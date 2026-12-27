import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s33639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940022812) (lf 792723700276658212) (lf 57349)) (node (lf 91277957943850287122137102) (lf 139650057355316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 1062934733740933134) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 8560117987306438590472) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 73733) (lf 1008913530458210348) (lf 1044926379995103270) (lf 73733)) (node (lf 65424767508503) (lf 9150593961442522431532) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056415) (lf 1130533259848810532) (lf 2056415) (lf 2056415)) (node (lf 8120901689) (lf 747674509863337996) (lf 8120901689) (lf 8120901689))) (node (node (lf 14295408773) (lf 1116998268757762112) (lf 936857587298123844) (lf 14295408773)) (node (lf 2056371) (lf 9372062982216054931510) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 114362363895876) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 7231916388498450808846) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981061849222) (lf 136349911810076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 1130511267736879112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 630578720528236552) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 114359142121492) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 1135014318951071772) (lf 882795692824231972) (lf 1335435)) (node (lf 35737416622125) (lf 116561655005256) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470204565) (lf 891797948303196180) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440148023) (lf 1044949471886901256) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3020136461) (lf 1116988376039227438) (lf 7305793455477668479024) (lf 3020136461)) (node (lf 135802505322663) (lf 7822320302841473335342) (lf 135802505322663) (lf 135802505322663)) (node (lf 761885) (lf 137999850078246) (lf 761885) (lf 761885)) (node (lf 2089211) (lf 828739303156154380) (lf 2089211) (lf 2089211))) (node (node (lf 12416376969) (lf 1144024269602144328) (lf 9076861041537218084932) (lf 12416376969)) (node (lf 12953559197) (lf 9298276011418640646208) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 138001997561926) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 882783598196326414) (lf 3522845) (lf 3522845))) (node (node (lf 7046897701) (lf 7822239228152575868956) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 698136016963354636) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718443) (lf 6051198663690790535176) (lf 17114718443) (lf 17114718443)) (node (lf 3342681) (lf 6494001593950499291158) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 1062939679261392932) (lf 11074084997)) (node (lf 12282405043) (lf 139653010145376) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164759) (lf 828747553654112278) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 6493893502061884063756) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95667109314694) (lf 1116991671687995444) (lf 1098992670099800112) (lf 95667109314694)) (node (lf 66524816023605) (lf 9372062977818008420398) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101321431) (lf 114361021718576) (lf 15101321431) (lf 15101321431)) (node (lf 140204310388927) (lf 1044949472155336716) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10537312397) (lf 1117010363385823299) (lf 130855843250264) (lf 10537312397)) (node (lf 12953575607) (lf 9371909876321398472788) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 127553751547992) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 6493929535256949604372) (lf 3424565) (lf 3424565))) (node (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 138002669076492) (lf 128106595147913) (lf 128106595147913)) (node (lf 130857723298000) (lf 6493992579054663139336) (lf 130857723298000) (lf 130857723298000)) (node (lf 3178857) (lf 882787996242837526) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617434119) (lf 17046986878) (lf 7231952430489609371686) (lf 2617434119)) (node (lf 134702322573477) (lf 8265006130714777223212) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526963769429) (lf 1130538756467507222) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393817) (lf 936831195260567564) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3422740499) (lf 1135014320695902262) (lf 891813887195267128) (lf 3422740499)) (node (lf 516139) (lf 9150593965840568942644) (lf 516139) (lf 516139)) (node (lf 942183) (lf 891813891691561016) (lf 942183) (lf 942183)) (node (lf 1729451534465302624) (lf 6125057700878335901710) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 99517413499013) (lf 1144050655733727352) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 698134917183275016) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 1071986464089030764) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522881) (lf 7231916391796985692180) (lf 3522881) (lf 3522881))) (node (node (lf 130304007577741) (lf 98967723868206) (lf 130304007577741) (lf 130304007577741)) (node (lf 182526178721804) (lf 1130494775464869902) (lf 182526178721804) (lf 182526178721804)) (node (lf 68727597867123) (lf 8707610875103090622472) (lf 68727597867123) (lf 68727597867123)) (node (lf 3228023) (lf 9076861016248450646038) (lf 3228023) (lf 3228023))))) (node (node (node (node (lf 548883) (lf 878296495806578716) (lf 9002803831672416895012) (lf 548883)) (node (lf 131403519221927) (lf 117659958689846) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972254741) (lf 1130537656418992142) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 8560172030501967134728) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13490004101) (lf 1135001675037114412) (lf 8707908129171172032550) (lf 13490004101)) (node (lf 101717107957927) (lf 9372062976718496792620) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728667) (lf 1130538757407031332) (lf 1728667) (lf 1728667)) (node (lf 136905775456441) (lf 6789194529629104635916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256777044238822162438) (lf 1135014321366990912) (lf 9002902928456405270596) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 9371846814931498893376) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 107760394633284) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 8560081961807954444302) (lf 3277077) (lf 3277077))) (node (node (lf 2617548809) (lf 7084324429206577840156) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821732469624815622) (lf 138002669043720) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484331) (lf 9076428662987640897544) (lf 16980484331) (lf 16980484331)) (node (lf 3539279) (lf 1062930883168370708) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 13087637548) (lf 936857585150640164) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 139651399532616) (lf 4362477615) (lf 4362477615)) (node (lf 1098995421161226388) (lf 1044920335634071572) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213253971786519461942) (lf 1044909887320686600) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 95118293049483) (lf 1144009973803499566) (lf 8707746005082144538672) (lf 95118293049483)) (node (lf 9076653869361651925142) (lf 9371846805035894243374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1130533259983028262) (lf 15101304989) (lf 15101304989)) (node (lf 8389566573) (lf 9076626823570268815372) (lf 8389566573) (lf 8389566573))) (node (node (lf 1515657) (lf 963886881576763476) (lf 1098992671576195142) (lf 1515657)) (node (lf 16980091061) (lf 8265096218100487585864) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 1130533262130511942) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 891790797451083790) (lf 3162407) (lf 3162407))) (node (node (lf 7046832137) (lf 8265006121918684200988) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 738667307118845964) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718383) (lf 7231790284410349322248) (lf 17114718383) (lf 17114718383)) (node (lf 3473755) (lf 747680007421476886) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 9003056033251550101540) (lf 13221601413)) (node (lf 16308953267) (lf 7084333445201925619756) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 1130512368188047382) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310323383) (lf 936826797213990924) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11678113926) (lf 1144013269854871604) (lf 1107982273275953200) (lf 11678113926)) (node (lf 12416639157) (lf 7379562419573154644020) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 1044931880975925296) (lf 1843297) (lf 1843297)) (node (lf 1148555359906676926) (lf 1062926485121859596) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1843357) (lf 1144031961552699459) (lf 1062977062656868440) (lf 1843357)) (node (lf 17114325175) (lf 9372062998708729348180) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 130852286480472) (lf 16040927463) (lf 16040927463)) (node (lf 3473719) (lf 6789140490831622602772) (lf 3473719) (lf 3473719))) (node (node (lf 90671650296583557193433100) (lf 9372062967922403770396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 1130531059214909452) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857454665904) (lf 936838891573641224) (lf 130857454665904) (lf 130857454665904)) (node (lf 3342701) (lf 936857584211116054) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10134560903) (lf 878297596391964716) (lf 8560118003799113007142) (lf 10134560903)) (node (lf 134702591025301) (lf 8265042159511796252716) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900403601495457864) (lf 792723704772952100) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121147449) (lf 6789140486433576091660) (lf 8121147449) (lf 8121147449))) (node (node (lf 1220629) (lf 900825489529700416) (lf 114361558040632) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 9372062981116543303732) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892581) (lf 101165472350264) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 936838891976294414) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682631049378) (lf 1144052854756982908) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 1130484879457419272) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 1108015261108060268) (lf 16712016101) (lf 16712016101)) (node (lf 3227973) (lf 936849887495389204) (lf 3227973) (lf 3227973))) (node (node (lf 8707655931444491223180) (lf 116559910174766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 183624750645262) (lf 1130504671069667342) (lf 183624750645262) (lf 183624750645262)) (node (lf 68727329169461) (lf 7305703361494888349704) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342711) (lf 7231871364596804927524) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1204357) (lf 878307490923020316) (lf 936849888569131044) (lf 1204357)) (node (lf 7010555477762724118670) (lf 139650191573046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762089264516544363790356) (lf 747682760227078164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513076) (lf 9076680864566774104072) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9597722763) (lf 1144021519279570988) (lf 7231952435987167510576) (lf 9597722763)) (node (lf 105015777091735) (lf 8264961095818015064110) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 828753601303609382) (lf 1810525) (lf 1810525)) (node (lf 136905708437688) (lf 792710506137124876) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429642887) (lf 963880284506996808) (lf 1098992671441977412) (lf 14429642887)) (node (lf 4094074925) (lf 9298113881832055013440) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 1062957274601717828) (lf 7852630117) (lf 7852630117)) (node (lf 3277079) (lf 7305739393590442262542) (lf 3277079) (lf 3277079))) (node (node (lf 7046832167) (lf 9371720694350722990108) (lf 7046832167) (lf 7046832167)) (node (lf 127008023044231) (lf 1130531058946473992) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484269) (lf 6493893499862860808200) (lf 16980484269) (lf 16980484269)) (node (lf 3473749) (lf 6493992586751244533782) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 12080144436) (lf 9076689887159191650340) (lf 4630585349)) (node (lf 532529) (lf 138552693194836) (lf 532529) (lf 532529)) (node (lf 65426915254343) (lf 1098963531162615828) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775538391) (lf 1107960283043397640) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 94567463469188) (lf 864790088998453300) (lf 936857585955946544) (lf 94567463469188)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 1135030266232471708) (lf 1130537658029604902) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1139548161054703836) (lf 8560172032700990390284) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269907) (lf 1117009263874179139) (lf 1071965570348023878) (lf 1269907)) (node (lf 9298023808193998979228) (lf 9150593976835685220424) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041038983332) (lf 16846028888) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375405) (lf 1098992667818098702) (lf 3375405) (lf 3375405))) (node (node (lf 11745468587) (lf 7896107269240841109532) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 1130494775330652172) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960177) (lf 9002677715489687502856) (lf 16040960177) (lf 16040960177)) (node (lf 3408225) (lf 7305703369191469744150) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231916401692590342182) (lf 7231862348606289805445)) (node (lf 31339638464533) (lf 9371729710346070769708) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1044920335768289302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363702) (lf 6789068428839538032652) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3288457225) (lf 963870386754863158) (lf 936856486981173304) (lf 3288457225)) (node (lf 16711622839) (lf 9298023803242437673012) (lf 16711622839) (lf 16711622839)) (node (lf 15101321425) (lf 1071953478740197424) (lf 15101321425) (lf 15101321425)) (node (lf 8523849793) (lf 9003056020057410568204) (lf 8523849793) (lf 8523849793))) (node (node (lf 319523) (lf 1135030262339436640) (lf 1108019656671527000) (lf 319523)) (node (lf 4362543153) (lf 9371954913417183887446) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 1062977065811017832) (lf 16577847527) (lf 16577847527)) (node (lf 3440955) (lf 8560027921910960783380) (lf 3440955) (lf 3440955))) (node (node (lf 90673421238059478307602444) (lf 105564659515436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249747592) (lf 1130537656284774412) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 111830139851395719213236274) (lf 9002749773083725561864) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3309935) (lf 114359276339222) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11208351879) (lf 864785690951942188) (lf 882796792335859750) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 8265096202707324796972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844770111514) (lf 891802896575283236) (lf 12765696389844770111514) (lf 12765696389844770111514)) (node (lf 8121131113) (lf 738667310608580620) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981059645083369476) (lf 954868679756505152) (lf 1062950674377670712) (lf 10182981059645083369476)) (node (lf 1548443) (lf 8265006136212335362102) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 1062950677531951160) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 7231871352502177021966) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 95667980976156) (lf 1368103) (lf 1368103)) (node (lf 5704851525) (lf 1130493675550572552) (lf 5704851525) (lf 5704851525)) (node (lf 1925227) (lf 1130538762775740532) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 936856484565254164) (lf 3211591) (lf 3211591))) (node (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130512367651176462) (lf 1728595) (lf 1728595)) (node (lf 112434676557187076642734132) (lf 8707655911099364409352) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3416479) (lf 8560036937906308562980) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 1008913529384468508) (lf 9002839860469435924516) (lf 1204359)) (node (lf 8781505959783715618958) (lf 123158187999296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 117112149942421) (lf 828747553519894548) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040562678857908) (lf 8707754990291166740488) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 13624270987) (lf 954870335063883822) (lf 8560118009296671146032) (lf 13624270987)) (node (lf 135802102669463) (lf 8265006131814288850990) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 891803996086911014) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 9076590794773249785868) (lf 1024123) (lf 1024123))) (node (node (lf 1237141) (lf 1135017065582231619) (lf 1098986069003272260) (lf 1237141)) (node (lf 8389107757) (lf 9371909865326282195008) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 1107993270875504708) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 9002839848374808018958) (lf 3391773) (lf 3391773))) (node (node (lf 3825606693) (lf 9371729701549977747484) (lf 3825606693) (lf 3825606693)) (node (lf 8486466154191170060422) (lf 1098963530357309448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960495) (lf 639585919782993928) (lf 7449960495) (lf 7449960495)) (node (lf 3178841) (lf 936838892513165334) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630683653) (lf 12886237248) (lf 1071971071530221604) (lf 4630683653)) (node (lf 12953460909) (lf 138552827412566) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 747682760361295894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204444672183) (lf 9076842994153359736840) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1171471) (lf 954870335466537012) (lf 8781541988576371720240) (lf 1171471)) (node (lf 4362543159) (lf 9150593962542034059310) (lf 4362543159) (lf 4362543159)) (node (lf 8523620447) (lf 882802294390292528) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 8560181039900245147660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164980977407000588) (lf 1135023667417153620) (lf 9076861042636729712710) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 9372062992111659581512) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 138004548681836) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 1071934784022446094) (lf 3359023) (lf 3359023))) (node (node (lf 15772016811) (lf 9371900838335818137628) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 882790748511567884) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709713) (lf 936831194992132104) (lf 15906709713) (lf 15906709713)) (node (lf 3539297) (lf 7305739397988488773654) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764803079) (lf 16912449571) (lf 8560081975002093977638) (lf 4764803079)) (node (lf 93089501971846011145191444) (lf 8264961094718503436332) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372058511608756486326) (lf 6051207673089068548108) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 149536802717708) (lf 1008913531129298998) (lf 8781532985775163473976) (lf 149536802717708)) (node (lf 16711688377) (lf 8265096207105371308084) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 1107982275759226928) (lf 876645) (lf 876645)) (node (lf 8389599329) (lf 936830095883141134) (lf 8389599329) (lf 8389599329))) (node (node (lf 1466531) (lf 1144037463741677664) (lf 9076897092324469669996) (lf 1466531)) (node (lf 12953559225) (lf 9298276029010826690656) (lf 12953559225) (lf 12953559225)) (node (lf 16577781927) (lf 1099005862830047336) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 936839991890591764) (lf 3375425) (lf 3375425))) (node (node (lf 103915728511141) (lf 123156845821996) (lf 103915728511141) (lf 103915728511141)) (node (lf 7315431437) (lf 738675560569667598) (lf 7315431437) (lf 7315431437)) (node (lf 16577880243) (lf 7305658325498614562824) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 1098960780235833366) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13356032135) (lf 954857684640227372) (lf 891803991590617126) (lf 13356032135)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 90170356072484) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 6494001588452941152268) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312389) (lf 963877535526600768) (lf 9003056044246666379320) (lf 10537312389)) (node (lf 1564827) (lf 9371909859828724056118) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 1130537659237564472) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 8560036925811680657422) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 109961632350236) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 1130500272620437512) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726059) (lf 6493884492663606050824) (lf 15906726059) (lf 15906726059)) (node (lf 3457353) (lf 8781532965983954173972) (lf 3457353) (lf 3457353))) (node (node (lf 61026049777679) (lf 116560312827956) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 85221681332238) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 7231952413996934955016) (lf 139104664576213) (lf 139104664576213)) (node (lf 3359103) (lf 6789194542823244169252) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 10469531676) (lf 8560081973902582349860) (lf 155653)) (node (lf 97318524510375) (lf 105565330604086) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933972369477) (lf 1071941932995690510) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641205973) (lf 7305793433487435923464) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 4899020805) (lf 1116987276527599660) (lf 1062940778773020710) (lf 4899020805)) (node (lf 65424633159703) (lf 9298167914032467279916) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 1071946881670430756) (lf 1826971) (lf 1826971)) (node (lf 66527500640313) (lf 8560036924712169029644) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14295670933) (lf 1116999922857476160) (lf 891820484265033796) (lf 14295670933)) (node (lf 1400987) (lf 7822320312737077985344) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 138002669535300) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 7305703364793423233038) (lf 3522833) (lf 3522833))) (node (node (lf 8486322024707295297670) (lf 138548935098396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 891797947497889800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389501035) (lf 8559919828922833928200) (lf 8389501035) (lf 8389501035)) (node (lf 3359055) (lf 1044949472692207636) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 1144003926019784732) (lf 8560172045895129923620) (lf 1597579)) (node (lf 3288719405) (lf 123158724870216) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364932) (lf 1130512368053829652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 1062963870396416008) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 237581) (lf 1116999921649516590) (lf 936856486444302384) (lf 237581)) (node (lf 135801968320663) (lf 7896107279136445759534) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369885) (lf 1044926383417786406) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 8560117989505461846028) (lf 2056435) (lf 2056435))) (node (node (lf 1220745) (lf 963886874261880867) (lf 114362497564742) (lf 1220745)) (node (lf 16980123837) (lf 9372062987713613070400) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 1044943975603830854) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 8560172033800502018062) (lf 3195173) (lf 3195173))) (node (node (lf 7046733833) (lf 8264961085922410414108) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 1130481581190922252) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 6124985639985762959368) (lf 16040943791) (lf 16040943791)) (node (lf 3359067) (lf 6789149499130388987926) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 14228414548) (lf 1098968476817227812) (lf 13221568645)) (node (lf 12148170899) (lf 138555109113976) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1130504671606538262) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 6789041407241773760524) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9597698182) (lf 1135006073083625524) (lf 1044931877553242160) (lf 9597698182)) (node (lf 8120639541) (lf 9372080992216517935150) (lf 8120639541) (lf 8120639541)) (node (lf 17114603743) (lf 138002669371440) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443678942) (lf 1098992667683880972) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12684861581) (lf 1117010368419266646) (lf 134154378182744) (lf 12684861581)) (node (lf 12953575599) (lf 9150593983432754987092) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 138004279394392) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 936831195797438484) (lf 3359031) (lf 3359031))) (node (node (lf 59926672416805) (lf 9298167905236374257692) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 85221547114508) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857723297968) (lf 6789140484234552836104) (lf 130857723297968) (lf 130857723297968)) (node (lf 3211625) (lf 8560172038198548529174) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764917767) (lf 17046683715) (lf 7305739406784581795878) (lf 4764917767)) (node (lf 103916265447589) (lf 9150449846254446313516) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769417) (lf 747687700647411739) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440393785) (lf 8559964867118130970636) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013707411) (lf 1144014371850010678) (lf 8560181064089500958776) (lf 12013707411)) (node (lf 417835) (lf 9298167918430513791028) (lf 417835) (lf 417835)) (node (lf 843811) (lf 1130512370469748792) (lf 843811) (lf 843811)) (node (lf 3162371) (lf 6493992582353198022670) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 1144050653250650179) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 1130480481410842632) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 1130534364192292972) (lf 16712016103) (lf 16712016103)) (node (lf 3547567) (lf 7305703368091958116372) (lf 3547567) (lf 3547567))) (node (node (lf 130303739076749) (lf 100067235512366) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495254456089477132) (lf 792718756098211854) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 68727597867093) (lf 9002758780282980319240) (lf 68727597867093) (lf 68727597867093)) (node (lf 3252619) (lf 9076897045045469675542) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955829489692) (lf 9076590807967389319204) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 123157516910646) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610133) (lf 698140415546802196) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 8707745983091911983112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 109960357789828) (lf 1135014320024813612) (lf 9003056034351061729318) (lf 109960357789828)) (node (lf 101717107957911) (lf 9372080991117006307372) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056395) (lf 792724804284579878) (lf 2056395) (lf 2056395)) (node (lf 136905641238713) (lf 7231916387398939181068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1252047979033059334) (lf 1144019869408149568) (lf 114362363347012) (lf 1252047979033059334)) (node (lf 4362575917) (lf 7896161332227578953792) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 138001863344196) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 9002803819577788989454) (lf 3293461) (lf 3293461))) (node (node (lf 7046750245) (lf 7895981168451274506268) (lf 7046750245) (lf 7046750245)) (node (lf 127008023060679) (lf 85221278679048) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726061) (lf 5534662808028219293704) (lf 15906726061) (lf 15906726061)) (node (lf 3375445) (lf 1071938082557329428) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 11678277678) (lf 891802892078989348) (lf 1089541)) (node (lf 4362477613) (lf 117661971955796) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 1130531059751780372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113038991888536552793096246) (lf 1062924286098604040) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 95118293049477) (lf 1144021519413788718) (lf 8781532981377116962864) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 8265096203806836424750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353237) (lf 1071947981182058534) (lf 16980353237) (lf 16980353237)) (node (lf 8389500989) (lf 7305793435686459179020) (lf 8389500989) (lf 8389500989))) (node (node (lf 101165137297544) (lf 1008922871206674499) (lf 1107999870830952518) (lf 101165137297544)) (node (lf 12684992669) (lf 9150539933640156676168) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 1130534361642156102) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 8560181040999756775438) (lf 3211559) (lf 3211559))) (node (node (lf 7046897673) (lf 9150449837458353291292) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745221) (lf 738675560435449868) (lf 57730333745221) (lf 57730333745221)) (node (lf 1144045712696983726) (lf 936830095480487944) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3539291) (lf 8560036930209727168534) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 9076843009546522525732) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 7379481350381815316524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 138002669158422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 639588118806249484) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 95667109314694) (lf 1144021519816441908) (lf 9003056039848619868208) (lf 95667109314694)) (node (lf 136901614297269) (lf 7822284277342989189172) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338137) (lf 1130531061630828592) (lf 6510338137) (lf 6510338137)) (node (lf 9408965512754617893054) (lf 1098955282677694476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843393) (lf 1144031966183538774) (lf 1099005860212703320) (lf 1843393)) (node (lf 17114325167) (lf 9372081013107238862932) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 138004682096728) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 7231862348601457147924) (lf 3506487) (lf 3506487))) (node (node (lf 90673421238059478307651620) (lf 95669054717996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 1062934733606715404) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 129757943038128) (lf 738665111585325064) (lf 129757943038128) (lf 129757943038128)) (node (lf 3211631) (lf 891795195497594902) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11208302727) (lf 810742501865848876) (lf 9002839861568947552294) (lf 11208302727)) (node (lf 134702322458773) (lf 9298059827641410191404) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900407449987498056) (lf 1130500274499485732) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440295513) (lf 7231862344203410636812) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46732801187861) (lf 900825483422752832) (lf 1044949475108126776) (lf 46732801187861)) (node (lf 1564861) (lf 9372080995515052818484) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 138001058037816) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 8560027918612425900046) (lf 3260675) (lf 3260675))) (node (node (lf 1026915284114751620) (lf 1144052852273938499) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 698140414741495816) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 1130538762238869612) (lf 15638241481) (lf 15638241481)) (node (lf 3260741) (lf 828743701202665492) (lf 3260741) (lf 3260741))) (node (node (lf 8707709976289488486540) (lf 117659421818926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 183625824583694) (lf 882790748645785614) (lf 183625824583694) (lf 183625824583694)) (node (lf 112434676557187077582389332) (lf 936845488643506184) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3449251) (lf 7305658340891777351716) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 900809546141335580) (lf 828752497295687716) (lf 1335429)) (node (lf 8781505959783715651750) (lf 109964048269376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 1130494775867523092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618382004) (lf 936857583271591944) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11476770955) (lf 819750800632234030) (lf 7305739412282139934768) (lf 11476770955)) (node (lf 135802505339063) (lf 9371765740242601426990) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321749) (lf 1130504672680280102) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 8560081960708442816524) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429905047) (lf 1008916280780783688) (lf 1044942872669519940) (lf 14429905047)) (node (lf 4094074909) (lf 9371900858127027437632) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637)) (node (lf 3293463) (lf 936849887092736014) (lf 3293463) (lf 3293463))) (node (node (lf 3825524745) (lf 7084333436405832597532) (lf 3825524745) (lf 3825524745)) (node (lf 1035945575462789314) (lf 1062934733338279944) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127590573) (lf 7231763262812585050120) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539285) (lf 6789140491931134230550) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 13087703092) (lf 114360215863332) (lf 1409392645)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1130537656821645332) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775538359) (lf 8707908112678497615880) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 94568470126730) (lf 900827139937992756) (lf 891809489148756016) (lf 94568470126730)) (node (lf 35737953558581) (lf 9150548926545760272430) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 1130538757541249062) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 8781532961585907662860) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269899) (lf 1117009268907638868) (lf 1098987168514900038) (lf 1269899)) (node (lf 1564735) (lf 9298167929425630068808) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 127557308735592) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 1107999867072856078) (lf 3391789) (lf 3391789))) (node (node (lf 11611234443) (lf 8265042150715703230492) (lf 11611234443) (lf 11611234443)) (node (lf 12101460469257547055112) (lf 792718755963994124) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040927441) (lf 6493929528659879837704) (lf 16040927441) (lf 16040927441)) (node (lf 3473761) (lf 792716003695263766) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 16644333688) (lf 7305703377987562766374) (lf 1105927)) (node (lf 64325255864357) (lf 7084360466799689891884) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 1130531059885998102) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372063017957968232630) (lf 936830095748923404) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3288440841) (lf 963877534855512118) (lf 882806687940509752) (lf 3288440841)) (node (lf 12953526453) (lf 7822320306140008218676) (lf 12953526453) (lf 12953526453)) (node (lf 15101305041) (lf 1130534360165761072) (lf 15101305041) (lf 15101305041)) (node (lf 8523817057) (lf 9076842996352382992396) (lf 8523817057) (lf 8523817057))) (node (node (lf 1351843) (lf 1135030259721961539) (lf 9076861061328427384936) (lf 1351843)) (node (lf 11806208975238779568176) (lf 9298276023513268551766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 1130533264412213352) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 6494001592850987663380) (lf 3473723) (lf 3473723))) (node (node (lf 97318390292645) (lf 109962706092076) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249731208) (lf 1107970729880502284) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577896691) (lf 6494001586253917896712) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 1107999867609726998) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 900814494413422636) (lf 8560172046994641551398) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 9150539918246993887276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 1130512369127571492) (lf 1827037) (lf 1827037)) (node (lf 8121131097) (lf 8560027917512914272268) (lf 8121131097) (lf 8121131097))) (node (node (lf 10182981059645553156100) (lf 954870336271843392) (lf 1071957873766629432) (lf 10182981059645553156100)) (node (lf 2056381) (lf 9150449851752004452406) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 1130533261190987832) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 7305658328797149446158) (lf 3350935) (lf 3350935))) (node (node (lf 3691372583) (lf 98966515908636) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115941660810297348) (lf 747682759421771784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 5239505895649074839560) (lf 7449976939) (lf 7449976939)) (node (lf 3260743) (lf 882786896731209748) (lf 3260743) (lf 3260743))) (node (node (lf 26941189316623) (lf 139649654702126) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 114359612325902) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028083) (lf 8781442887394336833544) (lf 139104933028083) (lf 139104933028083)) (node (lf 3473789) (lf 8707610890496253411364) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335431) (lf 1116982328255512604) (lf 9076626836764408348708) (lf 1335431)) (node (lf 8781505959233624260750) (lf 136352327729216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 1130504671472320532) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 9002902895471056437256) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 1008901984982138926) (lf 8707691961886615994416) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 9150449847353957941294) (lf 100617327796375) (lf 100617327796375)) (node (lf 761941) (lf 1130512369261789222) (lf 761941) (lf 761941)) (node (lf 1040507) (lf 7231952416195958210572) (lf 1040507) (lf 1040507))) (node (node (lf 10134659209) (lf 1135017070347386952) (lf 8707908145663846449220) (lf 10134659209)) (node (lf 8389107741) (lf 9150593972437638709312) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 1130538759554515012) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 9076626824669780443150) (lf 3440925) (lf 3440925))) (node (node (lf 3288637449) (lf 7822230220953321111580) (lf 3288637449) (lf 3288637449)) (node (lf 1035945575395639430) (lf 1130537656016338952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 8559928836122088685576) (lf 7449927727) (lf 7449927727)) (node (lf 3211609) (lf 738672808166719510) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 1098992669294493732) (lf 4630814725)) (node (lf 105564995961004) (lf 139652339056726) (lf 105564995961004) (lf 105564995961004)) (node (lf 103366625961301253300994070) (lf 1130494776001740822) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775440087) (lf 9076861008551869251592) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 122891) (lf 1008905283517022260) (lf 9002902917461288992816) (lf 122891)) (node (lf 66524816023607) (lf 9298167915131978907694) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1130511270421233712) (lf 778327) (lf 778327)) (node (lf 2089087) (lf 8707754992490189996044) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606868) (lf 1144030862041055299) (lf 9076897071433748742214) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 9372081006510169096264) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 138004682899566) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 1098956382189322254) (lf 3457327) (lf 3457327))) (node (node (lf 15771984011) (lf 8265105201110486532124) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 891797947766325260) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709681) (lf 675614716802023432) (lf 15906709681) (lf 15906709681)) (node (lf 3162467) (lf 828744800714293270) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1543626759) (lf 16912769148) (lf 8707655927592038826022) (lf 1543626759)) (node (lf 93091568025198314593337380) (lf 7379562415175108132908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 1098963531296833558) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 6124994649384040972300) (lf 2039929) (lf 2039929))) (node (node (lf 149536802717704) (lf 1116992774085738550) (lf 9002893914660080746552) (lf 149536802717704)) (node (lf 1116998273120780468) (lf 9150539922645040398388) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942181) (lf 1130538758212337712) (lf 942181) (lf 942181)) (node (lf 8389599297) (lf 6124994650483552600078) (lf 8389599297) (lf 8389599297))) (node (node (lf 1351717) (lf 1135043456478969976) (lf 1351717) (lf 1351717)) (node (lf 12953559217) (lf 9372063005305799114848) (lf 12953559217) (lf 12953559217)) (node (lf 15503777959) (lf 1130537662458789992) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 747678907909849108) (lf 3408193) (lf 3408193))) (node (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 182526178721860) (lf 1130493675953225742) (lf 182526178721860) (lf 182526178721860)) (node (lf 16309182643) (lf 936839991085285384) (lf 16309182643) (lf 16309182643)) (node (lf 3309941) (lf 1107967979624792086) (lf 3309941) (lf 3309941)))) (node (node (node (lf 7305658333200028598407) (lf 963864884029186092) (lf 8560181054193896308774) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 9150548925446248644652) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 1044925283906158628) (lf 1810587) (lf 1810587)) (node (lf 66528305946681) (lf 6789149493632830849036) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12147990677) (lf 1008911880586788928) (lf 9076843020541638803512) (lf 12147990677)) (node (lf 2056383) (lf 9150593966940080570422) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 1130538758749208632) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 8707610878401625505806) (lf 3375377) (lf 3375377))) (node (node (lf 819750800901554310) (lf 116558702215196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026937276696404162) (lf 828747552714588168) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943819) (lf 7231754255613330292744) (lf 16040943819) (lf 16040943819)) (node (lf 3375437) (lf 936857584076898324) (lf 3375437) (lf 3375437))) (node (node (lf 91276186993368266130636814) (lf 123157382692916) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 137998239465486) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 7305739390291907379208) (lf 139104664576181) (lf 139104664576181)) (node (lf 3383707) (lf 7231916400593078714404) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 8707655926492527198244) (lf 155655)) (node (lf 105015240155303) (lf 109963377180726) (lf 105015240155303) (lf 105015240155303)) (node (lf 46734814781461) (lf 1130534357884059662) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205941) (lf 936856483759947784) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 598025) (lf 1116987273641484332) (lf 1071947978161979430) (lf 598025)) (node (lf 93694038668630720082395158) (lf 9371954890327439704108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 1130534359360454692) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 8707610877302113878028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7822230220957683957892) (lf 1135012670153392192) (lf 8560181070686570725444) (lf 7822230220957683957892)) (node (lf 2056363) (lf 8265042170506912530496) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 107758045659163) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 936845489046159374) (lf 3178773) (lf 3178773))) (node (node (lf 3288653861) (lf 139648446742556) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 1130512367248523272) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 8707493781512778776584) (lf 8389500973) (lf 8389500973)) (node (lf 3408207) (lf 1098992668220751892) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335443) (lf 1144021518205829148) (lf 8707745998485074772004) (lf 1335443)) (node (lf 4362477615) (lf 136352864600136) (lf 4362477615) (lf 4362477615)) (node (lf 990909030104334484) (lf 138002669142036) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113039213253971786519593046) (lf 1098992667415445512) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 368653) (lf 1135002774548742190) (lf 882802289893998640) (lf 368653)) (node (lf 7010591510958326464662) (lf 8265042160611307880494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 1130531060959739942) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 8707691942095406694412) (lf 2056427) (lf 2056427))) (node (node (lf 1515669) (lf 963886879429279828) (lf 1044949476047650886) (lf 1515669)) (node (lf 12685058221) (lf 9372081002112122585152) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1130531063107223622) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 8781532962685419290638) (lf 3309861) (lf 3309861))) (node (node (lf 3825606665) (lf 7379562406379015110684) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745223) (lf 698139315498287116) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718439) (lf 6493920521460625080328) (lf 17114718439) (lf 17114718439)) (node (lf 3391835) (lf 7231871356900223533078) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 14227767363) (lf 1107975676206186532) (lf 10000375941)) (node (lf 16308936883) (lf 139654620758136) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 882790749182656534) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 7231763265011608305676) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 95667109314694) (lf 1135014320561684532) (lf 1071953475720118320) (lf 95667109314694)) (node (lf 8120705081) (lf 8264961099116549947444) (lf 8120705081) (lf 8120705081)) (node (lf 17114587351) (lf 96767425839152) (lf 17114587351) (lf 17114587351)) (node (lf 1148555360443678910) (lf 1107999866938638348) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8117414155484147122316) (lf 1135024762163740739) (lf 135253889826904) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 9298167936022699835476) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 129752774836312) (lf 7986798631) (lf 7986798631)) (node (lf 3408183) (lf 6125057704176870785044) (lf 3408183) (lf 3408183))) (node (node (lf 59926672416781) (lf 9371954881531346681884) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 137998105247756) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469257216176) (lf 7231862342004387381256) (lf 1071986469257216176) (lf 1071986469257216176)) (node (lf 3309929) (lf 8707745990788493377558) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 936849888703348774) (lf 4765048839)) (node (lf 101716973625493) (lf 9371810775139363586092) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438565960) (lf 747687708499165220) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8121147497) (lf 6125057699778824273932) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161191059) (lf 1144014369366499382) (lf 9002902921859335503928) (lf 14161191059)) (node (lf 1007667) (lf 9371954894725486215220) (lf 1007667) (lf 1007667)) (node (lf 942187) (lf 114361558589496) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 6789140487533087719438) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565637) (lf 1144050657881211000) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 15638257865) (lf 1099008061853302892) (lf 15638257865) (lf 15638257865)) (node (lf 3178821) (lf 792714904183635988) (lf 3178821) (lf 3178821))) (node (node (lf 6936768500368374268044) (lf 105564793733166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449665551) (lf 1130500273023090702) (lf 7449665551) (lf 7449665551)) (node (lf 68727597867061) (lf 6789194527430081380360) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277175) (lf 6494001601647080685604) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1106053) (lf 819744752848519196) (lf 7231952429390097743908) (lf 1106053)) (node (lf 96218744414351) (lf 136351656640566) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 1130485979774369812) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 8781532959386884407304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1138699) (lf 1144008874291871788) (lf 9076843010646034153510) (lf 1138699)) (node (lf 135802102669491) (lf 8264952088618760306734) (lf 135802102669491) (lf 135802102669491)) (node (lf 1663131) (lf 792724802137096230) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 7305703363693911605260) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282159251) (lf 1144019866924638272) (lf 1044949475913433156) (lf 12282159251)) (node (lf 4362575901) (lf 8265096213702441074752) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181)) (node (lf 3162391) (lf 9076590795872761413646) (lf 3162391) (lf 3162391))) (node (node (lf 3825606695) (lf 8264916049926136627228) (lf 3825606695) (lf 3825606695)) (node (lf 118210990497927) (lf 137997836812296) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 6051171642093026263048) (lf 16980484325) (lf 16980484325)) (node (lf 3391829) (lf 1098959680724205588) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 13087653934) (lf 8560181053094384680996) (lf 872488965)) (node (lf 401453) (lf 123159530176596) (lf 401453) (lf 401453)) (node (lf 1098999269653250196) (lf 1062934734143586324) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113039213253971785714155574) (lf 1071931485487562760) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 774704907278172292) (lf 819754099167117364) (lf 9002893910262034235440) (lf 774704907278172292)) (node (lf 9076653869361651826838) (lf 9150539919346505515054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 1130534359494672422) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 936856484028383244) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 237595) (lf 1008922877850550356) (lf 1044943972181147718) (lf 237595)) (node (lf 16980091053) (lf 9298113886230101524552) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 1130537660177088582) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 114358739468302) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 9371810766343270563868) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1130493675819008012) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960233) (lf 666607517547266056) (lf 16040960233) (lf 16040960233)) (node (lf 3318163) (lf 6789194535126662774806) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 9076861023945032040484) (lf 13221666949)) (node (lf 1482805) (lf 7895990184446622285868) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 85222218203158) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805189939383) (lf 8559928838321111941132) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1006739465) (lf 864791194952532022) (lf 9076861030542101807152) (lf 1006739465)) (node (lf 12953526455) (lf 8265006135112823734324) (lf 12953526455) (lf 12953526455)) (node (lf 6510321753) (lf 1062946279485440048) (lf 6510321753) (lf 6510321753)) (node (lf 8523849849) (lf 8707908114877520871436) (lf 8523849849) (lf 8523849849))) (node (node (lf 15033958556) (lf 1117015863829921888) (lf 1108013059601662040) (lf 15033958556)) (node (lf 1144019871287656622) (lf 9150593984532266614870) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638257863) (lf 138005084799064) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 936838892378947604) (lf 3359035) (lf 3359035))) (node (node (lf 90673421184014633310388236) (lf 98967589650476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 936859236700815496) (lf 1071941932861472780) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1990771) (lf 8560027915313891016712) (lf 1990771) (lf 1990771)) (node (lf 3244399) (lf 8560181045397803286550) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13355786375) (lf 819749701120606252) (lf 9076626837863919976486) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 9371846803936382615596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987481672) (lf 828752501791981604) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528440295481) (lf 7305649320498383061004) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182836931262867980292) (lf 900827140743299136) (lf 1062963873617641528) (lf 10182836931262867980292)) (node (lf 1548467) (lf 7379562420672666271798) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 1044936279022436408) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 6494001589552452780046) (lf 3285391) (lf 3285391))) (node (node (lf 1026919682161262724) (lf 1144052856904466556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 1130485978969063432) (lf 1728707) (lf 1728707)) (node (lf 16712016073) (lf 1130537662861443182) (lf 16712016073) (lf 16712016073)) (node (lf 3293509) (lf 8560117993903508357140) (lf 3293509) (lf 3293509))) (node (node (lf 8707709974640019669132) (lf 123156980039726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206729) (lf 1130511268139532302) (lf 15101206729) (lf 15101206729)) (node (lf 112434676557187077582258228) (lf 792708307113869320) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3187075) (lf 936839992964333604) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 900827138327379996) (lf 8560118002699601379364) (lf 1597573)) (node (lf 8781442908838841073806) (lf 116561118134336) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726246480931749908) (lf 792718756500865044) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9150688575524852891828) (lf 891787498916200456) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 13624254603) (lf 864786796906020910) (lf 936849889374437424) (lf 13624254603)) (node (lf 101717107859607) (lf 7822284274044454305838) (lf 101717107859607) (lf 101717107859607)) (node (lf 794717) (lf 882796796832153638) (lf 794717) (lf 794717)) (node (lf 136905708339384) (lf 8707655913298387664908) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 118209782145171) (lf 1117002669690388552) (lf 1062957271447437380) (lf 118209782145171)) (node (lf 8389107765) (lf 8265105220901695832128) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 1130534361507938372) (lf 7315693605) (lf 7315693605)) (node (lf 3326231) (lf 828740402667782158) (lf 3326231) (lf 3326231))) (node (node (lf 7046897703) (lf 8264925057125391384604) (lf 7046897703) (lf 7046897703)) (node (lf 963880284776317062) (lf 1130533257969762312) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1135037413930598572) (lf 7305550239107557474312) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359063) (lf 7231862349700968775702) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 12215148598) (lf 1044949473765949476) (lf 4630618117)) (node (lf 11879702701) (lf 123159664394326) (lf 11879702701) (lf 11879702701)) (node (lf 65426915254295) (lf 1107970730417373204) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672231) (lf 8781695088973470040072) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 774704907278172292) (lf 954862087988478004) (lf 8560181059691454447664) (lf 774704907278172292)) (node (lf 3825655861) (lf 9298122879135705120814) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 828759098861748272) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054572732) (lf 936857583540027404) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1286173) (lf 1135023665269669972) (lf 8707908146763358076998) (lf 1286173)) (node (lf 4362592311) (lf 9371954905720602493000) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 138004280246376) (lf 7449944167) (lf 7449944167)) (node (lf 3457325) (lf 1044913185855569934) (lf 3457325) (lf 3457325))) (node (node (lf 15772000427) (lf 8265096193911231774748) (lf 15772000427) (lf 15772000427)) (node (lf 12101532535098123517960) (lf 828747552983023628) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040927409) (lf 7231799291609604079624) (lf 16040927409) (lf 16040927409)) (node (lf 3490145) (lf 9076590800270807924758) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1543577607) (lf 16643981379) (lf 936845490656772134) (lf 1543577607)) (node (lf 64325255864341) (lf 7896017206044386557996) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603593) (lf 1062934734277804054) (lf 48934106603593) (lf 48934106603593)) (node (lf 9150697582724241866934) (lf 666609716570521612) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1225005487863463944) (lf 1008906383028650038) (lf 8560172056890246201400) (lf 1225005487863463944)) (node (lf 136902151184565) (lf 7896107282434980642868) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709958095056) (lf 1098975076504469552) (lf 123709958095056) (lf 123709958095056)) (node (lf 8523817025) (lf 9076861010750892507148) (lf 8523817025) (lf 8523817025))) (node (node (lf 1368227) (lf 1144037461594194016) (lf 9076897090125446414440) (lf 1368227)) (node (lf 12953575609) (lf 9372062999808240975958) (lf 12953575609) (lf 12953575609)) (node (lf 16040911015) (lf 1071984265065775208) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 6789149498030877360148) (lf 3506491) (lf 3506491))) (node (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246155) (lf 698139315632504846) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 6789149491433807593480) (lf 16443662547) (lf 16443662547)) (node (lf 3359091) (lf 1044917583902081046) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11208417415) (lf 900827139401121836) (lf 8707745999584586399782) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 9298113870836938735660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 114360216412196) (lf 1810643) (lf 1810643)) (node (lf 8121131065) (lf 8707601870102859120652) (lf 8121131065) (lf 8121131065))) (node (node (lf 12147925139) (lf 963875884313002048) (lf 1098979471933505592) (lf 12147925139)) (node (lf 1564851) (lf 9150539923744552026166) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 1071957876786708536) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 936839991487938574) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 1130494775062216712) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960235) (lf 5534653800828964536328) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 8560172037099036901396) (lf 3293511) (lf 3293511))) (node (node (lf 61026184060967) (lf 105565196386356) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 138002669092878) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 9002803816279254106120) (lf 136905641320661) (lf 136905641320661)) (node (lf 3506557) (lf 9002758795676143108132) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 1116999920441557020) (lf 7305793448880598712356) (lf 1597575)) (node (lf 1450033) (lf 138551351017536) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 882790749048438804) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511255) (lf 9076689871766028861448) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1155085) (lf 1008901980485607470) (lf 9002839867066505691184) (lf 1155085)) (node (lf 135801968418983) (lf 9298023799943902789678) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820701) (lf 138002669289510) (lf 6241820701) (lf 6241820701)) (node (lf 1007731) (lf 7305739392490930634764) (lf 1007731) (lf 1007731))) (node (node (lf 1237129) (lf 1144024267454660680) (lf 9003056050843736145988) (lf 1237129)) (node (lf 12953559221) (lf 9298167925027583557696) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 138002669551686) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 7305793436785970806798) (lf 3473693) (lf 3473693))) (node (node (lf 7046832165) (lf 8264952078723155656732) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 1107970729612066824) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 8707502788712033533960) (lf 8523735087) (lf 8523735087)) (node (lf 3277145) (lf 8560027923010472411158) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 1107999868549251108) (lf 9463472261)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 792718756635082774) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440055) (lf 6051171644292049518604) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 385039) (lf 1008913530995081268) (lf 9076689893756261417008) (lf 385039)) (node (lf 8120639543) (lf 9371954891426951331886) (lf 8120639543) (lf 8120639543)) (node (lf 8523604055) (lf 891809493645049904) (lf 8523604055) (lf 8523604055)) (node (lf 8523800687) (lf 9002902897670079692812) (lf 8523800687) (lf 8523800687))) (node (node (lf 10478164998020038606860) (lf 1008923970718318659) (lf 127557308317784) (lf 10478164998020038606860)) (node (lf 8523341879) (lf 9150548947436481200212) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 138005085552756) (lf 7986864231) (lf 7986864231)) (node (lf 3522863) (lf 9003056021156922195982) (lf 3522863) (lf 3522863))) (node (node (lf 8633859947400709554314) (lf 9150548916650155622428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 1130512367516958732) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906513073) (lf 8559964864919107715080) (lf 15906513073) (lf 15906513073)) (node (lf 3195235) (lf 8560117995003019984918) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617368583) (lf 16912449603) (lf 9002803832771928522790) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 7822284272944942678060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882121) (lf 1130537656955863062) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147509) (lf 6493929530858903093260) (lf 8121147509) (lf 8121147509))) (node (node (lf 149536802701320) (lf 1116999922186387510) (lf 9076680890955053170744) (lf 149536802701320)) (node (lf 499755) (lf 9150548929844295155764) (lf 499755) (lf 499755)) (node (lf 827459) (lf 882806692436803640) (lf 827459) (lf 827459)) (node (lf 8389402689) (lf 6493929531958414721038) (lf 8389402689) (lf 8389402689))) (node (node (lf 3557138469) (lf 1135043453861691459) (lf 3557138469) (lf 3557138469)) (node (lf 12953526449) (lf 9372081019704308629600) (lf 12953526449) (lf 12953526449)) (node (lf 1908841) (lf 1108013062084804712) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 8560036929110215540756) (lf 3473729) (lf 3473729))) (node (node (lf 130304007577765) (lf 138550008840236) (lf 130304007577765) (lf 130304007577765)) (node (lf 182525104783372) (lf 747682759824424974) (lf 182525104783372) (lf 182525104783372)) (node (lf 9224480056519836713138) (lf 747672310840082440) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162487) (lf 8707908120375079010326) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1122313) (lf 1008900885470511148) (lf 114360350081062) (lf 1122313)) (node (lf 31339772698647) (lf 9298122878036193493036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 1130531060825522212) (lf 1827027) (lf 1827027)) (node (lf 8121032793) (lf 7305658327697637818380) (lf 8121032793) (lf 8121032793))) (node (node (lf 14295474325) (lf 1008911876090257472) (lf 9076861034940148318264) (lf 14295474325)) (node (lf 1466539) (lf 9371954895824997842998) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 891820488761327684) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 9076545759876487626766) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981531652258) (lf 117658213859356) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 954873085387358340) (lf 1130504670667014152) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943787) (lf 7305541231908302716936) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 891794095985967124) (lf 3391821) (lf 3391821))) (node (node (lf 91277957943850287122169894) (lf 136351522422836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1044920335231418382) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028069) (lf 936849886690082824) (lf 139104933028069) (lf 139104933028069)) (node (lf 3473791) (lf 7305703376888051138596) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286739) (lf 774708756574732316) (lf 8781442902787499622436) (lf 286739)) (node (lf 97318524477583) (lf 116560447045686) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327403610181) (lf 1098963530759962638) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641074869) (lf 882780299661443080) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 13490004103) (lf 1116999921515298860) (lf 1107976775717814310) (lf 13490004103)) (node (lf 93696104730989123407855654) (lf 9298276000423524368428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1107975678689460260) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 9076545758776975998988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1252047976952643590) (lf 1135012667535679552) (lf 8707755023276515573828) (lf 1252047976952643590)) (node (lf 9224227824150015983770) (lf 9150485886046581620800) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 107762542116932) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 792711605648752654) (lf 3195157) (lf 3195157))) (node (node (lf 3825524773) (lf 6420241642551826022428) (lf 3825524773) (lf 3825524773)) (node (lf 5839069255) (lf 114359612276744) (lf 5839069255) (lf 5839069255)) (node (lf 13429788191944845590572) (lf 9002641686692668473352) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3457359) (lf 1044916484390453268) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 11544059948) (lf 8781532974780047196196) (lf 1597587)) (node (lf 401455) (lf 138551887888456) (lf 401455) (lf 401455)) (node (lf 1098999269653364884) (lf 137998642118676) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113039213253971786519593014) (lf 1107999866670202888) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 3020136461) (lf 1135014320159031342) (lf 8560172052492199690288) (lf 3020136461)) (node (lf 9076653869361651925158) (lf 9298059828740921819182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 1062940781927301158) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 9002839847275296391180) (lf 2072701) (lf 2072701))) (node (node (lf 12416360585) (lf 963886874261880899) (lf 1062963874557165638) (lf 12416360585)) (node (lf 12685058205) (lf 7896161336625625464904) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 1062958374113345606) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 936857583674245134) (lf 3326245) (lf 3326245))) (node (node (lf 7046897713) (lf 7822284264148849655836) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964745) (lf 1130484879725854732) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 6789068426640514777096) (lf 16040911023) (lf 16040911023)) (node (lf 3440987) (lf 936839992024809494) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 12282388627) (lf 139654889193596) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 1130511268676403222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323415) (lf 7305550241306580729868) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11678113930) (lf 1144013272338382900) (lf 1098975073886994480) (lf 11678113930)) (node (lf 106115288719541) (lf 9297978767246163886132) (lf 106115288719541) (lf 106115288719541)) (node (lf 139653010940118) (lf 138000521166896) (lf 139653010940118) (lf 139653010940118)) (node (lf 1148555360443547838) (lf 1044912086343942156) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1581213) (lf 1135024766928781398) (lf 1108015264664830060) (lf 1581213)) (node (lf 12819292335) (lf 9298276022413756923988) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 138004547862616) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 6493992585651732906004) (lf 3424567) (lf 3424567))) (node (node (lf 59926403915789) (lf 9298275991627431346204) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 1044920335097200652) (lf 128106595131529) (lf 128106595131529)) (node (lf 130857723101360) (lf 7305649318299359805448) (lf 130857723101360) (lf 130857723101360)) (node (lf 3244397) (lf 8781532967083465801750) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 828753596807315494) (lf 9597689991)) (node (lf 134702591025317) (lf 7822320301741961707564) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900407449987498068) (lf 1130494776941264932) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8121147481) (lf 6493992581253686394892) (lf 8121147481) (lf 8121147481))) (node (node (lf 7748434236364146507923) (lf 1144021519950659638) (lf 9076689898154307928120) (lf 7748434236364146507923)) (node (lf 352283) (lf 9298276004821570879540) (lf 352283) (lf 352283)) (node (lf 106994141370981130044981282) (lf 138002669436984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 7231862345302922264590) (lf 3195139) (lf 3195139))) (node (node (lf 810742502000967812) (lf 1144052852273938467) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 698139315229851656) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 1130537662727225452) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 7231952420594004721684) (lf 3195205) (lf 3195205))) (node (node (lf 8707709976289488486564) (lf 109962840309806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 183625824583750) (lf 828747553117241358) (lf 183625824583750) (lf 183625824583750)) (node (lf 66528305913909) (lf 7231916385199915925512) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309943) (lf 6789149506826970382372) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1138821) (lf 864780749122306076) (lf 7305739405685070168100) (lf 1138821)) (node (lf 131403384938639) (lf 138550679928886) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 738675560972320788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618513108) (lf 9002893888271801679880) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1006739467) (lf 1144008871808360492) (lf 9076861025044543668262) (lf 1006739467)) (node (lf 105015777091751) (lf 7896026214343152943150) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956932425629850) (lf 1130500274633703462) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933496) (lf 936845488911941644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642899) (lf 1144021520621748288) (lf 1062963874422947908) (lf 14429642899)) (node (lf 8389140541) (lf 9150539929242110165056) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149)) (node (lf 3211543) (lf 7231952417295469838350) (lf 3211543) (lf 3211543))) (node (node (lf 3288653833) (lf 9150359765465805717532) (lf 3288653833) (lf 3288653833)) (node (lf 127007083520135) (lf 1044920334828765192) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676909) (lf 6124958618387998687240) (lf 15906676909) (lf 15906676909)) (node (lf 3424597) (lf 9076861015148939018260) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 12080930868) (lf 8707755005684329529380) (lf 1409359877)) (node (lf 4362477613) (lf 136353669906516) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 1130533258775068692) (lf 1761367) (lf 1761367)) (node (lf 140204444672243) (lf 1098953083654438920) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85771370446980) (lf 864790095440904244) (lf 9076680886557006659632) (lf 85771370446980)) (node (lf 9076653868811560468630) (lf 9371900848231422787630) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 1098969578946330662) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 882782498684698636) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286299) (lf 1117009266760155220) (lf 1062958370959065158) (lf 1286299)) (node (lf 16980091037) (lf 8265105225299742343240) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 1130538759688732742) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 1044949472289554446) (lf 3326247) (lf 3326247))) (node (node (lf 3154485291) (lf 7822320292945868685340) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 747682759690207244) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960209) (lf 8559955857719852957704) (lf 16040960209) (lf 16040960209)) (node (lf 3375457) (lf 7231916392896497319958) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 6789194543922755797030) (lf 13221798021)) (node (lf 29140480991253) (lf 8264925065921484406828) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 137998776336406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957968363734) (lf 6493920523659648335884) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3288457229) (lf 864791188510081078) (lf 7305793459875714990136) (lf 3288457229)) (node (lf 136902151184567) (lf 9150449850652492824628) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348696) (lf 1130533260654116912) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523849825) (lf 8781695091172493295628) (lf 8523849825) (lf 8523849825))) (node (node (lf 303139) (lf 1117015860944044099) (lf 1108015258624950360) (lf 303139)) (node (lf 1581121) (lf 9298167937122211463254) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 138005219033176) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 738671708655091732) (lf 3391803) (lf 3391803))) (node (node (lf 90673421238059478307651596) (lf 100067101294636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 1098963530625744908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986913395) (lf 8707601867903835865096) (lf 7986913395) (lf 7986913395)) (node (lf 3285391) (lf 9002902903167637831702) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 864785697394393132) (lf 7305793449980110340134) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 7896161321232462676012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 882795697320525860) (lf 1007709) (lf 1007709)) (node (lf 66528440164409) (lf 936838891842076684) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10182981059645553156114) (lf 954868685058244672) (lf 1044936275599753272) (lf 10182981059645553156114)) (node (lf 1548459) (lf 7822284278442500816950) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 1130531062167699512) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 6789149494732342476814) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113556504708) (lf 94568469331996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 738675560167014408) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 1130538762373087342) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439))) (node (node (lf 8707709976289488437388) (lf 136351119769646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15034097864) (lf 891790796242771982) (lf 15034097864) (lf 15034097864)) (node (lf 112434528969722038816768052) (lf 8560081958509419560968) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3219847) (lf 747687704002871332) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 1008895937198424092) (lf 8707691955289546227748) (lf 1138823)) (node (lf 8781505959783715651726) (lf 117660629778496) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704470319301) (lf 1130500273425743892) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 8560181037701221892104) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11476787339) (lf 900827139535339566) (lf 828759094365454384) (lf 11476787339)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 1130511269750145062) (lf 8389402717) (lf 8389402717)) (node (lf 136905574121656) (lf 9002803818478277361676) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 963870385950048390) (lf 1117002666804314179) (lf 1071964470836396100) (lf 963870385950048390)) (node (lf 4094009373) (lf 9150548936441364922432) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 1130537660042870852) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 8560117990604973473806) (lf 3375389) (lf 3375389))) (node (node (lf 7046750217) (lf 9150368772665060474908) (lf 7046750217) (lf 7046750217)) (node (lf 1035937878814244998) (lf 1130534357481406472) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 936826796945555464) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 7305649325995941199894) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 1062963872275464228) (lf 2483200005)) (node (lf 12953460911) (lf 136353804124246) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 738675561106538518) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 9003056017858387312648) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 94568470126724) (lf 954862082686738484) (lf 8707755012281399296048) (lf 94568470126724)) (node (lf 66524279136309) (lf 9371909855430677545006) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 1130504673351368752) (lf 794719) (lf 794719)) (node (lf 1139548160517701820) (lf 891789697939456012) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478020865789331144716) (lf 1135023662652096579) (lf 9076843028238220197958) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 9298276015816687157320) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 129756331991148) (lf 7986815079) (lf 7986815079)) (node (lf 3506477) (lf 1062927584633487374) (lf 3506477) (lf 3506477))) (node (node (lf 11745452171) (lf 9298113862040845713436) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 1130504670935449612) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040730801) (lf 7305586267904576503816) (lf 16040730801) (lf 16040730801)) (node (lf 3514795) (lf 7231952421693516349462) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 16644595832) (lf 792724799788285990) (lf 2617319431)) (node (lf 64324987297813) (lf 8264952087519248678956) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882133) (lf 1130533258909286422) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372063017957162926262) (lf 8559955859918876213260) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 149534520999944) (lf 1008906378532118582) (lf 8707746009480191049784) (lf 149534520999944)) (node (lf 16711622837) (lf 8265042163909842763828) (lf 16711622837) (lf 16711622837)) (node (lf 843877) (lf 1130537658700693552) (lf 843877) (lf 843877)) (node (lf 8523620417) (lf 9076897039547911536652) (lf 8523620417) (lf 8523620417))) (node (node (lf 1400995) (lf 1144037459110920259) (lf 9076870070726705397868) (lf 1400995)) (node (lf 12953575601) (lf 9372081014206750490710) (lf 12953575601) (lf 12953575601)) (node (lf 16577781959) (lf 1130534363923857512) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935))) (node (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 128656485138570) (lf 1130485979371716622) (lf 128656485138570) (lf 128656485138570)) (node (lf 16577880275) (lf 7231871349203642138632) (lf 16577880275) (lf 16577880275)) (node (lf 3195253) (lf 1071939182068957206) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13355901063) (lf 954857689941966892) (lf 8781532975879558823974) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 9371900847131911159852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 138002669273124) (lf 1810635) (lf 1810635)) (node (lf 66528306077785) (lf 9002749775282748817420) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 117110136283283) (lf 963875879145463872) (lf 1107986671322464312) (lf 117110136283283)) (node (lf 1564843) (lf 9150548930943806783542) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 1130534360702631992) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 747675609374965774) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 105563585773596) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 792718755695558664) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726091) (lf 6124949611188743929864) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 8707745989688981749780) (lf 3342663) (lf 3342663))) (node (node (lf 61026184060943) (lf 109963242962996) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 78071231373326) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320629) (lf 9076590792574226530312) (lf 136905641320629) (lf 136905641320629)) (node (lf 3539325) (lf 9076545771971115532324) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 1134996726765027356) (lf 936856485638996004) (lf 1204363)) (node (lf 3288719405) (lf 139650862661696) (lf 3288719405) (lf 3288719405)) (node (lf 134705007206549) (lf 1130511268542185492) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827109511223) (lf 114358336815112) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1946263563) (lf 1008913530592428078) (lf 9076626843361478115376) (lf 1946263563)) (node (lf 105015642742935) (lf 9371810776238875213870) (lf 105015642742935) (lf 105015642742935)) (node (lf 1024093) (lf 91269867700262) (lf 1024093) (lf 1024093)) (node (lf 2072827) (lf 936849886958518284) (lf 2072827) (lf 2072827))) (node (node (lf 1515671) (lf 1144024264971190339) (lf 9003074065242245660740) (lf 1515671)) (node (lf 12953559213) (lf 9371954901322555981888) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 108862053744710) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 936856484162600974) (lf 3490077) (lf 3490077))) (node (node (lf 3825508361) (lf 9371756723147742019612) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964805) (lf 1130538755527983112) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538450182190) (lf 8781289765007005958152) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3293529) (lf 9076536757075279380502) (lf 3293529) (lf 3293529)))) (node (node (node (lf 10000343173) (lf 13422362691) (lf 1044925280483475492) (lf 10000343173)) (node (lf 3691421747) (lf 138553498501216) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 1130500273559961622) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775308983) (lf 6124958620587021942796) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3154239499) (lf 1116991674574110772) (lf 114361021169712) (lf 3154239499)) (node (lf 4362543157) (lf 9298276001523035996206) (lf 4362543157) (lf 4362543157)) (node (lf 1040479) (lf 1130512369932877872) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 114358605250572) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85837127663780156267462668) (lf 1008923977362178134) (lf 129756331606104) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 9298122900026426048596) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 138005219770486) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 9076861011850404134926) (lf 3391797) (lf 3391797))) (node (node (lf 1417261) (lf 9371909845535072895004) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 114359612309516) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638077617) (lf 6125057697579801018376) (lf 15638077617) (lf 15638077617)) (node (lf 3309923) (lf 9076626829067826954262) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764852231) (lf 16913031292) (lf 9076590809066900946982) (lf 4764852231)) (node (lf 101716973740197) (lf 7896071249239915102252) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 1107970730551590934) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393833) (lf 6789077436038792790028) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675923) (lf 1135007172595253302) (lf 936857586492817464) (lf 1543675923)) (node (lf 1007677) (lf 9371909858729212428340) (lf 1007677) (lf 1007677)) (node (lf 827427) (lf 1130511270958104632) (lf 827427) (lf 827427)) (node (lf 8120967233) (lf 936831195394785294) (lf 8120967233) (lf 8120967233))) (node (node (lf 88255274414894044026257412) (lf 1135043458626453624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 9372081032898448162936) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032777) (lf 1130538761970434152) (lf 8121032777) (lf 8121032777)) (node (lf 3506497) (lf 6789194534027151147028) (lf 3506497) (lf 3506497))) (node (node (lf 103915728511117) (lf 139649520484396) (lf 103915728511117) (lf 103915728511117)) (node (lf 182526178525196) (lf 747675611723776014) (lf 182526178525196) (lf 182526178525196)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157)) (node (lf 3211639) (lf 9076843001849941131286) (lf 3211639) (lf 3211639)))) (node (node (node (lf 73735) (lf 1008900880973979692) (lf 1044949473900167206) (lf 73735)) (node (lf 65424767508519) (lf 9371909854331165917228) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 1062939682415673380) (lf 1827019) (lf 1827019)) (node (lf 8121032761) (lf 936839991353720844) (lf 8121032761) (lf 8121032761))) (node (node (lf 12147925125) (lf 1116998271643877440) (lf 9076897063737167347768) (lf 12147925125)) (node (lf 1466523) (lf 9298276005921082507318) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 1130512371275055172) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 6789194530728616263694) (lf 3457297) (lf 3457297))) (node (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 882790748243132424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 936825697433911304) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457357) (lf 8560181044298291658772) (lf 3457357) (lf 3457357))) (node (node (lf 91277957943850287122169870) (lf 138550545711156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 1130531059349127182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 828737104132898824) (lf 139104933028053) (lf 139104933028053)) (node (lf 3211649) (lf 936845490522554404) (lf 3211649) (lf 3211649)))))))
set_option maxRecDepth 524288 in
private def p33639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4220efc08118ee31d40aa854f02fe06041a3844f1ffe497c101903924d649fc80f9033254249b414d81dea4db40f429e8c7718ea49b414481df83be0c1a936cf99207a10d413c9011055219bc120824925461db43b387ad0fde1f9c3cd862b08d2173c93652a386c249241b9926da076100493652a18a9e05540bf8203030231dc63a928f03bf077c0a180b2a4d7153c0aa817f24d640a2227c0d1089d4a7e06980cd1ffe3ba494ec20723994a6e1b4851d00920ee41bf5299887a123a94bc76706e610247a68141008a02ba94ad27f203e16ec2899036a52718bc282529180b24982947c29d05420c1a946c7570fd14a2e2dd8ffea5131fbc3de84e6a50f152c2dd8fff034a063c8088fed052e4a160aa8180a50700c420392490bd61f6e3ed876ca5031fb43ee527f8a9a0ee493ec5210add49ee290901ea4f316d481c83e5089d498e2e684e70b6a498a93bd029032606947f68fff248f05542a7926b02fd18b62a6862d0772407c1b08031248d18b61b48399238a10043165275852e0602939c2d10301195e1b0803106e649242048657207609a47a652718212037c8fbc1251e9918b6203840b203e47dc7a646298c5a1384314526f8062492232bc03106e64924200903b0a3e195a936c51f0c2949ae92f9269840e40e41f28ee8a4cf153c8ea526588e21e943f887b1099d498e2b99038a4c30d8c2a184310711497e10491cca4bb01340955257a4ba372403592571fd949760cb80851fda01e4814853906c601d47cc8053206610cc1c4925b8eea1eb43e2867d0ac14966092901083ab077c0ea8306a4af06540949010a4a31dd49288560a4ab003400b8509206e0784058525389f616aa928c7ad0f89493e8fa87c0a49b0f9481c524b89f6183a924c3610a2e491e2038372889f4814774444d889a11f4227524580f246c2921c3f5089549062e9852b0a0948fe0918f4ca47b10241b9523ba46a48de91b81088ec30d9c3b0523986c60e240839237a45e1dca91ac543086e0e22156c55700da0e62155c2ab05ea0ab2919c51f0d1615ba918c5d30d0e19521c9c369072548be3e7871084ef01cc1cb427384ee0bb4139519180f24642916c0fd095a109a312c4e70c4a1ef43f787dea45711e423983490d8d48a631c870a8c33054c02381668c27186427686128d930bcc17586c8a44f1fcc39ac7d30e6948962f285e71621488e20c848ea4430244056521f8ba6184290ec5d30a56184290dc293051a0c1a90cc3470549485e33f8f34a42b024406046578ba61852329c65309ea195a0c1c5590305479e1a191e6a4270d9c25283828e8f1fac3a3521183ce07bc0d980aea41f194432782a30891483604880aea41704cc09780aea4130fdc2ee52078ee21f5e3f787d6a40b0244061520382ae06cc01452018036141287fd0ff0cf219dc87b50ffa1fe1a0c8a851ff86c601941c447d98f9e1f628fec241060d198e331866121dd47ee0aa85550a09472600c91c8a3f306c4108478f8fd61e3a8fbc04d070147d63f6876ea3e71a8c2ea848ea3e3183435a40b7892a0f72059c0b3001e02da8f7c6a1098a192c36351ed8d8a0a5c10c51eb8c1217e428246b78d420d1426186c70aa20c8c25386b70aea478a8f4c4c323c9479e0d88233042d479635083450d91478e34f86b50d6e174c2928504a3c3054c020852d04ce05b28efc04d06f91ba600586e90dcd47762bd83d6873701dc1cd51db8d4218bc363847d0bb90e6e1b484450aae0e6a8ecc34b0d95475e290837aa3ab055414a81808e170d2436246f18de21c2a20dc32f0299105e20b841b091d474e264814ca3a3153c0c051cf8ab21a528e6c1550a9e05fa8e5c097041a03028e4c01f01851e7614c86548ddb1bb43ce8468931f028c052898e8d971a84365518586ce054c0278028800b00140009184980b1fbc38347db8de21f6a601cc051806123a8e3c52f009e0dfa8c2c0f1230a11a2391c7ef0e4547162178468a3870ef4393c54d237d1bce3798726813704cc04d4205840a080c18351a3a3460dca8e0c7cf0f39026604c80c2872b0da41ca51bf86d20e5a8ddc155237546c61b491b094d71b3c53551bd846e46da8ddc1810a9e156c1e751b995121b6454551b786860d7a8dac4c523671a8436451b18ab60e5a8d7c559030146b60aa8182a35706c410b51a986d20e6a8d3c3690ab60e6a8d2c1550ab6060a3c1c7fb0f05468e07891a18ed6467e3e787088f8f1f8c3e3519d8ba6183a8cdd18708c946168c28706a333129c8cbc329232b1a7c35b51938fde1d9a8c8c55b0301463e3d787958ff61e523c3c7010f611bd637a87868e671fc4399518d943e051c4c2518b863e45ca8c4c469230f1d9c8c2c7ef0f35460e3a087eb0e351b1635086c4a3031d9c3f787c2a2ff04cc061517d8362084a8bdc4e90ca145868b087f4a2f31544328517785fa086a8bac15702b20c1a8b9c1b103d545c61778212a2df019c045800f01851c663ad87018fe21c6237bc6f70e011cfe3ad87f10e7d45b61b5836d091d45ae03b8396a2d309048b3c1b1064a0c1a3ddc12d094604ea3b0c52b07011ca63f68728818f031c00b80c88df31be43b0473d8df21cf2372c6e50f76139a8b2c7fd0e771f4c39d47398ff61ce28b1c3f5084d1fe63fd87f8a2c31bdc38f515f825a028409e915d81b2456e38c87f10df9) (ReplayFast.packedGroup 6 0x10d431587e90eae1c5408480090b6a16ec81c90370a2203b21cbc5eb206a13742a6836900fe0e740c783968f7b40d426e854d06d201fc1ce87bd072f0e5c6e447bda06a13743de807e8887110c94c47bda4fe1ef23b6c3690f951d368b58f98888b0da403b8445073117ae81a84dd0a9a0da403f839d0e9a3fb22c1c5830bd51c3626e90350a9a01fc1ce83690e1a0e5e03683968e1b1db438647cb873a0e5a3ded01f075a40ca3b6d03509ba15341b4807f073a1d3603c839681db14f407644dd8f7a372409487bd1b92404426e8fff0eda01ac3a644dda0521db43de8dc900ce3ba426e90348f7b40a403f83a720651db6814807f20660e7c80f839d074e195c6e4474d831a3fb2395c517081a17ba32bc0430115042e3fd874d05d103b62b9862b0fbe1fa43f787570f7a1c542738007021101fe81a807f00a603b403c80771fda3e6463a86570cb61a243459033207a40ec1418545086a173c31587e90eae1c54085465798ea01cc774806d1b9201dc7cc80791fda15340299033031e3ffc93f901f18ee0e3432b903d050610d42da90390cce1af457b870b16a9195e1b085bb206e144c32b876d0ece1fbc3d6872b0f961efc9314c7798ee15bc919851d207640dc33986a9080e2cdc59584ab0d6131d603680790e1b3fb48d18dc881db01fc81a870d025203b23f3c0df0edf102401c80f081db40d4076807e8e5f102c2344707864a09d2373c5d30c9d03b6814876f1fda151c6e4870d01da196c344868b206640f481d92910862173c3ba87ad0fce18ac141872e81db1c3408f876f1fda1c34029800d1f3201ec6e490290a8e0d8c819843307121dcc3e787110ee21fbc3838151024a3d3401780df0212063c13c8fff06ba1b9c16d8e6f049a03b409a920c8edf01c47748dc918ea40a2386d0290ede01ac7f68547202201a47cc827d06c6014c38651bb84aa103407851a38326404263ac0d109ba3ffa3e6c437050248ea3b7cdc92022064c7f680711dd240a46e484dd034a3ffa26ec5b5249910b6194826c80ff40d403f8dc90fc601fc6e4903502520474808902909ba3e6421690330866018c1e3901f234648fa216c27904fa10b226ec4dd2022018c0458013008600fc80f8f4d18ea196c3b790331fda10cc2a7818104f21f3263ac08b007e3d34021901f0026018c1b19033086631d47f6827d23471a043e64c758a9e06042b782790a0e13623f1c3690a9a0f041cb47e182aa46423eec63f055510b67f6815523a110a6214847508591f463ed85ee8f9b037c204810908d21e8638a87570f411dbe808827d0a8e018c1b1870da06610cc1c487730f9e1c4408480df247d18b631f844c87030d9c1c04627890a11fc223459f8a0a06e42d1821689bf00f404544dd823a3e6226cc0390812037c1b981090eca02063f6870c80ff40d4040807f09ba1364345903b0a22145c81b901f253639bc069928a89b302042a6807f0a0e136c26b84d900fa15bc93f901f2066144c81b92870b5a16ec81e90391ffe063c11386670d7a3fb42cf91bb0f9a09e43f187e10c4d137680884dd010215343e844dd810201fc0d292951ffd0206040865b2052016481984dd0d121a2c81e876f2075137693b901083bf0d9c024837e810318b47f68193202240a481981df1ffe0d74040805900fe137c26e84d7023e3e6421983890ee61f3c38892791cde1b9c13c92708c5b077c9358ffe83bf03440698ee9240a39ba03fc1df0cb602043ee90330d1640ec03f8c7520521a2481e854d23463ffc8fb8fed0e5e151421a82830c5947de2a6815523aa497c0c08f99207209e421a853d0c59468e0c787771fd931d6344903d0d1640ec819865b0edf4984218876f0fda1e64234840b23ed1f760ef9011032606947f68fff0a9e491c81487d186d215b41cb462d8b9e18ac3ef87dd0fde1fb43b387990c5918a635e86288c5b18b4924927a8eef0554939472f823e3e62149c76708121fbc3cd846c83bf077c73780d31ffe0a4c93f901f0b760f6481b429383be39bc0698fff253e3fb40c9901106ba0544040807f2052151c3738293207a40a42da90390e161af408f9033089a10c4384c66716a90a4e0c99011250e1c2414946e786c60b6c1268125023e40cc7a68f990866037c1c487710fde1b9c383800b013e03b2384c1f10a8e0d8c0a88279053205d47cc872f0eae1ddc1c4843320650a4e2a5835d04760a4c16d87d1064a049480f81ed06ce0bf40ab81b5248209d2149c54706c609e414c8f99024a40cc7a6843301be48dc1c441df810201fc0ef8fed0326063c8088fff18ea0a4c8198fed207a151493f901f06c205441ae87d104f21c2477491a303e205d439587ef0ece0dcc20491f6a34740f42da870b20721af40fc8ac10cce40ca3e8c36105b60934092811f20663d347cc80df0812468a384c0911fda40f42a2927f203e0d840a88279242a07c40ba872b0fde4a5c819429398ea49fc80f83610a9a077c7f6818f1ffe064c808808100fe4a1c81b90330cae1db43b587ad0f9e1efc39687d10e124a849318ee8851b0a3414981d4a4c705442da90390a8207e42b9926302ea167c13c86bb0ca14a86819927f203e05441ae921503e2082c81c854102ea09e416d824d024a047c7a68f9901be10240784c7583be31d4814526d8bb20c1a63acfed031e49e47ff444f81be)) (q (ReplayFast.packedGroup 6 0x1b43f1405d82463e3c8a7865724f23cfc02e85470bd610cc3b9922f089e09f47cf52998bd610cc376c6ed0ee54a5e06f808f006618a61b186290bd54a5602081668caf0e748a7929122a60e941d59139224201b432b52918b7e451a946c06d0e4d4a2e03692878782022a93ccf9f24f2454c0ca908f040e031a93cd27925070f248a3527b82463e3a93cc06701160104826812921fa06840c391531dd2423a93bc6831f3d49d60ca8f9f825243f23f6c20f0fd93e6e7cd84331f3d17ae03185eaa4e7173c924862b0f4e1daa7c9c4331f2549c61a0835ea4d71d443d852698ab205fa933c6650ac1498e1249032a4bf06e42825259886a18aa92bc7c30ac149563038605070540c62108382812715f404981bc9f2f40c47cb524d8ec646068c085608fa7151c06f87d2a48f10242344f4588123d12920d1c10ee548e69308431247148fe25386b0a47b142c2b0523b8a12158291cc773238211aa91ac5532351488e3a9871685270a4c3b1520f8d023fe2904c4a5084903de07b80e6a3ef0d7c17682a4a3e3145c1b951efa00210d480551ed85d60aba8f4c5110d5217c28efc54b0d1215ba822c03924913e7e21b90449f373e6c2188f9ea3bb3b9477581951dc1475e23e84d48dcf152c34286e6a3ab091c07347fb8ff640547f381911ff1474603587f0a06310cc21a9030a3971484021837ea38f01ac045476188421d828d8ca05057a28928d7c06d0729469603687e4a34714841bf519189861352639cc7118e6123a8b5d22f001545a634b85d30d29457e293837e9e9b11f421347fb8ff6400c0c68ff08ff706540d38fe48fe308243f6c55502fd1fae2ad83988fcb15341cc47d58ab2483a064c06f01911f4e03192388f9f0eb494147bf869247b23dbc31722bd1ed61b392408f5b0d8c91a46638cbe198a3d5c69f23e11ade35b91e8827704b409d46ad8d321ab20afc14f02bd04f6096813c827f04b409f4137825a04da09cc12d027105d60a8817487130d8c1c446bf8d361afa3b1c3ab1e991c863b187208e071d8c38147a98f6e1ed23c0c7b70f011bbe3d686ee8f3f1eb43cf47758f5a1dd2389c7ad0e251dfe3e9877e8ef31f4c3bc46ff8fa61bfa3a0c7eb0e811d463f887508dd71fc4375477d8fe21df22e8c7fb0ba11d4e3fd87528e871fec3a147a78f9e1f92371c7ed0dc517463ea85d089cf1efc27344718f5611c23d2c7a708e11e8e3d484708ea71e8c23847518f4a11c2174c75105d11d3e3a982e88dd71d3c174400b8dd6002a371c6e300151bbe377800aa073154c1c942ad86d20ab281bc3a7252109de1b48276a0671a8c90446c989861b22814c36b23b9407e1b391dea0230d9c8eb4fff80ea47527f6c0712395039e09880e68bbb1a8c2ee41bd82ae06f2361c6a10d851b1e35086c682ff05540bf417d82aa05f21ebc36b07ad0516097814482df054c0b7416d82a605b20b4c15302d105ae0a9816a82f705540bd437d86ce0df21c1c367070515fe352857e8d6b1a7c35a46b38d3e1aca358c69f0d610e661b483988497056412543ff86da0ffa0b3c15302cd1ae634f86b886ff0d9c1bf437b86ce0dea3d0c0750f4111162ab84449f3301d49334ee980e24a7263bc34923dd1ef603c91a48edb0d9c8e3476785fa0bdc1534715805213dc0bf405787ea111a004c057023a00220c0c5d30cb1002600487152022015c3de8f990302016c77480632052156c7ff81ef80d60554103817e83031c5402b87bd00d606043b3855b0ed907a60f482ef03dd1ef638a87bc8fdf0eac63b47bd9fda00240ca90108ecf002480887bd00ae0604036855b237e40dc0c0805720220eec80f80090a1a05540c0855b00ae01b40bf8209207214d481986830ac21f0c3f787671e9a48fa81ec06d237d40de00490111fff069c7ff4f4d807231da6e4c06d0fd3154c8df47cd80da46c23e5c52703bd1d561a391688e3f1c7c17487b70ea91d5e03580ec8303015c09181810e2b04a402b471185061c520c0c00920221ef48148009202240cc1d28f4d0a720d8c02b815500d61f2c7cc80df08661d5c1c4903d0ee615643e78711089e09e40c047cb823a015a38ac1090c564a3438a47a182aa0a8c8d7475786c61f32314c6e90ee1015e0048dc903564044314805900ae40a23a6c7a1021118a681b8dc9001206ac80881971fda1f2c03c80ed207a40cc33584dd1f3210d43a68fff02aa156c0bf82092072464413c844f0e2a1d5c3f486288f9700246e481ab2022047c3e5503b82aa0a5c2ac817c8f973e643e590379e9a00246e481ab24b139be0aa818102fe0a2410247cba06e00246e481971fda01c477480cd0f9639ba81bcdc901be002481483a906c6065c7f68155035640443a68fff01da40f491a84370ee61f3c388810904f206040bd855524d103b60aa80eca06b1ec43c6c7f10f1931de1b0850d247931d638c83528bd70d8c2f540e581ca123a20ec41d24450dce1b0837295ef0ca4183418380ea055415181828f971d347ff800924aa495a3dec1951fd91d3600481a91b9113760aa84dc8bd710cc1c4405780ae17ac0aa8fec8e1b055414b91908bd7015c02a8fed1f32137614a9190872f01cc8d440ed8ab249d203fc079234d002626e807f073a40d42a683690e9a0e5c7ff870d206a1ef4344903d0bd60a0c2a280610d1640ec2e7865b2066) (ReplayFast.packedGroup 6 0x55c0aa8210a6670fd4212533184d64c6a997c49507c14cb62c685890a094cae2fd860b0a094ca627a84e90c294c9e1e983cd0a9a46a2992c49926451c0e38187b885bb08b404280dc83a3121423f844a839b074416e81cca6470c5c990c0a102794c7e25685ff262f0cbc35a52b1893e4ac497552e9895e4ba27f9c30b04424c5a6e7cdcf208e065c7f9531d89f6185a98dc52d02dd4c661a582198c6e1314363421584320bdc10a5317835e073a98ac3f30ea54c4e2d4930ca5f7192c97d531181fa1092987c76704254c361a591b2a61717942f38b2ca613129c8ca53078ab205f2982c5e904b94c0e1fe80e6a6030c8c8ca52ff88ea112a97ec07102f54bee08982a8a5f31d0412d52f7898a479239ec52902d507fe0ff873d07d5072e085873103954bd6300826ea5e714a40b452f18c721b1a8b0c0a507c104fe9759161027d4bbe171825aa5db14b429486b8a5d7161424f86aca5d30cbc8ca52e78b5248a2972c6010d6905de0bb9218a5c7163c2c58504a5b70cb496d52e18bfe0cb496fc4a70d694b760818426a5b7129c39d52d98a560dfa96bc55502f94b562d4834b04264b4e0388216a5a3062482c52cf8e421e4a966c1e5259714a40b652c981f609c23a7c3f508910a1e0b982868e7716448ca41fd847e05cc3a7873b03f94b1e2ab8392a58b0bf40f352c387ea108a960c2f703cd4afe1a18216a57b08fc08552bba5720f723c4c54f02f91cf639e8788a5731dfc38e52b78aae40f23fac7810fe94ad62968168a5670f5c24752b18fe64abe3bf83e0a55b109c21192ab809a457a952c04b02cd3a9605385851b0a39d40cf8ea4a3e3148c0b451a582d2059c274800d02fd462603b8394a2af102401c918906e5454e2919147808205aa847c3c123492bde30a860f04822bda071c0e3049538ee03987e88fdb10348f8426380e21fb20e9c077089500be01783ad0121017602e8e3b03a6423c131819722a50a2629792a484c70a2413150fd8096455a866c00d02d941360bf8755250935ae025852d04d605b23cbc797087115f6024837c851f14bc027838283b3025481441d383a6433413181d922a60a262d9914683b301740d48e3a83a7098c2aa805d1c7635ac6b4820902fe05f400b800d0b6a454c0d581a321fa4134147828903b20c1c0e9857d03794aa627d84eb0c294a9e133816ca54b013c1c05215840e4852951c1db0b894a4603780c2a50f14841e181de8ec301343b052838efe1e8a93ac52124e949ee21791a8a2af148c8a7c26502d944e603b8726a243153489c4f3f820609c276ac0730e4d39be34582da84c7455c02e8e3b04c63cfc8a991211daa011c826819b1cdd448602e8e3b2242034c86651219e7e448289cc3bd04ed3cfe006800f00ba38ec0cb81a90346423c866904d008e3b548a7913907ca3cfc91ec2070189453e02e8e3b247a033479f426384c6455a737d2912199098e02e8e3b1ad635a48a7913924f6454c0cb81ab0352068c84790fd219a413403c855b1cde07660ec826302cd49ee02e8e3b24f641340c4908f00f2470c8a3527b80ba38ec6b58d69228e16fc866818f211e01e4950527587720dfa91ec07300ba38ec0cb81a9211e433410391598ab605fa8a7c05d1c7635ac6b4914707ca3cfc8a79153032e06ac0d481a3211e43f4866904d00e2081c0bd817f05120a3c274816d02d6098c0e98306a29f453c2df90cca29f017471d8d6b1ad2063c0cd908f209a01c49505121a522454a3d2c78f0f494116296816c9fc311cc2254f9f864a45ca7c7c10322c51f3608780e689b3010403592a0841b148c0b5409188120dca02ec11d25463b5401e820d227201b402e928722a50176106913900da01742179275234e423a02ec05d219a02440c8908e8123083489c8fe101223cfc02d914f0f9a0e741dd912106c214343f0827909b249ea3e6c20d0f9a44e2106c09125463b5401e914f041a3e3c8e3908e9f1f0174866818d1f3d08361ce8fe108663cfc02d928281234a8c76a803d1fc2453c02e90cd00ce022c1ce8091211e018410691390866151c1c487710eea464c3e2818d21fa049c7c78185247a41348a991e1078e45648229120841b017486683c10322454a048c06725463b5401e809102aa083489c83690ab61f84014817f068e091c09482a8841b019c3f6915725463b5401e808b073a02447f0914f00ba35ac6b48063086614fc1c487750f8a48f48a992a10a9e05fc10680b1241a0cac0f352a3a5463cfc952806700ba43340458041209a06647cf52a5a5463cfc033805d219a4a9489c83c1077e454c2e281910fda423a952d14f1fc20e74031843325074a0c8a98539247a493c1c4523d80ba43340d3819d21fa41348f091590cee48f2951c05d019e4332950c54f0a464a7e942817f02da1d540b552798a5e05b293bc2f703d5017602e908f00d649dc8a3929d2242453c1d5929ea4ef017484791d122ae49e479f927707ca44e294fc5bf22a54a7602183c501154a6e297816aa4ef017484791d122ae01ac0918f8f25363b5401e808b07760f04890914f22a614d4286876323261f0c93b8560a537017484787e104f201ac0918f8f24f23cfc0478033228e0efc3f5808b085e010c0208113224241347f08361029e016c8b5c0df22d604223f1c1db02d5017608e927522a63f8402e91390caf))) (q (q (ReplayFast.packedGroup 6 0x33746708ce908124d9e2198928a6a700d49b3936926a54d9e52a850f2697054c0aa934aa6a74d4c9b39358a6a7295401a850f0b3e4dbc8bf830305f2085c52a8d5526a645645fe83e51a454dbe6aa8d0d060604c417c847b091204cc651821303ea4d2c0c68529008205b4676802923c209946ac842b1852103444c4a5594aa4d629a4c04126914d560769354a6db0b44089863f05514dae43380a710154da6098813306ce010c0145359977e143c067917f17e500d601a8b8726b2143a9b1c5f30bb9222e089812a806b222c01a8a55171e143c2418489031e06949b18ca319da156c26e9354911700d452a936706060be4691888b006a29549b38d5502660f940658bfca6cf16bc2cf533180964cc29b2c0150a094d8e0c781a5194603b46765361a6c20e8c1d68d1ea6c333f41d38d06806b143c0d4803526b6143a01ac035026204cc8c2936116fe0eac5c55361826604c48c2935f87620ebc683535d89f616529acc0d3177d00d628781a91716143c0988133006a4d645bf918526b706745b753598352143a01ac50f0cfa00d29abc059071100d60d481a70a1a2d845bd8035033a06445b78b7326ae1d8c9248b671ad62e629abc0ed173a14dc8c051fb84d60412404c57523f5143e4048cc90a1e32d49ab81ab16ed4d5e4048cc90a1e32d49ab815326b14d5e4048cc9198a143c65a859f26ae4d6c3418131026600a41b38369197232f42868123023a305461e843322ad4d6e0209359834231a29abc3ab26b24d6a488c36706d20f3a287d35d101233242cf8cc50a1e4d6c08f8c3d026204cc094935700520d9c1b48cbd079e10cc4885357a6ae33229aec8091992143c08f8131090604cc99e802926af054c0aa8c690316322a287ccc510123324241848926ae322c0768cd926ba30f4225850f073a0e943f58cbc8a1f10d4335850f02522dda287c50f026204cc0d18c69230a012c65c8c15005e461c923535d8262120c2448295852a045c26e8446a6b70e741d5915f19714d660218cb8a6af062c0cb8c6900822dda9aac44b23514d3e0d18c688a1f14342878cb9009e31a29a3c43712854d162ff86b48f9f145c3e7534189e6165252ac5b90b3d20262cf85b91981167e18182f103d620242cf8ccd17664d0465c804316ee013460a8cc5009e31a40e3812f090612240d1819f03124d146648cb5191603b47cc854f19b2112c61e9285086a262c53780eb059229529a2c04316ee013c634804d08f612241bb84270346067c0c48cc9196a322c2a79232a683167c5d983d91999167e2cf8bcb019e300a680c39f1a89300e8bf8c0090d309343b7459f901221a42cf934118060f640218bcd1a0206742d98d0ca6832024434859f18062e1c1ec8bcd0b6606745c74c0396c2010c0208bab033a2f1c2d98d008b3f300c434917f03522f1c2a48bc71012004c00a82f1060607ac17c818f033606945d78bab268205fc29184fb0b3d300e4048c0303520f64686804f2687066c63d4c038336300c03e934d026204cc8c2818f07b23252601c1a510d2152440482f1060607ac0bf93430b46300a9a1c5b30011300e00a81310266461429191fb18060f6466e4c0385fe12240768c02a6830bfc2448bab178e2ed4291854f01da1414601d33f0bb92f365e6804f00862dba5e6cb7f008231ba434c30305f221a4445d17f042d21a6434888b179a2dbc9a681a902fe153c63d4bcd911621a49a6819b033a05fc2a78b8e91230154227488b90d2222c5d5819d030a2f1c8e68bae91172024434804311160f64637488b808606740c283d91a1a473464a4869826604c48c28809008221a45b0818f175e05fc2a781a9178d21a61ec8b7f031e32540bf854f03523432404c2f1060607ac9a4934505e20c0c0f5813109060be423d8133269e4d04434821302aa00a44048c03179a4d0c5e391b3232a224444586bd0d9a1aa45e988870d0a2f3a601c12f268d20269a0812f1012028c5e54869a68221a409980cb026204cc6018155105200a29a0d35526822f2a9aac1c1038a31fa601cc0303ee07cc6554c03891a120c23d848917ba07d460153538266032a9a7cccd26a62eca9a2d345199a2ecc9a7935398d204c409983d9198232e41b3802902aa13c4645837f078a4d460c48b76a69f2ecc6668131026646141ec8cb8a69304c40999350a68b4d24178830303d64d140988133269e070c0e28bab02a600a40e2917f0b0a2ebc18182f105f211ec1088ba103e64654453535182d6054c2778028a69f0bc418181eb269d34065df83d91a014d3e09881331052209c014534da69a06140cd8b72a69b31940c78b6ea6974d2c0ce819118c94d2e63d818519454d26178830303d64d140988133194e4d24014815326954d26178830303d64d1465393492697061463f534989de05aa9a2c1310266055401484ef268a2f2c9a4816b18fd4d2609781c1268d4d169a29349269606745e3534ba69216cc5df5349825e070c9a3534589de04bc9a281c5268f028c404534385e20c0c0f58bb3026204cc9a1815500520674277934582d62eaa9a1cbb303222eba434c131026621a44338028a683070c5d547ab89560ca43d546ed88621bb4930533f84ce05a299ec36d06d2112295cc495014e04f495c932ea677149c2928422a6730cbc2579317232a17cc99653378d4a15ee2bd848ea66b) (ReplayFast.packedGroup 6 0x944686851b185204bc23d8489084a35043b784090de2266c39280a102bd2f2e094813105e211ec17f848902662f2c6148ced180226bc1368c7b030e0944651815500d64da40148d0d084a350420488b8980304a46768c01199206346514bcb82522f2c6008c031916065465a4c03834e06446484c0180d6482c01a4bcb825204c409989af179606840c58c9102aa01ac9b4936f00512f2e2468131090611ec2448133186e303c636819518ca05540359369005210946378369267a31e4204936718e52e4e0f19348935f0104041c1dd0e7900fe69b803f073a020c68889af18fe00ec28d8bcb17260f241df8d451aa2349c29c81a119e2048462a85eb0ee2464c048812718592f2e6a28bcb1a4e020c68889af18fe146c01f839d18023154219819f19e2066c666937b26ae1dc48c9802f024a30b2600c03f00fa2f2c04183cf135e31fc0c4819f194e3e646784bcb935e4dd2551c461130126be4d78041172600340238bcb019a300a533c66f0dd926be69b89af1aa204bc09985bf015e00b24d7c1530106344401f8d370262120c23d8489026626bc5c983bf1a8a349c5338d650846101c5518087023600a462a933d26cd2a8e69b803f135e2e4c6a28a67010634441df8d270a7214340a9839d02620bc417f8133185a00e4048876523ea17ac62a8069005213bc0b6812104e1299e01f8d37135e2e4c1df8d271a8a020c688850d073a478467886831ad630b48ab8195086210cc6538d690f4231524d7c55d135e349c1b4937926b126be041807d0aba00fc439c385079d1f4e29692a68107358469b803f076e349c1e28b9300b20f0c6a885391a8a0e74098848308f61224099808318fe4614027852f0fa630b49ac81ab00e201d46788c0118aa11249538433252e3594213840b12451f4e04187d318fd108621091fa8fa714bc0278d37007e0f145c983c31aa206ac0b6826519e1020e69b803f078a2e4c1e181a31aa100fe01f89af0106300403980671545020e4d7803f0106315403480771545020e43989af0fa63444041938317262f2c0198a6690e700fc4398b9300da349c1b18d01194e05443e98d1100a64e0c5e5808f0252048c6a28cf1185a10cc13e916a9ac34e0c5e54d01935e00fc03c806b1547349c9be8b92935f1f4c688803f00a621cc5c9806700d601b40348c01194e349c62a93831a8a048c0a8854717964a5c6164873935e21cc6a849af8fa6344401f800d08f612240d181ab18fe33c4297816d254e4dc41c048738fa6344401f800d1a6e4a1c2df830305e233340f5819b041a31fa3e9c03f0fa63334439807100d630040688b9290e71f4c4398ccd194e063c5c94873994e1f4c6668873007e0c0c24182f90912019c0368069180208446938c551a8a11240f9843315451f4e439803f135e2e4c035806d00d2329c6938c551a8a10cc3e98a67824630b24d7c87306de00fc241847b091226bc653807900ea349c62a8a6719e204946a28449185a10942198409164d299e69b81ab0b7e35424d7cd3702e216fc9ac487390e62e4c1d68d4490e700fc0368d011a4d00fe9bf8d5110e6344401f83ab1a8900fe9c28bcb22fe300401f80cd172500fe6b088731a2211ec9c28bcb06060bc40978489007e01046a28425185a07b420489af014e299a6b0d17f18024e145e580cd01162e4a439d38517964dfc6a8830302620bc4097813306ce46140f69387005245fc6a28d610fd2349c1d28813014221ca6b0cc0102aa329c181812f05f2358410d81f926d54e1e0998131230a31fc9bf8d510086068c5c95385a6fe3544097813327024e1405681db18fe068c26f8b92a70b00f40238b93034631fa9c1c04924154e0618182f1025e04cc05780b3008e079a9bfcd372386349c8bf8c0107ca16cc6b0537d874e35129bdc53f0a8e150c6b08ca71ad2082481d5379826204cc0aa807900514dde01e80aea6eb31fc0c481a3033e329c6a8935519e1082e10580c68197081c06553559f32153c241848900f24d529b9d2a702da4dc61328426a6b3329c0cb8d50819704cc03880caa6a7120c17c91b297432e842de802c997301e48ac4c158e6a1d725f9c48309122efe03c855b09ba4d525d9cc83034635525d7cbf3177e03345c34ba1825e120c23d84d5029926c64d88c8b0352328a4d8c18f032e3322434c2d306bd18a62dc8b868b3f18dc223402d805a167c31480cf01a22d82314c59f005a00d43148b61174201c40c78bae8c53167c01680d316ca00b4069859f006a01c45c3859f16e600b401a800d06060bc49a68191171e08342dc81ea8b3f00b401a806b00ce04a42cf80cf17ce06345ee459f976a06345d7402d806a120c2448bb3005a2f8c0668b7700d201ac0368c3d197a331422484330252027a287c0bd13d5027e6458c3d05f20bfc65a82a504fa2822016c053001a04bc241848900ce01cc038806f16ee32f46458c3d005a05442a38cc10a1e331422483a70866064c4d88cb5013e049431480df1829143e662839d0a8e17ac0c98771196a30140cb8189024a33246348c150a460f0c0b680df10d232e201ac59f006a4d6452a850ea69713c40144a558a4e010c1e2837e8a1f2954287934b006a4dc402093530a1e069c0ce812918d94dc69a980350a1e04c40998029034e4dbe1b4848308f61224091811d0252109460c84491882)) (q (ReplayFast.packedGroup 6 0xc6c5b74bfd80e248525fcc52d267d2fce1d6926e8fdb00e43f64beb86324baa5f3c52302d91eb603187ac97c743fc32f866d0cd643d23e8c52b0fa12f76027929a97b30c8c9844bd5895e4c5a5e9c3c723951fae03c87ea979f4bbc0e44bcd89424c825e5c4a118ea4c825e2c76d0f9607925e1c4c306921b1a5dcc30b045e0d4a5d9c49d264524962508924973b2f145e1848e973308dc8b8835e9727126c2384b878c0e4b725bdc6010d652dce19292c504dd2dbe251813c96d70d145094b678c6e1a425b2c6fd16c31df41f049b1895a4c424cdc0fd02892496051813c92470d2c2d486c491a718d4949427b85c60cd41a9827b03f522e61a580c68fdf1434937867723011f4602690308e57156494247258e4a1cac0d481971dd91cae784818f1df11c966c78d910322366a384cd8f030a3632382cee31dda06246c846f19e7619c479a46e3818e2eba314c00d237d15c603781168a330474225429580e24812065c01d2401027e1db915e805f00fc01780cb013e26c414a81e1006a01e4065809f052a078401a89b100e214640d48bfd1a460f946aa85af1a651466065809f13620a540f0803500e232f45f183e519a216bc6604295852a4d3c664429583524d0a04fc0cb013e00b45bb8b8f03c24d6a065c0cb005a078602386f08197032c04f86288197027c0f080cb0b720022065c19f033632d42d680cb06060be481d92d301d9032e17c84830b5a46cc6688f99187a053c2a781550a3a0bfc2448cd926aa032c29e86bd197a114466a85dd06c610dc2e785190cba18944a585710a09032e66c8f99187a120c244868b0b5a3344662844b086a032a0f0d34d19164d44634402f807e16ec01740cb8d7a1c22041c04f010500be01f809f0262234c0f0815b0a52020c0ee804b267e0034015804f02d2093401780cb179a2e3c5c58b67173214341d58091081219dc3b5919f23821f643f3872b16d6173c5ce8299238a045a065c29501961b8c08f8c508dc7065c08f8c38852b35040cb8c9e8197032c6148d591a1a145c3f740cb832e4d7c6088caf0e4a3252017c03f03c214a40ee8169049a234c99f8083009e012c214800d008e056c04f848309120a5406580ed08961b8c017870517fa2fe45ea8c0717d64d7c392c72524dd00be6288c451816313462f8c5b0cd6143401784090b9e1f42382c705019a2f0a382c705086a357468c8c350a1a1fbe0178725a3421f9a382c705019a2f4a382c4290e0a30c460e840714551c160668bc7179e2ee49af866b24de173c3ed46e389061224225802b179a2e2c5b38b6116d62d945ce83610fce102406f808f00b610d438289230dc5078604f88b90e4a027c0f080cb16c9078604f812f03c202e42de8bae8e4b027c45c87250fde01e46918071124a0f942d88bb28fdf027c45c8725025e1fbc49280cd178e07860f080b2852b04c4241848900ea1e8414a47258346027c45c88d30e4a00343f88bb313362fcc638499b87ca1fbc5ec47258346027c45c88d313360d9c0aa8131026600a40388925019a1c945d5499b834631e445c8c6f13360494607499b83461234241847b09121d8c20487650ed647d48e0899b190e03b481d807900e20824639892507ca2eca4cdc3b1206e19ac638846909ba10d461b48d3813e16f45c38ce5035634ca468c8d316de2dcc0c38b7a8e4b04bc09987249173234445c8b8e8fb71f6c395492597fa068c5ec48d391a6067c0c98c6491a732440c48c6c91a32344651818918f523460cb81a318c922e65b9818b16dd1fbe099923c8e4b078405646f18a52078c0b5409f823a048c3788725025204c4241848902661fbc04f83c9078e0f0422488d102aa01ac01488d3124a01ac244847b084a04a46058c4d188a102445c8c3d006a06645c98c3691730bc417f88b891a701ac244847b084a04a417882ff1842347c67e8409133622e64d788d304da094445c499b891a120c23d8489197a00d40cc8b9318e5249603589251336331401a8199172631e24cdd1d11dd235241f28bf8924b04cc098806b02aa00a4219884a91a726bc00448d189061224224812905f20bfc1528be7124a063413e818711a6266c219808711a1266e246848308f6122465e89af18e5234e66289af18f12346098813311a2234c0144925891211ec21281310266304464f8c99124a325204fc1290e4a1fbc8e3808b00ce01b404f8bdd1932266c2da83e51955266e28e8c8b033231940b581e30059027e5f3848309121124094818d030e30045e5899b0866027a600c9af0b6a31c45ec83e519052f9e61c818d030e30f44d78c36979733140c68c9e933732640c68cbc8fdf1fbc6748c19188204c4241847b091204cc1e383c1084a33742248ce1124b10242198929124a021c01447ef988233a42418489011601b42248ce108661fbc52a8ce48fdf33a460c847b0912109466e8409073e2c9a392c00d007a16ec01a46f182522f2c02086f10e4a33b463d818719451c9639281a1032a3192392cc6d03163242378c03d0082010c01586f10e4a310460c8ce9001a00f401a91d119ea14d40218cdd00561fbc1d5876523ea02042f58ce122b21f848d3820704f210bc5f3876f80b6113a392c00d008201f40d08c37181e2f342868c790d060eac8ab842f0866469c63846f185e20bfc1368c51185233b463d8bc701be) (q (ReplayFast.packedGroup 6 0x47160359268a34f085c1088555234301ac94251859d2237b40668f06a2ff0d3c04942018b3a08028b8d3070f7a05ec03a844c840302f41004c2d835e30b2171c30d05c52cce2c083e085bb2a0c16b86970ada0b74599516b8c0e040c13951678aa219628b0c6d516b14566957871c96c315b41e8409396c2053404990ff8c022f52818c2b91771024e0498a3e9ad316040e74d458b222dea5b0cb610482053416480fb064e09b40498a3f095e05140f092e896c3053404980fb064e28fc25787ab25d205142c08591013a28f46538a0b13b228b415d8bb909362d843ad4c15982a3fca688cf170cfa3c5267ec59125d133c68b691e294e303a4081813b026e12740508a70995f028c8ae4c7b85ee07b2360c30d045e2f2a34ec30d1249024e63d86d1012505e6922844c81e704441c6844c812705340bc809301e629042d482410d3a0c9c07d826d0a5a32bc00a816a81e7024c0bc814d0d4e093436080fb01e525661b883de81e70c9c1878a41046216a49868473028a02744ec8ca71416256415c86ff0eba0d4a077c0f3000603ba4acc2dd14451d560e4815b04e505e6353824d0da21b04049814d0da21b6c0bc823119f905e607d812f064a09041a38cf10eaa1a74136895512b22d6c35186a50a5a05e267ec6d1046a311457e82b907de4252622c23503620d2c2d48d1112453086492833518e92fbe15c88d491b30f64868489f855632e4316477b8d4a06d418346bb864a058c302826e8127024c3688a4085c731141a9427b80ce022a049c2e3113e09ec12083490b421a840a6812f064e03ec34e830722ea09b404981bd0a5a05140118c65245509ee4f682e3113e31c40638c731906328c2d286a7049a1aec3608a0b04f61a542da85b31e0909ee63986370ef609ea44fc6a7113e0d2412083250d42053409780fb1a8a0c1c31c8c212456051244fc32505c616942d0814d025e03ec46c889b113e35a45f78505048a33362fb827091b3031c63983250b4a16846388bef19fa0bd4136827102a617dc96b850511b23334691c1731ddd33f619286a122ea3344428850497df058c302827285c70b8c9148c7085c731cc353824d0d761b04691814d141603ec1938ca305c61b1436182f508e609b40a2815b013a27b418789d9035e072406c86f78dee1cda3bdc75b0efa33f2171cc8305c631c44f686370c6a09ee65180c7072609ec3bd8cfc84f70c3c34c873904f6276481881af17de042a171c9ed0eb2186c6518c8305c540c6511838714693ba64ec8c3712fd348e69186a7049a1aec36086c50d860bd4239814d064a03ec0a2826d03c6076c1f785c69a4708c46914d698db62ae2691cc730c3627b464182e30eb2282c1878d1e85c7282c3a1873902e60ae41714d1987ea48b2672ceff25fa413a657c241025e0c9c07d869d04da14b4657816b23b2011c68c4c9994321b0664c89fb1482339469186c09ac3028461b8ff31ab31cd438e46c198e61b046518d6118e215b434a8635018e08ec0be8d589ac3031c11d8efe8d831a841928d691ac215b434a86970c6a18bc302814d025e03ec6668ee90b421b048ba85049dd304bc19286a11dd245d48d992e30a0a11fc6204ee9864a0bd417b826d02a64b8c28285c30afe076c23b81449ad3031c6398a0b18e215b434a863502fa3bbc6b2c17313d9358616282b915f50b8e14382e303f535760b0920c9ab33bb40ca8f089aab04741e74d518b9e197c3ed4d49a1361aa484e4c21864a075c6104d239a4631c26a2c32506920904350812f01f61a74183826d02c6075c0a284ad0c1e13d432182a7055234de03a817e9a6701c40bf4d278c1e09c2691c56d0c721a5268fc2b906a5346623981449a2345f4680c559196933966728c7099e309042d4834b0d4208d40d8916718fe4b548bf4ce5948232644fd8ce519e208d43f9877f19fb276467ac49f0b0a4582678c2350ada1a5c2ef8beb13b1339649186350b5248a42b6834b0b86339434b86050b2a06e465a4ce5924618d42d49229069606c465a4ce1866e27b2655c2fd05de0c0c6554cdd848a17723edc7db0fd93366137827119ab012c0b54cd1848a17dc8ed4ccd85722362664c6050d1d331611181af0632127c2c280a518aa1cdc3c083e0998302740a24c658c92319265ecc6d001a010c8d483d0996b084c6458216995f0d2c35086490c8632ae8ba925f060d329e19a8a0a994708a41178a4e99070cdc6414c99990e27ea64ac073079d324603880ec991701c49424c8798f62862641c335152131fe1a591aa936b24944da465589da13a432a4c35986a09d263dc2d718e131e61839175036a141212fc32504bd31ce05e89ec98e31b6c51e4c6f80920e0a2ebc5d70a0931b61e983cb00da46a2634c06b02f5097e0f3825f060d3196321850498bf02f406d4c5b87ee108a62ac5851859314636d8ae0988b1d6c3808924988306d42bf4c3d8db62d6a3f1c0470fc530e60818428986f128c99141798a0a18f40bc82a6986b0bf40f64c318af20c1a31ec6330c7a1412616c0a5039d30a63c08736984305041364c1d8ada1a5260cc1b103cd30462d185a70a092e661a18b988fdf0ec43f74c0f862e4ae2149c3ab0525302e295837a980f14d491d4c0386924bea600c3f526211a7619392c8812300e404845d18d3a17425e6c31717992dee1948b7a96df) (ReplayFast.packedGroup 6 0x19cc33e86670e6237d46f7925f1bed45661698c3c9dd323ec3688954987b485461e8327236e042a76dd09b1ff2071c7444295842e0a541094d5981864cd266cc26d136a05aa61ecc3d01262c740b88a61135230dc38e8ca38efe33d219ec33d097e188c35f4075976601d41084c73845a298261ec10b17bf0c748db4bb3842e08442aa928495070ca4972433f867e2a0a58fcdeb1e0a0334747410ba42a0b4c08545e18bc21b92541cb5d22c22c7219fc731067d29c62e9917b0c1d042e0858093021628624e2c34925e126d6136852d04e10cfe61e8b1e83ff0cfc05e859d097e07fa4c6c77d07b91cc636891648dc7328c4da8a988d1f09bc2948cd8840302942c281cc8217051c398934d0dc6042c19486b508e61acc538810b0dc60ca4359858d02e21cc44c680a50166265411189c5150616ec66c8241134605cc100868f1382187c15e8ea89507042c37183290e6226540b8898d06be0bd49908bb2936b08a41118a608e63042c19486e30f561acc2c08731136a3b6a538c9b30b6247924dac3170142088c0d789b5039f35640e747318dc6042c19486b509221acc2c087ab02e2293c05091591369042e4bf917f02150b760d781c8821705c40859348847b18e4154415b8f060faa085c31d0dc60b741a289b3043a031c639810b13da3b6c0d7815b0482282c8e5934e821731cc09686e302e24c8411e824113da282c8e5833b02e62f7c4ec8317035e042c39847558ada1a5a16ec31d13da0b74541473181420c5c0b887170e6229c43aa4a838dc649a45418223035e056c11e8a41035e0c5c096869b02161c5c61b8a3e82b7028418b817104de09c40ad8d3314e12a0e0b88a8315021b3454242dd93da0c743718171264249a4774823d13b206bc52080a1062e04b40b8869b02161c5c61b82dca64309bc13880ff041a1a5a371c6e326424d3604989a8a6434d3430686e326a24d5418b80a1044606bc4da871d0e6a073c2c08329232a1244990535582e2024c530535181262a629a6c6e302e2024c9a4cb1d1532298499fc4a32643088c95cc0bd0f6d489e18c8beb244e315276ec5570ca12bf619d833f15f91b8e371860d1db627b41118c7312fe28b424e87b6976702cc1118341176627044d180a5057a3b725d9c3410166088c05092b91db926d618b8bb313694ae651e82bd14153b761ab8e889db705c44ec4ea58ab21942699cd59039130c60d0905893871c8495c49b3868a0d7a371d33f063a3b6c120834104da1b8c08c8241247a34cc15446e382e23b7476d83411dd231cc99f831d048209b408193210246046491e82a902aa32e42ac85d302fe00749a489b30dc6270c7528efd0c1e18f434286a5186217024d9c5bf13661f441e753499b223bfc0cf8ee2a4d30cfc5204edb818e3b6a752c5b113b23a944bf49b381b2036c0428a69014226ca77ec5250a3e17024e1c0d9150602844e14efb9baa36fc0d08dde9db73b7499f8171264231cc4f68a0b1db605f40bd854f260e01d463484e9025613d408186950c1d3b6e0b993491dda3bbc7708e3f1b1e0af40d0811d1df23b6c2dd82811df63bf40e3868515013b760b8933f063a3b749a6824104da03fc0568017023248f493482a8a69f28f40b982bd1ddd4d3699f8c7302e2027499089ed14163ba406a934f001e0034060934ca69f02740b8932113da282c77480d5244202b400b934d82f64d260b98eef033e3b82774ca3f0dfa1c047744edd82e24cfc990831d05ea0d0413680ff244202b400b817b18e60d04505835702323b729a1c48708f2109299fc17102b64c844f6897f147e3ba44ec831b0e3a02840d7873503913bd677a81931b2d4c86113822d149d4c5e05e80d8a5f7456c06e52d1a5f6400c9688deea5f74bec0cb81a31fc92af60c48e7e82e305c42c892e9157a0532130c2fd04c2079a988c0cd1bc94c26118822715314b06960835ea5f737040c58dd2957b0b4c1928abd25df0d0c119835e957b0c9455e9201868a480255ec23902e20c942c8835f25d20bdc1a081e703d6282c0b080af157a005c0bd52c98b22170a906c0a302712af60a38279064a16446a2919506be1acc23b82f70bf6182c0f381eb02a60584057920d00464b2455c82bd25de45e455e52ef8b8e170c2bf85050aca0fba964c17325911cae226806b0e55321e18d892482e305c48bf8c8706862862975c1a50352063c83452d3831a375a3ddc31b0f7535961138173017a3bb20b8d17f02e22862672c5630d2905c66438355190e0d046b2817125a605f497e8c690a9e0d044f68c73044e33926b2cc870682282c9698d65018e4b244f652dd87f618c42fb8cdca593089c96452d5823a1132969c357190d48f612082a49933326458d4c87a5a648f46438a3ea5a70b4c91e52c998e63bb295cc7f70d594abe6fa86a91be14a9e05781e48403186c100523da2fe286491e832506bd4a6e78d8b7d034e2e4278dcb79196e06ac6654abd957a187c6398f1aa52f183c1374ce59b2233940d58f08a527033473c526f996e323c0c98b789dbb3bfc76e827d1dd932660428b050d9a326292fcc990a9648ca91ec239242934ce2ac8d32a477019c045800f018148568bf8a1884030cfc10051658d9a2c6a100c59d097e08048b286bea417090431c82a6a40308e41af51fb805e00b48ecc5812701472e96b93070d89))))) (q (q (q (ReplayFast.packedGroup 6 0x516600b800d0159515e2ad8504a8ab28e42298a30a8a7114c50a5185a30a511ea238d9901a6392aa28c7a1088d513e0d1818920fd06ee0dd857ea89b37e41d08dfaa89743541d190e2986b30d41be53fda7fa3cb2a24d4392877381ca1d8e28a85750ac71481911bb90e662748398a88f033c0688d8094cb088c5325445845208bc528544385ea0bac1375437803e00440585421830a066c6ed4d5d864a079c6ae81eaa58b12bc35c529b832e323a78dd29b1e3517b60578161258a17b21fcd421286d03de1fc80f6a8830fe408b543f89321eda94dd29b034a06a467752eb8be2079282cd2eb20b150f6186813ca87350e488983a3225950ee1d08e14a8730ea41d79102a7e708c49f95437a12e37b40cf9000a86b14a42ca47cd87fa1f32a19c113247950c63b6837b203e14ac139542f9bd6064c82a524b8a4a492c2ca542d8a3e148c137542b831e06a484054298a420e02588c49709262c42a13c0a3135950967dd90f70506419a61ac04f186928aea12845b08c228aaa12ca2f08a628da130c32504c1215e43286d310ad4bae97594250322069c6ea5425a5d6377c0c68e00a6bb13b49ae54238b1a0e0aa10d4211bba06146e554218336063c7f7541f814625baa0ec37f00261412121c22f0452219a07bc24301ed506e27884ff0b29451e29491468f9b090c3e6534189d24d02a0cc5ed015d505e17a9032a82b2f74212826b084531e61928c78a1db0fec320844a936f125c24c8493136d236646c90eca6974d2c1c15413a24644f41d48e1ea823149c1bd4c6f8a4e31ba9f8c2f505d609d29f7d3f127dd503e01a848ea81b01b480ac04101153fc6020827a9df73fc4a0590150316068c77d540b9fe206ac0ca8efaa02b370c0cb8fe69fe33fc480a8187033e3bea80ad069031238027f8d0151fe2064c6e65409a812502c0c581a31bb9502e6e581971fdd502681f8e2903124202a03c52b0c1d30d61928049009a30d2a02c2fd05de09d25b9c32502c6147c0f38b7305fa049413a5059a80a413c82c81ab1ba55016a028def032a3792a02c197032642629f5d3eb162e11845855403848603d407354018a46477a9ffc223152d4fee11893faa7fb034470f53fb844e08b4524508583ee07cc84250c583f243129fcc4f509d2183a94bc15302b24a5a037c06f00ce04aa9fbc231044e279294bc50309e24a5a9fac22f0452272a9f9c22d13a14fc616282b914194fbe50d82bd14050a1e19d8286a7db116c4ed53eb88b6114c58753e984e2174c693c9b51a4d4f9e25a8438a563161418c92b0a7cb00640068104a4d317d493453e38a0213bc30a536f89564dba9f0c33914814f7e23d937f005d4c1625591eb0d6909762f3825c840b0a741025217825e12bc6784fed8a5a184256ccad9260a2b8a56cc5e515b130062568c009e773fb49474f199e3219d43408f3a9e333c543398f189a23344434092169ddf4e847778504a7bb14a40b753dba08a05b429486b2a6d7003c9b5536582524b428b6c00f001a030a2ebd16d0bae123a78bc2bf05862c6a777c0cb00460302772ceef1dca062c78b47d38fa614b49b2424b84960c1a9ecc59327af17f435953d5a56a4bcc35853d3a00219f480153d1859a0d7a9e7c5d904954ea625f80bd27514f362559194a79704b44bf53c98956108a9e3c6071e7d4f161a1823327354f0e09483cea78304a434a53bf8316388256cc5e315b14ef695a92f30d654eee191938f86824e3a9dcc23f04b94ede191934494af0c241858a56a76b186c34653b38c620fec22353b19bda37bc1d28de8a75f177c34653ad8c6218ec97153ab835e0c4437553a98b3a0faa9d3c4f524a54e960918144898f131c2474d598042006c6ac53a3865a0c1a8add15b262d0976189825d26694e86010801b01814e7e31b9242a73b487421353058bce2d1295ec33b2579460e189933523064c122edc5db07fa092a9cdc2d906bd4e362c8925f0d654e2e9c58acd271a2b129c5d39b271a4e2a9cdcb1b056e2bc29ccc249054d096e11f825aa72f1b4451f418183021a5a9cac24b2727007c00880ae8e7f08fc159873ea72318fc34a4ee99dd225429c7c2cf06bd4d16255934484bb03ac12e538d85660aec570538b85822bea97cd2f905d14e26010801301594e1e1778294a70b174c3284d698e6635a29c1c4a107c14dfe2c09300a6fb0c8c35a537b8bfa1ac29bcc54d0a094dd62ff8696a6df17fc358536b801a0312127c24f03914da62cb85c298a331445665367866e2ee29afc33517714d6e0d8917326b3079c9abc04717cd1d9e1018766a6ab01040b6489f8c7e044c44f53518a4607a29a7c5bb0d294c160759304a69b153c64553498c061a5a99ac313093a03ac09d532189d2184293cc04f24f11cfe1a9873f04b54c4628f8610a5e34bc456282bf15e14bc615a82b9159909768c1825ca4d3180c28249c389460c6c4e18b6ea4bf07ac0f39215808e41122f8c021002602ba2f6c047008a09b226dc5f109b617b28dbce9f1bfa0334789517f9d124c4477f4093812648528b2cea10cfa3a8a085cf2d1d7e033470f409382160d0c0498329046e21a28b0c719177145665cd86a9172932661c583d0987b0cd41a9473186de0f8a0b8c5230a3e09ca049d215012608dc0854093a2b230f40b8824d01260b5c0948a61045a2c6c58e8c991bda) (ReplayFast.packedGroup 6 0xe1435283050d460bcc24082fb0602121c02083c90b663fc404580692962086c06585bf0a96158c22882af02520d7c5478c8f19b62bcc65b4b09880e19842188b3c95ff2e0429181f30d4a1a8c23c869f0d42054c2df85b3172e0f645b1935715fe2e7c2a58505161235ac37386852666183a584c69f1736456448d856d12be19cc5c64aff970207cc23c869f0d42121c35e8aff21fa099c2158b69173645642068b4a95ff2de417982fb0d422df41af866906a22c242b68b2283e70e7457f81f30eda3b325f2c6bd0d3e1a8432e86a90ac62d7a0f9caff008207cc5f3927917ca39f46924be595fe07cc93c804117ce2f941d094c297cb39f468741f395fe0e740f9876d297907ce17d901500ce01a4035801d15fe1a9418286a30602054c5f28bf1193631245ff8d250a4616fc2828211197e152c0f982af1a5e0a0c4f14bffa02a2bfc0358c9b032a2ffa5f2d01500d62f941d28bff032a32825ffcaff073a11e42438e7d1d0a0a248f0937097cb40540338be50b7e16dc5ff83e51aad2f9680a82fb00ce1204034806b15fe0c142438211298a531c2a5854908a204a45478cd307ca2f92547c2fb06020abc5478c3b031a310a547ca8f17c206345f44a8fa992324c6598cad086e0a040fb8a8ea9930f940c68cf6a98f332c0948ca5031a33baa62d015003a1a94351815317f214142918d0f29870e7c6a15015873a4052a5ecd031a620e7c68e4aff873a2bfca0694bca9830c14179816702da14a40f54affa98252ec57f8d0f073a1db2a60caff073a065c3b69245192d52fe2de8cbaa97b2bfc1ce876d17012bfe57f83af073a0eaca068b8c95ff52ec57f8b91073a5032a5dc1530a462c0292dc5b724b552e633b8ceaa8af1a94351836928ad3b7635186a11db952d61d087eca53b1a8c34f929ca6f334b432f8d2ea53b099c7f6525b8d4a0c1417d86a10aa638ec10885aa96031a94351836926f11086027842095ff0eb46a14af384fe1a7c350866915e62bfc3688b009d9b3b345c68d210746342a766cecd17020e9c67f4ecd873e0eb45c24e8599d60e946714e7d9cfa0e841d28d0a9cfb34841d58cfe9ceb04746294e5b99c601946494d77993a019468e466d8cda19ac6754bf98d4a1a8c0a983670a5e1412151c5390a76326a0c0c50d0a16345a02fc3ed0b6e16bc2d980b317f2017c7668e931b06372475c81811ce6070c4e980b31ce635dc02182a31d6135de6bb91c71d0535de0c28e9283033a4c1f6818085470e7c7634181a9623a0c0c681291d45017e5fc80b307da060472d805f054635f41d28d8080bf2fe40598e5b03020fb402f8d7d054749140c1c1911aed017e5fc80b30b5e396c6c28509030216cc29c8e751ae6064402f8d770aaa360433e85610f8247d41c485eb24c210bc6ba8d8903060a8c2d486530cb2047c8b44e7597f202cc72d81810322098c6bb4e5b9cea0fb46e480b317f206042d78e5b1b9239f43b6819d0322399273ece7d07420e947574e7d9d560eac75b4e5b8166396c0c88e849cb7396c0c88e7c9cb714e428481911cb6496c7404e5b823a3a042f58e5a9ceb0fb46e480b317f206042d794b1253a52d429c819d1cea1424738867d0ac21f048fa85eb023a3962a5ad4b1033a39b294ec06b296a0e941d5929d1d5552d60358eb707424a7475754b180d640520c0c5b707da35e46e48e8d296216dc1f68dc91d1a16cc2d78e950a1252d473c82631c82017ca5c8e910aaa14e433e85610f8247d41c49261085e3a640c18757054616a40c08652a97314e4a5c54b5a96a3a446e48e8d0a7619f42b087c123ea17ac08e8e5ca9733974748867d296f49442f554b59b923a34a58c3a51d212fe605985b30b6e2fe4a588e93032e39e2a59c00d06f952c60d485b301662fe40c78e82a95f14aca3c4bf9816616cc2db83ed248a098c5fc8e4d01a23a4a5fcc1a3035206ac7448e671d1a2fe43b685391d2e3a2c3f78e90a95b0b548de54ab8862150c31554a98d0a487aa53c2650c314b9619484a725c95296018851306e54856133921485ff0bfc17c82a4a94709f44564bef97de23eaa50c1db17b9527e2198468a3ff151c8ff549d8a7e1b9201dc03b02bd526e84e8407212152661c38e14a9031c043dd50f1a90243c2222c2eb05da11143f582a4a92f061c6ed54959bce0e7c6f454939bf20e7c6fd54919bb20e7c6eb548f9b8a0e7c6e3548d87464082a45c4c10e9d522625291d70845521ea2c84dea90b01ac0bf54838fd618fc3f054818d5243d2960c31f258151fe71586a91c5d51f63c384cea8f70c8c3595479894a458aa3bc2d90ea951d612082c91e7d51ce30e9144a8e30d2c362546f82ba0022a36c54d072504ee189813aa19b05f40bd84e92199482e165920aa59308e4964520d894248329ecc32d27b151ae181802f0b020bc40f541fd867607f25e7c311179d49ce330927297970c5c5e540f786ee03dc01454698c7e111a862c26f0ec209b2842d0851dee3ce40fa8f06a10b42148629056a8cf0c5c09e462d822618b2a32c2eb05514d2e488934b07a5518e2ab8658a2d70b5c8b5492988b2117c494471582aa1c52551caa312f51f3607a87cca0ab37ac0c49054a5a74b4c830818f1bf14b4e0d292d2a8c3379c82881932121517e25c84b5147551762958382a8b72c7c06880cf1afd058e0f481630add)) (q (ReplayFast.packedGroup 6 0x60428681f309ae14a42de8cb70cda2e6c5b4872fa3021fb2336c1a90fde335a26bc48b090e11e421180cb01220e141e781f309ae19b45cd81a919ad19b63368693972a06a466744d7891614e404884d71ace1fbc5ca44d78916121c23c8423019602441c283cf09ae1a4c3978b9a8d2707cc336c69f0a2f101c3548b2c89af122c24384790846032c1c283cf03e61a7c2db84d71736101c8ac8b2c89af135c6b683d907ca2f445fe8c0889af14e43f741819e362df42de8bff03021fbc67c41818a5a1f8c1ec8bb6819314e4065848b012207cc15881ab032a069c3418f1b17022dd466980c90a5a1f8c1ec8b6281932e041588385079e11e424384231736101c94c8b2b16da1e8434940918916032c0f98041012214b46b58af323c205ac0c080c909ae306c0d38c170b7a076c61783d9174d03260f980cb091602446b5852d15e647840c085390cb6337c3368195034e325c65d91d11a2a301c3e091f50bd60f946238bed040e032226bc1f30196122c0488d6b0a5a2bcc0c085390cb6143492641818cb6343c6158409023a314c219929909ae455a002c431000a299a048c48b019607cc23c8487084606046878d5b012239d4677867b0a2e10cc8ab8123185502462038517070a07cc240869f090e049c61580910ed6467c8e081210892314c21992470fce179459f4181891607cc29c81810f4e345c54785eb18ba04843d3848b03e614e40c08d17151e17ac62e8cf9032a069c6588cd70f4216f48e88d67169235b2547c1f30ee21dd48c987c5012230cc0938cf9032a069c3418cb119ae16f48e88d67180e35b23d3c1810a72122c0f98677296e1e9c245867703022a3c08e8c3b032a310a547c539091607cc5478121024e49346064a8f8242311a3d3c48b0cee060429c848708f2108c06581f3151e2bfc2f587730f4e2c24203840b1a36307c2e794ab04f20a048d08cdf09d232da584c43309020e1424384470d1a2cf257fc481070a122c24384790846060454784470cee032c57f812118c210c4346869f16a62cf42f4840708162b741328c1e95ff122c243847908460604547867701961a4c5d181a715fe2c225d1c481070a121c2238cfb1746337a584cb0919b52bfe065848b0d2612041c28487088e19dc23c84230b7a474457f8b491ade34545d1c43118912d2602082f306020f945a4811b04e205b40b384e903b607bc5d183d917d92d2617d830105522f5c1038c68951f14e424581f30eae15643d08a8f0bd6310c0d38c3f23a207bc62c83e517ad2a3e24586770a7207cc928466d99be344c0d394be8917122c3368be519d6353c0d58195034e2e346508cc70ab247440f78d4b07ca2fea394d18f099d17866878517184e3294032854702a20d8c23c869f0d42121c074840d0fda10ac3b2872923ea2a3c8ff8551085e355c329827902ea16742cc8b490bc22d2a613c6a30d42156414b8650951f1a8c350864f0ca210bc14b91ff194919b624580cb1a86353c29c8d491a9a342c6a181f30cda2a3c6138cf317193526343929c99e70994952819703523284663823520752a3e68581f323c235343368127184d19b628687ed23261f0c2a1c6710ac1122e2a180cb03e6350c685850d0916313c3d687750f8a499a245cd0b0196350c3368cf3171a122c2408479090e065c0d48ca1198e3ffc2de84e91a8e1f8c547466d8a86032c1c281f31a16350c675866d0a1a06542b08ca10f8247d43d68c4f1aaa06aca588b8c99e7342c286854303e647846a6865f0ac21f0c3e0919323ea52d43d68c270236313a669cb950b7a2de265bc04b229d2ffe67981ab17292f960658d429237199432e8d5a8e5f065c65840cb9236032c29181f30b7e2f942b68af316121cbc6858d4d17fe309c87e81a519d52ffe3f6876523ea1eb45ff8c4e8e5f246c2df8be5019615b42918af3161207cc21890370ee21dcc8c991c1034a32dc3308bf30e5e337c87e8c1e996f032c5f2891b0c3616fc2b6852315e62c240d290370ee2464c0f98d1719f232dc87e8409186532dea5285b915fd2c262438479084612041c2861b088e32ec6638b0919ad31262038b3c97ff063c0d28ca11f3233aa5f2c91b0ada16fc0658523070a11e4243815315e6108c6248be517fe16e402e4bff8d4a0c14351848105f61a7c35084870a96194432787d50a0a4cf42dc85b30532351c6b3821317fd31261c286a309021a842438cbb1a361f540c78c9697cb160424384790a462bcc21185bf01960e1435283050d46120417d869f0d42054c5f2854b0ca2193c3ea8505267a16cc14c821318922ffc658818f19ad3126663818f19412ffe20389331272226433d82271a912f9648d848708f2148c579842302a6353c6b884070aca1a9435185050ce624ca57fc48708f2108c2408385088e359c6898d4716120172579c6a30d3e35ac9a1860e951f0f645ce491b81962bcc2df85b900fa246c2a7854b0ac62a3c667926f19b62f9494e8cd6951f152c2a7818f034a32a46598c9317ca4a74658491b8a4607cc35286a305e60bec34f86a102a614142b78a8f123624849ab82d706be1b444764af38a4616cc06581f30d4a1a8c34f81530b7e334c2dc8d63031e06946568cf70a9e48cc2828d6d0d52246a547c5230d4a0c1435182f302a614142dc801503d605aa065c5b901962bfc5ca40cb8a46) (ReplayFast.packedGroup 6 0x1d5c69742658aba024402e807103e601f4132827b09c21142245c5b7197d114669684790d3e121c69083cf0846145a13dc07108a109960f0809104ca138413d8d6d09ae32b429d848a89af1f8414b8d6f0a6e122e3f78d4a84f716dc0fa81a9253509960f0809104ca16dc0d58cf684cb01f42ae8f1a83c302442ae81e104f6122c78d809103c2122c132827b0a6a017426b8543232617840d58cdf19d633e43b18d6b18351786048805d03c20994245853504f6135c2a191930356337c5f98cea8a8714d428481f302a61f0c2b081970356324ca2b852d297233e226bc05d0a1207cc5be84d70f8615843418b8c89af2e0402e85810fae0f645b181db0fc618642968b8d049a2e6c341840722b2136a245c26504f614d402e81f309161f0c8c984d709c207d42f08b8117360f643f68b630a862da22f0c4e1232601740f98197192e32c41ec87ed1762304c2a1c1db294d1386351869f0f4d135e5bc81f52535122e02e850903e6158432d929d091619c45cd8d71032e309c658448b8cb64a742ae891a84cb09ec29a805d0a1201c40f98cff197e2e14228826523261f0c0cb85611936196c613929d26f109960f983d9177a076c90a86191a5a09943f68c2288a306ac671427b80ba01c40f980c919fe32fc690827b19c61a0c60387c323261f5c1ec8763177a308c0ed8d6b0c3234b4126840723d109ee02e807103e647840938d2d232619dc3e18c06841b01042cb81f3060a0beca58827b19362fc410d81f913cd07d62408487177d0786048805d0aba160410e9368824f01c467f81f323c234b43f681271845017603881f300ba33fc69485290b7a32fc2dc8d2503c22e14020816d049a069c0c88ce319361d5c8f082651a5e34b46a88c2283c316e469285bd035232fa02ec153297601746a985290b7a515c6658ca5031e07760648b9080bb0da435286a302a601742a985050a5216dc0ee8181a48a496a02ec1810b7a344c6b185350b7a03245ca803103e61a94351815317fe065c654855b0fc23ffc3e98279052e315c6b3805d1a8e10d4939418182a60604a2b8529248a07761df86928303032c64781970192334a065c19103522dd4064c3bf2819024603881531a3a52ec69a80911a7214a40ee94571986064464e40918192340c0388d1d2976160404883d925462f02048c0711a3a52ec69a809103c2339a048c0711a3a52ec69a80cb1a7a0244681850d03e6060464e87e109ba09e414b8c4b1a7e173c29b85610f824a0431584351a6106060388d1d019634f46818181297634d40cb812717110606a5d8d350a76024428681f30e5e3092065c0711a3a52ec69a86a30d3e054c2968d6b28ae19b464e819519cd03260648bc10302032c69c41e1834e06ac0ca8cc31712474464e41818d4a1a7ca1a40cb87b2340a064c0711a3a52ec69a8d0303e6011c30c816b049a14b469e809101920994612850d0fda1f6c8c984e124ad024633b8d3080e3024424580711a6a14340658d3d03c206040fa8bc10c3203241328c25296a464c3e1853903e6150a064c04702d618641798301019226d20fac091091601c469a80cb1a7a07841ec8d3883c307cc0f0852903ba330c0d481a703222e246738c9d00821d5c65b94c11a7e135c61241818916024469c8939012201c49518091091601c469a80cb1a7a143429c81f303022f040ed8cc30352069c0c88b8919ce32743ab85551a7e3ffc32f8c4b0ac2493c3d64181812201c469a86a5060a0bcc350809d03d6178464e8197032a2e240948ce6819714b40658cc303ba1f8c49c8d38819706a40d38b8923c2339a038c48b012207cc29180711ad606046124071812207cc291820d0b5a34ec0ee83e517ea1a941c286a30902121c0a98d3d0196153c03892850a0a00540b681f519223e641658d3f1896114432e934683eb330c17982fb19ce0d7c1a88675151e23b2065c0911a7a08342d68d3b03ba330c24581f3060a0bec23c8487193a084c0fa818d19ce43f4612842b081a2a8444c80ca841b024469c848b0a4608343f1893987b22f02106c0910b8e024469c852303e61a9418286a305e60bec34f86a102a615242828015041a16d466181eb1272339c1af8351121223b448786cd151f15b448149398916024423c869f090e43f490a8c25085634f420685eb8d5224e22f0c2090aaa16aa26bc24d1aa1122e0488d0283bb1a9434f852903ba16520c0d3430d461a7c30786170cb61a14345824d1a6234fc67384090009032e35286a302a6148c2b28504819303ec05940918916032c0f986a30d3e02440648d0f172201640c084d70a5a35ac9a18c2b0c2e1024133812b0dda33bc6af81930f42329226bc1810196032468780911722122c1c283cf03e611e434f84870846356c2038bf3165a1d943b591f5238240dca4f8d5f18a61e84652818f199616f43548d528303032c0648d0f09160e1404883cf03e611e434f84870cb606042118d5b261619ec203866115a633bc6af82650bc230aa064c09109160e1435184810d42121c064865b0cee19ac0c08b9b1ae2065c3ea8cb0830314b457940c98a72024424581f301922e040cb81a9192e32ec2db85bd1a2a344c60387c123ea40dc2f58d1b0f42311a064c0c90a72032c24580910d461a7c0c084d70f4f14b46b5866d84ce4d0c30b44d78196122c04885390192))) (q (q (ReplayFast.packedGroup 6 0x16e42df85b325d22dec7158ded1c5a05b408285130ae6372c6d681c30b0e1f24379803b0332095c6ff868b1c5d0dae245836906ce032c2778015080a16e42df836b16f605b4345948f292611a41cf81991bcd11a60cc8de8880b0da41b38469076f0e7c1d28e0886d70dac245840d076e032c27b84ef06d2007400a836706da16e45bd86b102da11cca478447080a1a249429493030e5242206c5ff0819122e1b5885106d20d9c1ce84f709de0074245856f09ae1164231894312be1b74367890312ca31dc262928511ba4794a4885a902e6228a245c36909161b3c28584e109b6252a270c50b09c20da436780cb0046145c70a84d70b7216cca3f8e2d0d0a113494883e51b31145e27b8369003a0d9c16c862d29264a144739491056a05cc46582651155142e270834503ea142c22c884a8a17032c26b85b90b6651fc272c6850d8913861b486cf0dba243c0fa88f909b71164a4c448b89b6242436b896d09c2116424544e18196135c2df82311bd9136e26d80cb09ae16e471583671c0e0f646c080150046051c05744db89ee0da400e836708b2251c31682d9250a2384a499491056a05cc4628265114d10ae18e89b28197032c21544d786d20d9ca1d448b83ea251a206c36706da4f221dbc929127e115449641f5898a07d21b5c36706d23b341db80cb081a0e7c1d38b7f06d511a670184518756385a206c3b701960d9c1b48ecd081a2e0c1b5440d876e032c1b383691d9a4d841b543b786ce0da4766840d08560dae1b5836d076d10ae70f836906ce442c1d19122881b0da41b39361171510161b4836d28d10ede26984d1091d032e065836906ce3814151c39f1c25032e1d680ca84f70b24a194267846a3e7a132c31d29590836202875283eb0da41b6859e83e70da41b6884b0b3e21920eec0a32575049e04988bc81df4b4ca3040cb86d20d9c1d391008193432421b8fb2810714dc1d5850d0cd64932038c42525b2109a034c4a726f901762ab87b4800b0174228800500e2339c698805d17f207cc0348d352976152c2a7808280d300140388ce71a6201745fc81f300d234ec2a985550aa2020e68e8d7714ce34fa034c00500e2339c03481a7198501a600280c91ad63094034805d24f209340f994a101062f0469c8c070f86301405180ee819300140388ce700d234c402e8bf924f209340f98d3d0a16032c69d80c9180e069c0fa8d38819300140f9805d17f249e41268d3100d234f428582f300e20c04138855d0a661f0c3eb85ef0b9e34fc2ab8d1d2532312c08d80c88197154c2aa85511a3a35dc0ee8d3e80d30014698805d17f249e40658ce704ce34f433b866100d1032e337868300d334fc2a58d34800b01743b6805d01960014106927904ce0f0c151400580ba09941db8069024e1034106805d24f2032c6b58bf903e60a3c1268401035606545b48b8516ea00142ac8b9e84cb09ec065805d24f207cc34f86a10512181c1324069881a017493c80cb04ce013c0f982fb08f20c0424383c52962022c1448b8700d20a948d8412784f6017493c81f308f21a7c3508487024e0f141448b8704c9049e206805d24f2032c1338bf90a5e054c21581272976515c2348b90824f2e140938d248857103402e92790196099c6b58bf90d460bcc34f830108560a2469383c30916473c652448b83262e42215c40d041a017493c80cb1ad62fe412681f30802181c21583c318562e440028d5f0ab211a60c98ca4885709ec0f9869f0d420992206c20d00ba49e4065826717f207cc2158b7d081a33bca5d854b0a9e0f0c0938cfb1cb60a2420086ec8857083402e92790196099c5fc8533009e07cc1e2940d01160a24671806908024a64621440d80ba49e406582670a5e054c5be842b19c6515c206442b8196017493c826716fa08340f98059085633ec376845188020a3a215c0cb00ba49e41338bf90ab210360cb8c9284f709ec02e42a38d0219f4677427b87da1db2106c0cb00ba49e41338ceb041a1db2132cb3116721b3c59b420d878a0f0c5c681ab1a85032e02e852f08f2121c065805d051e017493c82f306023cfa0fac083198507861dd91ae83bb173c93092070bdd032e65b8427051d01c602e8071051d03261e8876c81231124329407180ba14bc0278479090e4dca02ec0710122032402e80cb03ba3492065d4bb170a0f242d9820d1a550176064809100ba01c40f986a50d4611e434f848702a6032c67f8d2506c2144c29181e121fa1384611842b1a5a1fb4206876503ea17ac28241f58a6615242a5854f1a5634bc64d85730b9e054437241e180e2338c2df81a5197d049e671854f0326326a065c0c92976343c0658cef032632946a194bb02a6515c2968d5b00f2156c67781f317e6101c33d876b238249ec23440cb81220174a5d80c90196355c2b98d0f0a2613846ad8d4317e6101c3b4876b0f8e1f6435486730b0e136c1ec81bf049a18645e440cb819252ec687803101220174289836903e61a9435181530aa616dc2828ccb0a5a356c6a186a9249219cc3e7876909ca08b43e385868193024403881e1019633fc68a80c90b6e2e040d48cba8197078404882650aba01c406581271a56338c0d3848a824f03245cb85b71e35032e09380c9172e16dc5bc81f50195049e270805d0a1201c40f98b851a5a049c8c987c31a4219dc2b085370546) (ReplayFast.packedGroup 6 0x13cc1eb482da386003493a4825898a18dc361481d80860df2048c4810d42121c76e8090900b1a8c23c869f090e1844309852b08491f4e2a791a08f9301641d392388e2b00140ce819118cd17b60ce8185194914060028b7103862e5227ec005060a0bcc0f287cb09ad13de0c2819b16e913be0028c8f18d606245bc44db8a96193a215c4e90c9d0d9e0a28425084e012496c413f8636029c09f430f85fa0bbc13641cd82ba073201dd13f1d7e0f648854015861e21441b3830f10a2005436b8864802b00542158805112e00541b3803b09b61f4c3e4442b802a0c3c0a6412789861b0a01dc3671079009e1a491b280471604997401d868a10aa00ac01d04720c7c011803b028e164400a881d05a617b40134015807600742c8814704720c7c27780151a8a05b4908403b829621444128367024e212c4b64027a4ee0d7a00ec01d029621441b38856803b217c19182d9237a00ec420856d09ee13f428084ef1dde0074013801500461c540b588a7105a4772453c4f709fa14042778eef003a009c00a80230e2a05ac4168ee510eb061c0d08ef88ff71fec43a8199033a0614834487590ea061c618482586ce2092451c3450d890486090844c90bf049c42f44d7860a135a416c0bd10592266004942120a9225e1878850910f066c0c2819d1bbd22067f38ff9031e370a43ad04f03164262425c6cf10bd211e1168e8e8e5f0c74397483d907a243c3698902907b1b5c36f8964906f0b648de4833814e20a6116815d1ccd136e26d896d0dba243a26dc6d709b5209641286d30db225b2412c9650d9e257a30cd2310d8d161e25b84ce89af00140f3442b86460d7a1b6c23309ad092e18e842a837b06f41254369a8fa4cd211ec2d104790d9e30c836d069e13240a6858706d20d9c093856d079e1f4c42f4821899e20663bf87b289170e1c1f3436d9032122c9748591065e12bc00a80230162051407d836c8917122c30c47ad86961eb240ec32d0fc616449e693e2903318641a791d2902b1bd43d984ce8c3313dc277801d002a008c061883d0c3220540bf882d044e02f47828eed02e620dc163816d1dc61c140c5808b07923c2230cc21d047208dc414882d017a50fc30c4815868a16a449187ad042a03b4408c2ef1365201601d88ec8fdf02f41f5442b85aa0d7a163c2c708551fb6002929e8fc70cb42c886b28e770cb439d47db866e0d4a3ecc15d04563fe21b6cbd527c603f41b647d3802a008c257832f25d2164405893a48f9f4cd496784128f9315b448846ed8dda512c70047c78eb62ee23e1c4ab0f83164498047ad8b52085a3d3c59118311da61a282188eaf0cbc0a2472f858e49c2379c32904e108f6120834904791bb6a2683a9075e433a372c61f057a05cc8364693a0123fd40c78dd08cdb18545ea4537886e3f621b6c36706da12ac21241f58ada172a093c537024e20f20f9c1290ea9049e0f984ef002a049c126858702da0b6418794770bbe051c40c80a313864ac42c0888104724b020f9c147100a07cc0fa8587024e093435384ef06d214041b3836d0ada51dc1e78617024619b421280bd08e64c4c416466d868a13bc093824d0b0e1a9c1b4850106ce0db42b69477079e185c091842508e646cc2cb8c870cbf0fac3c1871683eb1b3c43241278a6e0c3c01d8127122623b4459849705b20c740fa88150d9e24844d994ad043a08e444b92b910e907d601d8537024e051c47641278a6e20f418781270d9e51dc0fa8619828e20120fac1f50bdf1ec43808c8683eb125c0f984cf1066181c43281f5108e114c42545eb8c0e30e229bc30f0a6e093436e81268a6f1a9c27783690a020d9c1b685370bd626c430b87550ada4f0a2f5c537061e0da41b386dd103215b41e7807d190e08c405192fa8a6f0c3c01d86dd122507ce25984b9096a07ca28bc3492415122e36f86dd12bd0c3e29b85870ada0524187814b12060da41b383ed079a048c24588f3002a047428b88f908ae204401180af01463afa187c58706d20d9c1f683cd00fa14dc2b685eb0986150c98985ef1146257c40e8225061e249438e86ff18bd17be2c383ed0bd6130c2a185ef0db60c349898619114e0b14315c925044a31d230cc333066e46cc2d488a68bdf1b6c41045eb8b0e0fb429b856d0bde129c96d85eb09aa12cc2608619104a1b5440e4619825a219434d86d51286221c49983f3179a1c845c945ef8bde259436d896c8bdf1b4436a895e8bd7161c1b4836707da0f34091848a8bc308cc8c545378a6e161a2cfc4c1088d161e01d88408a87129c8c8453786d20d9c1f683ca8a6706740c2908081930324859451786d20db4285c4c10891138685b8ffd038e3a3226dc6cf1211135e1a191f889170d9c1b69208880b129c065c4c109a900ee01d839d003a0054045403b86d20d9c065803b06d616fc24584050336135a202c0cb06ce0da401d836b09de13dc2df848b080a4d84766801d002a4a7c26d83a3031e41e226dc367031e41c226bc40500760da41b3948d2055122e202803b06d20d9c234d0a5074642ca202c03b075a0e9c1b3836906d64d840658ecd003a00542df90a1031e066c83792a120390daea1c83a707620eb4882403b873a13dc277803b06d615bc202440d898a123a1b5c03b073a13dc277856f09ad00ee24586a7019613bc013801506ce10341b58e0709ae)) (q (ReplayFast.packedGroup 6 0x88c27282d3023209b2272c15505a613ba1acc32105a6140c01a8345068213e432881c706420d0c175815902a609b41ac84e489df13bc27b892d1f5913de1418933209d13be84f89331f6913960aa815309ca22840b98fe520be413c140819f1f42046c6e944e58c3e0af484f4359806a140c1a2834109f219440e3834302aa0d6410f86e511050d660aa81531142187c15e906d030a406a0e3c321006a0d044368341068a238c12682eb038e196c16a8b7511be1b3c0a588d4838f0d041a18893043e0d641a08503068a13e432888e302a6402c46d81530d9a071c33286bd11be2f6480185ad200d0d661a088db0a060d1427c86510686224c10f815506b2417c333905686b30d041a18893043e0bac0ac81530312061c1aa826d02463792190c035068620ac413882f035e0c441a08835066608fc1a288610d36052c0a3884d100204b438f9324838f236c36988d4806b052c0e380350d420d64190894d0d9a25521acc035038e052c34f86a112d2256c369895086431b643678960838f0d6401a869f0d42210c0e38889111a1b3c43e41c7806a13940aa8153038e160409484ef09ee14040c78c66838f00d41ac84e5038e1a24190869f0d42054c38a896911861af42f64715806a0d6442184e5038e1a2419086a102a61c54463815d045a31aa38ac1530d9e1af445d85ed82ba32042d68c8489cb00d4179835e86b300d41798868864305540a98cdb1912061465941c782aa054c0e38ccb18d6062c64741c782aa054c38a85ed18f900d6009815700360564010803506462dc45e18306806b071c0ab801b02b20d6401a41c789ca071c5e0888917ae0c844414bc182aa054c3fd43218db2052c43e41c789ca2f045e8815502a61fec190831d2712071c5ebc56d16db004c00d808a806b0c1c09793890069071e278850302a618445b681c717fa070c5eb8e6897fb16040a98bd71db5071e0a981c7038a3fe45ebc6a90cea256a5b6cb6d038e07148044b6d9cee070c74b44e597a22f0418e835909ca2ff427885030c2205540a98b6d0d2513961ac831d02aa054c4218bfd111221f43fd86a90d9e2f5c349888d0b6613925fec321002600845fe80ad180d2ff60aa8153038e07145fe4c0782aa054c5f881c3110206347324bf182aa054c73c8d790312399a5e0c15702b22f2418348b5916a256c46185e712690fe60aa815307f122d65f888b50bc622fa349c693178241740c48df497ff3fbc0c8903e97fb37044408bfb83263f925fcc88117eb37940c4904e97e317942f4892e97a300bc8ba886717a109460aa8153001239fc74f8e6104a2394a5e8d41b17a12fb60aa815325a12f967338e79030e3a225ebc15502a622625e8c15502a6401482d8359030e426a128c25129452f26009801b004204bc5e1c0ad00692f060cd81851bc52efe1bf8424977b0c7c009815702a6008411c92a6974f130425283f522c61a1c22548438296210c42d8ba7046220e25d3c839174e05244004bab8292208a5d3c82f0da22184261891326262e9c19a833711252e9e18a8913190e1c043ad8353056620d25d2c33910c12e8e3688822973f08fc8c14b9b894a1352421c14910852e5e96d8807814a201a5c8c3ed09a9210e4178b910296200441c831310860b4441a82311841210e417814b107217c45c8880100260094051869d09421c743bf83e10b024dbc421810501d639425cacf9b1f2e40aa5c8c82f02960afc41c4b8da6de16e49ba4b89974a09445d54b87856a0afc4664b8586e223a23eec1130fb92e0e2ff9162970305540a98efa96fb13149cf4b7582b2054c46d92f511591e9e11a87a696e304bc34f832f22e92db6441886b0bca22225b4c4c326252d8e36a888c96930bac1524867845a08c4113886f10ce0d0c6ac4b3f967a241436c88fe967b1b7436f895a967318d4317886526dd2cde2c48b37236611cc23f919505de15fa59bc2eb05ee465423b857e965b22f438546478c8e24fa595c2b3277118363068f8e963f15341cb4b09963e516c6cb80d31c912bfe05280a313210a8e1b5941305462bce1db8e0295a714144878549079502be00b800d015d17ae2f5876d22d505de12081769543090416482708cbf197c4924a8f9eca3d042198f6294cf08a498b48738dfe1dfc37a80d707ba0fa403e836f10e526d628f919c93631c0c06d496d92361b1a4b2c6470c8214124afc0c71c81252e05081cf2649251e22983f3099e40d420949438eb603a4a40493f898a1b0a04fc4a7098213549b785ff28f24b0c3a7804d013d1f3e19486b4893b127407587ce9273152c2ec850492670a0413e905e925b3ed413f8fa092530224043802892431ad4239847b0d8e45d4459491b8aa246542ba884a922718e45e1491180e60e52487c5750aa61412484d1f3082e185a481c56d0d1923e69a2936f05da0bac8ed86c50b4a2192479c3010d3e0bcc002826d0c2d23b626080568d73012463783830a561ae2473c577012a0f5a00ac015283903de00a80f691c3005463c48dd802a4c12469c01524d1232e00a93ac918b005465548bd802a3192459c01511a5202600a88089157005497148a7802a304231ec0150c79225e00a933890cb0054996485f802a4caa42bc0152405214600a91ea8d6f005435b484b802a478a282c0150a0900a600a802890830d8ca4e483da37e) (q (ReplayFast.packedGroup 6 0x1cfa43ed411186921de28e8b7286330c6462a486d8562502a435c2d7278d219e168939090a70c14462482f898a25943634827898a0c8c1a28826905709242ee482792da4792137c15902aa09ba086c247021a4862411c69f2745206e1a583068f4f05540a98185910206140cd8dd48d5b05540ab86ac84a30cb43d341ed817a20aa058c0b1065a055c0a9859103da4ba42f840b1802600840588250902f049421243f9844602f4a1f42a382a62ed45c4882e84a31a7c1fc825105460c8c1ab917508f64c042de823727422eba151c2a3029a0fe4128815502a6071c0928efb100f16ec974442d86262492128c3f90246071c2728129024610b408e869f04a20c8c1ab93df22e909460aa815902a608ec90c87571cf639a40c58ea30b7e09423abcb87115e0ae445643f9806a20041fc8123025219b40e384e48cdb05540a98be4885b05640a9842c87f300d440083f9095e19b21fcc03510020fe43ab866d89ca2fc21fcc2a30cda049408c8035100213c40aa801302a62fc43fd83f909ca03ec07e8383014a00d40aa887d10de21dc435886d057e1184a4d84ef0d0a220a400c231045a21ba336c035054605340aa8b71068e03ec09280fd02320aac33688010d0a2f52400c03527f62fb2336c4f10a0619b2151c1490546052c41c44e58146201a151d2db101605540ac82a305d60ca427288010562205c15382a5101613e4281811d0226193c26191b30a8616cc2db8bec902f209c46d82b3117d200640592db05460bac40084e5843a08bc272888290030a8c96d834f1016200411d8b69102e1b5419c881b1796220a40bd2db104622345d28bca90030bac2f8880b09f213c40aa815310c235642b793a107da2c24094881685474b6c40584a70d3e4654444917506660a8c1a488530daa208c44682c50d810a8e96d82a310ce200415882b9058a0afc5ba48018be20a8c40b81291002028c5f848178be23a240518b9686b30ffc95942a3894e46542de85bb10160d3c96d86b50be213e4278801b0a06054c15186150196150c26a881708fa028c8d483590012224c441815d117d224e162916486b313c40098129024a0f445df42a3894e46542de85bb101613e4009801b004a00843d59423112604a42a1934b237e0a8c1ac8914912705540ac815304da048c77d488989062f242de84d490d332bc34e4861a6ca1fea40bc80f10361b54411480d8b5e16f410a480ba5ca210a38fcdd90316385a38ac2d1113d1c1e00a89508d5b0d2c38a461f82b2054c192826c84df0b4415342438c3e22ea09fd2ff09a9005609f80c509fe13e42788503101a090c38f826f094a0fd4081842501960fb400a426f89e22034281860f027e090c062871f05620c34137870710161b6c4b08b690d82228444182250d5a250c1a9480b861a25a45b4862b11491c7e27885030c22224c45a826f0e3e202c36d88c312d22cac63b88de901722fc4b08b2b18ee236a38fc9350db624ba121c80d048604fc062871f102e202a413c2c1057622b240bc26f0db625845b482291141202e38f826f12d22da411488a48e3f1c1c27885030c220c3438f895b11860b041a9875b0e024cd449a947901d2128409d471f89e2140c308801302b209bc36d8961117e300c46d823f0566460c49784a52586032c1f6837e8e0f0ce43838b6910c1090e406813f018a055440582eb064a50cc38f8243102e256c46f888905762f2a40bc80d10160c9406286d10db625844418b690b0a35844504243901a202c1758325048520360aa813f10860b5c3ee815309f2006c0ac85f1102e203431b82190d2a0bac2b6826d237e204e08c844c901b031438f88130da2237c15c880c9027238c15c8812902f05540ab815902a60c9413681ed03ca048c2dd8efa8fef07b42de81e4827f04fc42d86db10a51c1e19b882a8d5b05640a98706827f17c4062881705d6210c42d84a3061a055c0ac815305ae510c13685df01d21eec39087f70d5a16040f6813f104d205e40b8b69004a006c261834f10861a8427f850302a600848d985f107ae45ac1ff886909a616dca07486989e2004c00d80210182210c27c850302b2135423d88e1283608ec2e5856d123920d61f9849c903f16ac2e04243843a3564121481790b61b44430481392d2238c446833522c230da406c6c11111202e0ac815310d1140613789690db62582137c6d50da2256a062c81f069e20d44068501018a1b7436888171046210c5b482d7101608a41378b8102aa004c00d82b902e6022c1f6906484df207c009801b02b2054c342856d04de204c0458325010a08eca0d92ae818b140440f8153018a45ac46340c5903e2e8c40f850109e2004c00d8503004222a430b82d70dba205c2618b690d2a1b0c06285f10ada16d42d9891d81162c22454c501103e22a416b88c790861b7440b48a98d22140241ac81f106a1b6c40d4893824a51e2434c26d02064a5a41ac81f0dba1b4440b891310451c7e19a88348e2b16a410946e58d9e241230fc6dd118517b636e86d712d1140640d86db103d13de59e894d0db62542272c15502ae090c11782130b522d8a1acc6d512390c861a986df1905071e2578756806b219c01a832106b20bac0ac815305aa09bc1368119038e055427786850ff50d660e38321006a0d0c1a0834505d613e4281815902a619441ac888d1152) (ReplayFast.packedGroup 6 0x20ea3d2c36106ca124c3d2481586c620541f3425984b2057444746b9865e12bc35c81c7009a1f441c1852712591bce16586f29043027441083dc83bb07740a5883a8f2f0d941b18796911b1a6c25f882f89421eee1b08365025a028c41744a38f76128c91148898982490a441c5f302ad21be1c9839509d200341bf486586fe22b242dc393258e216a42fc4a509aa11f42ff936f29124aac213480b8aae09da0eec14903ba200a3cbc80b0f2d216e2d2812690a313ac1eb439986fa0dec00683988f4b1e94208484d894e1352425c5e70939210e3bf83e290731e2c20741dd86c21a7425081dc905f4a0c1ee464b8c9611320adc15b0eb10cfe19f882f0dba1b7c36b8b5e905f0cfc4178b210da62c92299c53317fd20be36786d916451bce12086f2904f06c4409c23524bd07ee19d8173044e07ea405c3650ea120062b283d28fcb01cc3f247b7a88648f23daca510dae29223d3cad915c22d0c2f48b5883ff06bc11181fe8eaf12843db4711886a10c47dc4709836e026a372c6e51bfe062480946e5830e064c6e546b785ea45da356cfb91f7e10c47dd466d8b9e198492c4013802624e231ec01311c5187e00988268be3004c41745ed802623ca2ebc0131659141600989288a07004c48745018026259227fc01315a513e6009891a80bb004c02e44f780262c0207bc01301ed13c600985d6864f004c46e42a38026220a137c01311a5090e00988ca844b004c45e41ed802622220cdc0131165056600988aa82af004c4534155802618f20a9c013112d03be0098864818b004c42f40b580261ed2058c01310a102b600986b6806b004c425402980261412012c0130051006e17686af0bb9004e058801b00250086384818f03363b8200dc0ad107200d200ac18d033236fa009c013002a1b94056815702a6200411388950d5a14044218149064a4baa00ac013002a089400d880b113500560098015003702b435681ec802b089c44a40138042005405684f102aa004c0a987fb016a006c0f6856d06fe2db4077884309fe040c5c288ee803702d40128015003613e4056815502a61fec2b691bf0c6e204a05ac0ad09ee05242f880c5014619b2012c02109f2006c8d48015015a05540a987fb004a02d40ac82a303da09bc2b685ed04850a8e2b684ff048723a41c388f482b302b40aa81530ff613e42788013003613dc280856f122a0fb41c18123264d02d600a80ad02461e9a012c0ad02aa054c7fe9053030e424a010c125002b006c01282430a0600540f6826f00420bac10c8116804309bc05680210eae047c08e87a6804305640a982d704d90056281884305ae140c421815902a609b430f8327002a02b40098021016a0a8c3364503848602b427c84f102aa054c27b8501023e1fec3888503122a22d444690088e2302b40aa81530ff6140c13942438486054c0aa80ad10c1090e056815502a6090c80090570312061c6f68129212d090e056815502a6090c7a38f530312061c6d281291ebd090e0568153109a3e44121871120121a2c281471181be13e4278840b0ce61c44344885a8e23054c05681551fca01848f7900b0a8a173c388424382a602b47fc886f0d0209cc804825504852136426886f02a609cc44682570ce6090e1218843117d21be05681550a061a1415584ef119a237c27f86dd11a9140e27c84f10a0621ba446c0ad02aa41740c3909c909b02b427c84f102aa140c0a98129109a1a4c345886f89ee140448a860e909b13e42788257081619cc426885b89ee140448a892e909b213416b84ff0485213616b88ae8487090c4574839828e2ef2407c4c12351202e36e88a484df0d2413747079b9e1c1c84481891c651c1e0d1818b1bc11b0619486148bdb0ae45f786dd11bd140647d8501120913fe40586e484df18e413744e582ba34ca1adc2bf0d810316062880e854721bc053880e815b13941ad82a3015a08dc05881ed0da2005409a8baa89cb02b411b883886b70d6c05642a3815a0a8c1adc15702aa16a41a5821b0036008406142a3815a02c411b89050bda0a8c0f640ad815a0d6c27286dd10991396058885a86b702c437280ad815a08e441c42a382921c1a0f6c5ed1dd102b627f84f909e20554281823b06ba0d5c1ad80ad025e45d477781ed17c2224c0c38be8815b004c01080ad04760d6c1ab835d02aa05640a9888d22ea23440918cd909ca0a8a446c23b00260084056835d02aa13945d8888d030e2eda47dc50111fe1b344854881894a2e42372c149002913de59f84f711f517b62f686e512151e9e0aa815311021e9c5fa496197ba012c214495b8fc251424aad2d7260e1b0a4a8c5c90aea172a3f6c06b008214b43f6429b853e0a6c1834247848e4c0a4a6c63304920aa24a1c4d5024a3d3249cc4ab0bfe4dbc2c685890d6a1a3417685632066141249ac569269124ce11a9172925b0cbc962491d8a3e14743584915898612945c8856e91f3181c3aa85ea91e748a416886390b421694469869091c72ce42ff88f88e7f0c2439f47a7843a1e9a46dc6a311e50ede1d383b6918f001495040cb894a032a462c15912711f7616887dc918712ac5c148bb863e4bba456c4a5258522a628f94a890a70bdc42944d9800a1362450c52326a9135e17984d6913f0efc6e44893800a2f6a446c0051759222634f8cf091071a7c90b473f866a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c3c9888487cf025445384990bbe031420a88c086c7229c39484cb09d613a40ee80eb012a1264096836506c6257434c86cf09461e8c4b180e90dea0f9c2cb91e5114611f423984c510fe109405a84268e5303ac04a88a7093204b41b28729096e1e3c4ae869924c91e3e45386d910b91ca627584e903ba025445384990646163439483272602177c06284730f1e1b4c3c888d512751e4645386d303ba025424c836106ca0d8c207878b0f061e4446491e50b2e22d23c7c0eb12621e4446047298b1a51ea379c45b0e510f8e25580b10d61077607588a710761b7c42a40eb905e218c07588a70d9e2172075c0eb276e20bc379872108e21c6c3c783e303ba224c46441dd9276025445384990f22077422f85df28ee247a238c095114e126409683650d3612e423846f381d64edc04a86f3179a21e46a2842d116d1bce4178095266a1bcc4648b7b179a164444746f3911a025230fc4b902771a6c3dd40eb905e03ac04a88a7093204b41b2890d0d3612e43678753120e1c5c09d88f70f4a23c430f86f30f2e188c46747a5812a12ac39d8bcd10e11bce04a88a709320d9409687530f161c5c1b087a5266a103c07488b10bbe1bca09dc095114e12641b2812d0ea61c5c4188095114e12643d588c3116203a409d483191e24cd444988b08e530254453849906ca0d8c394482f914e12dc417883f0d3203ac2178769117e18f441888f0907f03ac4178699114e20ec42e93b7112a2124422482f905e02522bac2d10c7248a41a489230b4a168441f8575005120fe2b486948aeb253469b939885cb18e44e2847d04b248ac91485a50b4203bc9bd802884b309249b140eb914e1b5c04a830d0dba12640968365108615d445e883f112623243c8933501d6132c22f87170e36247c3a987410f1e15b417281dd10ce177c47287e305660962449d2dd16f6180416b80ef0c761a4241fc843117a229c36e86d70aea20c631b8095114e126444a88310f224cd422f871b107e1e3c2b693af03b9210e45386dd10ba210c45386d711260f8a422c8450f2220c2449c8931062225634f8a8316f60ca4300847508e616342c4892103360bd42ee86c30b4a03ba449c8a7109221143c8c8a7012a4cd4075871b0f1e1e421f1c8a712762524229889307c6223a449c09506ca1f8c6a285df093a23221f1c095114e12641b080a7179a1c7438d877f0f1e0f8c3c8858101d62dec4644843914e1b5c36e809509320d84421896b09564dbc39d8581109f223c3c9c0a70f262f32421c63d1179200e16b88f88f27210c38e45758aea0864175885d268a21122bac93b12d64dbc009858d0b1213fe31d86310051128e04a812d06ca128a20ac1dd0f261c8499a43778aee465212ec23f056e0972110c5a1166d077604a836106ca03ac20a409583ba025442741d3836a06cc9594095812a200a07bc37700490256110809503a603dc36b889281ef088404a81d301ee051c36b88f108be23aa07bc221012a074c27f81470dae03da27fc89510ba13fc04a889510ba15b419086b9278513fe1c5815283a7218c1108895012a217427f8849065e12bc09784c525d2074c1c5858901de2f5401a83fb23e6112c473889c83a74ba426285890b1a2f54280893f0aa6140c8df85d503a513fe42484ff0d7207741b0836307de440227fc4c50d72118c9d98bd525d220942fe85750b5e13fa44ec119038d225e292861488c7225c42240f7920211844784095912a025498f885c812b088444a809501ee088444a86d3012903de0a386d71201025604a8855028e116c466409588c630041bb814701ee04440878025012a258c36f890c812b0fd407e8147095a04bc35084c5091e02540e3895d0dbe241a231cc011a3214ac07e88af08c622744ae48af9802346429580fd123222760ef81c681ef218c6008d190a5604bc35084c5082e490c3a786410a020e341ea80f711a2184244bc46110a9224e0a3861e90ff21fc4a08461124d21fe22d84531261212642484531089187e47b845311e1088611088a70d9e187a410c4ad22c51e461b083650926104230fc221114e12e440188930c3e1b4c0a388f7120e240419081251041187e45386d704410c860a9863b19c90886401889303ba22bc459879112a624f44ab81dd129e0774257861f11fa13141b0836519fa2344989889710fe2f5463b892b113a0c2c2ef88d70442103c15d87930df20c823c8c8af10aa232c40188af11661e4443188d110b91e4640188af11660d841b288d312d624ec9748bd5092616042ef879091a71b7c4658803115e22cc26288d3126e241c24988d5a3ca165c40a48d391961b7c40184af0c3e20ea468d2e917aa162405886478b4a191a466c6df11ed232e4498848916722cc36e86d9028e2402459c1dd129e051c36d88fc915f200c44988af116622f44248769107522fe4a28769120d22f645e885c902b12dc40a48bd8dba229a45ac4b707cd22ce4498803115e25ac0ee8957028e1b7448648af86c20d94974931f17aa054c2c088970bbe22bc3c8c40f0f221dfc1ed48af924e24ec455c5a51049224e44988028e531ca49f34893914e12d44498495104203f435c836106ca133c6848d0524d5208624a83611042071a453c1dd109d229630d889b85b23072449c85d028e0774449884e912f077424a849b125522560a388938dba) (ReplayFast.packedGroup 6 0x28542308a1a911b33f44f84885857a0a1a43fc9850da6260243dca1f10f31b3c50e48718bd2178c4fe4845821e009241cc839148a1b6452348398d9e1b4c52148278db233f450e401f8b26025419185910fc61d5c00f8933237a485412847578472128e1a093d0803f128c41c8593012a1f042558753092a209c00f8a2b0ead007e2c984a30ea620e451d8653012a1f8c11c859106460b4c130835f05ee07ac057941902f6007c08b88710da62112438c4ef1411128e2c984a301291d5e3ab84cf09722d545a08af904ba2b7a41cc5930fc6025411c8591064635149cd82f724bd209e4de86d3137d1d5e3d88701085a20e456f4753828e0252263c8e7098d1bd611289228d9316bc78246358336169445144039d7e42fc0678f2c812b164c31a92db012a285c11789d6812b1b242c9863525b6209c0598a17012a28ec34d92db13ae25f45e588710d3a1c743bf86ff05621c5c96d88150dea100c2b6875526ea1a542fe86f3070632f4044855707a1100e25384d509661284096885f2706160435885fd06f600ec06e8ead075a1d4c2018b268deb4b9434e871d0efe1bfc25092db102a129c1f6805f0eae037405c850f16661ac48ca936f0bfa0bac177837b0436085c3f585bf06d60afc56a46c98b2618d496d8827102a02cc5b486f50a1e031c720854325b6129c02f85bd0d924652438c6d5146d209e0a486348def0cb49a242c185822ee231ac635146918e61968591104e1f8a31ac6f7029918be2d48b37262611cc49186350c5e18e4077937a90c7231c10a485da7b2066a42ac717109f1e0c9d446f78b264ba42c68589142e1b7c36b86f71476248c0cd8a368def4ba42c084af0e761bd44eb89eb014a1e4437b8ff287bf125422f8371099e20641ef483f88c229ba41cc6d315b918e60cd9470849f1ccc1848337035e093c9d5460981560092005c0df021248bc0054593907e18242c9822d14f9164e31c814b0c1218e441f8839063e164c5a74839844e2ad2418c5590cb11bd637a885c8c1318240a58639907e08c450b4609907e182431c822d14f118e641f86090c721b641168a7a8c7320fc31c86090af608743678831045a29fa418c83705de0b642d4892310721eb2304c639107e0c7c304822710622ac2304c639063e182436786d90c720c7c41f821d108a0b644d98227156d21161138ab28c73053441f8639108a08bc36e8a78908b08b452f4639909e04bc0d8832b0c7221543688b510d420d2c42248558dba18e631c884f907e2154427883e90bb29341148a5e90ab08a436e8ab0909f089c54b4593906e0f9c2c98b5690930c4c09e4845852a0c1a41fca390c3f187c0a5883e908702bc902483f8c3e20fc5b48a170da228ea41fc83f0a1e1e3a41fc61f029225f241dc37107b920be37f93168c3f28d436e861f142e20bc51a4831906e2d341f38830905f20bc3678463147520e69148b990c6a322a304c83707ce1822377c23305a62f7a273c6ef09cd18e631c8b1490631b345a8461f942e187c51a882f8db228da30fc2d9028e20bc30f8ab113764cfc53c482f863e08e44d98a350d9e28ea40ac0a50146262a3ddc0bd04521e3e051878e8f4b039c0124095867228ea005c0950015139e04a84e68f47025494446ef812a1bba374c0950dd1189604a86248f2f1a7438e86ff0146299a3c9c3ed23210d8e18f83628f234c5c4f54319844606bc18c478fa2ba2dba379c3cb0aae31b231cc6390de51ca611f82868c131b3c30441f781ba07dc06b47218472092a31cc34b0b5208d48be81b10db2248c58b85590c7232d237ac22f27fd1bce36786dd1631187e4be89eb07f2275a304c6d916a9164e36986cf16a515ee4eb822313d5132e25787c089470d143e082390fc611cc00e86c723661544166923088e308e49cd4463868a16a411b892324524e6c31a841585de32d214ac1b1069616a411a892322fa0a542ec855902b224ca1f3c5a926a60d2c11a917d18fe248c350831f1e7631121b2c167256a25821b1c239271d0d8616c89b283bb0fec014413b898a0bac17891b3266e17c2075c4c507ea12ac34f86b1232a182417582f10be215ec8d94095812a229c24c80eb02760d8430f89628277229c369813b0b2e10540ee809509320d84251930109561bd440a436183ba0d14453813b0b2e10541b180eb012a12642d285a108c617c443f8814827710540ee80eb114e02541b091e508e61f0498085810276303c442413b83ba0d84451813b082a479423993010b021f0430d84b306c60d142f88365114e0254607887a86cb1bcc4534361914e0d84369886286c303ac04a88a7093204b41b289630d3612e423887530e421e2c0ee841501d604ec04a88a709320d841b28bcd110a1f043f192c90956177c49883e7081e117c2b2891689470254453849906c216042c8884e827713cc27d841503ba229c0778b3728f64c042ef8477095615fc0da813b094612e42c9413b81d60254453849909961bd409d89628deb229c36984611275164e0758095114e1264096836106ca128c34d86d30ea620e449844a3812a229c24c836106ca24ec447840f259e2f3220ac85d114e03ac36c885486c7077445384e909d60d8c36c841510ba118e1918326882b229c39480eb08c50d8e45384eb09d20774075809509320d841b18323064e24c41f3947b0b02)) (q (ReplayFast.packedGroup 6 0x38e5f1914a81af1db45e281e680f7038c03d823301ae47ec1aa886311760d0c11981b1063e479c1b685a71ffe128c3f0844d012249b47524355828e45b442186ef0bc10c1e4cc86d3132d075e2d08028832305f496b854f0b8501ee48f80e300f64bdc06b831f0946075c41c87c10b221f8c964847508e6171c2b283bd0321075e26483ef0b8e164441c4191a70a111a0b2c7fd0899039e05e89ee80f7031c06b80e3063e247c251807b0a9216b4073893b274e16ac2d984eb036a07ac0f3804711fe051c404820f25164b52073c07b01c60c7c48f834506be04a4169864b0b662c249ab889880f7038c18f891f0946035c03d812906be04741a2893b127a113203dc0e3063e247c25192d720b2038c48f831f0946035c8fd807b12760d549d382d3063e128c0a3811f089a154c2d58159036a1dec9ca81ea80f7038c16984c9123e0c7c25192d723f613141a286c70b4a1684092811f0c8214040ac85cb07de039c224807b079e0ff42ed837910ad039e26480e3063e247c25184c5068a1b1c32085a502b2172c1f785a10a02051c35092d723f610f41c680e727264f3c18381d70e4a218444380d11b7e06446e640e791f207a40b280e69013155440488e52359250626b831f04be0d7a49ec89f0aa6242a49dd1790aa2494a422cde9019a3a32028c119023a01444224939a32a1acc2559328926f179c518464b997245c4089864a881b1a8420649318a3a4d42497c38b0a961132073c2fd01ce215a490c0d11e612436276917a91ff0b4c9ab48fb9e2642540688dfc9057193415547fd87f6194237dc5572709026e0d9809a8a670bf40da82a90c8a00a2199c3fb066512c692292b70555091e23a8473117e4adc2244115822a091a199c6451055035e071831f278a038c18f891f01ae24841af82f71a8a4e3217cc5332002415c0c590c281af132406b82f90ada0fba17cc0e3123e0c7c490938f01ae45c41af82f705ea0be41218685258207ac9ab82710246083a17cc0d70ada2434071891f063e24849c79171041d035e071831f123e24841af833305f60be417b82f511f61da434a82430c764b042e181eb013a076449780d710d623fa06bc6950486170c2cb861b099212c41478443079e01f406b84b90d7e1ff437f80dd044e241206bc92d01ae1bec37e87010efa26145b780b7169524be264891f12421a5412183ef0b9524b605e89f291ff23fc2e181eb03ce16ac02384eb02d924ae9ac81ea91ff162c121826f0d19083e107942f034a23fa494c9190d2d249e70f8ebf01a642fa490c2d901c5247e11c80e292330f2c48c83d09237002448d8dfd0312419248dc19f292d23f647e84070812048c7c248fda222048c2058f708dcb1b9448d88fd123e061c6d184091bad247e6e284091b41246e0cf81931fde3d147f446e59236247c37281891bf210246d3491fa0ce247c7aa491b92363d2248fc40920c1246e809840920192466021945c922f002448b81a1030e41fa48bd0eb03164192487d139088d178611981b1063e4b342f0490d823a4a34226412187161a5409083ce921717244a885aa920f1a242e5490593e61b3c4f8490194521b3c51341838306360a47fc18d1bb523f63728ddc91f7051c07148f983d614a40f245db890e176c183488d804a02a404d487994361b6450e48278442140401485a5127d038e071859125d2474a071c4c9029a038c1b4882714350da636f86dd1485038e264888d01c5056e24c845f06d1038e0ad887901c6056c50f48f790ce15b430440e382b613240a688ab104a23dc2d08637098a00a41fd80e311ad23de10c84c52626031c47886370ad2038c5b583ef0d1a1a547968f2f0a5604a447ac3b1075638120adc4c902b6223667e814c82b7056c32fc6dd0dae291a0adc6dd02b50dde137837682b720942d0859704320ccc31b88ab18ee1314989815b25ba00a42b486050d19056e4ff89f102b60c2425b80bd0cbe260a0adc9ff141e223418482b3096e02f4114815b06a51836255860c91e72bbc1b88aec91e302f44f248ef8796010c1e84863898a4c4a0b0c23503620c9413381e71aba170c057816110c523ae2e485c70ac60562474c5570a960f4243ec37b0a5621f2472c0af03d5238e280893e91ab0fd4223807724850dde31b868d0ada2352106c339066a284205bc499025a12dc49280a3241a0b7c10680b683db0ddc0f648df898a271246eca1513ea4cd44bb48d587ea131431b8b7d11aa24fa46bc44b11ab111c08887e885130a240f448d3a37e233e9f2812a919b2c0c4d293351591185e30b868c9197028c4d548c98086457a463c5d5088d22e61598b9e90370f441e6852107051f760da81ea8d971a840d8881a81f30cac01280a901f20512071c63701e615b4071811f0d29083e6fe9065031e425207dc76d0a423bea071c637098a1a84195812f117e112c0e880fb07f60ff4054814501f2009442b809b1172031c3658307041e1f74071487190e228ba460c8c1159e2c842f48b0e9183489456885e315951f362d0857e8c1318b492287dc81f70cac07d87cd0c1122fe23a8fe0917b15fc0144821a666487441048b797ce49e41e748b58d762382459c3fb089522c693c9045084517761fd85dc908b04444224609828a02a60548608915f164449948a787ae13ec2798650913b06c411a81e4911f) (ReplayFast.packedGroup 6 0x2a5a559c31d152f0b4c8de4a7b94f628ee229845b14e525164a28a3294131f84942854f07a111463f08451250927ce2a6856e934b50b42b748798746103a422c08902551cae3f0872a88a3156422643b795661ff21b5d449134a0dac1db8450902b2e5434881a3229a44b421b8fd48d2338c46dd84371c2919667e884372245169642280cf01a235f20b2c165089115ee27684e90cb10b5650886cf141d092e1a2824b19a20b5445185a10b4a16d466480288a1f007c4f08879014e164c0a380b3102a143c4eb897d0af628ec34886d30b022dec51b450f868a1814063850f239638fc0b98a0893c321e4053807b159e27840a389f30d9e23e24f9c985148e277c1118a9693c301ec0a3889313e61b4c4f049f3828e2b3c03d89f2959f01ec3b48647028e23e436c8cc513b527ce4ef83f9130927864ed83f9130121e604a8879156e224c43d487990f21b7c36b83690c8e291243cca1b06d21b4c3238a1e86d30da443c461f8ad21a32306c4970932260a25cc497092628c2053c0a713c10b7e116943e814f0b7c306861f014e351448240a78972029a49dc45f099d12e63538904814f27c44e589f321fe2dec30093b7097225c42c089e9014e0f7ca3b89e68c3f183416f83450e42183416f8345049608740a38769159e187c25a89cb12e2200c61b893b13d12b3e16f889513e118363068acb8dba279255bc2d711562d9c41285a106f1183630682de956b18dc60e460d93ca27c436b889513e50b7e4f786d90c1a0b7a3a8c6d3155d183616989ef13e218340a38971156a27ac25a87fd0f621c0499289cb10221d4255ac9ef0c8e1d4636989f28c1b27bc4f8845b08c227ac30689e885bf279436f89ee827b1c041ec813d05be1d42543c2c902261934155855b0899182e543860a95671e1c9924ab189ea4c82427c84f0f5d2a763fd929520b124ee229893a8f531ea42c349b1817a26c42c34a978b0a1a42543c6d70dba2b0a435c7a9099d202622985868d2306bc404460785ae181c43594750d221a5c12285630cb106a62d48b988307060c0c781a91d052a0e454921f0a4a170a53fd2f323e2170a53ec1971dc126d64da8dd12092065c7fa4a7991ea387a08bc2ed23d90046008800d022d26d64da818b0346378a4dad08b031238da47ac8f5136929be7109413074a384a532c04d06fd262e0ae89d8910b32f4a2e481793b205744fd46c5a3661b1423e84730d0e109a3c2c125273a205a3a3c525263a16523a2c55100511cc64c591be8ddf0bb45a441cf862e073a375c6eb0e8a2212359cefd0bad11be2c4858d01de13fc4ae42258442190c112424f8cce402a09bc70128ce04dc237824e8c930d3c78b82c515c105be19784af25da05ba2f8c22112464c4c239803485d31e0439841fd847e1a6c0fe82e90d7a1d1c14343eb8d36128409683f30ea21e141f540eb844203ac41385f10a0217e4a0b422584420f8c058858d044a03ba323c6470d65181611086ef2456192430240f5889a22fc2819194804b03d407f802481d70fd40754225844a498a425c3f308ae212a528c4bb262920ee24d883a891712ec2454a4d8462347a524c4a5084d28e62b4858f0b9528d62f4849c8bf717ec07747c7839a0afc39987c6936726cc1c949bf81de46524a0c1b1068608e418f87c10b221f8c23d894124bd26f60538d33179926ee250943c84c3098492f49b5a21a44f41d68e20936724444c549ab81922a3c2048faf086a42ba4d2d44906d62bca4c5c55310bb491410a47ad8c6e049a377c2210dde190e27487ac8c0b190c11280ef0c091eb62d285d68d1f08dc2d487ac8aab3514347451784421cec3f193d910ba11cc4c5423da452145c2aa823c90230c7c90042dd843e0b723dfc323262611cc37a47ad8f5a1efc408468f865218045bd82cb04821a3a4cbc9f512ee20d450a46f584421bd42c69194931717cc36185a500511b2e2d4922918890a5614a86ca930f4ba4257937d0a4a18d40a940c58fc61f0411080c508e616948f2496d85fa0bbc138496b97ce07a24b4d36f002616342c48154854f1a5415482a70ac634da4b2c5f30d1903ae255933b01d5258e255937f181d1afe2cb85a30d7d258667a8b5e8d7f1afc13793b492bb0fec9b14957845a07324a9c9db0da6277a4a7d1b90d9e1b4c543494b868e47f2457c5a7115d252619c8a4490f7197c43d4947948a1b7c50f49458da628ba49ec15d13b524ee3c387fc923f27c436c89ee8d8f12dc36341cf979a029c0e7490993ba1b644ed48ff941a1b6450748f993060fe44ee48e5814a507a2aac5551a6d22ee191860116f6351412582d505ea1a3a457c5650b91223605180a5130d215e42b888c8e0b00e48dd44d7896a135a1b3c48506cd008601087048c6b13cc31a4639865a22ba319cd450c71007e03d801e84b318cc12c48998d0a26d2443c52b1211135e249894686cf11dc1b3425f89ae097a404c31712951ff624c84ce85470cbc15146b384420ca437780c508ea1acc2c680ef0a0233721bbc37710491bbe19480c50d690dde45585a106ed1b1e26787030c81182e3058a9c8c83029411193168c171b3c54f46058652182c35945e1892a2d922edca65153d0f5611d8b0886f34b74302802883770f540dd416f82de012c02381c686db00bc8ec946a86ab0ad46914233863e08e49cd82f72719))) (q (q (ReplayFast.packedGroup 6 0x8941728323059a051c2518811092a0874515831713de27ac4b8884b13d10c5e472915b10921b1c4b742a3835e057418b41cb863e11c20d4c1430546072c0d483150c1a1a3c05c848b05be2422306c1430546072c0d4831506ab122c48f83f912110c5618f87568353072c0a182a309160d1418a881112120fe448f89230b5208dc8de81a905de340218ac1cb028612dc151848b049a0c54491931310c6311423e847312120edc3c28a2a862b23fc1a280c72396247c1fc8d65047224220e5c5750395096e4b786b313a9072e0a18635068a072c2d48237082a0d820e5c14305b2050c3b482a30c1a050c40880c7068a472c0e589711396278c4f8932301421c7438d87350e82096c35489568397183425b824d11f20c5405e835506b60fe4579897507d20d940b98c6303950d6e0d780bd0b0e1ebc39c83b703f625d21aac355139d0a8e0a38143854631dc38586c5028608949f580950c860d6c2f8832f0e7d0d6e1518c770e161b140a1822527d602541ad873f849a286c4cb85e714290d6e1518c770e161b140a1809519fa0d6c4f242a385461b1439f809510c6279239fc4b70286093438586c50546279449d80239436274422d8495076e029426789770f62008c974435b896a07c450d93fb13a2116c24a8311035e02941db84cf12ee1ec46b492e885471cfc00f809503e21b1447880c70e16050c075824d06b64fec151473f8d8a1c2c39f8a1b13a2116c24a86c68e7f1c2c36281430442093467e832d0b2224e41f1835a8e171b140a1846f0c5e145c31e89e5012a1b2624a8a150e522742151c4c504422f54974932905461b2449f46c58dbe1b140a184c90e7e190c38589ef083617c2385c1430e7e13240f88229017a031c0a68643044212bc19792e9006a1c2c364c5b10d911cfe36286df0e7e283415983350d8a1b7c0a1824d0e92276c24a822f014a2f2c9af89810eb64ba43be8b328e9324ec4f7473f8dbe1b1450682290d8a1b7c0a182b30e961d6c3ae87010dfe1a74320898119fa276a362c14308de0254172863d0a2e18bc362849513c60acc9fa89e90e96114c3d4875e8d8b050c31780c708de0254172863d0a2e1b1424a8a07139e1ca622986c68d8b02f411482b30e961d7437f8a6701b60274472807d15ba4ba48db85bd1dfd1b0e05e88148287050c1b445a1846a45f20a1c14300f64c6431b864b03ba4fec11d824d0999077641285a1115613142b6856903ba159a266c68d256a21820a1c5750286474a143c2b50e510a1618482bf0fb5050e2c986c308a6050c365834b0b524c4c23e847310b24fcc15a8285143a28544e880fd160e16140ae86c51ff2405c2de8008850b093436e89dd15a228c439f85df2459050e42c8287047620ec9fd823b018e205414282b502e6413c776812902864a4c6e9428786560a1611f84cd08a6116425a93f7102a0ad40b9833b10d623c45098a150ada03f42568145013a21cc3a48287086a0a12435c6dd0e9628c4513875d01fa12b405e856d198221ca361c5930d861b2c42c82b527e612d424a84cf0f621ee439986f90e96287458089d08e970c2461e46c38b261b0c40a885902e60ad43a590670c3633940be46c38b261b0c40a885902e60ac43a5861b27ee415c08f87e10191216650186dd141d1d2e25a8729092a21ac3a546c38b261b0c40acacb13e11b0e42c824d023e049409486c302fa1f8486693070ac62052361c0c706560ac425a824d099224f41f785b70b7e50240ed9279028a0f3c2398491095a0e1436184cf0c361ebc3a1879508720fcc3948a06927b41f47968e1f03f2065c8a085b52279216611d93fb0992216409490bf1bda0fbc2b68197218521669fd9057107705f49a08190906b420483883af1bb9209e50886d314191b664ef86cf13b90d6e5018977142a097450d422b84560d6c0ae82e1062d11be455821905ea0bac4ae846f27ae209a10fc453076d006e23e801a8397087c0ae81af0d320cec11f82b503961aa497c46b388a620d22ebc2ed28c9166e50086d313f9166649e86d302ba277a273c9ff0db227f2245c9810db2260a21dc1af062d10464c286cf1305103e50086cf13fd0fa60ae896e87b72c4450d43b387e628d205fc349044246cc35985d708e61634358405593e228c442c8a2707e60dc441d848b070e10ec21c83db081e10441d9803307d216642cd80df00aa14442e780bf09cd267e4cf8990962b1b545214619868a0c8c3e085910fc611cc49c861896231b4c50f493b865a164446bc9390be1159e31b88d7104904862b381208927124c49d49bd868e4c3a130c2fd04c10c5e18b89bc8bb751142ed41ed88fe07b24a1c4a512852c1ea0a836493c310bc4f0464389e6190a4aec63112b918d62748634951b029c546450f849a143a410c4ad10412c0e196938c83db11dc0f6453385ee14ca580c15d04012be6838819522252bce4be845312f52bb6161815d045a2f3a56fcb0f06e22c1a308c5250c21285e25a8a16824318ec0904add824a071a12dc31102ba096a56ac7e125a12b4e07e88c295a305744ff425b856a096a567c2eb270d267e0ae899e8fb30afc3ec40e5820a04c40724a7b9fa64514219912a80471df401142dd82ba0b7245dc8530afd18065bd86010d2e16ec45d4a5f936e051c5884a3b94ba114c52f483f947620fc53d4a978652) (ReplayFast.packedGroup 6 0x1ee1a2801f00f61da40e58593028609941258803014e031c11e9307039225bc4ea847108a602f40b98ef6839326dc00f80a707f20d6a0a1c07b068a072c00f89cd003e01ec23180d9814e0fe44b9407b80f60b4c559881106a901ee00f84e680eb0c5418b401f80f601d400f8143039218cc06c821f09964ba42c08bd50bbe4c7c35c815314ba088c112809d02b503660a1801f00ea01ec0e4821f0c664ba42c08bd50be6177c98f86b902a612bc097869f099212dc052825b0dae28cc11283df286e0364514425b828601d403d81c9043e007c126863325d22f542f985df263e1ae40a9816f095e04bc34f84c9142a0894a1b80d907de51ba06cc12101b108960e38add01d20c84188421f80f6474a0e4c07b050d056e24a932f1032161a06cc3ff098d01ee00f80751282051c0598323049a4ef441b823700f6050c4a9407b814a20a203ac1c90d1e007c11b834300f609340a3883705b2036417682ef02b6164c9b68075239245b4082806f043e226c2b6863b250a2a7210fd16d244209340b38143096e26dc208821f0e021ec441989d50926274a10fc1430c6a1b3c30c40759766469c03a88ce82b71a3c00f8237028e036403d824d0166056ca3b85df256a2394414825a82b7051c06c807b028610440ad8225043e28820adc4b508b2056c1db89d480f707240a3807a844b29ac536407b8286197c03d81c901b3007c18f8143106e20e203dc14310f601ec0a18411003e164c05984c90d1e036436782dd07de08944ee42dd868620dc176936d05de0b6411b889b126a18c431d8157196908960508237108d03660a189df264a1c743bf8cf5148d01ee0a1807b0822007c11b80b3092a0c4c36789250d1e20dc17782d9049a03642b6893522d2055c2e192bf22da4f74472882913b9036638087b10c1a289a03dc143231a125400f814300f612d406c845913be20dc17782d9046e4c9438e877f044a15b449a916902ae4afc05c82de844b33d459d40d9876e133c2f78a8a80f7050c4a793250e3a1dfc25a83b708b6258200fc14300f6036400f8225060e182c67e86f70fc6177c16e86d7155e1acc4cc42dd93261acc54a422581b2007c25a8143085a1b5c11482dd0b221cec9748491095608941f489b8844b08a4112442d81b2007c25a807b02860b743f185910e76177c97484910956117c2168453109e133a216c9a710aa10b222fc9ad0d662c4a16ec07b0393050c43d40d980f6050c0e487b50c16117c36b944505ba26649748581014a178449680d885bb072422f86d70286511403d87b509324c8c380875b09ae2a4c30582dd12d21c5455784e5843e025226bc2b30e95087e25a821e88bf01ec4f281c98286072422f84cb8dae277a22fc07b03922742111ca5d1476117c0908a5a8393072411186410dfe1d7414241c98392050c0ff813523190c4626b80948393072436b807b099626249fd8310899707fc0e4c14300f6176c0e4899106231264112c0a3017a08920e4c14300f6176c1268311099602940d786410dfa1ccc4cf81c8899706bc188814300f6176c24c9323014213921f4c453099e1ee437c8284860f0c1c36986d715350c1e54f86df15810b7603d8287850e1b4c36b8a1a850f050c4a3407b849a1b1403d82870f86132c3f1801f0bbe08cc0a183070d661d445564287828e1b1403d80b3064609349de888d12e2272c414842d0e3a1bfc10e80dd02ba0d740048e690b7e06ac739407b8d8a0c8c126828704721f0c3e084cb1606124417b835f003e12d403d814305b20a8c216887e85471c043d88a2b099d0a1e0a380b30b3212543628323049a4ef416c82dd11ca0a1c1f48975056a39a2143c22710921c5c38e86ff0e86037415189cf010a0a1c45289d285bb166436280b3092a4edc191824d277a050c1a7871528be239416e918d07d225f4579897b0d362ea41f9926485bb0c4c424871d0e021cd43d884cf0d8e114c16e89d68d8f0b744ea4599828e02cc3628323049a4ef40a186c711ca16641138e668d8f1b14191824d277a08741ae80b3028623942cc8e690586260421d89da8d8b050c48281430d1e1b1411c836305b2051c16a822702e60ad4827817b25fa31a4057917e8d8b051c36382230d891b1e0a186d88d8b12540a18311035e104447284e526451a3e0a188388c874c5c38185868c6b4c8c99a8a748c334c8c99a8a768c1b11642c3448b85a211860aa869486c312b44cd42f9817a27a2112d15d109106a67998f2d08623c9a0a1c14303520c8c11282f90ed24edc3178517130e12541b0821d11ca0d6c424871d08c21bfc3c8435b896e25bc579835b12e1118624a871d0e021bfc3d88461101227a2230c8e5262d0be60a18147028606a417c824d044a0c5c24a846112fa25bc43180eb12e22a8c3634461849a050c0d48225062e239424a82f91092122c38e871b0e021cd43a087b10b0e11844f78863146d118633984610c1a218c07589e88c1b2bb44eb448b8286089412681a9062e239424a88490e3a1bfc113931685f309340a181a9044a0c5c0a38323049a122c306898112e2116c17c460d91ca125442487010f6210bc2c3845b1456258c4ed448b91ca1254245898112de116c363448b90921e1c1fc93ed0b0d11c61fc89ce85f3248c2f882370a9615649de82f8862f01ec30c8810844b050c0d487bf18ee)) (q (ReplayFast.packedGroup 6 0x1540b7807b0ea6024c11986ec84974ba42c48bd50a4a0cbc257807b0ea604bc09580fd0ec24ca430a803507f6074420683ef0ade043e125810e84b74ba412d88070b720154100909484b74ba42c4832f00f61d4c12d85bd19320f4c19386b884b701540b7825b040308c410040a7898a234405342a3a65218542e982a2858315941e083c7089a30049c286450c290a8e81e844c852b00743714265a12e426484883ab04c90a1e00e881684cb007484b909921223d7c3b184092335096e7fc8de503464262125ca7911ea43bc1d790d2847b09dc42e4233822246fa117c01d14ad080600e8c72821f00740878b0483f74e2c63b833e82b702a40554141982a4d9a087c01d16621b5459a40aba7f608ec84e40a9803a192458d82c31599024e00e8b0514d21f6456b40759d5a3afc1d58ec080ab051c02a406f803a088c582405580f61d4c049832b029201d40fd81b100aa090c11a893303ce02ac0a0920500e6019c03788b7015101560fd8075046a01ec3a9810f065645b48e4920502b601520fdc0c700e9043e0888073089902a61f7890680eb33f410081fb00f61d4c049832b098a18dc11780750232043c054814508ea111c45591be845f007403d8753012618dc26286a103f633f40a4812f022211340e888bf00da0774346888707de08965118223810a29e210fc11f183907ee67e81fb0403052405b81ff803a4e5c52041fb80f61d4c04984c50c6e03cc03a811f156901d622581d1117e0ff403a41f7988200a2049c149012507264388a42827304e484c867b218504e633c8677212d024e67e80b7003a31c451f407b803a01ec0a4809281f304e407c407b829201ea09ec671229901ee06c8147027a01ec00e89d927e6262c67a8c29040101ee00e80b7027a1b440e4807b0d9629020e4c01d016e31c409e41af97d6328c3f9415ba596227209ec13d0287007451f413d803a050c0ad813d0c6601ea0a1c13d17aa4ba40a985fd0b12158c245413d827a007405b86d51479029e257812f17aa4ba499488e7014d04f600e81431482007409e8a3f003a056e05b8ca713b208bc97480a50b021f1a09ec01d027a28fa0a1c01d00f60cac0d8814316ba2f542c8881282870cac03d812f052904f619784af0dea01ee0a4807a82731b4436d8ae881f32bac36a8ae681d30074628407b80f6031406cc01d13f5031600e8092814f47cc077407b82920074062807b014e27b411480d901fa1b4452080e913b206bc24f8585014a489c18c85df0e6e0ba421440e9803a17b450582b304520cac1b0809d0e9620bc3ae40d9814e01ec062801d13da00743688a41145a08a406c801d09ae15d450540d9803a1b4452083f30d321d6437c87390f06036450584bb017a2e4c17381fa81b348a44e2859709661fba062c149003a01ec63880a6816f007450c40a782920074053807b157633849748cfd0b02293c052822f0f8d029e0a4801d147e01ec00e833719fa276497480a50b023fcc39b87330f021d6c1608a3d263e28b424d83e080f7051c00e8149143101d607c800f10ad015619580a922e5008e05e8970803f02f44f8401d8046015400f87ab003a01d436b86df148a28cc6a290ff1126277c272898480eb00740118055003e1eac1ed8a151a8a43fc44989d109ca25da00fc023003a007c50086d713e90156011801d10f5008e00f80230dbe015403a931310c618bc23989fd0e760ca43d589db232a28ac052858102b501d6011801f0dbe0154053822900ea225432387ab0a1e125451584b5099e0a8c3d8869d0e66260467e92e913b616041858c2c80eb008c00f86df00aa00744fe85170c7a11bc4e689f9092a1ca404a405580461b7400e801f13fe0da44018ab70972515402a92e70d9621644ee83350b0e1ee437c903080ab008c36e801f13fe00741b48ab71006515425c8095096a133c3d987790f621e343be87af0f2a1e0c053822905ae031c3618055136215b479a81ab1e29008e00e801f13ea01d444a86470652025450b807b124616a41a585f10ab21684011407b803e029c00e89f500ea191c04a87ab112a125450b888f099e0a8c3d787b100f633f4364407b8efa007400f89f50f56285405b897680eb00741b480750d96274450e8585014a218c04a801f13ea056c401945280eb007400f89f50a1e0da44018a1508a612d450e8497099e200c50a86990f5e031c4788bf714a1007603a807b05a6180403a807b0f56007c5598495028e143c25a80a713c20074515887f025a0edc3fe87b112a6028c2c882390e5e209c0c88945044e05cc1f9898d027a416a03dc07b00ea08cc00f89cd00f601d400f801d14020c8c41b81ff014d01ee00e801f0b3501d600e834f003e01d418e8ab30a1e278405382d31072181c52f807b0e420d8c11c82f505aa051c20880a3018a240444d856d28ee4c1c2fb87fb22ce089c0b985c303c639e2062c4b508b218343d787b10f661fe43ca87010f1a1bfc5b78139148e28c4074833d0c460fcc13881f70872177c43c407b803a051c36c801f00ea2acc053801d07f2104203ac01d003e103a00ec14700f6007c03a86470f56181444a80c505a62a5c24a801d014e087406c883f11ca190a06cc49525720d6a03ac07b003e03644e6851700e9036603d801f028618bc06c414380f60c8c00f897307f2303c053858111ad) (q (ReplayFast.packedGroup 6 0xba418980d8836706cc1ed81e7067e08cc112822f02e60cec11f8c8d20ae199c37541e78366079c1738173191a0f6c4928717257a03620d9c1b3044e079e1a181ff04ba2a320d9c2270449020e0a180c5037a01540d98083043a0f1c0d88b02836706cc169830d046506ce18483130495020e0a180c5037a0154041833d05a608cc34e871908cd020e0a181bd018a0154041823503ce06cc17441e7866e131c1a187010eb60a120d9c0a3124a1c7438086ff0eb6119c98b82008107050c06283e1037a01542c881b303d2020c93c81e721360f6484841e78b220cb40f581b503d249e431c82db27b21f8c9ed936b23c21a2c2f98b090b8600a41f78553079d06ce1f08591065a02bc14a825103ce05ec0d9937725a21f8c7378bf8852b0cb402393da810716440f48e8924f20b6c74593d90fc632dc34586871c9e3a4c74c80831d2106f62678265018a06f40a388e501660c8c9de882901b106f626780c50a2e1a7c191823706024ef49ef8357052a05ec0be8017003213d427981bc852b2394059821d050e39940b9833f08760a5228bc14700dd143e05e836889cf025403d814c8423038c10844e59472055c4754137825a0c24050813689bf08d48d5442b89da10aa161c2c306cd133e062806f02990576539815d15b513361f6856d07961a548b49462821f15b41f685530aa22464481407591ca043c03a44cb90ca1326456804d28f10fe67638eaf07423ada18ec5630ad203f218cc40907f1097612e831885ab0b4c1258337063a097416a44c78d3a0cfa25dc04324b912e680f837d008604aa25bc47f09a9062e0c58d9b1df20624775418b896e363c0c58d8c896f068c53e44b5896a41ec0c4902c896b068c0cb8fea8967009c4aa44af8012513c9df8dda893329bca0983b1074e449224bc4971b8e06ac81644978342067c70b44958e22439a249c43108663f7a238d06b03160762237c2eb18f511b61478275085b149c216446ba4fe01dc99343038592222a0e9c30303a511a62b384752321119e19a8a4c813f027c08c88c288cb129c3e744638092468a22fc45f292a37b222fc469075a0e9c850445ba762116c85983b12169116e1d383a92185110622088a7091d0a26a08828888b3096c0ae82c088a70cbc15a82c0860308dc1b441c981520722136c301000a09b2049c093029910e629085270b9510b602683828487090c45981588823091416b8ccc83df156c0f7440f8d060a4a206c93f07250fe61d58763230e0d8200ec01d0f4d0fa600e87c887c3007497843df803a2b621edc01d27950f1e00e9308876f007457e4293803a0a4a1b4c01d13d90d9e00e8b5886c700743704361803a11921adc01d08cd0d5600e846a869700742364343803a2a4219fc01d13450cf600e8ac4866f0074578432f803a2bea195c01d16510c8600e8a2c863b00745864319803a2aaa18bc01d16850c5600e8b44862300745974307803a288a174c01d12fd0b9e00e8a0a85bf007451e42dd803a2c7216ac01d16350b4e00e8acc8583007457042a3803a2b8a14ac01d14b1099600e89d884b70074540424b803a26a2119c01d133908be00e89c0844b00744ca4201803a2a620ffc01d157107ee00e8b5a839b007459a41c7803a2a920d7c1af038e07340c58fbd0866438a0eec1a1032a3fd20ecd08b2092061c87c41cda0c610cc7d141c7a1de062c83341afa0263e4c807406780ce32520adc6db0da227220a2c6130bb904be05784de8243055c4298216821f0df42be80431afd03f635186a5005103ce219809481c70bac93b40b782521a5a037c1490156015403d875300de3464569801d0bbe02dc53081af163902de1bb81fe80df007405b806f029201540718a61159a2c345828b1d0bd202942c28beb0fea2562071c01d00f61d4c055814900de02dc09783ef03fe1a84262863703ba159c346869508ea12140948887044902de03781490156015403d8753003a02dc5308acd161a2c742f481ae816f15b40ff86372632237c45580f3052a46b411d84cc80df007435c80b7029201ec3a980ab00aa2f5419092e908de1a2c0948add07de16040378223013a4f841188a690f8e2b5a05bc07b0ea602ac0908152815302a44fc85e313fd02a62f28936814f029c05440ab8292024a054c0e317c643e43379154814f177c3318be3229a19ec87d4093814e0cfc049807b0ea631dc16d40a7803a024c158805500f61d4c56e92e9013a160405380b7045e4f8411883530eb61ccc10086d515ca07345424093803a024c03d875303f6024c054833f003a015403d875310c603f468c87a7015502a6049833f003a015403d875310c602a468c87a702b503f626286a1025e184c25680fd07ea300420b852b02760d9a054c4c50d4204bc30984ad01fa0fd4600882106ea105c09d893f03b20512049c0a917aa4ba4292807b0ea6024c08e8123038e043c15187cb1801043e00e80930246071c04e92e90b02015403d8753014e043c10e80b7045e4f841a9875b0e66080436a816e84030074540895715c105be00e8a40821f01ec3a98bd525d21494049811d0246071c05382c1065e12bc08783bb078a113427c85c8821f015403d820104c9024e5ea92e90a4a01ec3a9825b049604640e387cb18024ca42b78bd500f61d4c97481c70f96300499480a70496024c2de810e8127) (ReplayFast.packedGroup 6 0x1352009c05100ba1a9c05e808325b6052409481250166004c217809f00ea043c0a9836b248a23940b4819b1d620eb46c1419b86320ec46bd41699b023b1c0cb8834821f1a9c05e808300ba4b6c0a4805105b24b940fe40f581de48fa009c6a7017a020c96d814900a20b6402e92e503fa1a9c05e8083094e014416c92db029202cc07a812502520174087885f0bfe4d149b7801308520bac17785bd258e457c22d800d22da2ecc9fd410f894e1a7c03a822306d613441c984f509e6043a07ac2f11742465203ac37b282206ca028c05d0d4e02f404192db25ca01d40a5814902d215a42b191f10166071c5c685b906f648fc0cd85f30d0a00a40dd88e501ea01440e841c78d4e02f4041814925b602cc0b485630ad2052c253807509aa11fc0cd80ef0b7617cc35a82eb05de32d49fd88e51d1d066e253923f232a17cc17788bc81eb01742b186a7017a020c1c9809525b616e42df80f5247e4fec3428e911d1a10c474c41698d4e02f404181490296017496d92e500ea4dd48b486970d2a17f4059837b0336071c08e81cd012a13fc2c481bb02d201420e6c42f106200440f341c78d4e02f404186950d2e17f40cd805d26ea07941bd84d102924b6c059916902964b9403a81f3012a4b1c41881cd025601f40e385bd1539071e353808325b6170c10e81c711ca037437e86ff0e021d7446e83f908aa281c26b89f8838f239497d81c6839b048c998836b039907ce02e86a7017a020c25392e500ea13fc31d8589232a0bbc2bf8485089240f4469419b8442066a0f3d31b1df5079635380bd01061a5c2fe92db25ca05a435380bd01061a5420291690a8620c448b41cd940a06bc15a82b91591017635380bd0106129c96d807507da15b43c984050b8216342c481cd26ea1a5c34a892900ba13320e6c14b080a02549728129023e0f4c97981cd070617fc4a141cd87a201fc65e8557281207346dc84351c4d07360e681e51f4e10d40d18ff683cb423421a8faa839b065c0e684350312412a0e6c1891f3906e66c484351ae9054e0a981b907620eb47ba41b99b5e0eac6d441539f0e36b41d78f72821f0e5400b801906b103d635380bd0106129c03a85b90ac616fc8ca82eb082902f605e85890b1a122c07a84a7017a16e42b180ef23ae096207ac0f5059e02f42c6858902aa4d3c9dd40f5829a155403740bd85a201d405e93d901ea1cec23b8c410052158c23040bd817a054c2fe810f0915054e03a810f03ca170205ec075017a11dc2bf81b925d2129c275810f016615540b488e505a2031c2878e431c7a068472640bda5d24c040a68075232a4c0408785c1017a4ba42aa83ed02a5071e4bc89bb1199054e27581bb02d20b4411d82ef05d60bb434a863f088a02540a9820725220a920a9c21b0f4202cc47281531cda3ae40d08e9c82a7054c2198e631cbe068472c41539d8e3a840d08e70821f03d405e92e900ea15a42df85630052043c11d814d10a6129c25b857e821f15a42b180f5005202f403a930128f608dc1ab82cf08ee1a1415382fd0afd03d62f9825908ea1ac205ed3bb099e01d42e185630ad2129c91f91950be61a2c34282ed05d60bbc01482a9054e085c0dd929080eb1a9c087808300ea16d49dd84ce80eb1a9c087808300ea16342c4848a80eb043c974807500aa053203ac1fb021e1a9c041896901ea4ba4168869710ce1a54963859705ca079c05e849900fa521c03a40bd839a0cac4bc8311038e12fc05e83ea81eb1a9c087808312d207ec07a82d1125103d608786a7010603d42fe82d10d2d03d62a986a7021e020c4b481fb02a6172c0f985f303ce00a40ff8695059e08ec196873b08f6080407a829105161dea100c88518d907fe31f88850de507ce0fd85cb0d4e043c04187e30d1a51ec0aa85a30475054e353810f01061624281815512c9043e0ff85b102a607ec20292db021e40e40f9822503ce031c0a48200844b12649728bd500d207f60fe897883e707fc0a981f30d5e02da0f9c153094e13e49e0410f83fe08940f985ff0be6043c077422583fe16340a981fb080a0f441e992350a0600342f991691286508a0ffd23f03ce2f640a981fb0b964b6c11d415383f6129c20292db0ada158c2d685b510be40e40a9923f17b2465434581e70d0a0bb41759011054e4b5c04a80c70402048c08e81fe840302cc58441ffa7f613bc4d58a0683fb27dc509822b13a507ee2d792e90d4e07ec0fe808283f716bc97481fb03fb4b6c472805e83f716dc2d792e9277605320f2c2d10eaa07920f3c5fd1105079691f83ee839705244bc40ad92f202b451387bb13cd02b64bc80ad16d2279a09bd2db149502b60568a1325ca27dc1148913140a0acc3a5875b0e024cd409b8a2125c2274a0d9c5fd247d06b61bf94af06f905ee19184a282e70b0c1514055828e01540b983e706d105ce02a831f0472128c0d982df106e0da202ac31f0472128c173831f0472128c0f383b7036607c40418055063603141ed822702e643340bd80af03ca06b417b81cb03f60b0422981fc82e705cc113831f0472128c0f381b3018a036416f82b505b2413a0f3c345063e08e425181f123960b9c0f880c70472359202ac0c500aa0ba20d9c16f03231b3404141458226191412492430289020e0a180c5037a164402a808304721f0c4a08b03032206b417b81cb0366))))) (q (q (q (ReplayFast.packedGroup 6 0x400c7fd852123be0d847c891ef20160d646e0900106ba094480182a71ff60da47fe854d001216cc93f85b92466401c8029009081a004c29e85730a221aa42e786bd12ce18921aec3691ffa0d5c1ac83691ffa0d847c8836b06ba47ba1b5c3591b8204947a383691ffa0d847c8900105761e64040889104f22b521b0c3591b8201641ac8dc106d6400c1b0836b20060d646e0900106e20d646e0836b20060ee402cc0591ff90dc614291391ff90dae1ac8dc12002157496881ab0f423fe480584dd07d23ff21b4c35900b237021acc009060a40041e483bf078a400c7fe8ffb02523fe42078f4706d2400418283c9200604a47fc8683078a3fec1df8ffd0a72103c7a3811b1f220aec031835886d34004219811b1f210c1680083051ffa09b4801825917a63fea182d03d0a9a156c8018fe5032a04a47fc4293a7a64004148829307820c147fe4293a0020a441498dc100b23ff41dc836186c23fea149d0010522400c335829320150d7638692d085274f4c800835d1f2210cc7fe900306d20eec7fd829302463d1a1b4d0011f2210cc7fe842f00fe4b421aec11d06ba3702182c43306090d8680082a706af0ef40044059a0020a14800835700b210cc7c8835d8f423f940c9811f1ff10d56028850a80b30d547fd805906ba0f0c004435da002400c9e9853905760d6692082a886af4004190900a8567101c5f9918705650d561c2807d06de0f341f6838500fa0dbc1e783550eca15b41c2807d06de0f3c80091f5206e402c2a583cd00b216cc2dc9007200a14fc2898573055210bc2198f910f423f940a8819310823fe42e6879c86ab0e1403e836f079e40045f9900906aa196c34283e920150d561c2807d06de0f3c8008bf32012147c1e680310b72401428982b508020c84805833f8ba6031430a43218cce0fa2182c11d1f210be60b485928473349c27a89a4846f1ab411b90e1086e43da11bc433092901a6182806884570fb42024191829608e40a3819111ca02cc11b80c70a1e38f428780c7016603148d2929506ba38fc6b981931c8506460a58239018a0a1a0b7cb5f0b0a2a220a9c6970d2a0cfc2e4414182de064416f40a5828228cc1aa8a1506422da417c80a5146208c43c7814912f505060528a3106aa1b4450a40a586aa28540098a2f058a0c8496d89d5094e08c4052897b02a608ac2c0919713f1029619092db13aa02941aa8a15002628bc16292e90b0205044f48b690daa28ca1aac14b06410d2e8938259221d0d269099190868b08d407184de8687162c245426f8b46169c0ab826f0c3d0cfe2e98744860b0c1429b9150867b028c4bb4131826604c4282433b808606b219bc0270ca90cd623a88bf256e142a196cf811e8610cc7bd432b9d6a3afc2198e60863f010c038837c862744a48888259228501c6252807086230c940f54309a806475416d43079d2239742198e8c80ef130403b874e860b10cc2188fe28603429c85a825921850bde852826d21410b961138a9485c3415c169d05304b24142167d0f521b6096487242c3873a1582160c39d06c10aee1ce8354856b0e741b942b3873a0d2a154c39d071102b61da80ac854f0eb405642a5875e02b214ac3ab0159021604280ac85231174056428b88aa02b2144c3a901590a161d380ac84db0e940564261874602b212ec3a1015909661cf80ac84a30ec405641cd8abe02b20e3c1cd038d092e11a84e483a70c140e9423f8afa0a22119d30d096508be176826083db12340f641c189560702112c2f304d9088e23280c4843f169c35f421981fa23820ffc0fd09e107f60fe86d50da22afa0fecac10db62b0a0fdd1af28da06ca0cdc52114c901de252888907ea51e42ab8425237e003496c4075815a117c808845a80df01d40fd821d00de086417b82eb26321eb455b87690c6e066c2d985af0d1a497c9fd407580de1eb4262807709aa16cc31b8695023e2adc1bb806f0c6e1a34262807709aa4c643d68913039e113403a87bd113e16dc29692d083f701bc3c9807780de1eb4262863708ea22fc2238077043e1fa2037c769029a2adc3b4806e83e7490c1fa890e83cf465436086b083cb02549808592839f18c445940c9819210cc2188fb4839b124c7ea8437229901a689d91331f9e113421a809500d2164a0e5cfb1019210d485e41c79f9a44b421a913680bb1a6424f805d16dd01e62ad8079101d04f684a813d1bf9071671d85c883870fd4313848e838317e462d41b384460f4c0564169870e02b209fc4e1027e39b40e18eba827f07040e2902e827b034c74f413787a212640564121929a048209ac36b015902f61b880ad817a02b2087c0a3270502f60a58306815b284c18381cb021e28140568a25027a02f43cb8168817b0c1c96d869d0e3a1bfc051813d017a04d45549445262d04d609a830709860d242a1805f2365043e18680ad144a0cd415d862b015a289415d813d060e1a7438086db0eb62a9c9af8136815b04fc0878307027a02b20cdc4c308d105a636d8aa682a72f2c17081ce827b04f409fc0bd145104f65b48306817b1b4405e8a26821f052418340bd80261b54512409f813e19cc32e813c813f027c8aa86672295027e332867d22a101d6009861680bb294438b405188ea475a00dc4c1027d004e35380bd0106129c02e80510026158c3449233247e1ad42dc80ef0036) (ReplayFast.packedGroup 6 0xde20c1c1810306034c11c837306ad08e615382511d61060e0c082fb0742060c06383710471060e3f08b690306087410893f2830738ec13b8557074a0e9c35e8231284e060a1d3ce39052a38421d2ce0d052a38d21d0c7e128550bee17d83571c0e097470a42fb85f60e241d042fb84da096417d43a19c060a5470b438981a60a9c1428eaa86f3098475b437381a60a9475743579d8e034c71442fb9c12034c75842399b260a546cd41b586b64fcc116916f02520d6c06b8181012e08740da85af0b7208e417d8c690ff508e62dc916f281a52c44068371027d06d611692db22de04a410e81e9281a0104a58808b042200641b884d109a6048c09f81e911420c940f582fd036a25b40e982390baa0ffc2b18378830306049f9876d043a00b427e81e9047e149c95585af0b72457c2c5800f001a45b41eb918509a2105c2658357012a0e5417d837106e6362c2198d9485f7227417584de8303087452a93f30eda07a204bc09701ae060417d8213842603441c442fb85f606041ad822d296246843e9855911da047404a81c7033a2e521c4c21d230a084c14280d31c8d0bee0c0822d094a0d6c17d8389012a109408c850a87130d6c1fa809505f7060404b80d7045a0d6c0a4821d05f6033c1b882150422017a17dc0d705f602140948212842320340d8821085f705a41c44213843a46141d180cf1b2a09646c94181812e035c116835b043a1f840c0837104260fd48d7946d0e49084e116835b01ae025c0c093fb06e21f84252821d084a108c6b581e90b72048c39241818fc2129410e802d0e6226cc10a801709820fd446a8181266e02661eb8442812f08b4252821d01ae00b41d087e11c7601cc06383950186026426083f5012e123c17d82128743035c116835b22de08c404283a101460e8e6bd8d7d04b236021d0c14912ed035e11681491086035a1cfc68705b5035e1168149025e035a1cec0af01150e26779818d1e210cfe7968f2f04da3c9a09fc13f1e423ca412e8f34827f04fc78e82951e5504fe12c826d1e4502f605e813e81af0cfc116835b029202bc1b880d1043a1cc406b93fd026e384c12c84631c09035e8fd80b30362035c5d982eb073a381c70a825d071238a21cec39d04b209b41c48e08873b380c14a8e17071316cc2dc816126b50dc611888f0867f08b40a4833f06e202bc1bbc377070f0e1c153828504a23c743938f22870f3c8415282611e6a1c9c7944377a50e077c27491bf06e63cd41448f2886e70a141288f2a86e33cb4153828504a23c7c79383711e5d0cfe1168149043a0cfc6cc40d78362035c05782eb17650cfe19f8d9686e3012493a433f813a02bc1b88d9304b20a546ca8727067d0dc694387cb1b36170c13687e91b290dae7228e4b052a39321b4c3631d8e3ae412c8eb086c70d8c757825d1d6d0d8e13682951d550d767568ec1052a3afa1adc14b04590d5ea3c9441149108b62678055045a099203dc07b0ea50cfe6cd88431b050b96309821d11f60d4446089211c4909a62fd822283f307e4118822d04d20b942f392db14a50b9696d8a6284d308b411892db14b907e611888c0827f08c41724053827e014ca3640598812016c1344053885e04fc1ab833f0a9a016401891bf22720034029835d28520d8c6f38db303f23694204826981be0d6c3cc8081020d07e61b1854d237e0034a148de70a3649146e991391b6637c400c9121029e07e46fb83691bea1a2c134810525d2184a0fccdd31b221a242d98df3042a07e405e8aac86d3101c14185450b9e19b43ef87d70b061e8a1b1c54d237e0034a14924506c50d7602c813f067e0d5c1ae9245006220b41b1c2a7031241421aed13906ba1a248908b7916ee15348df8017248a0d8c22184a507dd0d8e6c89029042a039a1aec88905be1a2c9b792af02850d5e19f813f052614840ef8b091c76171a19fc13f0a9a16e414987cb04b50a4e6f582a72145096e13b8b08849f032ca08413f827e0a4c14282591bce16cc6f9852106fe003c00683e50186364209fc29300b237a415390a1250e3a3412786890b7207a409f825b0292263a127c0590b7242f415390a1250e00c40a781e9216e04fc28a824f0d1642ec2e786a90b6642e429e85730d7a1e8c3ff8362849f42f42d9825b2172049c35e8a8880b3093c02c42939bd60a14858405982520164919854b05260a1433390bc85270164919854b0cce37da02cc0590a42477c14982851bea19846fb4293a176198485e424f8cb6153493f9233207a016602c82a70ce642b202cc6731be900c680083591b8206ac32d803104a20a1415390031ffa49fc7fd40318356400412781ab2002483c1ac8dc100b20d5c80181ab05260d646e0900107723fec018900917e6101c3b591c1058100c61ab9003077a0ee40d5865b00620cfc44c854304561b9a19fc51f0a96245425286e7266608ac13488a880630d5c801854b0ba6147c01483591b820ee47fd803103560a4c32d9001067e1004160879b23260ad42899005018a16244544357835615749e941ab86b237041ae8ff906ae06ac80143618e9a0aea1abc3591b8240041b0900b07d23ff41ab900106b237041b0900b07d23ff41ae8ff9248a2fea1b0c35d1ff20d646e0900103263f941b08285054e3ff47fd948324fd0d861ab835900b237021aec3591b8240041ae8251054e)) (q (ReplayFast.packedGroup 6 0x90612082cb0b720d52165d2450e4e153415593e50c8a0bf444c424189820904922872705564f948cc88988483147c22684490c8a226423a81e680b313043048113066a135409484b1089a522c322824100b224742dc81e680b3090408981290962522c0a48123085e12e496d80b322de23941b583631d463b1c72b8eb11cc61a0402c42418226130409484b1089212242438485089a1914a45814b0292048c3048899036a184c1208d2705d60c9413d80b322de4fcc14391d111ca0b2c1b542fd86520a2a16ec2c902462a8413982eb296209ea16ac1230269054e4a88152859749148e3804305960d8c75c42cb87ca3acc12e8ece858f4b6c009898e814302841e382e885470ed4073428b894e26fa0b9c1bd0f1247342a78523001a15bc5f382cb02e508662dc834283d70c94a3581eb0b860bf42b180e882e70904a3585b90a9e0c740718d37129a22d20a6c4bb01c903a635d8218817f053405f80e900f605ca0a6c0e909cd02fe062814d017e1a9c074859300f60ba405283b301b1053605f86a701d2164c14580a4817f020c2ba825b01060b5407480bf062a164c16e836707e60644163845707be0a8c24e814705d102fe05f832f029a16c40bd84ce829b172c974819102990cbe2da85ad25d205ec0a643178c2644ca16ac0e9069e139a074c0e918ee020a074c0c50d4e03a403784c526260644309801d018e08b42878f0a81d331dc037851705d203a416a83170db622e419743178db60c5a1e8c4712031072e0298dec819303240e543c78292031428b434b869644fa1e1d0d121d20a9c6fe43a1874244421d8d0c72176096485643af87620eba1decd9f1e720a9c79243b7925a1b3400f42619bfe434c13090e0876b007c36d88f087630ec470782591c350ec614282a722110ebe88c913304c238ba1d6d0912126096484b43ab9e0e3c0412c8f0287530ea48858e05050a44021d4c3a9054e098489143a99c26096470f42fb85f642ca1d0ce25054e450a1c4cd9d054e3cda1bcca65083a13a44288017237d0dce58a8a4683133e746de81891f550d5e1ab837304da0a2471543739c320944897436589821f844ad850a86af38cc8a4828522690c361858e2b1c160a54719430b86164454128911a86170a94153914885cb0b9470c8e2b04b2382a172c2e5222a0a1488342e5854e0984897428d91b23a7a0aec30d061625ba055c28d20220d940ae829306ba11cc23a80ab02260534224844b094e22a41b982e506ae0a5c0fc869286e7153471d85c70a3a15ba1b2c63f022622fa146c4a5095a05320aec5bb06ba11ec23c847308ea404405581130892112c322814d094e4c441b2872727ca02bc0958357010a0a340858e25001236ac205867302b90d9623a847302263b54224428d851a0d946bf83d91c450d960e48e0e86bb03142528475022611cc22584d3059212e41ae81b308920d94922827a86cb0b2431f8a8704820d92149c293217d0d9617589a486bb0314089833486af11cc23a94010a4627cc223433f82d242ca180c19102f50bee6f6826121490bde14282591bcd0a1e18082f704ba0a5485941c58026071212dc1bd07dd093e47280b3032208b4287895e844f05340b9c191044e020c1168055059a031405988e51d1205ec0e28172844f06440de86a7045a015406280b311ca0714113824f1d2e4ad401884591d22199c2e588a91d31093e0c8822d00aa239435380c5038a089c3548e94844f031411686a725e64d7401884590c223a5c3398e90838b06f42b682d928ee172c4a88153126a1d1a0dec3ed018a089c0c881c500aa06f42b6814705b251dc05988e51d124ad474981a1006106f611383ed00aa0644127817b0379093e11383ed00aa07140c880c5028e2394059824f1d2e00741b28e91006219cc22c424f87da03141138191038a4ad41438030844f0fb426741f78ae61e8a0fac15903ed07161f6822c836b105ca03418394f6196421a84311f9106063d0845081e744842d9821481af1a5c8b1819b115902f611882271535025e1ad93f7046208b41ad8149012e2da41f6821d27e625dc50f92db014628745b7871d0efe1b340878a1b0b0207d204bc0bd01e6025c06b822d06b60874028811d0cae142c04a832b019e45bc2018f2708663b7a079c0bd012e035c1ad822d043a2c2449380f30302060c70982591c0a14842b7854b1c4e10c404a84c100ae45b4a1441839daa2c220c0c0d3054e0a14756927f1d6903ce06b8097043a08b405e89271612060406982a7050a3ab40798eb4830302f42b480d7012e08744938b09030238ec70982591c0a45b41bf4181817a08b406b8097043a249c584835b0b8e060470982591c0a093c04a8433239215c46dc4181843a158c12d40f38fca38ec12785c6817b025c06b821d017a2c240e28136817b025c06b821d01e601b40458043017a45bc78f8403052a3cba079c09701ae03cc8b7833e81e7033c75f8eb504da3b0205ec0cf06b9025e0da822d06b6052406b8181012e060c2d985b904720bec06780bd0426031c5b480f31c0e0f6471540f381ae084c9a6835b06ae380c969811f06e636d422680f286e7477c344890c86af09641ec8e18817b08743f09121042a02f46c942fb847208741d187e1224208541b88d728473034c0688239054e0e248908e448473034ca238eaf2242) (q (ReplayFast.packedGroup 6 0x5209ec0d301fa032c028842d051e04ac089828b1df5034e0d985bb01a623dc2b6813c81a706cc2dd80d3003a04f604b829281a7051c0d983c701fa034c2dd8565079a05640bc87e1041d034e0d980cb0b7607f4059924b027a034c33a898f036a0a4c1a88adf1d5905e60898645003503f60a383c7029a04a4092811f03fa0b8416e82e901fa14742dd81cb0036096c8ce927f02f205640dac0b301a64fcc47281b482f3006c199935d0bb20b6c192827503c6034c04b90a3124e05e46f541b59d223a2c6bc81798ce60aca07ec129023e0b8416e81b30a4e03f409b82e903fa04940a383c7029a0bdc16487e1048a02cc9ae859517ba2e8428185770af206d40bc93f1070645b410d823b12a109160a68159064a0fec16f824508964e140bc846c85ef04a408f82e105ba06cc29380fd05d207f40a383c7029a0b6c0a28159005202cc19885791742486c00d42e98252047c17082dd029a2d8416882d70ada090c97982e78fc212ba170c12905c2032ca0881b285c3047c28e91df00350b7e0a690ec85bb24bc64c40d3a1823b0c0698e2485ab1bc4339867d1e790b3e0a68416859b43a4868825921bd0b2e858825921450b1e2ab93f9014d0af6885912304ba44f2039cb0f16160af400e8aee80ab01cc02a41f983f2015215bc2c700a90a5e8cc805485170d9402a426b86760152132d48b00a9096e1aa8054845708ac02a424f86920152034c06900a90906285805480e301c402a423d863e015206bc0d700a908b6904805480f301e402a407780ee0152113ca4900a901460288054835b06b402a42238996015200dc01b00a907fe5cd805483fb101402a41ed909a0152093c12700a9077642d805483b348fc02a41cb910201520e2c94300a906965b48054833f2e9c02a418591da01520bdc54300a9017e02f805482f351e402a4177a5b601520b3d21300a9053626080548297129402a4149898601520a3c14b00a9050e26a80548283134c02a413589a20152099c4a900a9045e253805481f703ec85282a51bd903ee12882951bcd032e065805481f3153411e40d980aa129445840c58b3e015205fc6cd1439019e0339204815701b491a40a1879e04d2018c2fb01560bdc8504015802a00c40508bf8802b06140d2801481570bec17b82a71bd102860c3819f1ba5020e1d6818705c101561e3825b044e08b402a80f901f6133c0c8801d13660be4858405580aa03ec06284cf0322020c35380d905ce0b7c15b85e5014202fc2d488a323ca2a0c23e8473018a133c0c8822d0f0a4272050c14100ab015406284cf0322045c132822d028e071417480a10155045e04180f9028503ee1e384cf00aa093a07cc301099d015602a84ce81eb4b2c5f385ca81cb094485a40ab810a024e97d8b6e80e70ff4285404b8096211202cc3d103ba0762022d3fb052500961ac90cb0342427200ec025003a0fbc02c81131112522c26492b70482491445680fb09950096089860900b2007412d8025025212c4226864d02460b740a58c7706660cec07a81c9022604a4258801d00b218241678045076216fc039868114360afc07c4073a23244cc12e914a808b0d4450d86810cfe452c450819920850096039801d09a6052c1e380590c12044c0128045024a024c05591c30b7e404403a81f9075d02ae21780e5237e13a4326811725be0724042837b015638ba072c135051e504491f809881270a5c0bc40458982044c09580450126142c09a8485090e0532049d245105646fa022c1130256130400e91c30a16121424380e50b7e12ec022916d042601d2012c073003a134c0a584c102260b241818a87004a46fc099850b089a50c424281350b6616fc2dc81bb00ea07fc43b93f280e70074269814b09820f1c63b80590c12044c00b8073024a4f941118a8702ee031ca1880af0126039c0a485bf0b7246140b3898f1c8a0a9c6b94167926214cc1884149826a491415582ff0f6e10f4002848f20520dac46583bd03fa028c2ce89c881270edc78c4073801a052c1e3801d00b20ccc3048113060604ac0398be70b7e16e405781e90b7e4fcc04281ca80e700341be814b078e10bc09a9245072201cc05780f5010a024c04c8167015636648c2947f046a007a055c1c91b62383c18c8e36813307244da409382b216f439e93f310c10076089801d012613040a480cb00360d5426a864d256e0d748df80ab001a4f940d681b28127133c00ecc7700b20ccc304811306820b340a5801d07ea06441af91f70bae49143ea84730846109c21c8a64803b03141808191045a007486040598c12016404c82c9059a024a04cc0590c1202642678191018a05ec309409980b218240898099248a11343a786450c9a11cc0f689bf0646106a04cc05902261bbc15586450c9a02643a78473137e18240f6c1130e9e11cc32283f5018a487498882d50849026608982ab0c9a191417f86ef0c1212c40958103083e09ac34f81ed0885016630481130982016404c92430e9e19143269245237e0034120812b02061bbc145826b9fda4c4477d424187ea0494038409980b21824089824105924aa499492330132113405a81348133184c25393292552130492280990896045c1fd8897232902668df8017094e1a7c01a82f10131090602c8609022604ac0a48761048204d492282ab0c9a46fc9f2826b1df5) (ReplayFast.packedGroup 6 0xaa43b8877323261c8c9178109000e000c07080671e9e146c15a849b00e63e342098af70f1614942e881f71f1101ce7a7825302be06fc05988e51ca9019e26c8246806f00e406f81090e1e48bc60286e90ee61c14271814f055240ac3f691328057000408e8129024610bc8698fc11ee6037c03380730e56007401b91030056018c88b81090a7e48bc3b982a880e70474000812921a6019c0918f731f82037c0a3842f20e2018408487130e5a2be432b8fc100c2113412091030a9612141fd8547031a05d40c390a503e2408411d85b50a4607d2033cfc104f209f43959070806f000409490d3006e0efc00e940d0fc240840c39070806f000488540338f8a0b0a015c001221606f4000811d0252434c00e85b30e562be2000c11d0252048c2178033000200743f0803700ce3d9c7db906100560a0c95b90dc80570184a06900d029e037c036808b007a3a6c015844f0e1e1c4c374872d011e3c3c91d8e3b03e203c486c4067806e00cc0368001011600f4015801d0fc25034091811d085e019c0398fe91f2a39ac0a8806101be09f4084870f0e261ba4396808f1dce48ec71d81f1204e03c62a0817480e7000400e8033006e1f840d081870cae41ca033cf4b030e3d5a01bc033000200743f0940d02460a5401b806700e63d740c38f5080e700040198123003a00dc033822d0252051c217840900e64adc34a407380e60b1415c8af480cf195c01940378066195c0008295006600743f08123045a047409490eb20d233b46778f6d1f7a050402c840908861a5487d866705062bd2000c033023a04a4091842f078202241df802f000200dc07e8f68806f000401983bf005e0f0409480371e1e019c1464037800204a401983c121aa0efc01790d70a12048c7b3811d1f6e037c217805b0cfa0aec1b0879f04f21f143f082c30a764182000c033077e00bc09883c1023a048c2178243049a00047e180df006e41cc13e80610d020d8201bc42f0246047401983c1077e00bc121824d026200047e180df071601b42288279022a141404680f11e461dbc02d870f06c219ec88e87ed2046053c01b86e881e30efc1e08263010307bc2e24001871601b4217868305761e6c3cc8c050102068408390251f8a037c0ca907508a21fb413c911f089e0954205800101e1041e284842f0d060aec3cf87c50f32020416181a7032a14d412f8fa520ee414406f820b1de2016c083425f80da10bc228827904be1dbc7e387f11f5d097e12f8f0104c642aa12fc1ef23a23c92126cf751eee1a0c284819505763d5c3cf87c50586069c29a8f6123a23de2121c033077e00bc098808907820e2c0368123023a10bc07e82430d06143415d879b232606540d0824d056a23f400487ed1eb109362178683032a00040018f431eb20d8413c8450848710bc08e83c101120efc01780fd02463e0a07ec409063200e4160879b2326301415a85070a36144c7ee8243208d00ce01980fd048f06f41e542438fce09340b641b58816101c7b340fd823a00cc1208475029a0f240a14033823a09041fd848508ea1134091822d02520f1c0a3814d003a1cac019854b028616fc2d9812f22de085407e856903ea454c9fd8359075a061c16940fd889a152c2b7851f126202949f793f32935034e06980fd221900ce0918243023a0074395822d02520f1c217812f048e06d41368eb120e643547e1803302a2018406f827d030e0424811870f1fe21ba4047813e848f096420482951f9a438c75c907b04fa028c4d041b5836a4412122c00f002e022a121c24304b20a547bf42439eea09b47b74205829a050a0f1d0d304da433a0dad0cf032a41ba02cc48500b1063e0c7868122c9063e763867f1d4103f612c912481a70af4136829522010116705818f20e90086069854d0ade0084094812302e1008600e8021121a011408f801a808b05c408c801a8043147c29083a1003a034c3f085230a9a05340d280450786510c33a91b301ce09dc2da8020808b05340a1847b034a148c28f8521005e0494a0293f1236616d412f804481a703f40698171023e096a069c0fd019600bc0a681fd01a6050c028825b08ee111c08f88990a0225b43e640d381fa034c06581b503c6152c2b741e3829a078a0dac1fd029a15940b2811f023a0f340da81e380a2111a0dac899051e09ca07ec11904b5034e089825a80b3053495b8518805f034c0178059023a05340a1801b04b6155c1218491043a16041e388e516ca03f20c0c8e5138503f603e88e501b901661e381fd028e034c091802f135e03f40c0822d023a006c123827304b6155c0a6814308f611e42dd81b5028a0564198823b040a01620dac273234201660e48058805f034c08e802f01eb195c12d402f81a6048c0c0822d01fa09140f18089036a04740fe801b12a200bc014859502f217648d080f5064a4fa207ac0f50ff500be06980fd036a14a40178c7723421fea017c58f078e07f40a380d30246060411680fd048a047400d82470a5209cc198814d028611e40f181b50b0200bc486890b022a14140db928f0ff5091e292919c848b1a5c2928152845b0fd411641e381a604740a68247028506d6069811d0036034c08e855704b50606069814d0086149c09ec1670285034e069813d0196504209ec0d301fa053409e85bb0772032c0288241088e0a3c08881130302)))) (q (q (ReplayFast.packedGroup 6 0x51c015856d0196044c08c8a0900b6011c37280a480b74fbc8db404f805615ac0de80cb00020e0c147800d0976044c026ca09123500ae00081bd029a04dc0d9802b0256044c21f805b009a013c4ad8efa80b706f409b843f036607f40a6852b0a5e0dd43aa82730392256c4da404d829a06f409e402b837a00040d9804d00a200aa026c7d10ea900ae08c814d089600040de81b30196013464c838309d603f463b802b00b616ac10481bd005e172a02dc1bd00b500ae63b802f078e00ac40f40fd800206f40d980cb051e24340d2864b1df502d629581bd11d202d42e9919d044207f432740f581ea3b2c33e8ed081eb19c43398ec6814f06e46c04049814e04dc03f81b30732051c32d83c7013e0254a2e82010092154c9fc9329024e05dc16480f511ca03ee7438d89032e3b4a07ac61d0c422842053c13703660e640a3828f0cb6029ca2e852b0fa2080425d88db058e154c994817703da1724194830f0022120c4a5823a81e3239402f40e584d20a5a070c3f70ba6089a05bc043103a468c1bf8603016d037e38f8dc681a71d9c11a821b06620a6a067cdbb1b6a0a546de40c5818a033c6a082a71a19033e12882a51a0d03165c78b8b052a2dfa05dcdbd1c72380414c8652813709c4139832522a5011608b891c807f011404d803f050a44fa01fc03f008a449a04dce23008b00fc1ab803f05ca4a1c022803f01363aec1428ec881370f1c94385bf0eda07a44724045807e0d5c17292871b0a468c2df916d1be2033c6ce403f807e0dbc186946d029a153413b8727007e0e24022809b0b7e46141538d85019e37c204dc727078e02ba022c143008a388c153810a810316d4005807383ea08ea022c133015d00fe0398081007e4914045911b221e16fc02290a8811721bc0a6808b035a003c00691bf107a13a41bd8417044502066a98d130a4213da039c0730102382a047c52b18160dfc007800d10de20f4167408d8aae4b1c04591bf001a06b2040c55d0eda49143834073810201ca045c379203d0206128876d03464102039c55d061501b62c9811703c901ae0358e1d04da38e2035c28504a244da019c03300d60a14072406b9bd209b46f74033a18637b414490b2800b00cc002406781f6429c86182a71bdd01967018e0708623842031d01106f620741be84e90c5204da030c0d30579016616590be80ab051c04a40398a9606442df8051018a025401c9145030644ac142811d1c4d00ee11a80e6807306442a585bf00a2031401c8095023a060a01cc1910a9616fc02880c5012a153c01c8431010a384a01cc191012a00dc89184371fa241f408f819321d100de0b48e14806700cc877825921a900ce1c2825d03c5001600290e280570d1c086827b0209002e014815711750016867829521c10006000812304d604740008003078a096a001c04300da0eec0454001823a04a4000802b000a002c01980390006097401b827d21de16cc8b790f307ca3c5201bcfbb1faa16fc0c68fb2800700e4094811d0002000c00580330076001402a827d189e313401b8fca80ab00e4094811d0002000c0058033007600146758ce9006e438201cc033001600140158001023a04a4091842f077e0f2402a8505011a00e47e5827d21c100e60a880650a8e0aa43b8803904fa016201ccf6b1f7600e406f86e880670014001802b00020474094842f1f52419c03083bf079241e4840853900c6143433f82a90eea00ca030c0010006002c0949067023a3ea414090871942327c002802b078e00dc83c825d210216e4097908307b23a0201bc141006d002e00280030056000408e8129024610bc0058f5b1f52419c06f8061003a0204840825d20f250340d08fee80c30efc1e49079210214e4031806680170014000811d0252002c7dd806107920162030c0050002047400581291f76000c00e808100b306547ea403780b2110a005c151000a000c0158001024608b40948147085e0184039801d00d6002c040916f017600da040c5bf0b6645bc10a908513c501ae7b5806b0b7e23cc1a88f6480e701840a880050056000408e8129024610bc1df83c900aa1414046800b1ed601ae0ca8f86801700e40054005823a001407a805b805e170201dd42504fa09fc7ed4005800a00bc00083c726ee00ea002c00302520f1c0a3814d000a16d40a184770416016c11d809b03b6245a02dc709046a02ca01bcf15032a3cd2002c11d006e0912001c11d0e56007400191d1000a00de017825b0782172a002c11d0e5606f400e4003824604743958115003a1414046813104f200ac0008129085e000c7c590f31fae45041df844d22621564031803680070474395801d00060f04433811d0e56007400183bf0036048c08e872b022a00742828003077e00bc0dd855b078208b409486450052016c34f8005044a184c298405b823a1cac14e8003003a0efc0178123022a141465c8347078204c41e3814d0102016c003c4770285000e08e872b0246045400e8505026209e4035802b000208b409483c7028e10bc22682410c5a186c8e2855905420a7432283f1090a121c02d8007000643847b580630a7e037c033d2370551016e0db8709042e07540594007836e081c7d993f3209a208c0fc86131fb1000e0db808d00d6000c02d80631e52081c85993f3209a208c0fc8316800709e401b8f7d0a7e) (ReplayFast.packedGroup 6 0x4fec11d80750fd2170a00ac017005600046059011003600741bd8015121a027a000c04b0056013405980cb002e005407888e5005e011c3b080011009012e02680cb002e00ac3b68015029a1a8407580f126a646cc017893f01160bd4175921d04ca047c86240478056013405980cb07ea006c00b8015003a053402f802f0096490c0f9811f031d006e00a801b009a263c023404d8296032c1fa801700561db400a801d029a074c0268227044604642748449248602448df808d015e0bc43fb404d829a0fd40a581d301961db43b0852b00e2077c00787f705e20bcc09d808f0386110403b40478036051c06580150166017c01780470f5600040d280e714864fec3c789808003005c015876107ea005400e814d0002012c048811f04490006015801700021db40a6804c808f005c015876100020fd43b68015003a0534402804700960136921805703e6047c9228efa80971d84038800f02964e1427985570a960f5c20b8b9d177609b45e34047802e0054075921d127d00be0a383f50296005c0158015003a05341138223255a066c08c84ed09d2170c9218651034a08ea00dc01700561db400a881d2022302c80f857d2822076400d8021131e00bc02393f10391011e01091b500be018a017cd871d9609447684021a82215f43b6823f08de46d42db80628037005c0158c0b282207641bd84e906fa0034808881d0eda005400e801b131e21f49428098803700ac00b837b09d20df400691bf0056007400b837b002a2434605941103b213a42be881d029a059408f943103923b5c6c38ecb06423af200bc0530056013400b8001014249140108117028e05dc0238015005e019c3589195052e16dc99482eb05de09dc10d823a802f014c00a804700964fe40268021005600040a080a1018a019c8df85b7002e044402786a105be24fc00d860e809f011c00a804b0c260f1c015802127f2013400080a1237e02bc08880670b6e00bc01f8277248a051c00e814d14e2112c1fd860f0a5a02140c5940905460e941d382670cce1af40b7404b800200ac026802100a6019c00a8191078e16dc06280a1003a0504025880b1dba155c22191bf002e02bc1eb84fb0ca20694151836b05aa013c465404b824e027c50d804b1485014e015801d012d013600080210b72011c00a814d009a0504029891d0d62079c2ea85d3088d014e0268047002a0534029851f1132231c30740538042051c015804d0b7200fc1d786a9143a00ac00a8047004216e42df804d00a60fec01f83af0d5201d42d9801d029a0d44521867304c2049408f844d0a961944a0091b327e202a2029c03f075e1aa40a380750482046408f8a1d06a2098433981b5168d01360158021078e470c057854d0b7e16e400a8147009a0a5c0b191c3015e16cc2df80f922424fec47282a31c810136010814700560f1c8e19139008e005400e80528043011c00a802b003a0f1c026800107521c9c89c81470042014e9f282db0255013600081b2808f08b4081814b07ea108c00a802b003a053402381f31152174c2a580eb0ca1011e0a583f5084608b400a802b003a0534026804700021a7c07580c5091e046437d81d0809b08b4132811b0141011e1168103002a052c1fa8423156200ac00e814d207a46fc062801702222354048921f003721442214015802600ac00e80150002051c08c8097003644e4023814b0bd60fd40c288a9084d011e0a693b30ad200ac017800700e9006e08f869507361e84050876d1df50056000802b003a025c00d802f0029006e00d812b029a004c015814b0bd6490c1fa80d70e9e040492280d911523bea00ac01b028e04ac0a681cf078e01bc015801d0972011c2b48007052601d42d987270fc202bc9f280f3002a0d340f5401599aa0052003c5630b7e001c04040478d2a1a5c05094831ad63bea00dc02b003a025c092819f003600be015802f282216e42de8066803700ac00e82d9012e0b5c0a681cf078e00fc02386890ac615a400d81d1089a09dc8df8081005216cc0579185188229fc0294047805604940cf801d05b2025c16b82b1029a073c03783c7002602140268047248a1144a5980a0809b287410682e31305011e355804d00e60274472804701b61bf438088dc808f02e402388f080e7024c4bb404d841a1b441a9875d0dfe036c06e80b9125a027457f8047849608d4108402b837a00ac000811f05ba032c12d838d008e15b41e98777051e12ba023c1bd040a124423b81470056047c000802f078e08ac023804d034a016e1b9804b8da21b6c5224047837a0b741158a1d143625dc18d892501461c743bf83dd06de1b340d98a1f0ad60b7c023804a809b0004015811f028e06f409280cb078e06f400d93f7037a029406381fd054601340d980b505aa013e4348980809b06f40fe88991e5a3b642058f30809706f42e585c70ad6075a023c1a50b6a08ec62088e2805706f40158001009e0f341c6804b1412011c2b5804d041e08d40b5891a809b06f40158001009e0f341c6804b141215b40fe8147018e0a8c77a8f12809706f4000804f079a0e340a3802b0aca15ac017820502f211dc005817f041e16d40394047837a000402783cd071a00ac2b685650ad607f4017814d008e211402580ff009a05141028477001605fc48d404d837a0132023c1bd0002013c8b683cd071a)) (q (ReplayFast.packedGroup 6 0x17e41c1401d800606f40008c6d197a05dc1e381d9284602cc57f81c5031d0056001805b02ee00440de81ed08fe045c000856b0aca001427d82c5002a194c3738035068e076417785ad0b76085a00ac003037a07b423f856b0aca0014072800f028e000400d801505b6047c1a38249055e01fc0c1401b89f602c481982ed064d0056001800f037a029422b90f70cce19a487440118daa051c00085db125a031c11d8f070ce619f43338f0b1e121b9c786400f80020152003c003037a06cc0008049016a03d2002c0ef0015000e0018001000a16e40368003000a001c8d1800f001a030c2df876d0b724a1c0f48bd3000251b4008835b27e500460b485a51e05001e0a3800705220004001800528da16fc2d985b900f60074018801f002a00441a28239003500760118003000a051c00382910cb60004a3685bf0b7201ec0978129023a0cfc9f981e901c6007491e88a08047001c148800100060014a3685bf012e0cfa00fc0070522196c0008003000a51b42df807b00620054063817704260a8c05783871b3100560598239006d001e003800100060014a3685bf00f6051c00a801f018e008c097803106e2364c6cc82591b29008e0018007002a007c0028563000251b42df85b30b72008c0f48173004a00fc01883a307b2019434492d2804b038c0f48123025222840f583250821008e0a393fb006204a4a429153010606aa00fc0050ad2158c001800128da16fc2d985b900f6004400d8215003e047409491a1068e048200fc2130061006e8b7916d074623940f48f9f17cd00560a3800100060014a3685bf0b6616e403d8a1b002a004400d916f22da00c401693f302c225aa00dc003000201ec00285b90b6616fca368007028e286c00a8011034a08541a2854f131e15bc1d185230a3e10ac08e8123025201a4214827303f2032200ac0c701ce27bc11483aa800f0004001800528da16fc03d807d0062001c057920501a20dda008d381016606c40b08acf1255001e03e8003000a16fc000946d047200c2002c00100f6001c00291af072a4b1c0ee9189015e00440a38015010a029c50d82b70146056c4e34015a58e46bc14880151c6219947144015852224440e68f35019a3b1a008c001000a21bc8d7809503220d6c0334005800201540088007000201ec00a81470252001400d8a1b06a20a1c097916f06d204fc01d898e80370a440b4867f2259005600a8011000e0004021876d06fe14ac215811d024604a404f8b9500d209cc11b825313f90056008807d000e0004001807b034a031c00a821d00360dbc02188c9103a1db41bf85c3028e13a4275852b01e204a41f181e9013a007c68880bc803f039c011801f052243c45b7871d0ef219fc056401b802a06940638007027e051c9fd81770545005600a800700060a1c2db8149004e0644008812927de001200ac00302920044003800100861db41bf852b023a048c09480150b6e0cdc093401584e62a3c18280250272095c4fe40118002004404a819106b600ca008c169000602843b680070002021401484971bf638546e38e17033a00cc2db8135023e08cc00a861b01421db42158a6506f60384327855900525024436826d08660a1405d40078002001c00886950d2e4b1c050876d0ec204ac3d08efa8023001c00080130b260b5c00880a10fd60e54963839323120034274816d2812006c21a8085074d006ea0480cf04a20622008c2d105ae0b6400380010026164c3b6886f00221a34015837f09d215ec0d2817d003500ae346876d001a03b400dc01b005312d406f401ba81209b42198285023e36f2008c86f0eda0e7c295837f0022071c5ca801b051209b4348401b838e00540d18e14802b01ac12884351b6d001e0948697000e010c96c4007800600048d7814700f604bc8b7813f000e00542de836911ca0d140518022802b000c000807b235e051c0038697050e170c29293f30432025a003c12f22d21a5c34a85af0b6e154414393f3045e07a4071836d008203a482240038002000c00d80b70252001c03082ad0d29001e001801b025202dc000908f059a15a4091811d0026051c04a80150b760d2c00384fb03060cb43428155118a0c4c04d86a904aa287415c8ac6800f16ec2b48563010211fc00340158006006c09480b70002423c16685690ac6048c00a8059033200244509153064a104401481590fb9006e001801b0002051ca3683a900a201ec03191a303361db40ff85eb044e45b424185f50d161a1425d8011123615a42b1831d002634dc14f826f10a6034c10b401b800200ac09b40038002000c094801b28da00ae43781b28037000c09483a9026e006c0a481430296404200dc003025204dc1d48001028e025400d90108007051c001401d8a9e52142b782351261000e017801d24fe000c00087eb072a0e4c8c4800d09d204ac1c081030832036448b401d80020254017801d005604da00ec001234649f4007800d0976152c2a785490072004409389bd018200740d4402f800202540fd80610752047409181830a9615bc28f804502e210a40e483128057048c028823c80431b444784015802a00f4000807b0739007649680e7052251ca00dc125023e060c00bc0e109b5005600a83a908c604da00ac00100f602bc1ca4001878e005c0158001002a0694010814706fa0034a089011103a) (q (ReplayFast.packedGroup 5 0x1400382d724f2000c0de812916c20b442b682e6800f000c002856d0026051c1e381bd00021d5434a91690a56054c0058b6111de04c41278167028612040048007238a080c418928f046a49541984009a4aa4112003c005000606f43aa852b0ada002c477824f16c204740a985df22d2001c0a3800f001a031c004801110ea06ba008c021125900360038003000a15b40a383c7037a08d40ab85c10b0206044c286d112ed002e00280030ada1d5434a83c7000201fc1dd8557073646a4095801908423bea003c003028e003c1e380050026260c0968a1d0ada06f405189bb09421c5c38e87f90efe001c523869b097a0ce400589f1021e29442c080a5043e1702005c0050026051c50e8007148e0f1c4c180a310aa26ea003c147078e00140098983143a028c4dd871d0dfe069453389f0800b000c0a383c7037a00140d2817b000e260c4f887971439001e00281a5078e001c36d89810f2e27ba003c00f000a052400181cb014a051c1e3833d12ee04b402e4005800e003c0a38005143e18741e3833d017e000c1e381bd000205dc0598ebf1d8a19cc33e8ec30dce3b02003c005028e286a002c3c700b605dc0598003001e016c0bb8231078e057400389490016001415883530eba1bfc08f8011037a07b406e8009065601e455e400b878e0ada002c05b02ee0f1c0598003000a0474005800f037a0caa002c00b0006051c02d81770462001c0de81ed08fe0f1c00081370ad6159400680b3131e005408c80170036001406383d4802b000c00783c702ee02cc0de83cd026e0c1c09585bb0fa20762006c05b0006002c0de8137079a1594072856b000e05dc1e380b3070645b48db82bf13f9002e02d8011000606f40f6800100f2002c93f81e11df5002e00181bd00b607b423f8177028e0f1c000801503662004993856b163e11ac0728019001a5164584812b0b7608ec08281c10015005600181bd00b607b403c814702ee08c4003847f078e0574028800100fa021c0448123023a0f0405586f30b920aac11d820d0166263c00a80b90e121adc3d2401581aa1bfc3ae93ef06a500460bb8117000606f49ea8bdd052e03948a38800800f000c02d817700221b540de81ed08fe0f1c000800722da488457f8015072e0074162856b000a13ec00f8ea10ce6199c75386e71d51007e094881b0162071200ac177000645b41e39221037a1594457818f040e04a447480fb0cca199c76340078006016c0bb80110daa06f40f6847f00a2051c1e38015003a02cc57f8709031e04a4092811f036604dc0038309071e03da00ec00300b605dc00886d5037a07b423f8001197a31b400e852b000a) (ReplayFast.packedGroup 0 0x3000a15b40de8001000e0f4c37993c0800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33639 : (runProg 6 (evenMask 217) (s33639,get4 s33639 0) p33639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h15 h20 h38 h39 h64 h72 h76 h79 h80 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u39 (R u38 (R u8 Z2034 8) 38) 39)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s33639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4122 u15 15) u79 79),(R Z7505 u108 108),(R u1 Z3 1)⟩,⟨Z1173,(R (R Z5246 u15 15) u79 79),Z1173,Z1173⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨Z2985,Z6833,Z2985,Z2985⟩⟩,⟨⟨(R u20 (R u8 Z153 8) 20),Z4352,(R Z7612 u108 108),(R u20 (R u8 Z153 8) 20)⟩,⟨Z1370,Z5500,Z1370,Z1370⟩,⟨(R u109 Z2320 109),Z6384,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3071 64),(R Z6964 u108 108),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4543,(R Z7733 u40 40),(R u76 Z500 76)⟩,⟨(R u93 Z1495 93),Z5706,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),(R Z6538 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3397,Z7108,Z3397,Z3397⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5070 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1762,Z5992,Z1762,Z1762⟩,⟨Z2734,(R Z6724 u108 108),Z2734,Z2734⟩,⟨Z3677,(R (R Z7265 u40 40) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4184,(R Z7524 u108 108),(R u65 Z29 65)⟩,⟨Z1203,(R (R Z5270 u15 15) u79 79),Z1203,Z1203⟩,⟨Z2182,Z6198,Z2182,Z2182⟩,⟨Z3009,(R Z6857 u40 40),Z3009,Z3009⟩⟩,⟨⟨(R u8 Z261 8),Z4410,Z7643,(R u8 Z261 8)⟩,⟨Z1404,Z5544,Z1404,Z1404⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z6424 u108 108),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6985 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z599 76),Z4588,Z7761,(R u76 Z599 76)⟩,⟨(R u93 Z1529 93),Z5750,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),(R Z6576 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3458,(R Z7130 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z1004 20),Z5131,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨(R u120 Z2815 120),Z6750,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3732,Z7320,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4216 u15 15) u79 79),(R Z7547 u108 108),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2231,Z6250,Z2231,Z2231⟩,⟨Z3037,Z6889,Z3037,Z3037⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4459,(R Z7664 u40 40),(R (R Z347 u72 72) u79 79)⟩,⟨Z1426,Z5585,Z1426,Z1426⟩,⟨(R u109 Z2409 109),(R Z6462 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3255,(R Z7010 u40 40),Z3255,Z3255⟩⟩,⟨⟨(R u80 Z708 80),Z4683,(R (R Z7799 u40 40) u108 108),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),Z5842,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),(R Z6630 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3566,Z7176,Z3566,Z3566⟩⟩,⟨⟨Z1107,Z5184,Z1107,Z1107⟩,⟨Z1854,(R Z6072 u40 40),Z1854,Z1854⟩,⟨(R (R u120 Z2887 120) u128 128),Z6794,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,⟨Z3793,(R Z7355 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4250 u15 15) u79 79),Z7578,(R u1 Z102 1)⟩,⟨Z1342,Z5459,Z1342,Z1342⟩,⟨Z2254,Z6288,Z2254,Z2254⟩,⟨Z3055,(R Z6924 u40 40),Z3055,Z3055⟩⟩,⟨⟨(R u1 Z420 1),Z4508,(R Z7698 u108 108),(R u1 Z420 1)⟩,⟨(R u29 Z1474 29),Z5644,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2496 49),Z6498,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7082,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨Z926,Z4726,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5954,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2649 u56 56),Z6674,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3619,Z7228,Z3619,Z3619⟩⟩,⟨⟨Z1137,(R (R Z5222 u15 15) u79 79),Z1137,Z1137⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u40 40),Z6120,(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40)⟩,⟨Z2947,Z6813,Z2947,Z2947⟩,⟨Z3853,Z7390,Z3853,Z3853⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4132,Z7509,(R u1 Z16 1)⟩,⟨Z1181,(R (R Z5252 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2151,Z6160,Z2151,Z2151⟩,⟨Z2989,Z6842,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z182 76),Z4362,Z7618,(R u76 Z182 76)⟩,⟨Z1388,Z5507,Z1388,Z1388⟩,⟨(R u109 Z2324 109),Z6396,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3087,Z6971,Z3087,Z3087⟩⟩,⟨⟨(R Z536 u12 12),Z4548,Z7738,(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),Z5716,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R Z6543 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3417,Z7112,Z3417,Z3417⟩⟩,⟨⟨(R u20 Z992 20),Z5091,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1789,(R Z6000 u40 40),Z1789,Z1789⟩,⟨(R u120 Z2762 120),Z6729,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3688,(R Z7273 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4196 u15 15) u79 79),(R Z7531 u40 40),(R u65 Z34 65)⟩,⟨(R u8 Z1209 8),(R (R Z5276 u15 15) u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2186 u108 108),Z6210,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3022,(R Z6863 u108 108),Z3022,Z3022⟩⟩,⟨⟨Z281,Z4418,Z7647,Z281⟩,⟨Z1409,Z5550,Z1409,Z1409⟩,⟨(R u109 Z2359 109),Z6432,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3169 64),Z6990,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4652,(R Z7773 u40 40),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1533 93),Z5769,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),Z6584,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3498,(R Z7138 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u20 Z1008 20),Z5143,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,Z6045,Z1828,Z1828⟩,⟨(R u120 Z2822 120),Z6754,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3738,(R Z7325 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4231 u15 15) u79 79),Z7554,(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),Z5420,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),Z6260,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3043,(R Z6893 u40 40),Z3043,Z3043⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4467,(R Z7671 u108 108),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u76 Z1442 76),Z5598,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2435,Z6470,Z2435,Z2435⟩,⟨(R Z3261 u128 128),(R Z7017 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4691,(R Z7818 u108 108),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1592 93),Z5851,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),(R Z6638 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3577,Z7204,Z3577,Z3577⟩⟩,⟨⟨Z1116,Z5191,Z1116,Z1116⟩,⟨Z1863,Z6080,Z1863,Z1863⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6798 u40 40),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,⟨Z3817,(R Z7362 u40 40),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4316,Z7582,(R u65 Z116 65)⟩,⟨Z1349,Z5468,Z1349,Z1349⟩,⟨(R Z2266 u12 12),Z6354,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 Z3059 64),Z6948,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z459,Z4514,(R (R Z7705 u40 40) u108 108),Z459⟩,⟨(R u29 Z1483 29),Z5651,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2506 113),(R Z6506 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R Z7087 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R Z931 u84 84),Z4730,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5964,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2665 120),Z6682,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3635,(R Z7240 u40 40),Z3635,Z3635⟩⟩,⟨⟨Z1144,(R (R Z5228 u15 15) u79 79),Z1144,Z1144⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u40 40),Z6128,(R (R u39 (R Z1999 u37 37) 39) u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40)⟩,⟨Z2965,Z6820,Z2965,Z2965⟩,⟨Z3857,Z7491,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R Z7514 u40 40),(R u65 Z21 65)⟩,⟨Z1195,(R (R Z5257 u15 15) u79 79),Z1195,Z1195⟩,⟨Z2158,Z6182,Z2158,Z2158⟩,⟨Z2994,Z6846,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z221 65),Z4368,Z7633,(R u65 Z221 65)⟩,⟨Z1392,Z5527,Z1392,Z1392⟩,⟨Z2329,Z6406,Z2329,Z2329⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6975 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z547 76),Z4568,(R Z7745 u40 40),(R u76 Z547 76)⟩,⟨(R u29 Z1505 29),Z5736,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),Z6550,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3427,Z7119,Z3427,Z3427⟩⟩,⟨⟨(R u20 Z996 20),Z5101,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1811,Z6008,Z1811,Z1811⟩,⟨(R u120 Z2775 120),Z6736,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3712,Z7308,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4203 u15 15) u79 79),Z7537,(R u1 Z39 1)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R (R Z5296 u15 15) u79 79),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2197,Z6222,Z2197,Z2197⟩,⟨Z3028,(R Z6867 u108 108),Z3028,Z3028⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4427,(R Z7652 u40 40),(R (R Z296 u72 72) u102 102)⟩,⟨Z1413,Z5572,Z1413,Z1413⟩,⟨(R Z2381 u102 102),Z6440,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3205 u128 128),Z6995,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4663,(R Z7778 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1552,Z5780,Z1552,Z1552⟩,⟨Z2574,(R (R Z6604 u40 40) u108 108),Z2574,Z2574⟩,⟨Z3527,(R Z7149 u40 40),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1070 93),Z5151,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z6052,Z1838,Z1838⟩,⟨(R u120 Z2870 120),Z6761,(R u120 Z2870 120),(R u120 Z2870 120)⟩,⟨Z3759,Z7334,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4236 u15 15) u79 79),Z7568,Z87⟩,⟨Z1321,Z5430,Z1321,Z1321⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨Z3047,Z6906,Z3047,Z3047⟩⟩,⟨⟨(R u8 Z359 8),Z4490,(R Z7689 u40 40),(R u8 Z359 8)⟩,⟨(R u76 Z1449 76),Z5606,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u80 Z2470 80),Z6478,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3268 64),Z7024,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4702,(R Z7830 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1624 64),Z5856,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2612 113),Z6654,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3593,Z7209,Z3593,Z3593⟩⟩,⟨⟨Z1121,(R (R Z5211 u15 15) u79 79),Z1121,Z1121⟩,⟨(R Z1869 u108 108),Z6092,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2916,Z6803,Z2916,Z2916⟩,⟨Z3824,(R (R Z7370 u40 40) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4327,(R Z7590 u108 108),(R u65 Z126 65)⟩,⟨Z1356,Z5489,Z1356,Z1356⟩,⟨(R u45 (R Z2312 u37 37) 45),Z6366,(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,⟨(R u64 Z3063 64),(R Z6952 u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4527,(R Z7713 u108 108),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),Z5658,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),Z6514,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,Z7097,Z3326,Z3326⟩⟩,⟨⟨Z936,(R (R Z5059 u15 15) u79 79),Z936,Z936⟩,⟨(R u38 Z1723 38),Z5976,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2681,Z6704,Z2681,Z2681⟩,⟨Z3644,(R Z7249 u40 40),Z3644,Z3644⟩⟩,⟨⟨Z1148,(R (R Z5233 u15 15) u79 79),Z1148,Z1148⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨Z2972,Z6824,Z2972,Z2972⟩,⟨Z3875,Z7495,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4172,Z7519,(R u65 Z25 65)⟩,⟨Z1199,(R (R Z5263 u15 15) u79 79),Z1199,Z1199⟩,⟨Z2171,Z6190,Z2171,Z2171⟩,⟨Z2998,Z6851,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z233 65),Z4396,Z7637,(R u65 Z233 65)⟩,⟨Z1396,Z5537,Z1396,Z1396⟩,⟨(R u45 Z2333 45),Z6414,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6980,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4583,(R Z7751 u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1509 29),Z5742,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),Z6562,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,Z7125,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z1000 20),Z5114,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1815,Z6018,Z1815,Z1815⟩,⟨(R u39 Z2803 39),(R Z6741 u108 108),(R u39 Z2803 39),(R u39 Z2803 39)⟩,⟨Z3725,(R Z7312 u40 40),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4210 u15 15) u79 79),(R Z7542 u40 40),(R u1 Z44 1)⟩,⟨(R u120 Z1242 120),(R (R Z5301 u15 15) u79 79),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2210,Z6242,Z2210,Z2210⟩,⟨Z3032,Z6872,Z3032,Z3032⟩⟩,⟨⟨Z300,Z4444,Z7656,Z300⟩,⟨(R u20 Z1418 20),Z5578,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2385 45),Z6454,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,Z7003,Z3209,Z3209⟩⟩,⟨⟨(R Z693 u16 16),Z4668,Z7789,(R Z693 u16 16)⟩,⟨(R u29 Z1557 29),Z5787,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R Z6612 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3536,(R Z7154 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1083 93),Z5177,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨(R u120 Z2878 120),(R Z6771 u40 40),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3764,Z7344,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4245 u15 15) u79 79),Z7572,(R u1 Z92 1)⟩,⟨Z1328,Z5449,Z1328,Z1328⟩,⟨Z2247,Z6280,Z2247,Z2247⟩,⟨Z3051,Z6918,Z3051,Z3051⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4496,Z7693,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u76 Z1458 76),Z5633,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u49 Z2491 49),Z6486,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3276 64),(R Z7045 u40 40),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4708,Z7846,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1644 80),Z5866,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2616 113),Z6662,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,(R Z7219 u40 40),Z3614,Z3614⟩⟩,⟨⟨Z1132,(R (R Z5217 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u38 Z1943 38),Z6114,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2934 113),Z6809,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3847,(R Z7380 u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4343,(R Z7598 u108 108),(R u65 Z130 65)⟩,⟨Z1360,Z5494,Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R Z6374 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z6959,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z496 76),Z4532,Z7720,(R u76 Z496 76)⟩,⟨(R u93 Z1491 93),Z5697,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),Z6524,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,Z7101,Z3339,Z3339⟩⟩,⟨⟨Z980,(R (R Z5063 u15 15) u79 79),Z980,Z980⟩,⟨Z1754,Z5984,Z1754,Z1754⟩,⟨(R u113 Z2714 113),Z6719,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3656,Z7253,Z3656,Z3656⟩⟩,⟨⟨Z1167,(R (R Z5240 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R Z6142 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,Z6829,Z2978,Z2978⟩,⟨Z3880,Z7501,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4123 u15 15) u79 79),Z7506,(R u1 Z5 1)⟩,⟨Z1175,(R (R Z5247 u15 15) u79 79),Z1175,Z1175⟩,⟨Z2138,Z6154,Z2138,Z2138⟩,⟨Z2986,Z6839,Z2986,Z2986⟩⟩,⟨⟨(R u8 Z154 8),Z4358,(R Z7613 u108 108),(R u8 Z154 8)⟩,⟨Z1380,Z5501,Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z6386,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3072,Z6965,Z3072,Z3072⟩⟩,⟨⟨(R u76 Z501 76),Z4544,(R Z7734 u108 108),(R u76 Z501 76)⟩,⟨(R u93 Z1496 93),Z5710,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),(R Z6540 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3399,Z7109,Z3399,Z3399⟩⟩,⟨⟨Z988,(R (R Z5071 u15 15) u79 79),Z988,Z988⟩,⟨(R Z1763 u102 102),Z5994,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u38 Z2742 38),Z6725,(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3680,(R Z7266 u40 40),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4186,Z7525,(R u65 Z30 65)⟩,⟨(R u8 Z1204 8),(R (R Z5272 u15 15) u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2183 u108 108),Z6200,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R Z6858 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z4412,(R Z7644 u40 40),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1406,Z5545,Z1406,Z1406⟩,⟨(R u45 Z2339 45),Z6426,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6986,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4649,(R (R Z7769 u40 40) u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1530 93),Z5751,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),Z6578,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,Z7131,Z3489,Z3489⟩⟩,⟨⟨(R u20 Z1005 20),Z5133,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨(R u120 Z2817 120),Z6751,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3733,Z7321,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4226 u15 15) u79 79),(R Z7549 u108 108),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),(R (R Z5310 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2232,Z6252,Z2232,Z2232⟩,⟨Z3038,Z6890,Z3038,Z3038⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4462,(R Z7667 u108 108),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u20 Z1428 20),Z5586,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2411 109),(R Z6464 u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3258 u128 128),(R Z7013 u40 40),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4684,(R (R Z7800 u40 40) u108 108),(R u80 Z711 80)⟩,⟨(R u93 Z1581 93),Z5844,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),(R Z6632 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3572,(R Z7180 u40 40),Z3572,Z3572⟩⟩,⟨⟨Z1108,Z5185,Z1108,Z1108⟩,⟨Z1856,(R Z6074 u108 108),Z1856,Z1856⟩,⟨(R (R u120 Z2888 120) u128 128),Z6795,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,⟨Z3794,Z7356,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4251 u15 15) u79 79),Z7579,(R u1 Z103 1)⟩,⟨Z1344,Z5461,Z1344,Z1344⟩,⟨Z2259,Z6349,Z2259,Z2259⟩,⟨Z3056,Z6926,Z3056,Z3056⟩⟩,⟨⟨(R u65 Z440 65),Z4510,Z7699,(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z5645,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),Z6500,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3317,Z7083,Z3317,Z3317⟩⟩,⟨⟨Z927,Z4727,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5956,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2659 120),Z6676,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3620,Z7229,Z3620,Z3620⟩⟩,⟨⟨Z1140,(R (R Z5223 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u38 (R Z1949 u37 37) 38),Z6122,(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,⟨Z2958,Z6815,Z2958,Z2958⟩,⟨Z3854,Z7395,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4134,Z7510,(R u1 Z18 1)⟩,⟨Z1184,(R (R Z5253 u15 15) u79 79),Z1184,Z1184⟩,⟨Z2152,Z6170,Z2152,Z2152⟩,⟨Z2990,Z6843,Z2990,Z2990⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4364,Z7620,(R (R Z190 u72 72) u84 84)⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨(R u109 Z2325 109),Z6402,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,Z6972,Z3093,Z3093⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4550,(R (R Z7741 u40 40) u108 108),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1502 29),Z5732,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R Z6544 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z7115,Z3418,Z3418⟩⟩,⟨⟨(R u20 Z993 20),Z5096,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1799,(R Z6002 u108 108),Z1799,Z1799⟩,⟨(R u120 Z2764 120),Z6732,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3707,(R Z7274 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4198 u15 15) u79 79),(R Z7532 u108 108),Z35⟩,⟨(R u20 Z1212 20),(R (R Z5292 u15 15) u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2187,Z6212,Z2187,Z2187⟩,⟨Z3023,(R Z6864 u108 108),Z3023,Z3023⟩⟩,⟨⟨Z290,Z4420,Z7648,Z290⟩,⟨Z1410,Z5567,Z1410,Z1410⟩,⟨(R u109 Z2361 109),Z6434,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3173 64),Z6992,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4655,(R Z7774 u40 40),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1534 93),Z5771,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),Z6588,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩,⟨⟨(R u20 Z1009 20),Z5145,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1832,Z6046,Z1832,Z1832⟩,⟨(R Z2839 u103 103),(R Z6756 u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3741,Z7326,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4232 u15 15) u79 79),Z7555,(R u65 Z69 65)⟩,⟨Z1304,Z5421,Z1304,Z1304⟩,⟨(R Z2238 u108 108),(R Z6264 u40 40),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3044,(R Z6894 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4468,Z7675,(R (R Z352 u79 79) u103 103)⟩,⟨Z1443,Z5601,Z1443,Z1443⟩,⟨(R u64 Z2441 64),Z6472,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3263,(R Z7019 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4692,(R Z7820 u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1594 93),Z5852,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),(R Z6640 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3578,Z7205,Z3578,Z3578⟩⟩,⟨⟨Z1117,(R (R Z5208 u15 15) u79 79),Z1117,Z1117⟩,⟨(R Z1865 u108 108),Z6082,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6799 u108 108),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,⟨Z3820,(R Z7363 u108 108),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,Z7585,(R u65 Z117 65)⟩,⟨Z1353,Z5471,Z1353,Z1353⟩,⟨(R Z2267 u12 12),Z6356,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3060,Z6949,Z3060,Z3060⟩⟩,⟨⟨Z478,Z4515,(R Z7706 u40 40),Z478⟩,⟨(R u93 Z1484 93),Z5652,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),(R Z6508 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,Z7089,Z3323,Z3323⟩⟩,⟨⟨(R Z932 u84 84),Z4731,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5966,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2666 120),Z6684,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3637,(R Z7241 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z1145,(R (R Z5229 u15 15) u79 79),Z1145,Z1145⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u40 40),Z6130,(R (R u39 (R Z2001 u37 37) 39) u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40)⟩,⟨Z2967,(R Z6821 u40 40),Z2967,Z2967⟩,⟨Z3861,Z7492,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4150,(R Z7515 u108 108),(R u65 Z22 65)⟩,⟨Z1196,(R (R Z5258 u15 15) u79 79),Z1196,Z1196⟩,⟨Z2159,Z6184,Z2159,Z2159⟩,⟨Z2995,(R Z6848 u40 40),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z226 65),Z4374,Z7634,(R u65 Z226 65)⟩,⟨Z1393,Z5531,Z1393,Z1393⟩,⟨(R u45 Z2330 45),Z6408,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3102 u108 108),Z6976,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u76 Z548 76),Z4572,(R Z7748 u108 108),(R u76 Z548 76)⟩,⟨(R u29 Z1506 29),Z5737,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3428,(R Z7120 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R u20 Z997 20),Z5104,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1812 u103 103),Z6010,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2778,Z6738,Z2778,Z2778⟩,⟨Z3715,Z7309,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4204 u15 15) u79 79),(R (R Z7539 u40 40) u108 108),(R u1 Z40 1)⟩,⟨Z1229,(R (R Z5297 u15 15) u79 79),Z1229,Z1229⟩,⟨Z2198,Z6224,Z2198,Z2198⟩,⟨Z3029,Z6869,Z3029,Z3029⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4432,(R Z7653 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨Z1414,Z5574,Z1414,Z1414⟩,⟨Z2382,Z6444,Z2382,Z2382⟩,⟨(R Z3206 u128 128),Z6997,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4664,(R Z7779 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5781,Z1553,Z1553⟩,⟨Z2575,(R Z6606 u40 40),Z2575,Z2575⟩,⟨Z3528,(R Z7150 u40 40),Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1076 93),Z5152,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1840 u40 40),Z6054,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 Z2872 120),Z6767,(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3761,(R Z7336 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4242 u15 15) u79 79),Z7569,Z88⟩,⟨Z1322,Z5432,Z1322,Z1322⟩,⟨Z2243,Z6272,Z2243,Z2243⟩,⟨Z3048,(R Z6909 u40 40),Z3048,Z3048⟩⟩,⟨⟨(R u8 Z365 8),Z4492,(R Z7690 u108 108),(R u8 Z365 8)⟩,⟨(R u76 Z1451 76),Z5610,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u80 Z2476 80),Z6480,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3270 64),Z7025,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4703,Z7835,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1627 u16 16),Z5860,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2613 113),Z6656,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3594,Z7215,Z3594,Z3594⟩⟩,⟨⟨Z1122,(R (R Z5212 u15 15) u79 79),Z1122,Z1122⟩,⟨(R Z1870 u108 108),Z6094,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2921 113),Z6806,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3830,(R Z7375 u40 40),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4330,Z7591,(R u65 Z127 65)⟩,⟨Z1357,Z5491,Z1357,Z1357⟩,⟨(R u109 Z2313 109),Z6368,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3064 64),Z6953,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R Z485 u12 12),Z4528,(R Z7714 u108 108),(R Z485 u12 12)⟩,⟨(R u93 Z1488 93),Z5660,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),Z6516,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,Z7098,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5060 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1736,Z5978,Z1736,Z1736⟩,⟨(R u49 Z2682 49),Z6713,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3647,(R Z7250 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z1154,(R (R Z5234 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R Z6138 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2973,Z6825,Z2973,Z2973⟩,⟨Z3877,Z7496,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4178,Z7520,(R u65 Z26 65)⟩,⟨Z1200,(R (R Z5265 u15 15) u79 79),Z1200,Z1200⟩,⟨Z2179,Z6192,Z2179,Z2179⟩,⟨Z2999,Z6853,Z2999,Z2999⟩⟩,⟨⟨Z244,Z4402,Z7638,Z244⟩,⟨Z1400,Z5539,Z1400,Z1400⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6416,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6982,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z593 76),Z4584,Z7754,(R u76 Z593 76)⟩,⟨(R u29 Z1510 29),Z5744,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),Z6564,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3454,Z7126,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z1001 20),Z5120,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1817 u103 103),Z6020,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u39 Z2806 39),Z6742,(R u39 Z2806 39),(R u39 Z2806 39)⟩,⟨Z3726,(R Z7313 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4211 u15 15) u79 79),(R Z7543 u40 40),(R u1 Z45 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5302 u15 15) u79 79),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2211,Z6244,Z2211,Z2211⟩,⟨Z3033,Z6876,Z3033,Z3033⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z4450,Z7657,(R u39 (R u8 Z304 8) 39)⟩,⟨Z1420,Z5579,Z1420,Z1420⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6456,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3211,Z7004,Z3211,Z3211⟩⟩,⟨⟨(R Z694 u16 16),Z4671,Z7794,(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z5788,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R Z6616 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3540,(R Z7155 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1088 93),Z5178,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R u120 Z2879 120),(R Z6772 u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩,⟨Z3765,(R Z7346 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4246 u15 15) u79 79),Z7573,(R u1 Z99 1)⟩,⟨Z1329,Z5454,Z1329,Z1329⟩,⟨Z2248,Z6282,Z2248,Z2248⟩,⟨Z3052,Z6919,Z3052,Z3052⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4502,Z7694,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R Z1461 u84 84),Z5635,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u49 Z2492 49),Z6488,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3277 64),Z7055,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z883,Z4722,Z883,Z883⟩,⟨(R u80 Z1646 80),Z5867,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2617 113),Z6664,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,(R Z7220 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z1133,(R (R Z5219 u15 15) u79 79),Z1133,Z1133⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u40 40),Z6116,(R (R u38 (R Z1945 u37 37) 38) u40 40),(R (R u38 (R Z1945 u37 37) 38) u40 40)⟩,⟨(R u113 Z2939 113),(R Z6810 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3848,(R Z7381 u108 108),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z139,Z4347,Z7599,Z139⟩,⟨Z1362,Z5496,Z1362,Z1362⟩,⟨(R u109 Z2317 109),Z6378,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3068,Z6960,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z497 76),Z4534,Z7721,(R u76 Z497 76)⟩,⟨(R u93 Z1492 93),Z5699,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),Z6528,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3392,Z7102,Z3392,Z3392⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5066 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1759 u102 102),Z5986,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2719 113),Z6721,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3671,(R Z7257 u40 40),Z3671,Z3671⟩⟩,⟨⟨Z1169,(R (R Z5242 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u109 Z2121 109),(R Z6144 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6830,Z2979,Z2979⟩,⟨Z3881,Z7502,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4124 u15 15) u79 79),Z7507,(R u1 Z9 1)⟩,⟨Z1179,(R (R Z5248 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2145,Z6156,Z2145,Z2145⟩,⟨Z2987,(R Z6840 u40 40),Z2987,Z2987⟩⟩,⟨⟨(R u20 (R u8 Z160 8) 20),Z4359,(R Z7614 u108 108),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1381,Z5502,Z1381,Z1381⟩,⟨(R u109 Z2322 109),Z6388,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,Z6966,Z3080,Z3080⟩⟩,⟨⟨Z510,Z4546,Z7735,Z510⟩,⟨(R u93 Z1497 93),Z5712,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),(R Z6541 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3412,(R Z7110 u40 40),Z3412,Z3412⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5072 u15 15) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R u38 Z2754 38),Z6726,(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3682,(R Z7269 u40 40),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4188,Z7526,(R u65 Z31 65)⟩,⟨(R u20 Z1206 20),(R (R Z5274 u15 15) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z2184 u108 108),(R Z6204 u40 40),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3020,(R Z6860 u40 40),Z3020,Z3020⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z4414,(R Z7645 u108 108),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1407,Z5546,Z1407,Z1407⟩,⟨(R u109 Z2356 109),Z6428,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6987,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4650,(R Z7770 u40 40),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1531 93),Z5752,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6580,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,Z7133,Z3495,Z3495⟩⟩,⟨⟨(R u20 Z1006 20),Z5138,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1826,Z6034,Z1826,Z1826⟩,⟨(R u120 Z2818 120),Z6752,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3735,Z7322,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4227 u15 15) u79 79),(R Z7550 u108 108),(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),(R (R Z5311 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,Z6254,Z2235,Z2235⟩,⟨Z3041,Z6891,Z3041,Z3041⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4464,(R Z7669 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u20 Z1431 20),Z5593,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2420 109),(R Z6466 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3259 u128 128),(R Z7014 u40 40),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z722,Z4687,(R (R Z7801 u40 40) u108 108),Z722⟩,⟨(R u93 Z1583 93),Z5845,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2590 49),(R Z6634 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3574,Z7202,Z3574,Z3574⟩⟩,⟨⟨Z1111,Z5186,Z1111,Z1111⟩,⟨Z1857,(R Z6076 u108 108),Z1857,Z1857⟩,⟨(R u120 Z2889 120),Z6796,(R u120 Z2889 120),(R u120 Z2889 120)⟩,⟨Z3799,Z7357,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4252 u15 15) u79 79),(R Z7580 u40 40),(R u1 Z104 1)⟩,⟨Z1347,Z5463,Z1347,Z1347⟩,⟨(R Z2264 u12 12),Z6350,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 Z3057 64),Z6946,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4511,Z7702,(R u65 Z441 65)⟩,⟨(R u29 Z1479 29),Z5646,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u49 Z2499 49),(R Z6502 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3318,Z7084,Z3318,Z3318⟩⟩,⟨⟨Z928,Z4728,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2660 120),Z6678,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3632,(R Z7231 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z1142,(R (R Z5224 u15 15) u79 79),Z1142,Z1142⟩,⟨(R u39 Z1996 39),Z6124,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2959,Z6818,Z2959,Z2959⟩,⟨Z3855,Z7489,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,Z7512,(R u65 Z19 65)⟩,⟨Z1186,(R (R Z5255 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2156,Z6172,Z2156,Z2156⟩,⟨Z2991,Z6844,Z2991,Z2991⟩⟩,⟨⟨Z194,Z4366,Z7621,Z194⟩,⟨Z1390,Z5516,Z1390,Z1390⟩,⟨(R u109 Z2326 109),Z6403,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6973,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z541 76),Z4551,(R Z7742 u40 40),(R u76 Z541 76)⟩,⟨(R u29 Z1503 29),Z5733,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3422,Z7116,Z3422,Z3422⟩⟩,⟨⟨(R u20 Z994 20),Z5097,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1800,(R Z6004 u108 108),Z1800,Z1800⟩,⟨(R u120 Z2771 120),Z6734,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3708,(R Z7275 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4200 u15 15) u79 79),Z7533,(R u1 Z36 1)⟩,⟨(R u20 (R u8 Z1213 8) 20),(R (R Z5293 u15 15) u79 79),(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R Z2188 u108 108),Z6214,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3024,(R Z6865 u108 108),Z3024,Z3024⟩⟩,⟨⟨(R Z294 u72 72),Z4422,Z7649,(R Z294 u72 72)⟩,⟨Z1411,Z5569,Z1411,Z1411⟩,⟨(R u109 Z2362 109),Z6436,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3183,(R Z6993 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4656,(R Z7776 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z5772,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),Z6592,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,(R (R Z7145 u40 40) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z1042,Z5147,Z1042,Z1042⟩,⟨Z1833,Z6048,Z1833,Z1833⟩,⟨(R u120 Z2867 120),(R Z6757 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3756,Z7332,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4234 u15 15) u79 79),Z7559,(R u65 Z70 65)⟩,⟨Z1307,Z5425,Z1307,Z1307⟩,⟨(R Z2239 u108 108),(R Z6266 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3045,Z6895,Z3045,Z3045⟩⟩,⟨⟨(R u8 Z354 8),Z4470,Z7680,(R u8 Z354 8)⟩,⟨(R u76 Z1445 76),Z5603,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u64 Z2447 64),Z6474,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨(R u64 Z3265 64),Z7022,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4698,(R Z7821 u108 108),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R Z1604 u79 79),Z5854,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2604 113),(R Z6644 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R Z7207 u40 40),Z3589,Z3589⟩⟩,⟨⟨Z1118,(R (R Z5209 u15 15) u79 79),Z1118,Z1118⟩,⟨(R Z1866 u108 108),Z6086,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2893,Z6800,Z2893,Z2893⟩,⟨Z3821,Z7364,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4322,Z7586,(R u65 Z118 65)⟩,⟨Z1354,Z5472,Z1354,Z1354⟩,⟨(R Z2268 u12 12),Z6358,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3061,Z6950,Z3061,Z3061⟩⟩,⟨⟨(R Z480 u12 12),Z4516,(R Z7707 u40 40),(R Z480 u12 12)⟩,⟨(R u93 Z1485 93),Z5653,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z6510,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,Z7095,Z3324,Z3324⟩⟩,⟨⟨(R Z933 u84 84),Z4732,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5968,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2671 120),Z6692,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3639,Z7242,Z3639,Z3639⟩⟩,⟨⟨Z1146,(R (R Z5230 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u120 Z2073 120),Z6132,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2969,(R Z6822 u108 108),Z2969,Z2969⟩,⟨Z3866,(R Z7493 u40 40),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,Z7516,(R u65 Z23 65)⟩,⟨Z1197,(R (R Z5261 u15 15) u79 79),Z1197,Z1197⟩,⟨Z2161,Z6186,Z2161,Z2161⟩,⟨Z2996,(R Z6849 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z227 65),Z4378,(R Z7635 u40 40),(R u65 Z227 65)⟩,⟨Z1394,Z5535,Z1394,Z1394⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6410,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6977,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z554,Z4578,(R Z7749 u108 108),Z554⟩,⟨(R u29 Z1507 29),Z5738,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z6556,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3430,(R Z7121 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u20 Z998 20),Z5110,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1813 u103 103),Z6012,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2785 u102 102),Z6739,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3716,Z7310,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4206 u15 15) u79 79),(R Z7540 u40 40),(R u1 Z42 1)⟩,⟨(R u120 Z1231 120),(R (R Z5298 u15 15) u79 79),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2199,Z6226,Z2199,Z2199⟩,⟨Z3030,Z6870,Z3030,Z3030⟩⟩,⟨⟨(R Z298 u102 102),Z4442,Z7654,(R Z298 u102 102)⟩,⟨(R u20 Z1415 20),Z5575,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2383 45),Z6450,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3207 u128 128),(R Z7001 u40 40),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z671,Z4666,Z7782,Z671⟩,⟨(R u29 Z1554 29),Z5782,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R Z6608 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3531,(R Z7152 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1077 93),Z5173,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1844 u40 40),Z6058,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u120 Z2873 120),Z6769,(R u120 Z2873 120),(R u120 Z2873 120)⟩,⟨Z3762,Z7341,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4243 u15 15) u79 79),(R Z7570 u40 40),(R u1 Z90 1)⟩,⟨Z1323,Z5437,Z1323,Z1323⟩,⟨Z2244,Z6274,Z2244,Z2244⟩,⟨Z3049,(R Z6910 u108 108),Z3049,Z3049⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4494,Z7691,(R (R u8 Z374 8) u16 16)⟩,⟨Z1452,Z5611,Z1452,Z1452⟩,⟨(R (R Z2482 u108 108) u128 128),Z6482,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3271 64),Z7029,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4706,Z7840,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1638 80),Z5861,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2614 113),Z6658,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3595,Z7216,Z3595,Z3595⟩⟩,⟨⟨Z1124,(R (R Z5215 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u109 Z1917 109),Z6102,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2927 113),Z6807,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3833,(R Z7377 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4332,Z7592,(R u65 Z128 65)⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R Z6370 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3065 64),Z6954,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4530,(R Z7715 u108 108),(R u76 Z488 76)⟩,⟨(R u93 Z1489 93),Z5690,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),Z6518,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,(R Z7099 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z962,(R (R Z5061 u15 15) u79 79),Z962,Z962⟩,⟨Z1752,Z5980,Z1752,Z1752⟩,⟨(R u113 Z2708 113),Z6715,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3649,Z7251,Z3649,Z3649⟩⟩,⟨⟨Z1155,(R (R Z5236 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u109 Z2110 109),(R Z6140 u40 40),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,Z6826,Z2975,Z2975⟩,⟨Z3878,Z7498,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4180,Z7522,(R u65 Z27 65)⟩,⟨Z1201,(R (R Z5266 u15 15) u79 79),Z1201,Z1201⟩,⟨Z2180,Z6194,Z2180,Z2180⟩,⟨Z3005,Z6854,Z3005,Z3005⟩⟩,⟨⟨Z247,Z4403,Z7640,Z247⟩,⟨Z1401,Z5540,Z1401,Z1401⟩,⟨(R u45 Z2336 45),(R Z6420 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6983,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4586,Z7756,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1527 93),Z5745,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R Z6572 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,Z7128,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z1002 20),Z5122,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1818,Z6022,Z1818,Z1818⟩,⟨(R u39 Z2807 39),Z6743,(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3729,Z7314,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4212 u15 15) u79 79),(R Z7544 u40 40),(R u65 Z62 65)⟩,⟨Z1254,(R (R Z5304 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2229,Z6246,Z2229,Z2229⟩,⟨Z3034,Z6887,Z3034,Z3034⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4452,Z7658,(R u39 (R u8 Z310 8) 39)⟩,⟨(R u20 Z1422 20),Z5580,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2394 45),Z6458,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3216 64),Z7006,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4675,(R (R Z7797 u40 40) u108 108),(R Z695 u16 16)⟩,⟨(R u29 Z1566 29),Z5840,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),(R Z6620 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3543,Z7160,Z3543,Z3543⟩⟩,⟨⟨Z1091,Z5180,Z1091,Z1091⟩,⟨Z1850,Z6068,Z1850,Z1850⟩,⟨(R u120 Z2882 120),Z6773,(R u120 Z2882 120),(R u120 Z2882 120)⟩,⟨Z3767,Z7347,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4247 u15 15) u79 79),Z7575,(R u1 Z100 1)⟩,⟨Z1330,Z5457,Z1330,Z1330⟩,⟨Z2250,Z6284,Z2250,Z2250⟩,⟨(R u64 Z3053 64),Z6920,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4504,Z7695,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u29 Z1470 29),Z5640,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2493 49),Z6494,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3280 64),Z7056,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4723,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u80 Z1649 80),Z5868,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2628,Z6666,Z2628,Z2628⟩,⟨Z3617,Z7221,Z3617,Z3617⟩⟩,⟨⟨Z1134,(R (R Z5220 u15 15) u79 79),Z1134,Z1134⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u40 40),Z6118,(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40)⟩,⟨Z2942,(R Z6811 u108 108),Z2942,Z2942⟩,⟨Z3850,Z7383,Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z141,Z4350,(R (R Z7605 u40 40) u108 108),Z141⟩,⟨Z1368,Z5497,Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z6380,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3069 64),Z6962,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u76 Z498 76),Z4535,Z7725,(R u76 Z498 76)⟩,⟨(R u93 Z1493 93),Z5701,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),Z6534,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3393,Z7105,Z3393,Z3393⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5067 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1760 u102 102),Z5988,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2720 113),Z6722,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3672,(R Z7258 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z1170,(R (R Z5244 u15 15) u79 79),Z1170,Z1170⟩,⟨(R u109 Z2122 109),Z6146,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2983,(R Z6831 u40 40),Z2983,Z2983⟩,⟨Z3884,Z7503,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4130,Z7508,(R u1 Z15 1)⟩,⟨Z1180,(R (R Z5251 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2150,Z6158,Z2150,Z2150⟩,⟨Z2988,(R Z6841 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z176 76),Z4360,(R Z7616 u108 108),(R u76 Z176 76)⟩,⟨Z1382,Z5506,Z1382,Z1382⟩,⟨(R u109 Z2323 109),Z6394,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,Z6969,Z3082,Z3082⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4547,Z7736,(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1499 93),Z5714,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R Z6542 u108 108),Z2522,Z2522⟩,⟨Z3413,(R Z7111 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u20 Z991 20),Z5088,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u39 Z1770 39),(R Z5998 u40 40),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2756 u56 56),Z6728,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3684,(R Z7272 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4194 u15 15) u79 79),Z7527,(R u65 Z32 65)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (R Z5275 u15 15) u79 79),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R Z2185 u108 108),(R Z6208 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3021,(R Z6861 u40 40),Z3021,Z3021⟩⟩,⟨⟨(R u38 Z267 38),Z4416,Z7646,(R u38 Z267 38)⟩,⟨Z1408,Z5549,Z1408,Z1408⟩,⟨(R u109 Z2358 109),Z6430,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z6989,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z605 76),Z4651,(R Z7771 u40 40),(R u76 Z605 76)⟩,⟨(R u93 Z1532 93),Z5768,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),Z6582,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,(R Z7137 u40 40),Z3496,Z3496⟩⟩,⟨⟨(R u20 Z1007 20),Z5141,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1827,Z6036,Z1827,Z1827⟩,⟨(R u120 Z2820 120),Z6753,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3737,(R Z7324 u40 40),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4228 u15 15) u79 79),Z7552,(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),Z6256,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3042,Z6892,Z3042,Z3042⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4466,(R Z7670 u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1440,Z5596,Z1440,Z1440⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6468 u108 108),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R Z3260 u128 128),(R Z7016 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4688,(R Z7810 u40 40),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1590 93),Z5850,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R Z6636 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3575,Z7203,Z3575,Z3575⟩⟩,⟨⟨Z1114,Z5190,Z1114,Z1114⟩,⟨Z1860,Z6078,Z1860,Z1860⟩,⟨(R (R u120 Z2890 120) u128 128),Z6797,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,⟨Z3813,Z7358,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R Z7581 u108 108),(R u65 Z115 65)⟩,⟨Z1348,Z5466,Z1348,Z1348⟩,⟨(R Z2265 u12 12),Z6352,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u64 Z3058 64),Z6947,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z455,Z4512,Z7703,Z455⟩,⟨(R u29 Z1480 29),Z5650,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u49 Z2505 49),(R Z6504 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z7085,Z3319,Z3319⟩⟩,⟨⟨(R Z930 u84 84),Z4729,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5962,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2662,Z6680,Z2662,Z2662⟩,⟨Z3633,Z7238,Z3633,Z3633⟩⟩,⟨⟨Z1143,(R (R Z5225 u15 15) u79 79),Z1143,Z1143⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u40 40),Z6126,(R (R u39 (R Z1998 u37 37) 39) u40 40),(R (R u39 (R Z1998 u37 37) 39) u40 40)⟩,⟨Z2962,Z6819,Z2962,Z2962⟩,⟨Z3856,Z7490,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4146,Z7513,(R u65 Z20 65)⟩,⟨Z1193,(R (R Z5256 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2157,Z6178,Z2157,Z2157⟩,⟨Z2993,Z6845,Z2993,Z2993⟩⟩,⟨⟨(R u1 Z195 1),Z4367,Z7625,(R u1 Z195 1)⟩,⟨Z1391,Z5526,Z1391,Z1391⟩,⟨(R u109 Z2328 109),Z6404,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u128 128),(R Z6974 u40 40),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u76 Z542 76),Z4552,(R Z7743 u40 40),(R u76 Z542 76)⟩,⟨(R u29 Z1504 29),Z5735,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3424,Z7118,Z3424,Z3424⟩⟩,⟨⟨(R u20 Z995 20),Z5099,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1801,Z6006,Z1801,Z1801⟩,⟨(R u120 Z2773 120),Z6735,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3710,Z7285,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4202 u15 15) u79 79),Z7534,(R u1 Z37 1)⟩,⟨(R u8 Z1215 8),(R (R Z5295 u15 15) u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2189,Z6216,Z2189,Z2189⟩,⟨Z3026,(R Z6866 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4426,Z7650,(R (R Z295 u72 72) u102 102)⟩,⟨Z1412,Z5571,Z1412,Z1412⟩,⟨(R u109 Z2365 109),Z6438,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3202,(R Z6994 u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4662,(R Z7777 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5774,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2558 113),Z6596,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,(R Z7146 u40 40),Z3506,Z3506⟩⟩,⟨⟨(R u29 Z1044 29),Z5150,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z6050,Z1834,Z1834⟩,⟨(R u120 Z2869 120),Z6758,(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3758,Z7333,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4235 u15 15) u79 79),Z7567,(R u65 Z71 65)⟩,⟨Z1315,Z5426,Z1315,Z1315⟩,⟨(R Z2240 u108 108),(R Z6268 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3046,Z6905,Z3046,Z3046⟩⟩,⟨⟨(R u8 Z356 8),Z4471,Z7688,(R u8 Z356 8)⟩,⟨Z1446,Z5605,Z1446,Z1446⟩,⟨(R (R Z2457 u16 16) u40 40),Z6476,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u64 Z3267 64),Z7023,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4699,(R Z7825 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5855,Z1606,Z1606⟩,⟨(R u113 Z2605 113),(R Z6648 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R Z7208 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z1119,(R (R Z5210 u15 15) u79 79),Z1119,Z1119⟩,⟨(R Z1868 u108 108),Z6090,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2895 49),Z6801,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3823,Z7367,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4326,Z7588,(R u65 Z125 65)⟩,⟨Z1355,Z5488,Z1355,Z1355⟩,⟨(R u45 Z2300 45),Z6362,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3062,(R Z6951 u40 40),Z3062,Z3062⟩⟩,⟨⟨(R Z482 u12 12),Z4526,(R Z7712 u108 108),(R Z482 u12 12)⟩,⟨(R u93 Z1486 93),Z5656,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),Z6512,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z7096,Z3325,Z3325⟩⟩,⟨⟨Z934,(R (R Z5058 u15 15) u79 79),Z934,Z934⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R Z2678 u84 84),Z6696,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3642,Z7248,Z3642,Z3642⟩⟩,⟨⟨Z1147,(R (R Z5232 u15 15) u79 79),Z1147,Z1147⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6133,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2970,Z6823,Z2970,Z2970⟩,⟨Z3868,(R Z7494 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4170,Z7517,(R u65 Z24 65)⟩,⟨Z1198,(R (R Z5262 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2170,Z6188,Z2170,Z2170⟩,⟨Z2997,Z6850,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z232 65),Z4384,(R Z7636 u108 108),(R u65 Z232 65)⟩,⟨Z1395,Z5536,Z1395,Z1395⟩,⟨(R u45 Z2332 45),Z6412,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6979,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z564 u79 79),Z4579,(R Z7750 u108 108),(R Z564 u79 79)⟩,⟨(R u29 Z1508 29),Z5740,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z6560,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,Z7122,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z999 20),Z5112,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1814 u103 103),Z6016,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2787,(R Z6740 u40 40),Z2787,Z2787⟩,⟨Z3718,Z7311,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4208 u15 15) u79 79),(R Z7541 u40 40),(R u1 Z43 1)⟩,⟨(R u120 Z1236 120),(R (R Z5300 u15 15) u79 79),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2209,Z6238,Z2209,Z2209⟩,⟨Z3031,Z6871,Z3031,Z3031⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4443,Z7655,(R (R Z299 u72 72) u102 102)⟩,⟨Z1417,Z5576,Z1417,Z1417⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6452,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3208 u128 128),(R Z7002 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4667,Z7785,(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),Z5786,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),(R Z6610 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3533,(R Z7153 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u93 Z1082 93),Z5176,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z6060,Z1845,Z1845⟩,⟨(R u120 Z2876 120),Z6770,(R u120 Z2876 120),(R u120 Z2876 120)⟩,⟨Z3763,Z7343,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4244 u15 15) u79 79),(R Z7571 u108 108),(R u1 Z91 1)⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨Z2245,Z6276,Z2245,Z2245⟩,⟨Z3050,Z6911,Z3050,Z3050⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4495,Z7692,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u76 Z1455 76),Z5612,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2490 49),Z6484,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3274 64),Z7034,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4707,Z7844,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1640 80),Z5862,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2615 113),Z6660,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3613,Z7217,Z3613,Z3613⟩⟩,⟨⟨Z1127,(R (R Z5216 u15 15) u79 79),Z1127,Z1127⟩,⟨(R (R Z1920 u102 102) u103 103),Z6108,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2933 113),Z6808,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3843,(R Z7379 u108 108),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4342,Z7593,(R u65 Z129 65)⟩,⟨Z1359,Z5493,Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R Z6372 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3066,Z6956,Z3066,Z3066⟩⟩,⟨⟨Z495,Z4531,(R Z7716 u108 108),Z495⟩,⟨(R u93 Z1490 93),Z5695,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,(R Z7100 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z979,(R (R Z5062 u15 15) u79 79),Z979,Z979⟩,⟨Z1753,Z5982,Z1753,Z1753⟩,⟨(R u113 Z2713 113),Z6718,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3651,Z7252,Z3651,Z3651⟩⟩,⟨⟨Z1158,(R (R Z5237 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u109 Z2115 109),(R Z6141 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2976,Z6827,Z2976,Z2976⟩,⟨Z3879,Z7499,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4182,(R Z7523 u40 40),(R u65 Z28 65)⟩,⟨(R u20 Z1202 20),(R (R Z5267 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2181,Z6196,Z2181,Z2181⟩,⟨Z3006,(R (R Z6856 u40 40) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u8 Z249 8),Z4404,Z7641,(R u8 Z249 8)⟩,⟨Z1403,Z5541,Z1403,Z1403⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z6422 u108 108),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6984 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4587,Z7760,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1528 93),Z5746,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R Z6574 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,(R Z7129 u40 40),Z3456,Z3456⟩⟩,⟨⟨(R u20 Z1003 20),Z5126,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1820,Z6024,Z1820,Z1820⟩,⟨(R Z2809 u56 56),Z6744,(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3730,Z7318,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4215 u15 15) u79 79),(R Z7546 u108 108),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,Z6248,Z2230,Z2230⟩,⟨Z3035,Z6888,Z3035,Z3035⟩⟩,⟨⟨(R u39 Z316 39),Z4458,(R (R Z7660 u40 40) u108 108),(R u39 Z316 39)⟩,⟨(R u20 Z1424 20),Z5584,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6460,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3237,(R (R Z7009 u40 40) u108 108),Z3237,Z3237⟩⟩,⟨⟨Z696,Z4676,(R (R Z7798 u40 40) u108 108),Z696⟩,⟨(R u29 Z1568 29),Z5841,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),(R Z6624 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3564,Z7165,Z3564,Z3564⟩⟩,⟨⟨Z1095,Z5182,Z1095,Z1095⟩,⟨Z1851,(R Z6070 u40 40),Z1851,Z1851⟩,⟨(R u120 Z2885 120),Z6793,(R u120 Z2885 120),(R u120 Z2885 120)⟩,⟨Z3773,Z7351,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4248 u15 15) u79 79),Z7576,(R u1 Z101 1)⟩,⟨Z1335,Z5458,Z1335,Z1335⟩,⟨Z2253,Z6286,Z2253,Z2253⟩,⟨Z3054,Z6921,Z3054,Z3054⟩⟩,⟨⟨(R u1 Z408 1),Z4506,(R Z7697 u40 40),(R u1 Z408 1)⟩,⟨(R u29 Z1472 29),Z5642,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2494 49),Z6496,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3283 64),(R Z7060 u40 40),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z908,Z4724,Z908,Z908⟩,⟨(R Z1654 u128 128),Z5872,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u20 Z2648 20),Z6668,(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3618,Z7227,Z3618,Z3618⟩⟩,⟨⟨Z1135,(R (R Z5221 u15 15) u79 79),Z1135,Z1135⟩,⟨(R (R u38 (R Z1947 u37 37) 38) u40 40),Z6119,(R (R u38 (R Z1947 u37 37) 38) u40 40),(R (R u38 (R Z1947 u37 37) 38) u40 40)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩,⟨Z3852,Z7386,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),Z4351,(R Z7606 u40 40),(R u20 (R u8 Z147 8) 20)⟩,⟨Z1369,Z5498,Z1369,Z1369⟩,⟨(R u109 Z2319 109),Z6382,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3070 64),(R Z6963 u40 40),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4542,Z7730,(R u76 Z499 76)⟩,⟨(R u93 Z1494 93),Z5705,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),Z6536,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3395,Z7107,Z3395,Z3395⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5068 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1761 u102 102),Z5990,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2731,(R Z6723 u40 40),Z2731,Z2731⟩,⟨Z3675,Z7259,Z3675,Z3675⟩⟩,⟨⟨Z1172,(R (R Z5245 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2133,Z6148,Z2133,Z2133⟩,⟨Z2984,(R Z6832 u108 108),Z2984,Z2984⟩,⟨Z3888,(R Z7504 u40 40),Z3888,Z3888⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33639 ok33639)
