import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s33328 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 57349) (lf 57349)) (node (lf 1253401) (lf 1008922875703066708) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 8264961095818015064110) (lf 516147) (lf 516147)) (node (lf 12987084341976450695248) (lf 135249326424076) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119098552453) (lf 7822320286348798918672) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441906352) (lf 882790748243132424) (lf 140750441906352) (lf 140750441906352)) (node (lf 7986864231) (lf 91270471270436) (lf 7986864231) (lf 7986864231))) (node (node (lf 25839664226315) (lf 878296495538143256) (lf 25839664226315) (lf 25839664226315)) (node (lf 90671650296583557193433100) (lf 7895918118056491204636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560226109437932765320) (lf 13288824902) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1675403390463279156) (lf 16376332404) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 29139004497941) (lf 783720904101576748) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 7822284265248361283614) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 127557845606504) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 1044953874094161990) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 118757524684936) (lf 6420151563962208682000) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362575925) (lf 7896026217641687826484) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 14496677902) (lf 827459) (lf 827459))) (node (node (lf 84122371432581) (lf 3244399) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218610196615) (lf 85772107743256) (lf 96218610196615) (lf 96218610196615)) (node (lf 14295801989) (lf 882790748511567884) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 14496874534) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745239183) (lf 92369916755996) (lf 11745239183) (lf 11745239183)) (node (lf 8707709974640019669132) (lf 94568469331996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845521) (lf 882795697320525860) (lf 16040845521) (lf 16040845521)) (node (lf 2023543) (lf 792723698129174564) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 900815593925050414) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 819750800967778350) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 81372987424776) (lf 135804116066455) (lf 135804116066455)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (node (lf 86321998758028) (lf 6346391609265000529936) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 96766955749396) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 128104984289447) (lf 7822194189957278826520) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453701) (lf 891797947900542990) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 140749300564016) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 13087506460) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015240155279) (lf 100066027552796) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712273) (lf 1107976778201088038) (lf 1712273) (lf 1712273)) (node (lf 17249001689) (lf 1062968270456193062) (lf 17249001689) (lf 17249001689))) (node (node (lf 30238650343447) (lf 12080144436) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 14228455508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368537) (lf 130851011411976) (lf 14564368537) (lf 14564368537)) (lf 3375385))) (node (node (node (lf 1543626759) (lf 3473749) (lf 1543626759) (lf 1543626759)) (node (lf 319523) (lf 94567664025616) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 117660629778496) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 96767089967126) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940491) (lf 810737552788455440) (lf 9731940491) (lf 9731940491)) (node (lf 11745468587) (lf 7896071238244798824472) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 10403102742) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927727) (lf 135253084520516) (lf 7449927727) (lf 7449927727))) (node (node (lf 936828446616682632) (lf 10603749406) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318524526761) (lf 6420241643651337650206) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544200348022960848916) (lf 118760410406980) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17181868220) (lf 9445840948013237714992) (lf 17181868220) (lf 17181868220))) (node (node (lf 100615582834823) (lf 963877535526600768) (lf 100615582834823) (lf 100615582834823)) (node (lf 855784546461073558) (lf 8264961094718503436332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321693) (lf 1062968268442927112) (lf 6510321693) (lf 6510321693)) (lf 3178789)))) (node (node (node (node (lf 548871) (lf 3211569) (lf 548871) (lf 548871)) (node (lf 31337759285257) (lf 14228676692) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 8265006131814288850990) (lf 1564861) (lf 1564861)) (node (lf 1585337444088922192) (lf 7674638245168773726220) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 40133852274697) (lf 3309923) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229502117) (lf 123154966773776) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 1044920334828765192) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 108862657576996) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 864780748853870616) (lf 25840603750411) (lf 25840603750411)) (node (lf 90673421238057828838834188) (lf 819747501627588636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1486246156182241290) (lf 15570526312) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 2007283) (lf 135255500439656) (lf 2007283) (lf 2007283))) (node (node (lf 46731190509573) (lf 864785690750451747) (lf 46731190509573) (lf 46731190509573)) (node (lf 7717937171) (lf 109961766567966) (lf 7717937171) (lf 7717937171)) (node (lf 12618104422856248672326) (lf 1071984265065775208) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260675) (lf 1071984269159415912) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 253979) (lf 7379382255796850196496) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 8265006135112823734324) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 135249460641806) (lf 942187) (lf 942187))) (node (node (lf 110512261111941) (lf 3482023) (lf 110512261111941) (lf 110512261111941)) (node (lf 127004935774343) (lf 8264852997332330070040) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027664485213765386246) (lf 1044920335097200652) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1621353597059760200) (lf 135251071254566) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911367) (lf 819740898585133084) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060967) (lf 7895990175650529263644) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040648847) (lf 1062939682415673380) (lf 16040648847) (lf 16040648847)) (node (lf 7986667575) (lf 972885282657959972) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 11677319203) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987297813) (lf 954862088324022324) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 7305577260705321746440) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 1302559) (lf 7379409277394614468624) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 7896161326730020814902) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 114359142055956) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 128104447385737) (lf 7084333434206809341976) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 1062934733740933134) (lf 44535120453641) (lf 44535120453641)) (node (lf 200118431989860) (lf 1769528) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 10035244958226898321416) (lf 783715955963707422) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7010555477762724118670) (lf 105563585773596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027399313) (lf 891809493645049904) (lf 14027399313) (lf 14027399313)) (node (lf 16443580633) (lf 1153040263003766822) (lf 16443580633) (lf 16443580633))) (node (node (lf 47830836371475) (lf 900819991971561526) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772698647) (lf 7822203208151649861676) (lf 31339772698647) (lf 31339772698647)) (node (lf 8265118743802991411352) (lf 972874285662470152) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3375389))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 1368227) (lf 7822203192758487072784) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 123158724870216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 14496743446) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772016811) (lf 109961363914776) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 118757658902550) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407344877742) (lf 127556637229126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 936845489248239752) (lf 95668787241006) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524493969) (lf 8264916051025648255006) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509764628) (lf 1107993270875504708) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1720445434319454302) (lf 130856380121144) (lf 1720445434319454302) (lf 1720445434319454302))) (node (node (lf 118208171532435) (lf 12885426211) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974220062870) (lf 7896071249239915102252) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794719) (lf 6493893502061884063756) (lf 794719) (lf 794719)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 7896161322331974303790) (lf 1564851) (lf 1564851)) (node (lf 141302345490641) (lf 82472901722126) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9740205143286557491204) (lf 3260777) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526037914533249156) (lf 6420169582758764707864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 698136016963354636) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879765196810) (lf 954852741401444376) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 97318390243469) (lf 6420241642551826022428) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906414733) (lf 16375832692) (lf 15906414733) (lf 15906414733)) (node (lf 2007269) (lf 140753327095916) (lf 2007269) (lf 2007269))) (node (node (lf 99516071190675) (lf 900827139401121836) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 8265105202209998159902) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 76974940848136) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 1153051261475487852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 1269907) (lf 6346382602065745772560) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 7896161325630509187124) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 7674638246268285353998) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 3277173) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707362447522) (lf 954855490180513816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430052551) (lf 1107970729880502284) (lf 14430052551) (lf 14430052551)) (node (lf 15638257865) (lf 108863462883376) (lf 15638257865) (lf 15638257865))) (node (node (lf 6420178585566483398790) (lf 954852741669879836) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 7822230220953321111580) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855843971214) (lf 792724804284579878) (lf 130855843971214) (lf 130855843971214)) (node (lf 16577781975) (lf 1108004266595762212) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822122132367603810436) (lf 819754099167117364) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025196665124454420) (lf 1008906383364194358) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441764505) (lf 91268592222216) (lf 119311441764505) (lf 119311441764505)) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 783718703803252752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 117659958689846) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 134150351650836) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559947) (lf 1335363) (lf 15944059559947) (lf 15944059559947)) (node (lf 8560081976655523119240) (lf 7084360455804573614104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 10403086356) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941739) (lf 16375513144) (lf 1941739) (lf 1941739))) (node (node (lf 114908697059469) (lf 900809546275553310) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959783715618958) (lf 8265096193911231774748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309199059) (lf 1071953478740197424) (lf 16309199059) (lf 16309199059)) (node (lf 135256306680024) (lf 972885283463266352) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 84022336846697872777953286) (lf 1008906378532118582) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633258023) (lf 7084360466799689891884) (lf 65424633258023) (lf 65424633258023)) (node (lf 778323) (lf 8560172030501967134728) (lf 778323) (lf 778323)) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 29140078338053) (lf 7822230214356251344912) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705568816) (lf 123159664394326) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443547845) (lf 6494001593950499291158) (lf 16443547845) (lf 16443547845))) (node (node (lf 11611021453) (lf 1008885487811190800) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131661) (lf 117657945423896) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 11141341222) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577896691) (lf 140750776959046) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 109962438402120) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 95668115193886) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1044943975603830854) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105473) (lf 8560226106682844512324) (lf 2105473) (lf 2105473))) (node (node (lf 118209782210711) (lf 954873083104755784) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 109962706092076) (lf 35737953558553) (lf 35737953558553)) (node (lf 778271) (lf 972859992279531532) (lf 778271) (lf 778271)) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 84122707067016) (lf 15033983072) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466523) (lf 117659421818926) (lf 1466523) (lf 1466523)) (node (lf 140752589668560) (lf 9529917454) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 92918464454791) (lf 3244397) (lf 92918464454791) (lf 92918464454791)) (node (lf 10847144912193109418018) (lf 7379400274593406222360) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 738675560435449868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 11140530214) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 13087473688) (lf 96216999387271) (lf 96216999387271)) (node (lf 6936768500368374268044) (lf 7379472334386467536924) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15839297676) (lf 17181139072) (lf 15839297676) (lf 15839297676)) (node (lf 16443416757) (lf 135256305746036) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136283283) (lf 11544059948) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 810742502201393196) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 78074452492296) (lf 119311441649815) (lf 119311441649815)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 10478164980977407000588) (lf 7084252365015470014480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548469) (lf 117659824472116) (lf 1548469) (lf 1548469)) (node (lf 1876131) (lf 1108004265119367182) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 6641602569237720039448) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430036103) (lf 747682759824424974) (lf 14430036103) (lf 14430036103)) (node (lf 1049465172316979368) (lf 129754184122416) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44531361898509) (lf 1008892084880957468) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510351) (lf 7084369465202851627036) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750363153) (lf 118758397141030) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001717) (lf 9076590809066900946982) (lf 17249001717) (lf 17249001717))) (node (node (lf 7822230220957885309060) (lf 954862082686738484) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 846776247694688404) (lf 12886278208) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272277) (lf 108860778528776) (lf 15101272277) (lf 15101272277)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 999903581552459918) (lf 6641602564839673528336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 7896161332227578953792) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 972874286467776532) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887580933094851559428) (lf 774708755769425936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 7822239225953552613400) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 936833944576983060) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 114362363281476) (lf 15906676909) (lf 15906676909))) (node (node (lf 114908697043081) (lf 963877533244899358) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189365777) (lf 123155772080156) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929188018558074372242) (lf 14496784440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248919741) (lf 1098997068146311216) (lf 17248919741) (lf 17248919741))) (node (node (lf 118207768879251) (lf 900827140743299136) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 8264952087519248678956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 8560181037701221892104) (lf 1826971) (lf 1826971)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 7822239221555506102288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151792) (lf 10402988040) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449944167) (lf 9002803823975835500566) (lf 7449944167) (lf 7449944167))) (node (node (lf 11611119757) (lf 878287699444989976) (lf 11611119757) (lf 11611119757)) (node (lf 59926672416805) (lf 6641539521041959993372) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 1269816) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108019665060905138) (lf 134154378182736) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1220629) (lf 123156577935456) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 98966650126366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704470204565) (lf 118761215713360) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105537) (lf 1098997069488488516) (lf 2105537) (lf 2105537))) (node (node (lf 7896026205551489900690) (lf 13423108168) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1405158271937314840) (lf 8264952088618760306734) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827031) (lf 108861046964236) (lf 1827031) (lf 1827031)) (lf 3375405))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 90117) (lf 90117)) (node (lf 13745439023113) (lf 1008922871206674499) (lf 13745439023113) (lf 13745439023113)) (node (lf 516139) (lf 100067235512366) (lf 516139) (lf 516139)) (node (lf 1585320401457348688) (lf 140746884644876) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 8265042144118633463824) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 891797947497889800) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 96768029491236) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204103) (lf 810737553325326360) (lf 17043571204103) (lf 17043571204103)) (node (lf 90673421238059478307651620) (lf 8264852999531353325596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262138234951729288) (lf 13959913552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1675403390463148084) (lf 16510550134) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 46731190542357) (lf 878297596391964716) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 7896071241543333707806) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070629994644) (lf 130856380489838) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195139) (lf 1062968272603676742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 118757524668552) (lf 6641512492847125954576) (lf 118757524668552) (lf 118757524668552)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 127552879132686) (lf 827427) (lf 827427))) (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005338443943) (lf 6346391613663047041048) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 891797947766325260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 774708756574732316) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 7084333436405832597532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966988943) (lf 891802896575283236) (lf 14966988943) (lf 14966988943)) (node (lf 7986896983) (lf 972874287541518372) (lf 7986896983) (lf 7986896983))) (node (node (lf 117108257235077) (lf 963865988708352046) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638464533) (lf 900815594260594734) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 6051198663690790535176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 103364630364308) (lf 6420178585559972954128) (lf 103364630364308) (lf 103364630364308)) (node (lf 4362592311) (lf 105565330604086) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 9932570644) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 128104447402121) (lf 8264916047727113371672) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 936833944174329870) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 13153894456) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 92369916772382) (lf 44531361882121) (lf 44531361882121)) (node (lf 131404458762415) (lf 7822284264148849655836) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101206729) (lf 1153012774474874918) (lf 15101206729) (lf 15101206729)) (node (lf 16577798361) (lf 1071975469710950438) (lf 16577798361) (lf 16577798361))) (node (node (lf 47830836387863) (lf 13087703092) (lf 47830836387863) (lf 47830836387863)) (node (lf 1098981675319459988) (lf 14362673238) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101272265) (lf 135249057988616) (lf 15101272265) (lf 15101272265)) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 352291) (lf 6641611572038928285712) (lf 352291) (lf 352291)) (node (lf 864796144030826654) (lf 123158187999296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906709733) (lf 10066788374) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 819744752043212816) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234443) (lf 8265006119719660945432) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 747682760361295894) (lf 128107668906183) (lf 128107668906183)) (node (lf 1648378493627318318) (lf 140750642741316) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7674638247921714299016) (lf 13087522846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751783085) (lf 6641602572536254922782) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879316) (lf 1044942876092203076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17181802684) (lf 891820483057057848) (lf 17181802684) (lf 17181802684))) (node (node (lf 118207768879239) (lf 1008911880586788928) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107989974220161190) (lf 100067101294636) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820701) (lf 1071975467697684488) (lf 6241820701) (lf 6241820701)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 1261021641035644936) (lf 14362001443) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 1585337444088905808) (lf 972874285930905612) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 9739988966106397196292) (lf 3342691) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6641602578041397330052) (lf 5829873772398985314328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 1071941932593037320) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 114360215797796) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750407) (lf 878307490654584856) (lf 25840603750407) (lf 25840603750407)) (node (lf 90673421238059478307602444) (lf 864783497901375516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906513093) (lf 15838961772) (lf 15906513093) (lf 15906513093)) (node (lf 16443662549) (lf 140753058660456) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801187861) (lf 864785697394393132) (lf 46732801187861) (lf 46732801187861)) (node (lf 92487031301390908245950482) (lf 7896161313535881281566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12617996332616565440534) (lf 1099005862830047336) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3285391) (lf 1099005866923688040) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 221203) (lf 7822104113566684741648) (lf 221203) (lf 221203)) (node (lf 4094009373) (lf 105565196386356) (lf 4094009373) (lf 4094009373)) (node (lf 876611) (lf 140747018862606) (lf 876611) (lf 876611))) (node (node (lf 92919001391241) (lf 3178869) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059360903) (lf 86871619387416) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 1062934733606715404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621353597059760200) (lf 140748629475366) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480967) (lf 864780749122306076) (lf 10671480967) (lf 10671480967)) (node (lf 61026184060943) (lf 95667980976156) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845455) (lf 1071946881670430756) (lf 16040845455) (lf 16040845455)) (node (lf 13798700558169410289718) (lf 1062968270321975332) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136348821) (lf 11678277678) (lf 117110136348821) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 1008905283852566580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 8559955857719852957704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293453))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 10551816850382935736334) (lf 7822131135164449013776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 8265096208204882935862) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 14496727060) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289417) (lf 7895990173451506008088) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259986953) (lf 1071941932995690510) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639370194860933164) (lf 15570108472) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10035389090457605734408) (lf 810737553727979550) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959783715651750) (lf 7822320292945868685340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 936845489918836784) (lf 1728595) (lf 1728595)) (node (lf 17248887001) (lf 118759067418672) (lf 17248887001) (lf 17248887001))) (node (node (lf 30238650327047) (lf 954863182198366262) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508519) (lf 8264925065921484406828) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 1098953083654176776) (lf 778333) (lf 778333)) (lf 3391773))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 95667175669776) (lf 1400995) (lf 1400995)) (node (lf 96718788228421268288241712) (lf 8265105231896812109908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443613413) (lf 130851950936086) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940485) (lf 954852740864573456) (lf 9731940485) (lf 9731940485)) (node (lf 8633859947400709554314) (lf 8265096191712208519192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035269) (lf 1044920335768289302) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990771) (lf 129755660517446) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 98967322124340) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783057) (lf 94568603549726) (lf 106114751783057) (lf 106114751783057)) (node (lf 119311307530437) (lf 1153029267149291588) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720445434319323198) (lf 7674737355146901635140) (lf 1720445434319323198) (lf 1720445434319323198))) (node (node (lf 118209782145171) (lf 12886237248) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 8265006130714777223212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 7674485122781442850828) (lf 6510338079) (lf 6510338079)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 119307280507029) (lf 15033172003) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 8265096203806836424750) (lf 1564843) (lf 1564843)) (node (lf 141302345441489) (lf 90169483231246) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9740205143287027277830) (lf 3309929) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 6641530511643681980440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 698139315498287116) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 135250937036836) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879765196806) (lf 954870333587488792) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130304007577765) (lf 6641602571436743295004) (lf 130304007577765) (lf 130304007577765)) (node (lf 15839396036) (lf 16509747227) (lf 15839396036) (lf 15839396036)) (node (lf 2007253) (lf 134156391448686) (lf 2007253) (lf 2007253))) (node (node (lf 117108257235091) (lf 954857684640227372) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 117658348077086) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 6493884492663606050824) (lf 119311441748119) (lf 119311441748119)) (node (lf 3449251) (lf 1108016364713328750) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 1269899) (lf 6420169578360718196752) (lf 1269899) (lf 1269899)) (node (lf 1581245) (lf 8265096207105371308084) (lf 1581245) (lf 1581245)) (node (lf 1925349) (lf 972874286065123342) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3162487) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 1008898685709058072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503794375) (lf 698140415144149006) (lf 15503794375) (lf 15503794375)) (node (lf 15638257833) (lf 114361021104176) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 954870333855924252) (lf 1187857) (lf 1187857)) (node (lf 91276186993368266130636814) (lf 7896017197248293535772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783577230) (lf 882796796832153638) (lf 130856783577230) (lf 130856783577230)) (node (lf 16577781943) (lf 1153040262869549092) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957885309074) (lf 864790095440904244) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 12215189558) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 96766150443016) (lf 15101272279) (lf 15101272279)) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 855771350710796430) (lf 900812294115098640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516143) (lf 123157516910646) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 135249863294996) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 878285499884830736) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 7379508360984463310872) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 747682760227078164) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 16509747256) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316511015049) (lf 900827138461597726) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959233624260750) (lf 116558702215196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 107762541953080) (lf 14295916691) (lf 14295916691)) (node (lf 140753999036632) (lf 9445615768031868780592) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 84023517546404981246148614) (lf 1008913531129298998) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633258007) (lf 7379508371979579588652) (lf 65424633258007) (lf 65424633258007)) (node (lf 679963) (lf 9445615746041636225032) (lf 679963) (lf 679963)) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 55528894341157) (lf 98965710602256) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664571351088) (lf 698134917183275016) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16443547813) (lf 792716001547780118) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 10939924496) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 123155503644696) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 11811553307) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662547) (lf 14497218640) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 116559508168788) (lf 14161191059) (lf 14161191059)) (node (lf 106114751733905) (lf 6715425577628246376478) (lf 106114751733905) (lf 106114751733905)) (node (lf 134704738771141) (lf 1071965573368102982) (lf 134704738771141) (lf 134704738771141)) (node (lf 8657838145) (lf 1044953873959944260) (lf 8657838145) (lf 8657838145))) (node (node (lf 118209782145159) (lf 954873077803057219) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 116559775957036) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321431) (lf 90169349013516) (lf 15101321431) (lf 15101321431)) (lf 3260711)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 972861642219094152) (lf 5756068777307456864272) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1400987) (lf 123156980039726) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 107761669537806) (lf 843877) (lf 843877))) (node (node (lf 110510650499207) (lf 3260781) (lf 110510650499207) (lf 110510650499207)) (node (lf 10847144907794593103878) (lf 7822122132363240767512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940565910645915652) (lf 747682759690207244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 107763280150566) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956871) (lf 734173611149213724) (lf 9731956871) (lf 9731956871)) (node (lf 8707709976289488486564) (lf 7822194192156302082076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988999) (lf 747687708499165220) (lf 14966988999) (lf 14966988999)) (node (lf 16443547861) (lf 140753863966836) (lf 16443547861) (lf 16443547861))) (node (node (lf 86321931657349) (lf 13087637548) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638579237) (lf 900814494748966956) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 6493893499862860808200) (lf 135804116164807) (lf 135804116164807)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 10478164998020038606868) (lf 7379400270195359711248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 1153040261393154062) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 6715389545532692463640) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 792718756098211854) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 130853695766576) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 10469269532) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015240155303) (lf 7822239228152575868956) (lf 105015240155303) (lf 105015240155303)) (node (lf 184723389874192) (lf 1044926383417786406) (lf 184723389874192) (lf 184723389874192)) (node (lf 16577896681) (lf 9445525690541763067942) (lf 16577896681) (lf 16577896681))) (node (node (lf 1237015) (lf 954870335466537012) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574692) (lf 954873083440300104) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709622493337) (lf 114358336749576) (lf 123709622493337) (lf 123709622493337)) (lf 3162391))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1543577607) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 6715389541134645952528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 8265096213702441074752) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 9445525680646158417940) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652990688889487364) (lf 774698305241579536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154485291) (lf 8264961083723387158552) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 118757658886164) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941677) (lf 14497120324) (lf 1941677) (lf 1941677))) (node (node (lf 114910844559501) (lf 1008895937332641822) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416622097) (lf 783718704742776862) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 130852286480440) (lf 1744981) (lf 1744981)) (node (lf 16443613373) (lf 1108004267401068592) (lf 16443613373) (lf 16443613373))) (node (node (lf 87421443301511) (lf 954868685058244672) (lf 87421443301511) (lf 87421443301511)) (node (lf 100617327796375) (lf 98967589650476) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 9445624753240890982408) (lf 1728667) (lf 1728667)) (lf 3473695))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 100065222246416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922748) (lf 738675560167014408) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986815079) (lf 9076590800270807924758) (lf 7986815079) (lf 7986815079))) (node (node (lf 6346382602072256233604) (lf 92369916723224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416781) (lf 6715326497336932417564) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 13153894427) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007157) (lf 135253889826896) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 123156577386563) (lf 15944596496403) (lf 15944596496403)) (node (lf 864788446912544912) (lf 7084369466302363254814) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098997070630109380) (lf 1044949473161969744) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248821441) (lf 1153040265017032772) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026202252887867526) (lf 13423370312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516157) (lf 98967723868206) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 14496661516) (lf 14967038111) (lf 14967038111)) (lf 3391789))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 90119) (lf 90119)) (node (lf 31337759301653) (lf 14228414548) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 7822284274044454305838) (lf 417835) (lf 417835)) (node (lf 1585337444088922204) (lf 7674584201973245181964) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 13745036271623) (lf 3539297) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517145063557) (lf 116557896908816) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 936833943771676680) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 11006312484) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226311) (lf 878300893584719896) (lf 25839664226311) (lf 25839664226311)) (node (lf 90673421184014633310388236) (lf 86871887822876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560262142083443769480) (lf 1769499) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13724904574675183108148) (lf 17181638784) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 8265006123018195828766) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 135254427000950) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 1153040265151250502) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 1269787) (lf 6715299469142098378768) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 100067638165556) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 130851414065166) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3309935) (lf 92919001325701) (lf 92919001325701)) (node (lf 100616656707719) (lf 7084261376612771282968) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 936833944040112140) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760200) (lf 130853024677926) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480971) (lf 810737553593761820) (lf 10671480971) (lf 10671480971)) (node (lf 1433647) (lf 7379481341585722294300) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 118758262923300) (lf 16040730767) (lf 16040730767)) (node (lf 7986896951) (lf 9445525689442251440164) (lf 7986896951) (lf 7986896951))) (node (node (lf 117110136316053) (lf 1008901984982138926) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864357) (lf 11678318638) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 666607515399782408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 103364630364300) (lf 6641539514444890226704) (lf 103364630364300) (lf 103364630364300)) (node (lf 4362592303) (lf 7822320307239519846454) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 107762072190996) (lf 1925315) (lf 1925315))) (node (node (lf 5033287691) (lf 3441023) (lf 5033287691) (lf 5033287691)) (node (lf 97318121808009) (lf 94568200896536) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 118757658837006) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857723322538) (lf 13288128568) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 44533509398541) (lf 774708756708950046) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403519221903) (lf 7896071240443822080028) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399313) (lf 96760781733915) (lf 14027399313) (lf 14027399313)) (node (lf 17248985321) (lf 1098997067475222566) (lf 17248985321) (lf 17248985321))) (node (node (lf 47832447000599) (lf 864791194952532022) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 15033761888) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 140746616209416) (lf 15101272217) (lf 15101272217)) (lf 3490073))) (node (node (node (lf 4764852231) (lf 3539285) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 7084333429808762830864) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 116561655005256) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 108861718052886) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246859) (lf 878307490117713936) (lf 10537246859) (lf 10537246859)) (node (lf 15772000427) (lf 105563317338136) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 882790749182656534) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 114362497499206) (lf 16040943791) (lf 16040943791))) (node (node (lf 936845489248256140) (lf 94569275613228) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524526737) (lf 7084324430306089467934) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308434414017740820) (lf 1071964473856475204) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16376496316) (lf 118760409694264) (lf 16376496316) (lf 16376496316))) (node (node (lf 118209782161559) (lf 1008911876090257472) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161174) (lf 7379562415175108132908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 9445777875628221857800) (lf 1826911) (lf 1826911)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1261038683667218452) (lf 14362632278) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548459) (lf 8265042160611307880494) (lf 1548459) (lf 1548459)) (node (lf 123710025179345) (lf 1062968268711362572) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855906) (lf 756690509505986584) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1107970729612066824) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 14496858148) (lf 16040927463) (lf 16040927463))) (node (node (lf 81604190059559036492267526) (lf 900809545872900120) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390292645) (lf 1008898685977493532) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366541) (lf 15972810779) (lf 14027366541) (lf 14027366541)) (node (lf 16443662517) (lf 130857722298476) (lf 16443662517) (lf 16443662517))) (node (node (lf 83418980840614172431630340) (lf 878307491996762156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 8265096195010743402526) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 1108013062084804712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 1153049062452232296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 1286299) (lf 83572547584016) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 7822320306140008218676) (lf 12953559221) (lf 12953559221)) (node (lf 942147) (lf 972867688995258382) (lf 942147) (lf 942147))) (node (node (lf 110511187435657) (lf 3195253) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875364007) (lf 810740302104395800) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1071941932861472780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 197919140266056) (lf 11811618864) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 11745222791) (lf 900809546141335580) (lf 11745222791) (lf 11745222791)) (node (lf 25841409253391) (lf 6715425576528734748700) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783577286) (lf 1107975678689460260) (lf 130856783577286) (lf 130856783577286)) (node (lf 16577880279) (lf 1071975469576732708) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283269) (lf 11677491246) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 12080971828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441764553) (lf 9002677715489687502856) (lf 119311441764553) (lf 119311441764553)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 86871082516496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 116560447045686) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 127553281785876) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 765696608578928779) (lf 3178881) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 792726454291169416) (lf 8264925054926368129048) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729796874309) (lf 1107970730014720014) (lf 57729796874309) (lf 57729796874309)) (node (lf 200118431989804) (lf 15838576696) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 79724190736521) (lf 864780749256523806) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781442908838841073806) (lf 109961632350236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 1044931880975925296) (lf 5839167571) (lf 5839167571)) (node (lf 140753999134952) (lf 1107982273275691056) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 47830836371463) (lf 954870335600754742) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424767508503) (lf 95669054717996) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 7674728314962298044424) (lf 761939) (lf 761939)) (lf 3440925))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 7084360451406527102992) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705601592) (lf 117661971955796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 135249997512726) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293082253) (lf 954842291477438480) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1071941933532561430) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986913395) (lf 130855172161606) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422724115) (lf 100066833752118) (lf 3422724115) (lf 3422724115)) (node (lf 106114751766697) (lf 7084333437505344225310) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311307530389) (lf 936857584546742342) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720445433782452286) (lf 972886384317087812) (lf 1720445433782452286) (lf 1720445433782452286))) (node (node (lf 100615985488007) (lf 12885450816) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 105564659515436) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 972855594232954892) (lf 778327) (lf 778327)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (node (lf 119307280507017) (lf 15033720928) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564827) (lf 116559910174766) (lf 1564827) (lf 1564827)) (node (lf 123709958062288) (lf 91268994875406) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9740205143287027277828) (lf 3342697) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1368103) (lf 6715317487938654404632) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 698140415009931276) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577847527) (lf 140748495257636) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387275) (lf 10939990040) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304007577741) (lf 6715389547731715719196) (lf 130304007577741) (lf 130304007577741)) (node (lf 13960249484) (lf 16510050422) (lf 13960249484) (lf 13960249484)) (node (lf 2007221) (lf 135255903092846) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626131) (lf 954870334929666092) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308953267) (lf 123155906297886) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881991) (lf 7674476113383164837896) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 1153052360987115630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 1286173) (lf 6641530507245635469328) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 116560312827956) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 118756785717262) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 11275534360) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512007) (lf 10403037198) (lf 13490512007) (lf 13490512007)) (node (lf 15638241449) (lf 14496956464) (lf 15638241449) (lf 15638241449))) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122169870) (lf 8264952078723155656732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783495310) (lf 891803996086911014) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577650871) (lf 792724797640802342) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230218758660702340) (lf 900818892459933748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 900825489865244736) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 9127264264) (lf 14564384969) (lf 14564384969)) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 999886538786652302) (lf 11275468816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516127) (lf 7822320312737077985344) (lf 516127) (lf 516127)) (node (lf 7047258149) (lf 140747421515796) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888517) (lf 878288798419763216) (lf 24740957888517) (lf 24740957888517)) (node (lf 1044931881915957384) (lf 8264952076524132401176) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912455614661) (lf 882790749048438804) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726061) (lf 17180917816) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697059465) (lf 954852741804097566) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450033) (lf 8265105201110486532124) (lf 1450033) (lf 1450033)) (node (lf 16309215443) (lf 108862053597240) (lf 16309215443) (lf 16309215443)) (node (lf 140753864818904) (lf 972891880533131312) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 87421443301523) (lf 12215148598) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 7822230229749414133804) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955020955674) (lf 7674737322161552801800) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 10773132750418740527108) (lf 7084369458605781860368) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197744817) (lf 698136016694919176) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 972874286601994262) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246853) (lf 13087408144) (lf 10537246853) (lf 10537246853)) (node (lf 59926403964965) (lf 6346391615862070296604) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 11812429872) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443662515) (lf 127557308317776) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 117659019796566) (lf 14161207443) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 7084360459103108497438) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311307415701) (lf 1107994370387132486) (lf 119311307415701) (lf 119311307415701)) (node (lf 211114890362944) (lf 1062968272469459012) (lf 211114890362944) (lf 211114890362944))) (node (node (lf 6715326495144419672198) (lf 954873085252239432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405154423445291032) (lf 117659287601196) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1843423) (lf 96766418878476) (lf 1843423) (lf 1843423)) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 118757524684948) (lf 756688309945827344) (lf 118757524684948) (lf 118757524684948)) (node (lf 855787295240175770) (lf 7379517383576880857140) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 876645) (lf 108861181181966) (lf 876645) (lf 876645))) (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (node (lf 10847144912192639614982) (lf 7895909108658213191704) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295834821) (lf 792718755963994124) (lf 14295834821) (lf 14295834821)) (node (lf 16577781927) (lf 108862791794726) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 711654507528044572) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 7895981168451274506268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730823) (lf 792723704772952100) (lf 16040730823) (lf 16040730823)) (node (lf 16443547829) (lf 140753998184566) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 810743601377476654) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638579221) (lf 1008900885806055468) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 7674485120582419595272) (lf 118211661586583) (lf 118211661586583)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 10478164998020038606860) (lf 7822122127965194256400) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548461) (lf 7822284278442500816950) (lf 1548461) (lf 1548461)) (node (lf 1990887) (lf 90169885884436) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 3416479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 7084324427007554584600) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 85221681070094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 134152230699056) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898505) (lf 10940022812) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524477583) (lf 7896026204447548293148) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712329) (lf 1071947981182058534) (lf 1712329) (lf 1712329)) (node (lf 16577896665) (lf 118758396330022) (lf 16577896665) (lf 16577896665))) (node (node (lf 17044108140563) (lf 1008905279020490804) (lf 17044108140563) (lf 17044108140563)) (node (lf 1098981675319574676) (lf 963880282695057480) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564368585) (lf 14496628744) (lf 14564368585) (lf 14564368585)) (lf 3211543))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 1335331) (lf 7084324422609508073488) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 116561118134336) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 1098997066267262996) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 783715955024183312) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251147) (lf 100065759117336) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013063) (lf 1044920335634071572) (lf 119311039013063) (lf 119311039013063)) (node (lf 1957999) (lf 127556503011396) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 1008893184392585246) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416605713) (lf 1008898686111711262) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 891820488761327684) (lf 64327135043605) (lf 64327135043605)) (node (lf 17181868268) (lf 1153040263674855472) (lf 17181868268) (lf 17181868268))) (node (node (lf 100615985504407) (lf 954868679756505152) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 7084369473998944649260) (lf 105015642742935) (lf 105015642742935)) (node (lf 14899888282) (lf 8560226073697495678984) (lf 14899888282) (lf 14899888282)) (lf 3490079))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 7822284257551779889168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151792) (lf 747682759421771784) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 9445525681745670045718) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 107213659242520) (lf 1171471) (lf 1171471)) (node (lf 33538124849165) (lf 7084261378811794538524) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 13154607172) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 64329148440629) (lf 140751448047696) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29139004465171) (lf 1376419) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912512144) (lf 8264961087021922041886) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 972894631594852500) (lf 1071971070926241872) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17248821441) (lf 9445777908613570691140) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026205551489900678) (lf 963886879429279828) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499763) (lf 7084369475098456277038) (lf 499763) (lf 499763)) (node (lf 1826975) (lf 130851279847436) (lf 1826975) (lf 1826975)) (lf 3457325))))) (node (node (node (node (node (lf 286727) (lf 3178801) (lf 286727) (lf 286727)) (node (lf 31337759301641) (lf 14227767363) (lf 31337759301641) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 7896071250339426730030) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12987084341976450695248) (lf 792710503989641228) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 40133315338247) (lf 3162467) (lf 40133315338247) (lf 40133315338247)) (node (lf 125906229469349) (lf 117657408552976) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 118757658787848) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 107763145932836) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 819744752580083736) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238059478307651596) (lf 774711505353801756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443753096) (lf 1769627) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1675403389523623988) (lf 130857453863016) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 29139004465157) (lf 819749701120606252) (lf 29139004465157) (lf 29139004465157)) (node (lf 7717953587) (lf 105563719991326) (lf 7717953587) (lf 7717953587)) (node (lf 65426780905495) (lf 140751985139840) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 9445777909713082318918) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 237595) (lf 7084234350616960499728) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 134149948997646) (lf 843843) (lf 843843))) (node (node (lf 110511187370117) (lf 3342703) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875314855) (lf 7822131139562495524888) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504451858498) (lf 118757658820620) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 197919140266084) (lf 134151559610406) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11745222795) (lf 819744752848519196) (lf 11745222795) (lf 11745222795)) (node (lf 26941189316623) (lf 7822203199355556839452) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966907023) (lf 1044925283906158628) (lf 14966907023) (lf 14966907023)) (node (lf 7986798679) (lf 118758262112292) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626117) (lf 1008913530592428078) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 900818892795478068) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 7231790284410349322248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 846763051944411276) (lf 7084261372214724771856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 109963377180726) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 108861583835156) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 128104984289445) (lf 6641611576436974796824) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874311) (lf 1044920335231418382) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 13959299128) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 878296495940796446) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403384938639) (lf 8265006121918684200988) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 882802294390292528) (lf 15101206673) (lf 15101206673)) (node (lf 17248985305) (lf 1108004266729979942) (lf 17248985305) (lf 17248985305))) (node (node (lf 30238650327059) (lf 878307492667850806) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772796951) (lf 7084333445201925619756) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564270233) (lf 7674638242969750470664) (lf 14564270233) (lf 14564270233)) (lf 3522841))) (node (node (node (lf 2617434119) (lf 3359063) (lf 2617434119) (lf 2617434119)) (node (lf 1351843) (lf 7379481334988652527632) (lf 1351843) (lf 1351843)) (node (lf 70922862534705) (lf 117661166649416) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638241477) (lf 114359276273686) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988683) (lf 900809545336029200) (lf 11610988683) (lf 11610988683)) (node (lf 11745452171) (lf 7822320290746845429784) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 936833944711200790) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 14497136710) (lf 16040911023) (lf 16040911023))) (node (node (lf 936845489248256136) (lf 107213927809068) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783081) (lf 7822194193255813709854) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974726246480931749908) (lf 1098986071620747332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8658018415) (lf 129756868476984) (lf 8658018415) (lf 8658018415))) (node (node (lf 100615985488019) (lf 1008913531800387648) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107986125593821334) (lf 7822284272944942678060) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338135) (lf 78074720927756) (lf 6510338135) (lf 6510338135)) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 1261038683667202056) (lf 14362001475) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548443) (lf 109962840309806) (lf 1548443) (lf 1548443)) (node (lf 141302345490649) (lf 1071975467966119948) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412490009117514285188) (lf 6346382606463792283672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1153006725885853704) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 130852890460196) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448974183116652550) (lf 900827138058944536) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739125901) (lf 11275567132) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906513037) (lf 15973179502) (lf 15906513037) (lf 15906513037)) (node (lf 16443662517) (lf 135255768875116) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657363) (lf 900814494413422636) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 116558836432926) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 5239505895649074839560) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326211) (lf 1099008065946943596) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 1302683) (lf 756690508969115664) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 109963242962996) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 972868788506902542) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3228021) (lf 110512261177481) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 900812294651969560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504384708614) (lf 1098963530625744908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 197919140249672) (lf 107763951239216) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 11745353871) (lf 900827138327379996) (lf 11745353871) (lf 11745353871)) (node (lf 61026049810471) (lf 7379508363183486566428) (lf 61026049810471) (lf 61026049810471)) (node (lf 122059750949006) (lf 1153011674963247140) (lf 122059750949006) (lf 122059750949006)) (node (lf 16577880247) (lf 1098997067341004836) (lf 16577880247) (lf 16577880247))) (node (node (lf 6641530511650192507012) (lf 13087653934) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 900819992307105846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384981) (lf 82472499068936) (lf 14564384981) (lf 14564384981)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 774711504548495376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516151) (lf 8265105215404137693238) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 129752305074196) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 98966985793588) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957412) (lf 95667712540696) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535120437257) (lf 698140415546802196) (lf 44535120437257) (lf 44535120437257)) (node (lf 200118431940652) (lf 15972810808) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 97316511015053) (lf 878307491057238046) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651726) (lf 7896161312436369653788) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 1062946279485440048) (lf 14430150867) (lf 14430150867)) (node (lf 140753999134936) (lf 1153018270220484656) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 47832447049751) (lf 1008906383028650038) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 6715425585324827770924) (lf 30239992635415) (lf 30239992635415)) (node (lf 761883) (lf 972885280778911752) (lf 761883) (lf 761883)) (lf 3473693))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 7379508356586416799760) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601584) (lf 123159530176596) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906676901) (lf 140747555733526) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537279629) (lf 954870333050617872) (lf 10537279629) (lf 10537279629)) (node (lf 26941055131685) (lf 8265105198911463276568) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 11007123492) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852679219) (lf 135253218738246) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422740499) (lf 105564391891008) (lf 3422740499) (lf 3422740499)) (node (lf 97318390276241) (lf 8264925058224903012382) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704470319301) (lf 118760544624710) (lf 134704470319301) (lf 134704470319301)) (node (lf 1720439936224313406) (lf 9445624786226239815748) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118208171532423) (lf 13087801408) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 7822320301741961707564) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376054815) (lf 81373255860236) (lf 6376054815) (lf 6376054815)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 119307280490633) (lf 15033172035) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 8265105211006091182126) (lf 1466539) (lf 1466539)) (node (lf 140752589668568) (lf 96766553096206) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 84122371432583) (lf 3195245) (lf 84122371432583) (lf 84122371432583)) (node (lf 10846928735012479320070) (lf 7084252369413516525592) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940559313576148996) (lf 10403020812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 96768163708966) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956875) (lf 10201096216) (lf 9731956875) (lf 9731956875)) (node (lf 130303739076749) (lf 7084324429206577840156) (lf 130303739076749) (lf 130303739076749)) (node (lf 15839395980) (lf 17180917787) (lf 15839395980) (lf 15839395980)) (node (lf 16443547829) (lf 140753461313646) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525670547) (lf 11543085091) (lf 117108525670547) (lf 117108525670547)) (node (lf 8929043885775664726162) (lf 783720904437121068) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 972854494452875272) (lf 135804250415303) (lf 135804250415303)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 10478020865789331144716) (lf 6715317483540607893520) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 8265105214304626065460) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 1071975468100337678) (lf 1876163) (lf 1876163))) (node (node (lf 7379454313395251101828) (lf 3449251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 6420241640352802766872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 738675560569667598) (lf 15503909063) (lf 15503909063)) (node (lf 15638012073) (lf 127555160834096) (lf 15638012073) (lf 15638012073))) (node (node (lf 26939175854093) (lf 1008895937198424092) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524510375) (lf 98966515908636) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 936839992360697894) (lf 1712209) (lf 1712209)) (node (lf 1112522164304265398) (lf 972874287675736102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7822230220957683957892) (lf 954862087988478004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 1008911880922333248) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 107761266884616) (lf 14564384921) (lf 14564384921)) (lf 3227925))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 999903581552459926) (lf 6420241635954756255760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 109964048269376) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 792714902036152340) (lf 7852630117) (lf 7852630117))) (node (node (lf 80999653353768227677749252) (lf 92369916657680) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915941000) (lf 98966247473176) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 119310502125765) (lf 891797948303196180) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941733) (lf 108864805060676) (lf 1941733) (lf 1941733))) (node (node (lf 97316510998665) (lf 954849988058832926) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622125) (lf 117658213859356) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 114359611818040) (lf 14430134419) (lf 14430134419)) (node (lf 17248985325) (lf 1071975470382039088) (lf 17248985325) (lf 17248985325))) (node (node (lf 100615582834835) (lf 13087719478) (lf 100615582834835) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 7896017206044386557996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 972886380290555912) (lf 1827027) (lf 1827027)) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927599370608674) (lf 7379517363785671557136) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115624304816) (lf 698139315229851656) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892455) (lf 8560081966206000955414) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 734172511369134104) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 6420178592157042720796) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013001) (lf 458779) (lf 119311039013001) (lf 119311039013001)) (node (lf 16309182643) (lf 130855843250256) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 123156577386531) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544936) (lf 8264952079822667284510) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134704738771093) (lf 1153030366660919366) (lf 134704738771093) (lf 134704738771093)) (node (lf 2105569) (lf 1071975471724216388) (lf 2105569) (lf 2105569))) (node (node (lf 7895918115861830975622) (lf 963880284506996808) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271937331224) (lf 123156845821996) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101321375) (lf 9395699724) (lf 15101321375) (lf 15101321375)) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 972861642219094152) (lf 6346364587667236257808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 7822239241346715402292) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 114358739402766) (lf 942181) (lf 942181))) (node (node (lf 110511187370119) (lf 3162479) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059377319) (lf 8264843990133075312664) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495621) (lf 85221546852364) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 114360350015526) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 878288799225069596) (lf 10671497359) (lf 10671497359)) (node (lf 8707709976289488486540) (lf 8264916049926136627228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027382927) (lf 90170355810340) (lf 14027382927) (lf 14027382927)) (node (lf 16443416757) (lf 972868789983297572) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525703317) (lf 864786796906020910) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 11544100908) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 972855593964519432) (lf 135804653068487) (lf 135804653068487)) (lf 3260681))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 103914386137229) (lf 85771570872336) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548445) (lf 7896071254737473241142) (lf 1548445) (lf 1548445)) (node (lf 1892547) (lf 91269397528596) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 97318121824393) (lf 7379472332187444281368) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 882790748645785614) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 135251742343216) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398543) (lf 10469531676) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403519221927) (lf 8264961085922410414108) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843409) (lf 1098969578946330662) (lf 1843409) (lf 1843409)) (node (lf 17249001705) (lf 972885282792177702) (lf 17249001705) (lf 17249001705))) (node (node (lf 17044108140551) (lf 12080930868) (lf 17044108140551) (lf 17044108140551)) (node (lf 1098977826827436180) (lf 13423149128) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307448473) (lf 127552476479496) (lf 119311307448473) (lf 119311307448473)) (lf 3277079))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 7822194185559232315408) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 8265105220901695832128) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 91269531746326) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 810727101253836816) (lf 95117487743115) (lf 95117487743115)) (node (lf 7181017131) (lf 7822284261949826400280) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 1071941933398343700) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960495) (lf 130855037943876) (lf 7449960495) (lf 7449960495))) (node (node (lf 792713258540826760) (lf 10940039198) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1369121227842879504) (lf 11275583518) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544308438262509879364) (lf 936856485035114564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753864851644) (lf 9445831940813982957616) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 118208171548823) (lf 954870336271843392) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 7822239236948668891180) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 1044953869933412360) (lf 6510321749) (lf 6510321749)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 105562780467216) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922736) (lf 85221278416904) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047274535) (lf 1098997066401480726) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 774708756306296856) (lf 17043571204107) (lf 17043571204107)) (node (lf 59926403915789) (lf 7822131141761518780444) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 13288128539) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 64328208916533) (lf 15571026024) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 46731190509587) (lf 1597608) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446778294416) (lf 100066161770526) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1098997070630109332) (lf 1107999867945271376) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162371) (lf 8560226107782356140102) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551422750854) (lf 963886874261880899) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 7379517380278345973806) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 134149814779916) (lf 1843297) (lf 1843297)) (lf 3506477))))))
set_option maxRecDepth 524288 in
private def p33328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118415b508588ba0f82841c64b005542060b881f6a0ff18c431986e8a0fb20ac44a47818d561e04446427984be00e417f8278a0f705c40da507983560ef283bc0c7026141d62fc85dc9f9f08bc7e785dca0e7065c238507184d21a7415b4e1188b23842837c36d0179095e2fe8256918b0f644628819916e206212cc46104b1091611682448c2b17dc30a506d8aa21be2456c8bb115941ae13582e30055412e02f904aa0d30f2c14e48458f321e063c088450955419e00e864ca0cb1a2c255c48709550d0e1a186e8a0c71f9c458c8a3116141861c6841ca0bf09a434c864ca0bb0a7482dcfb30f31164e0ba85930ab1416620785dca0af15ac8215055811e1f8e3f1905391761e6a405c8b510154146354829b209f3ecc446504d9172201a825c487095641260479047908a22e43cc504580da14ba42fc8b710bd410e24684f120830124251503f84be3fb413e503d884a11b224bc485092d40ee3f090399172211281bc00501b540d612f8278a06701bc05a503180da01cc2975025890a194c2668496a03b1ea43f250158de617727ffc3a30caa00f413d481d87ea1fb445c881c9ffb0b8406581309f731c7c3b04eeb82e206c274ec1df0bf6096a744c45f1f71388e71186049ccf127428a4e65845211340e0824e9cbf181c711c46f1c3b220444188349c3708bc12b4e1185c20d8c1a748218bbe18023c2c7130ec912062c6847f8f261f620dcc7610ec61bc4335864c836706cc00981b8817b1204204847e817702f400780ba8f0700343c287828f87181c3c5c76d061b22fc43d4085916e1f0a004c669057a1ae2003c05b00ba017c02c8133010e02140a08e5f001238747328eb11d3a015c19e902b1dd209a43c5867710420abc1ee83db1d8a3404003800106fa0de423282ed085e0fdc20e881f061a1e1474487e31123195413c482180ae40ac774800700020ae474488211d891e2e02b902b1dd209a4003800105660adc76282b907be3a2477786550cf61e2a004c14300b601640048e670a3e38423f5c48f0fd500260a1805f00b200244488e1f1ffe3bda448c00900b2147c28e8e248013397c0a08143010a021c099805d00b2015c003800100123acc70f8e9f067a09a434f902b05663bd415c86791d8e3a2c410c6550f171aac44788910f0a1e2c3f1882104f20fdc176846506f50026042808700ba016402b8ffd0012407470d902b0a3e388a70dc2690d3e0cf471184df0582386c8124009810e017402c901d091e015c34f851f196a002425e851b2029386e77582b4801313540048e1aa05f165c25e502d8ade1772815c2690d260b041595029872a1072813c7190ea1409624784df0d2212f2811c38d07c5408602981b4a03f403c40f5009845a1772775c1e5155d3a6e45188209cbf050402d805d00b2015c1e28eeb1d36384472f8e61067a3fea775c3c50282050c043805d00be016402b800700023b9470e8eb11d3a0cf413482b7055e19dc34c869305723bb47748e890caa00243559009111e1e143f1827905fe142c7754e9b8286017402c8e9b1d3e407628f8e149d370f140a0814300b2015c7fd8e9b1d660cf470f4e9b80ae0f147fd869f091e050402e8059203a3a6c26a84bd0bf2167428f8cb50bb940761e2805704d21a7c15a8ffb010e01647fe833f067a0b0471280091c453ff60a0814300be01647fe5017891a405a80dc48d04ce015401550198a9e177280bc53d0945404680886aa8f6b22ec3da489f9172227a80ac59d0bb9404e66585dca023403c447484190f22102807c8bb0fc51fae2cc84dd09791e463c887ea819b08cc066500d8a7e1452802c51f0a3a0d3a3cbc7df0c0e1e5c44247d5a00a1f52805c6dd069d3a6e70d8eaf067a3a6a804ced71ff63a6a803c269056d4016460887aa00706a40cb802aa003064c0d1802a9fff14942948ee49ffb3acc70b851f1d6109662fe822f025e09627fdc2690d3e0ada7fcc83f0f5322d43d440098cf200227f8c22d1fe11ee645187b8913322d444c4ff78db62fda7fac8bb10793fce34f82b490cf2304433486d8f9621f23fdc8bd0ff521ae441886c8f271e4c435481b90da220c40d4fe5845a3f927f8c43104893fbe1b384789fdb210443c87e89fd710bc7eb4fe98d6e1d4a004c0090002194c24b8fe78d5620f445d888e9fcb10fc1224fe386ce11da7f0c2e1069506b60d684a10b053f7e21784769fbb0fac7edc41706a53f66135826d08393f5e170831e9fab10f436d87649fa720bc3e5c8bd0f953f4613f843506313f3e0ba82569f9b20bc408c8bd10213f2e24885dc9f9323a4473802a9f8f0e0c1d74fc58a9a16327e1c38d05c210d420e4fc18a9617727dfc437033a11c27dec245048210dc0da4fbb834a088a7dcc22f03ba095a7dbc67109453ed63f08fb391721fb27d8c1071c2d3ebe465846b106f1e5c41b48878f02221c31748c7918e200e4548802900323044004fad82e200aa7d5c22f04b13ea62a7857e9f4f20b47d2c8c10fa93e8e46487dd91061f7245fc8c1117d10b621684769f4322fc460882c9f3f08b407c843b04891e562228425044e0d5c23780d3106a08f4239c7950fa1090e116819f048511c6116824287f711cc1fd84709f3b089c2f0842504753e6e11485eb088e093a305c0b10445182630585cb0c113e661f8844308e13e5e362841b0bb9) (ReplayFast.packedGroup 6 0x17f412a51458f1a1fd2878d0f1092d450e33186b8a09f413c89f510b80c6442a8a0c67f053544fe32986a8a27b1a5c25e513b85e20e743c451378eaa1bc43a950b780ca42da3fbc7f720c944860b89014a1fb1ad43a187490df21932877c5d70a5d438622e83e2912f225c36450b7a0ca1a2c19387f6a16317dc7d550af8076194c7f39024a147043c854829a8fef21343fb829aa0a30cfc817c699056540560fb81fb08be17f47d54fbd8d3e12f2460c691097922f6084878291773f2c80a48b980ba428a45bc4cb215d22d61168fbc915319fc82848a38cfe4482448c4ef21f9222603b91369107016488548818d1a440243cc05d219521de03390e090eb123485b487380d640ba438c4872161218e03590ee9073097c448423b844e08ea125c22904950946114825084ef097c13b427d84be09f213ac25f04e909ee12f827a847b089c11e4237844e08da11cc2270471125624284948937121424d424f8452093a126c22904990a5e1308296895b121c256429b84c20a6a14cc261053112be24384ae8fbf20e43ef47d390721f4a3e3c8390f8d216644188809057220c43147c591061f123c7c82b0f1d1ec641587b08f4720ac3d1482590f220923c6c8790f19212e43c884a8f5721e43d547b391521eca409c8b7102520a645e88288f1322f43c4484f9182213a40bc8c1102d0e2e451838a90a722d442c47a791761e9a3bfc8b90efd18be444862e8bab21dc2ea485190ea1752427c8710ba920a643985d48a13214c2844827909e1422412c8510a11101e4148406901b209c2034789904a101a1c5c80d071500363c4800c8f0f1e1c006477f8efe00323c6c78d00191e3e3c7800ca1b7019486d50cf80d6433a15bc269056d423e133908e84f3196c13c45938922164a832c06b20c93a761178e9c8fd701f43f540098d2600220bbc23102ed0bae13582ea856709a415942b184d20ac2120c22d0481091e11682468527099c149429184ce0a42146c26705190a3e133828e855f09a415744bd891e12f21cbc26d072d156624885588517099c1454255845e095212dc22f04b5094e11782528b431a6c2d0502b80ee40aa7fdc07f1ff542fe20b841307c5129e33e8487217e129a89cc1d5005544de15f8153016d44d630e86e2853b19fc130911f05390c8e0388269057e0cf4159431d863a103419151338ce240b42d5513182f20872897c6e30c3a1a9a896c0bf021d44ae0d79129804203ea1f4c4e5091e165c1f44fc388ba3f0a3e8c7d1080e220c4145127873206d23fbc82b0fed4146130832920a1449602484f12155448e23283f8a243025488fd04f0d5544762fe852ca23721f442ec8bd10b944667e98468a02b40542ee81750ab1445e0b985dc8933121424c511584c20a7286fc2610cfe437a889c67d1089444609a808ea21f19f4255510d824e00aa820c2612081442e33f90caa213194c33c86a8a20f0504047507d8f4641f43545105a0fa1e8a2cfd05b0115166e2cf859a91171fdc317882b1115429e03e90a68adb15b42ee51038a4e17722d0c48f00fa168425e43c380ce0f0a880c2cb0d71002e005810e8f8717a43e150ff88ce0fda44bc8bb112d43f602486672086170405c50fb8796207404a47ad91721eb2450c8b5114143e617d865921b91fb63f6835ea1ef085c02280b8a19b199c86650f5824202ea866c5752199208e4608823080d432e13090caa1e7413486d50f18c3612aa254c7a31056213424384a8975315745d450ef8792433a876c217008a02d2875c6b70169432603590c9219d3fce1348ff2a1d316dc10e50e78e6a0f9a864d0c90fed439639a85a88947123425150e38956413608787af10911fb682687ec8f7722e43dd50e18c46186c86fc3c9053902561308094a1bb1aec365425784ae41da853c691091e138c853502b867a40aa861c63f0c8200aa817c48707aa42c486790c31095166e2cd85dc8d1f123c34784e3205d436e34184aaa1b3017c25550698c36412a459c4d90d710ad613482b48d1322e445940958d1241a2049c09300020252866c48d2199435e345904aa1ab1f2c3eb505385d2107241ed0531079434e11f81b6a19b014c86650d18d0e412a867c2610d160a72866c4ef0945417613082070792417404950cb864e0a6a864c82b109a419244ac8950fed1efe1e483a7103a1efa863c00f003e19c42b984a2a18b3fd442350c390f21fd2321c6430dd1430632786aaa17f1aac85ed03911194106194829a8b57123c26d90408b5316a42eb85aaa17716c485cc54f0b4d42de37886710c9942d6338857320853ede2468fb6a1670f543df4895905622543534e05806600bc70250b18d0e161c25650afa126017c44990ad81221e8643c87a0a157085403780b887d31a6c03984bc87cf0f9c20883e89fff097c7ff47bf84c21efa854c7f10f5f22d43d750a78b3212f2852c013001e07d2851c2610536416c04847bf8cfe019c14e43c384c205ac10283c9053a074c3f988a30f7d0efe1e1840b077d42862fc84b10b453fce03f8ff2a13f067c2bf509d9d9207f61048e4a83f307f400d81f8a137111c2f58e22a133392c76482051cd1425e0b881aea12b00840728fbc8ffb22a43fe50938cfa1aaa848c2db0669423e33a82928ae315c42ee508d8d7e1ba2845c0c701f54226092802aa10f1b7429642b788be)) (q (ReplayFast.packedGroup 6 0x128c96bc0f5048d0ffe128830b8faa1812182c30b07fe0c1296ac8bf1f4a115495482510dba03f429a52d38bf214d27b8c42b01a608f26eecf711bba13147bf52d1887e1d82967c54d0ac54b360ce83bea58b108c1ab92c4a4e7103420482a124e54b2e2a0851486a319cc149434d86a2104c1a652c98bf207642db85a6a58f067c12052c585b60c1a961c29f07cd4b060cf857ca57f0a7c95ed0bf06954aee0778fe4a57310fc23852b781de09020bbc55702ed4ad605e92b388b20de2958c77908f53f8e22c8fe2a55f12e429752ad88661d8a955c77d08f54aa622a85f10ed9190e337828e8c7b18f432152a785de0eaa184c0cf0611402e07e900aa54b1c541dd52a38cde0a32402c7dd10094a86218923ca53f15040b2482b886211ea40ac6730cde1d92407c0ef1fe1174e1d7880f102a208c41585d30ac54a763898760a53710cc927c779249d4a6621f8762a52f1ddc30b43ad880a0bbc1d65295887e090a949c0cf1fc94a460bc8560a51f12ec298528d8eee4a2e38a8760a5130aac842528788921daa942c5c524ed4a0e22b8476a50304841a4458d90d61632074c779085e49c405e40df81d2037c015527f822e033293ec66d094549ee39081bb07cd206e40d83d8a4f310f43bb8760a4ef1ddc931481990321f6293ac55302ed49ce08c834890cb1f4c43252719fca0c543b1526f8ef202f2936c54f0b4903b60768fe4a4d705e41df5269834a0ef2933c77d24cb1714931c5f50c2d151e2fa85470c314986078831ea4bf115c92ec43308f5496e219924ea4b311543b58fa304a1495e0c0823aa4ab104c18d5253835611c2928c5f30b66185a927c36b08b211f2926c7290ed5492e1b980bca49304741a7486b90d62322923c6730519491622b842ca48706ec920c72107c948fe14f8348a47b115c23d523b8cc2472291cc211210148de3348047051d4536273914c9167199c459501fa3ce0e9480f523580b204ec04552338412471c3f18092a463012c80481b69f5b01d47d6522f828e024a916c68b053548ae8e4814120a948a630d829aa44b1954019879b0f32403c7d9883904f6450421382db2449489e019814120aa4802003c091000e024a912c67f00ba450488a838308960cd4401880ca44719fc8c74bb588ce02f45da52218d1a19a435c51638aba458a90fc133209540be03b902ea43b1e84449921b8cfe1aaa90cc7f9060d485e28e8516917b013414741d18f321eec7d9879b04c247041e4816b0c4e0a5c45e81d0a42b134c3565213874609d28f9c67523e5484632f83a901161f8c13d51278cc2449a907c5fb1f55483615e82908deb1bd41cb520b88ce0fe2904c79f1d360fd2869c04b21a5481e33a80551f8548160288673076e0a422c4c8690b11457e26b915ea40704ec82548b78062082445b52018caa47228ffc08f22d71e848b551fd8cfa132c01991fb8caa47ba8fcc02f209547de01a8090a023195433c9011239144460178059222147d62cc84d71f7947ce02a84a2a3e300bc33c814323df41f404745958b2a16442ee47b98f7209ea8f6c331228147ae33c8780a3d30154820514f80a6453a8d5c65f2391410615e91aa90a71a14820479d8a76214c3ce51e7874a479a8eac685005e04d48ea51e78cbe09ea8f2c661092d478634191e0a3c713ac35c51e1805e050c82551df8d221ae28eec38d07c9476e13d901fa03e0fd23dcc7b903194766342829a975f0f9c1e48baea3af1a1402e813d23ab0cc404791d3a0b60a6a8e8c0bf0662043a8e7c69f0565473626386a8a3971e9406d5033842a40ca862c4ab218a125a8e4c03905ee40d28e3c03f238b0e8c13d51c389f6011c16490aaa383019c1e4911490a3217c42851bf8ce60a428ced19d111d46f61c6845d07c946ee0d28fa8a37307640bb4ba3864e2e8a8dbc2c9008e01c48d551b58cd20a3a8d9c54f20e946c6421879104f546be8b787e0a35b0e8c7ff901f07f146ae34986691f870ad415982911f860a3a8d4c6750521469e0de877ea34b19d4147428b808e0a2a8d1cfff0caa40428d0c5f90a65467e03882bf01654676807827aa33717f470d47b98f721f9a8ccc04909e602da8cbc43708e14656020865523271aa444791919fea125a8c7c6550d55463633f913ea24f010424c827b0ab6449a827c67f209d462e345806b06521fda8c4c699200d40be1a3902ea30f117c1f241d182d608140e850e38e121932360c0bf0d0e438a187c30f01931b040644855807621528c2c7fd101943c6302882910f9215629d885710aa3fd481c90f0a09b019486d832b2099460e0b89020a3030e341dc517f872a41b28bec2e90c99044e2eb85328223044c0028110a2f717642975179894a14c2064c0c905d545de3bc8a7ea2eb1c642bd4ff98cb202fc01d82fb01b63fe424b51738f963e7286fc06721bd413e827910aa2e322348b7d03920c945b633e84ab2072223489f48758d7e21d28b5c8930d5945a60cc8176a2cf19443555165807640928b1c65d0931458601d8496a2bf15d425147878f0e043a8aec8950535456e429853aa2b310c4238515788be094a864c3c9219145561c781768f5f0b0c03880b68f0f1ebc3c35153857e01c482846af8ca6228a356c6af0c361ab28a8c66d0a2d453e2bc8fb6a29b01cc460514b910214c28a4cd230bb93f7622e8fdca28f) (ReplayFast.packedGroup 6 0x32846ae848f0056147c0288cd5028200bc6b2841b045a10541a78cbf017e016419589ad174a2cac4d4828517f605f40c087830f031e6c045400799ea31e46578781195600bc0a09011000e4c0c97d4007a02231e467a8caf0f0232ac11982312036099c247802b00a2050420d84150a3e401400387990f423ecc3dd8893264213749a98ccb00b2220c69e869f1f7a1fac2c29350a6a74424607832b197d4d466658cdf19da220c0b582031a7a074c1e29006a643360c8848d60a5fb016402d8cc50fd632ca003c02f000e44440478201198a016c99e8cb2a5f700bc1198231203635cc6ae91090ca6223c4498ff50f421264003855b04024d04990501198f232bc3c08cab005e08cc118901b20224d1432985250a3a33048889191a3221e6a808cc7919ea32bc3c08cab02824d4a655c2330462406c67a8ca7194240446558caca02308cc118901b194200d4329867922124bec4468ca320724362655c0350a3a328c9818cab26991e066578cf518f2035c3c0802f02824d4480892fd26b6349297ec51d0a824bf29a8c67d00be47f404787a1112644fc2858d208f03329c64c865500664bec651867d00be1e0297dccf50a3a32b497e867902661aa488292fa995f33d463c80d726ae4d646538ca526a232bc64c80330f3a4bea9acc23304624d749ac5363a67a33929acccf518f24d5c9a9901119de4d649ad5361868e346a808c6a30bb2176c8a492272022017402c8d731a6a330416b902ea6bf08c4119935da03614529add227202201646c1852919894d660179201244e40443f4805900b61e840038201267a33b42948cb2a5f74bec047820100b64d62657d351091e08c411982670cde406c0158ca1005a01446498caf25f64c541009359a67a3252657c79b0f423fd44499163221244fc6578cad0cf619fc35f8cb119361bc482f5351846208cc65193510cfa017c80d8ca1006a34a29abc147028232929aac141192d4d4e0179302a6a3326465191fd80be47f29a7c08f00be340297ec51f09ba33d420d841508320d3c9a68a6725fa485a9a6c13b028232429a5c5d90a594d2603588a8a09b02fc09b904ca68f14a40b153458a3a35729a1c053212d4bee97d8093000e051c6525341846208b402881b0876f0edc0db533f8d7e417a99ec231045e16640fb533b8ca619546a380551a394ce633d86aaa10708c4119864921054cde1d283cb1361430e118823321854cd62ec868d0d2214b2999c015002e198c20c85db0d7e43f435c5331881e4cbe3a4874b0ec14c7e3f1808a81af33d406b8d0aa62b016c101808aa3df1f943d48cc90a4a31d2664c0bf026e036a06bccc901ae4c5463c4ff99a02130c68440d781ae325a6c3c749195d32ae0a385251949035e6558cc9005a05046c38517263e035c0bd8525198d05ee02f864f099619f48f740d780be121c0a082fb005a02fc9978ff91ac601540298d2719ba097c13c87e10fca1fa43bf87a90f42035c0bd808a9ff305042628ff8a65f193c265867d20fa444298fc02d0a3a35c4997879b0a32014c66b852519824c7c91a532f8c9e08c42ec85db04663fd480782792292406c6ae84d1092d4cae26985291ae1361e207876505f6103c20d831f082a1d143a484791ab24cac6c3532d9ade13246bc532b88ce2fb2994c497107a023a993c7a701b54c960238cee9013403c4045323a64601540248c7aa64732040238d20a643335c98fc2091aa94c7628f8d7ca06f40dc04553078412347a655d307195633ba98cc5eb07fd32ae98c93071a1e1aec655865b262e09e298cccc9260e343c6559318a637017442953198d76326432d802d206a4c5e3f288990d954c2e119822f26154c560248518a6270cac09b835ea6131a4c15952fd9ff63ef434f87eb0b2f165c1f24cc9a60e3322694c08f220a44fa664c40f08360c7c6648cab046208cc98a4cab9a524bf46554d2985ee0bec6945217a42e0cac1938d3ca42f17642ed8cb90652404a6a7c233045e485a664ccc9081e106c18f8231082a08cc1178d4f193a354468e82ff0a2e1464246802b04d20d2c6988983066232ec90bc54102613326207841b063e08c41198cc91a9e32749838d1d05fe145c28c848d005609a4698921704f235243f0868b00d63ecc14d822f128a14942a08cbb020e2362983c23104664c1a664c23104663324983d01b0a31332620a840f08360c7c984931306923324118823326324c5c98353199936324464c832705f2260a98bc40f08360c7c66482fb13314c564cd9310a61b08c4119930ca627149428b5311933200aa987d05b011d4c3614782670c6e00aa982c44708d93326207841b063e08c41199305005632ac1338d2905ee145c2a0852511b204dc664530b82aa04c2984c231046609a4983c02b260b123428c53038cfa412a980c7450ec94bfe807888f0d4d260e11882331306260401552fd85f2326297dc091246a017c648851f19454be60e1824c9f7310e47dc52078d3e01fc90352f7853e0b5297ac1a5043d4bce135826906914bc62f09256a5df3f9402592b883df07a40f7802aa5db0edc1a852eb85ce0d3a38ec48d0a251c3e387871d0c994ba622f85fb03e2386a973c45f03ba094a972c5fb03be0952971c5fb03be386a970c5e11ee14b7e2f08f7110da181296ec5e11ee221b430352db8faa182296cc671229e))) (q (q (ReplayFast.packedGroup 6 0x2f94650808f0f363fd4834849697df017c0198d429633002428a8d2f1a9e1234207841b04de0c6467a800926ae08c41198b19005605a446c4b19881e106c137831919ea00bc004935711b608b4029849f09422c645f78d5519ae060c0c580930fc609d26aac02f00be31da6a7ccf50012001c46d8c8901ae17642ed8d552292017c01793570cc647840478d2b0f321afc81c8d4e9aab00249af4d438f3a023a697cd2f0f3240e467a82f70012035c00388db1912198c6a191e126be34ac35f8d4f8a2a293c8328d1a949f123420784190bb6293c82f4d4385ee08c4119935d1a4534be67a82f705da00249ab800711b63224697805f00ba34d469182bd261a01446aa8cd70412024a697ccf5005e00249ab808e892b3fd43c1817f092932266548c891af635c49ab8231046634bc9ae8d269a5f017c264802f18ef41a491548db800e34241198231091e236c134802b0012035c20c85db0cc631dc35f905f0a2a127c7de872d1a5b1c2437c4cdf9ac2133c6bc4c77801231dc28a4c8b8e6a0f9263fc12114a531de67a800911b6103c20d82330462406c18c8c7726ae123c134802b00a600b463f8c991926329c8538c9500b6080c9088d8698ff176429984d91f7a08cc118848f04d200ac029901b081e106463f8ffb077232046928cdb1ab20bdc10483a31572079410f4c81882a106434790a707c931fe26c8fbd046608c480d812118fe34ac6408d8305ee16dc50f4c7f846608c480d8a6105ee34943478d2d0ece1d2c6974c77846608c424782690056014c80d849318e64c8c17b8c77081e106463f83b907462f6a643c08f20b6214a640cd83219a429c66f820319d931f669b84cf1a65167e02e859f10a529466be84cf1ac9236e00488db0a29293e38486f90e7e1d82474d23b1fda479246dc8db046208cc80d88e8938f1d9c6a148e98d220b3445948db8012001c67a841b0462103c1198ca9191235ec69d814111b636244748d6320360c6469382d105ee4d1c52748e991b6362402e8141005e133c047879b0f323fd47d984970c3621e44e348db80ba0504017823104660ca442987f10fea202c3d0835f011e0bdc2678d272036358a360c15f14a100260038d090d8233d406b841b081e105433180090632236c6458c7d19020af44744c818d7213d46434c7d9916106c20a869311d331f41a58329190e1d2c47448db91b61b042ec8c810d2214d2640c8db08361b0420780090632035c3318c811ae932be64d8d3d1a6a413465c4c8184ce08c4119848f09be00ac14086b891b708cc118840f0836002418c901b0a3e32bc46d4be5805e00d465048db8a3e08cc118840f0836002418c901b0d8233d467e8d01192e00d402f81412092343c28f8d010d064362004ccf511b64d5436080d70a16236c29e8cf5083610546a7834b069e002428f8c831aee36147028c8119de325c68c82f708ce2f92702ccfd098a34026c2c74b1a0d353e6a78d77881e105423b4d758bb214d26a7cd4f19ea057c6b5ca6b14fe347e1ab8a60991f1a0c8254c81993e35546a98d1f00be19849154c75a03a036a474cc7f081e1054647847908ce302a46dd331190d1b0667a80d70d7e1b042858c750cc626b446d88e918e631ec64082f7247600e48f748e981ae147428588e9195f4cc4646cd6f098a3582641c033005e3262474c53d01ae1afc33189ad04d21a3467a840f0832176c64187610e7e1be432685250a824d344744c838e1227ec32648db8d1a0af446d49ad8d1a26b263ac0071a11271e2948cc69353014497648db84ce103c20c930d051a005c028870f07791b060038d0918f233d400380d70d7e103c20d83190cde236c4d4851d01ae1afc67a868d0dd226b4292832500124d3427a8ca71ade3614662805f0d8126b620d84150dd214941a449a9881e1cfc39d876091b708cc118901b04ce103c20a84190bb612fc28e89a919121a3435c8009190e1d2c3a190fd18fa31fc1f18479191e236c64649a9897e099c20784150832176c4d484c51ae235bc34686b900121d2c3a190fd1a6a35541f184791aee236c6ba49a9897e099c20784150832176c6b1868d0d7200246b0874b0e8643f46998d5307c611e46b58d6911b70f2c23389c6800f035c00389a911b6142c28e89ad09a2132c9a249ad9906130c64048db9352001c67a8231046632ac80d88db18e631ec64282f70072480426387e519061ea42948cc918e9236e207841b046608c40038cab20360c644d484bf19ea08bc26984cb26ae35e46528e051d1635b412f82f7240214a489e87e10fd2058c66185990f42236c52080bf00b2339c8d392349353001c1188233135226b480d8cab995613442698d5e995732142668c80935b26a40038cf5046608bc4d68c73191631ec64282f7240205143f2880b26260d7c63a832502d204c24d6c2310466134426984cb26ae357c6bc8ca51c0a35f47458d6d091a0bdc90087e50fd2202c3d0835f065234dc13491f50056339c029931519b126a60038cf501ae26a465584d1099626b42858ca0935b26b4687851f0a16348465f82f72402202498949ad8bb2176c8a489ad1ae532ae4d48cf518e6322c63d89ad8cf2195497f92009353001c67a841b04621054119901b135231cc6458c810986320c28f8c75069e04dc195854114d526a611982312036099c67a84d10996) (ReplayFast.packedGroup 6 0xc941958d730d7e18f482f4081800e015c0518081099619f48fc867d0996324442286c090eb194c24b4081800e015c0518d0b1a9a32a4663802f1f92023c3cc8fb3010233ac03d8d3b0d1621e2040cd0b1a9a331c65480071f9241346c480a3085a020c0dd80810d3221d4641c325211921d66858fc900ae00bc04787990f5a44b2168c42d000e015c0518d0b1906469c047879b201e0b446b88d4919ae20e469142d1994a028c6418d0b085a469c981800701060b44154807b0146015c6418d0b085a469c047879920721e6c807801d1a9a349c6548cc719d648ec915904d10e2358c32f8d891b1a21d46c551a7a34e132c7e4cfc9099235ea8d3cd7121fb134c2688d6d0a1635727e4c4cb098a142c6b14d31996e436c6954ca58146020c0af8a54885b001c03f808305aa10b264ecd3b1a7a44246994c739986339c6528d370d8200bc05f83271f911b068888c96885b001c03c80a301061b046a68c731a9610b426991a698e732740038079197601fc69880571a1631cc8ea851d1aa131ce268850b1a8d1b06003807900fe028c04186c118e6485c87e91a780f212d428e816314a543f690b84d30a3a436669b832719851b0620a800700f2106c03f83490146020c3604caf995e34c2824c04d2091002e00581d2a15f0ddc0908160a107079410e50698d26450a82ac211016541263378317051d40c60a68153000d407636d80faa037198c8ef5011846208cc322864700553fe6036917a8c871764818800686270c4c32143b78af20eda3dcc65f07521ee27e4c10d0f31361e1e4901e9b0b0c9c10383c9246a416c14b4d818cd20b1c35c4d7d8fc63ffa6bbcfb5206912ae26284aa9aeb08b4119854101f535be02580fa9aab056402180b69a9f08c4119826900fe00aa697d05520690d162ec8233045e04c41a2852c9a53081c0494d0f899a42ba4b3c2310466259a655c3310d0a428a086c2610f5a3ecc14d8297021a189c0e3877e9933134c33f91fa991717c41284c8989924caa4c8ccab1a52357a4c1cfa708d9235e03f91ce906720bc234480989a619548f847ed8ffa20ca216c5d90a650a0e900880906bd035e88290c0815f13248f040a986521fb442940a3800e33d464b8137028232d40368c78800f035c67a80070146142c46b8283097e13e427080a919120aec64b8cfd1a12340467881370ca64d2465a85251a1d02a606b80070146142c46b8283015e02a467a841b0462103c119842d0056099c18c898311b110b605180070506138406b850b11ae02c405784f9097e33d44698c9719fa342468086531916103c20a82bb19e211dc67c806b11ca0fc414e428381ae001c051850b11ae103c20d842d06320a04861828304ce420c36a864d091e0b2466e89fa885b035c00380a30a16235c67a8231082a08cc64482670cde011c15d82c9052600ac2478c99085a33744ec835d13213266247850b046208cc64c8cdd1f91326620d841502aa32d41a48cdd19e20c9c6074c8981ae028c2858cfd19ea001c05180d70a16235c64b8c8b0836105401d8cef05ee48ec3f287a919923222645ccef19fa23a602088e8991332d498585250a3e0d2c1618ff8973735846c084c31add235e051800719ea106c20784151736099c134831912ca235c17b8c89261614941a54c8984d2326c20a92f319220c9c4b448d7845a24841338c9901a6150446b4b9b881e106c0038d2f008e0c646458c89014633d49928c9719fa0bdc90087e51016341c27b8b9b1ff2147428f8d0f262632d2697c233046225fc0154cdd9ff233f2645cd091913028c00380d70836176420a866309f21ae434686930d220d2c985853488fb1de423e4c7b898619f489f498f898e13346ae40a3800e028c134898e98ef123c2964a5783ca322a42bcd1908ce33e2051c00719ea106c2078415046608bc9af831914ae322442b834b026204cc051898398f6325a051c0a31305215e52b885718ed335e2ec85db19460bdc8a44c8994ae33d442b8c77190b33c41948d0e98ef14a46804c73998e0c9c69d4b979a360c9c65b4b198d7e1a343744a57882a106c1a485d914ae190432386e90a65295e003898f931e1452051ca5701462e5a4c7c23104661234024802a90af2c64207841b26be0c64681800719ea035c64b814518e614540a28231046601240158c77131e33bc17b8857015e23624c7c98f18f70bdc6774c77881e106425f84c724fa349c6c085730aea0bdc6c58cdd07820ea44c24c7381ae103c9af8007046208b420c85db0466198c99a8515009213cc93e802b26621ae4389857f077606bc05588f297df45c49114b19891a14524b3c267008e00aa46dc41b082a08cc11781310a520d2a42bc231046625944b3802a8a7712949a54009a63e484a003c00910ae321446d8d6d00be293c67a9357194a001c64485d90a5a14bc58c90d71a6e14ec63b8e8a9633002446d8857190a33d40038bef1911293e11882331906406c5f24857801208c41198b19149e4d7463d453b857a40ba002c4c1007614ec42a8857000a4c9a527cb1911b600242ec852d081e106c137831918e633d417b80d7000e002446d8c890cc608c411986bf0d1a1454527848d1942127c9884ca1859a1ae258cccf5000e002446d8c8916322fbe998932c963333d4004935711b62c64651805f046208cc5f78c992036)) (q (ReplayFast.packedGroup 6 0x106420a829507d6321468a8ce107aa2ffa216c691009e10b46b046f1828e1266047879b1fea4792216c04f19be0174016842d0f361e647fa8fb310a6125c0268d0b0c36198414d8c831a5510b643c808e810f02040078007009a013c20d8415010e33c4216851f200a3fec64084990de2211609d8cc4885b33c40438081001e001c026804b019e342c216884510f3051c6bc48459a1602040078007019e012c026808719e210b402784990de335846928d590d831984919467b8cc2471a2ddc5bb1446060c51a45bb8316061450d4499801e001c0258cd0885b1a44007840f0bb2106434790a709c64ccc29983b9190203f47fd8121085a051c66c8e8b1afe339c6ab83a3079a3072216c22f045a28ec5248a6f0be2115421482510fae1f2c11e82370bc2178c0c08a83150216ec51442d18d22003c003804d09be1262043c0810d22003c003804d0096013c0418d0b097e0b44043842d09330b348a1442d8102003c25f88c1000e0134025804f005a106c2078415083210b428e851f200a3fec39a83b919020f946628d2519b6360c6ac81e506560e8c1048ac6885b133c66f8cd91d16429c3308ce71aae4c543f191c6810f133c685850f19b2021c04484cf097e23042c28cdf1d161a3c85386611afe339c0b58d57238e0f341efc7e10f76074a168c00f000e012c0278cd51a660f7c1688147027610b46af43df87be3582168c00f000e01340278d2100963354040802d083610541688cdf0a3e40146a98cbf1ff60e8c91a83c524110b468538ce500b648443a48d668103342c04082d11a12134c26886c087bf0804101936285a334240408d0b05a20f7c01a86c0885b147c65f43df81020b4442282d1085a0204685849907be015c03c850f1a961bc469b43df89320b4421683df0a3a34dc02e867b0a3a14a4378ccc302764c3c44143df8932194c24982d1085a02041ef8d4b0d2b143c68543df8d2a485c1ef80590de221d609d808e8de31e643d08fb31126450464e43df99720f7c02e88a88d2b020c07e88db07be04cc0a886791a6e01744c8449985a210b4040849919ea21d4685813b0d2a1bc444748758a5214746a588398276330a24cc42d01020b4468584990f361bc67fa88748cf714746a54499891e353c025804d0ca6126434f808f00b219ec2948695a2120f7a33dc05925fa330a1efc5d90bb64c7480942d1885a02041688695009e012c026883910f20f7c294867b0ca61ab424cc00f111e224c7fa900f0f421264047809300b608043788ccf267a336a378cc89260d19ee6908cd50caa359433c86a9111e403c7ff8d5287bf013c43c804d0096123c68583df1a42335465f865500b2023c3cd87a1201e224c13d86a9075219ec33c8d671ad21bc46b243df809e21e4812822f10863fd43d1888f011e024c89f805900b6080433d8cb3199a0f7c8524c89830a09ea378c6bf0de219ac82f48799a16051c09e8d47197614a46a88679227e324444748398d2a003c21688390266051c09e88db197520e634a800f05a210b441c808f0126017402d820119c64cf469c483981021a54026804b009e0054168842d0f42224c41c887900ba326243cc7a111261e6c7fa848f1a1634cc64e8cd30d7e1a5c8b1913f1a7e19ec3358d410de2193241ccd21231a346a34ac2d1085a123c0408d0b046208cc6a78511107221e464a808f0f361e647fa8fb3191240946908d3304ce220c01580790d293256118823300ae017401582671a3521e604082d1107210b42478d4f192a21e241ccd0b045a08cc099814701f620e47f68c88992b342c288879b0f423fd44499025244634ca43cc08f0f23017467842d1885a123c04080831a1600b401a80331a9e14441688d20885b02046858879085a1e44643c0350a2233f2422c6c11a151e46685822d0466321c64a88450266143c07d887505da0c5c42187911d15211664a9303108921d643a86c0992b051c64a879b269d32567fa8c95204a33f264ac5111a15321e685800f009e01340758c871fea21d46ae86c11a42051c8fe4c87990e211c8878d00990f08cc117805f00ba016469a8cc1068e04c2216cd0b1a92017c643842d011e1e6c648cff51913143c2888d4b204a351a41ccd0b05da0c5c41c8d1c990f017c685842d0266342c1168233190e143c07d85111a960bb418b8d47204a347442187918f2220e2643c04f1a8e4cec33e90c490f3020468588738bb2143c29648459a16143c6b646c18a1e14446af46958a2232fa216c0350a22351a168c2d52091020668580070146015c216808100ee0b448d38695193634d469e802f23c2023c69b87a11126142c64e4695800e020403b82d11a1610b48d3869500ea015c051867f0d8200bc64a905d193d1b0633f800700ae028c04787991f664504360832920963522360c67f0146412c6b94695800e015c0518d4d195234ec6c4802f190d0b460408525000e020403b842d014621141688d71195234ec01790d685a310b4040884510e6342c003807500ee028c168867d209600bc360869521190b46216800700ae028c1684873800e01dc08c80a301060b5452a4845991235ec2658d6c8d8332a464a8c9b1962132c43942d19ae2328c6b6802f09a647fa040c42d000e015c00f80a31a160b4433780811ae235246608ca3017e43f488887991f661eb48858d35021e) (ReplayFast.packedGroup 6 0x215e22e923e9073077422f83e08fef1c543af47918866116c958468f8d1e14ca2b8c0530ae249f2378c7710d2b1b6c3b1468fa0ee01e4296466380e20afc05b4643808e0b14189453b809a0c5c14944df89c2355224ccff5201e449a216c071058622421f4d14d0bf2199c80c85aa868f199c26c807f094646cc46042d1875209ea14ed11f053506e629e852e81470f2414e409b8cc210b2003c0071a0d020633080410d29001e26f808100e6139424783471a9e08cc118802b12ce001c68585110a1e430c25e859907d2106420a83eb05a2001c1a386a30132053467e8d03045e026c05584cd12a2272448681c119c1026e20a841b069225c44b484cd0a75026616780b68103020463c82d11a160d1c04c809b000e144467a86430146001c68585d90a5e048424c81b88c8708bc2ec82330a5e40c409840a3931e35b42618d5e81373fe404cc09b2662342c20d84150a16143c051800700e201b41a48643013233d2321c06d196902660388cdd19e22e8c193809914cd0b469988d0881374cc42ec84bf09be13c427b8347013635346b8864305a234ec29785d9206220e429642d18c8608cc117806b216e331c81882d10261190e038806d1a7642dc6634347801e010c003409b868e026c3214499845a08cc24c409b8136198c00346439a1608b4119864309330c5c07d43478c8612fc2ec86630de241140dcc22d046603ec17682310bb2176c117868f00560d1c329842d22923a2c33e91cd111a23d40dc907722de4d8429643478bb208bc6ae8d210cfa195435488f5111a12648b790771a660d1c296468f845e09a48bd9077064a1e4432a842d1aba1a3c69947918bb2176c8a48d1b0d1f01ac347442d808210b2378cd1d1a8e010437846638bb2198a34ad163075246c2331c14d0a5d14ee86c8d4a89bf020463c44999abe04fc65f41b99d1604fc65b40878082198481a40819a1602040dc808726623234285932c8147143c0514087810e0204685841b0bb210542478d4f0932001c03c8349110614cc24780871a9e126400380791a16020420a841b0692220c26f8d3d1a721d0c3a589c71a81137e0408cf5091e021c6a784990146001c03e80791a16105420d8349110614ec26f921700ae198c6748d851ab1198e0518083081e10543a5847902be215c53244df9972332c659859f040e32f224cc1b91a16144424780871a9e33d4041841b0462105411984990a3e01e42948c7d14a200ac1a5832904ce0b344b444999a16123c0438d4f01021a4420d8415069242342ec86950a6506e667a80870102106c20a84990372123c6a784df0a3e0d2428e9217181d126624c81b98372340224cc66319ea021c685848f1a9e14444c887f711b604cc3c88cfd091e353c11982310056099c4398035011e1e647d988530a5212623fbc48f010e353c3fb805d00b232e23fbc415091e021c6a7841b069233d43fb82330462264401586630102342c2888a3b197e34cc19389ad134128ee1338d0b0a22123c0438d4f19ea00d4047879b0f323fd47d9887323ca125c5cb9228935b1adc4b449918cc602046858511091e021c6a78cf50836105402b807d00f21fdc1a48883242e264401a808f0f361e647fa8fb3113e125c30d829b226a34f24c8cce51a6635946a9868520b9220e348908c893334ac24c8d6490f3456c3f848739a3634cc24cc0330931198e0438cf50372001c051866300ae007c6b68d4f00fa01e46394663800e007c0518cf5010e342c04080830836105443986630d22353c03c834902c6299c84692168cc7001c02b80a30372198a439c515000e015c05181b901021364331cca3005e350a0dcc081037200bc018866317ca324c8668ca68cc7342c64381b88a77142c2878be48373342c0dc850f0cc614ea422c2bd209120e6119822f068e01dc09847f7828e20e2331c0870372342c040868d0cc6017c099808f0f36403c68586bf094a17643748121209614bc30d8d7505da0c5c81a8cee8cc708b4119901c87eb007c83341b99a1602041fa8007003a198c346801f0d7e193420c85db1a5a0074346801f0d7e103c39f81b887eb017c051808f0f3e3a6c3cc90391f66001c67a80871a160204331841b082a1fdc1a788450d2601ec825861b0d0632b4676922b1a620af490682b10732356c1e2820707e91fde051800700ee1fda422c4a5195e485c91647f7a1ae412c3418d3c8de3342c116823301f60bb418b8d1d0cc210b624b8fed2069021e0438cf485a30c9434741518cf6082485687e8810f342c0438151001e21cc00341519a1602040a886930bb2003c003908d068e021c287852e82a30b44043800f000e0134027802d1a1602046998d1b1a6a017c26281510fee1bc469b4151801e001c0278d331a6a13140168d3d02a21a0c9018cb885a3021c0078007009e0204685829500ba10b464682d10fee054490b88450f323ecc429829b0d1635ca422c02d108a023a3fbc6bf13590b460078007009e021c2168c8d052a013468580810cc6020c16884ff0d1a3282347c68b0fed10b6998808085a30a54016800f02a20b44660918b19950b4602e813b011e1e647d9903910a641946b94151883610541a58007046608bc9a581510261021e0078007009e02040418d0b083610543488087052a0b44216868f214e138c999834b10f2340c2678cfc90f3)))) (q (q (q (ReplayFast.packedGroup 6 0x1e22904d0311a7135066a092091811485e40692138e2a4b42908c179257147be1dd841d04de0b6418151e583563ea2818c7dd080d36261dd866f051d20365ac84390e2a1b3c11391ff20624824906842b01a60b6c6c491e507021d9436383070ffa47bc222880ca41b1b3c5fb520986b60d645f55031a3fe1b3c60484251a8247ec3b89031105e480e224846ea3ff1de48fdc439251540c63678bcb08561f2c3fd90309ad335a418351f9852a0f8a82fc1a120bd47d603a81f49b1310ac3e487f9046e362418051e588560eec1de826f02f247928f8c2db0601413e1c0904f06013ea62d78fa8a3cb479411b4d8982f236228f7c381071a208c2258c40a3db17f474451eb86b22fda8f2cd6906012da65b480d31605478e2298fa51a71478611182190b6e07fa8efc3f11d5947566568ec0a39f09645ca51cd9fa611b28e3c54d090317bc24051a58bc646928d8c1db228d2ace5598bb6a34f178c21291a5830608ea15ac6e7056a0d228c4c1e12511461e92a8478a2fb060c967516d802e00a40d8516388b611ea8afc6990dd13f1639081bb1f89456e07180cc8e1b35cc8a343918aaa1cb438683909f7b11542f88fbd2551455e75583cb1da945462db85a89bab130c6ea510988aa4422718ce1b00ea3eaa6f4ce971c2e0cc475d40b3808602ca6e3cd7304a5366e6cd8de9028638c26c9cd9b1b2604e46e35149896245062fc852ca273010c05a51358bde115452881cf1f790ece1d9841ca12b17f470d90951f5544b62db8220a24f1adc169510d80ea3ff2884c2e106923f8407e86dd1f46322a87ec071056937267058dc9026a38ca879c07123113e8e7d192a88f83205c3e050d98376386a5d8c5f11cc92ace55983f11761432e1fd846f084a431654f83f1167d338e7df86cf1a56338a861c221057e3a62671c6cf19c6430621c87712515338e58f844908de338c4174b8d96d228ec5c64b1f884a108c58f46cf8e2a3f52366c5e304751876367861d0d9942b62fc8c72a13f1c640d283be8edf1c8436e876e9ff3171c7fc509583aa35ca847c5191a3647ca846c6e7005604a4947508985d21b1283cc7ed258941a60698df4a0cf0a141dc505f850a0efa82ec6c70eae0c0c827c26f0775338e3fd87cb087234ac5fb8b59208a034c38f81a519c5312e5f08a3b189541165fb8a3b18dd40c621c8bcb01a628ec11b8c1302f21c7c671c765077e1b1c671501d88260c82809c1a10771402e2348a49084a2c7a802c06d00ea086a7fcc6b70ea93f26173841c9a47348c4654fc595063ef67d1824e9d672a0c921824e9b1b1f2c1ae8d849b1706941c78d749b1309bc1df4d85905e11ba6c1c26d1a9d1c5e954900b19150b96172841c851310d41448717077534e62f88d389aff076c89c4d7b80da02da6aecd5d183535e607c82469aeb075493a4d73825642226b8c5b10a9e427a6b6c45104a104a6096910c824704a409141a7834e4b5a6b4c7fd0f9d0ace03d82b29acf06540d3802a9acb3f4c2374d6383ba096a6b0cfa708dd357e7d382509abb041c5ca4cd78b6a335a6adc35b183535661de83bb2682107237cc417081a0eea091c12300550e461c886f8851f0eec1de8051051d355e10687c58f8a20d26a9cbe107e22b0a6a8ca15143219326a7c38f00552e761ae8b9c9a9b0d2c69e834e9a973f648be841c9a932a7c7328b029a8f111c2218b7c9a830d6c1ae8bca9a7f01348da4d3d80ee0ad269dc391083934e608382509a6f260c7324d35848a143c7594d33893a144a698c0cb05d534ae1ae8bf69a4f06ac1234d2585ca1b12691c83708d934867da91148b7f16fc9604d1f888e094268ec53d1ccd346e29e85169a1710ec07c831e99db10ec07c8fd699d7117c20e4ce9886e494a673c1cf0bde093a672c1a50b050df618e832105c20df2671c26f0609337e39787330c99336e1c083bc99b30e348c34cd7896216a20e8c06703a1335601e921090ab130442a4cab80c632aa669c05d1b09333e33f90c0875b109c1d64ccd80ca43ca665c4c723d5331e33e91cc998b13348274cc3898645b2660c05d20b932fe0089094958f1c645634cbd8bce3f121a3cc83068d0b4632f82d099770d6c68f44ab80be12aa65cc557259132de21992b0996717bc97c4cb180624c52657c5f124b132b621e9270995310a492b4ca7807a484a652c66723c5328e02e91ec994300e48f24c9f80c6432a1c5c265071514262448508904b122441248278912209a3dfc2050f7d2a0e2f88a8294a3113c52847f788721fda26fc07309bd327602091e499370b048344c9980d648b264ac36924e522ce34888b2992700fc8b14c9180de48e2646c05322bd322603e91f490e301a44384c878d060cac35d86e2990b10c4121425b8bfa096a29dc66f0a75320e2478d4e990301548d24c7d859248da639c07f1f79307602a908e97cb08b421f87650dae1b442ee85550c992e8e22d92e2972f11c412280c720052b1e1c69078950711543b54a818872069438f83bc94cf0a7c8424a518bda4932524c42306ba11a251dc5e31ee127262f88fa5117e093c1e6876a84b71184097825a938f1dcc4d6c5e90c0926868a88514932321ec302498f81de4b1a4b8c5e712cf178430241f183e2455a240c481049d254621b824291b717bc0e1824e912317f4441c11f1f5521ce302830d0ed5) (ReplayFast.packedGroup 6 0x128422f81dd1b8d381e069842705b6114c7fb882f08de318a239cb591836034c113813306f6350416d845308e6404c72b8be11c0d404e22982db01a6089c21382371fee20bc809905387460e748c28300a027114c5248c629caf034c1138427019204cc3e787cb0ffa20bc18383010d8e1d7438990131cae062c1d18a4918b5395e5f08e56a027012c89490d297c3109c5f0447385b6034c2138d410ec61d8436383070ffe11cc38990449fef10ac11387cb0ff61e2411b8fc9873e0c026a9c29f1fb934ee035914519311dbe22a85f106ce116414f8d3b1aa61f743b888c908f2102c20683e30ede0d2a6c9c6b705a935662e0857a9aa7117414f83671a761f744648a8325521c8436e92bc9a770d9c22a85f124aa093c07e81bb19cf339c42b4b7796ee0fb45be4ce7882e299a671d2390f99322e6fb8e43009644aa627c5c10ea92fae3e487cd1046204c9534be18f921f3c41187fd16d310141cd8300918b113c39488c514a12c7e1c9841c956719a4148470b8e1641b219bc337217d279e7d288bf1d66105c38b49e38e6a079487388d722a1274e0f285f92175273e21485e3031608ea45ec44308d91c5e22a87169033113467343398b821d3a15ac7cb04750a8e02a91a88543073c2f783d91032093a143c8130fb10a1618f831b009a46fa064c6cf08720a1406482a108ba0e34116841d2572414c7df82a314ce0a7c15a83e324261c541dd8d2b050e1cd43978733117a0fd419c9120917b1d0475a42a38d9e0a841c6871525890a1606482a108ba0e3421c82a3178a299c14f83e323f61c541de83bb04ce0a1c1428eeb24e61b4466f87410df31244246857a856b0d9c92242a382661b3c064843905420e3422e82a3178a3f8c533901319c607840eb89e713c6273c0158c971f910a8e15180fb251608cc45e42a3809a012c1dc42a18192096438a84390ec21dc415186cf25f234ac1508fe5056a10e406481331bee2acc7568b6908aa273c805882d1f4a22fc64592a901fa04d436e8db5058a0afc37c83bb08220d4a4e7cbeb01a62d1a151c4390ec21dc43b286c70d9e4be469582a11fca0ad46a982a3163e351c86290cb2562034c41783050f9609bc935823685471b3c97c82b51aa60a847f28b85168e310422a80d3139244d464b87c918be28ec91442a185464ae40ca92ef25f20ad421c80c90d9e1c5496887650ee234ac07286d70da2143c1508d471a762f844e789d315b62df4606802b211a20b41fa8fa50722236c6274d3b85420a8c38a86cf25f24b446958771056a34ec1fd882d1f4a2e5415a8bb115e50a8621c82a30e2a1d9436886d701ca4b443b892b9032a4bbc674905f25f20ad406489e713c6477c015839105420fd483386b30e6212dc3504d3b9a8e354c1f88c0d24a62aa2151c1330d9e4a3c82f80cf25f20ad421c80c90e2a1d943b08d931ab21b5c368877101f6422c695802304663fdc69d864d0546419c1a94ff78d8e104422083bb04de4ac41828ff6a5631fe43fd8fa5105e432c5c28ae31762310282fc1330d9e0ad497c8b9d15651c1e0c18da08e0710e495842b5856a4be46718b8518821b3c6718beb1f7e2d1c069820108720e6438a8dff1bee0fe440f88ad0c3e28ec82f87c88c3f1c1c30f8702a0bf11344e487710ec10ad697c8ce3170a310415a8ce313c604cc7df86cf251e10e406487150ec21d9482f87710dae143c845913518be0e442fc90670a650ad67df81330d9e032438a8d93258a0dfc20882b4a5f30324976c459196d22f67e488bca5d7108c18152c1825e17f47e5906725814b260368500a58b10e46c487649adf0ef402883ba917b35bc45e52c184b617f429a85dd0b3a22ea947c025002e03ea945cd5901f608cc20e5013850a404a944c5f108aa093a939c4390e3e1d92938d0d51475496622a89c8a4af010c331525588aa322a559cab306fe3ab2929c9c9105949362368fa7176148de2878530a45b0b9c07280cca42f19a433283be9a5734ac6314b9d973a2eda906c6dd01fa0d328efd2371881348e691876ca0f30b9c06650678dca1b9c326504f8a9e16b4704c49d0af5366e0f681e700550f4e22785f115060f4c1274d93809601341df4d59882e0b9c07d804b20cd0ad684580fb00320b9c15a92ea99e7364c6cd8135027a38225e5d0791819069e21b81a696df46cc638480d8aae1772064c6cf249a35045b7880d242e1dc421b81330e2a1d941bd8bcb1f7e33a47f28ead19e6033c0648d5908a6354c16d8c6308463034827882e9aa7354c5f54d59871a117c6ac4bcb901a10dc38a87650d8e04cc92686cf242e0dec6a08b6f0ee208b45e58c0919c611242118c0d159a20bc3fd920d23be3002906c38d24592dbe099880d249a3f9406786cf1a82485c3b8843716de114c90682db06f6318c38a8423181a20bc679904e981b108c2374b6f8266203492686cf1a82485c3b8822d17962dbc604845519c6108c2378acd105a4bbc7d288bf1916236c95480fd182e1b7496984b10972303405a80890b2a36f2926c779242d490e14a83e0a47f1f6491cc085041948de5718c5b18be17b43948a510a9a07142c651e58e32479245ed237117a0ee223ac4751c2d3ace2f884551f4a22fc7595237877219cc1de523388be0f8a916c45f23dd48a68d98c5aa44701f40fd4ceb871a33aa827c7fb209e)) (q (ReplayFast.packedGroup 6 0x30ec629842107062856234882f102248441d742cfa08a30ea140cc4b08ca040c0998fdf1fc2352496887090e224a640998a19142a0b3c3698d5119be1acc153875305020b541f385c720650b3e50a92d10e2210fc06482cf182d3f8623280c9114d3f7e6ad813308ca35247564fc58e5a15542d14fa99ae646c40154e57830a4b3a691c2db084e1e22625cc4b1a46318a6aed06716b9354e21f9013182e3fdc359875304264ae26a4ccad06f5348e081906f087e381c9508d229a8f1acc04e82a905a5348e0648c3b18a60e0c0648bf71836357461d8b95084e0b6c2299255045240c262dd2b925de06d2625c1031802318a167c6b3054e0b5416780470525310635982ce980310fc8b14bb781fa44825d5c45d053e11542f88a671f8a0f8a5b7c7fb0f120e841814b038e6a16bc3a74aa9887a10723c7c023003a04c237bc4050702490c19943d987de0f621cbc6f70aae0e5a081c10317890a1621e86db050a3f52081c78f02062aa458180c918761bc45d58c63208a2d64224842108da20bc3e589cf19f22dba5d5cb7717292e7622a924c970b0e541f14b7786c20a7c22e910896bb0d8414f845d1fc12d462248d22961b43ac1664b0384b21e3a575cfa5117e1c5a3b4c6dd0ed11e3e3c78bc48de310f4378478f96b23004081878f15d6306a554caa902052bae214843d08a62aa4575835b172a34e47d2882d0de211ba575cb851a721f5c3e589cf134a316a554c36d24dd269e8478320918b06145a8478f98361e3c0818aa9118a269a554c1030d2b10f434a49a798c6032461d877108a61084237882f0f962d644e78c6f134b1c4c7ea497b87e6473465442818502029416b497784ce09a416748c59ab6318a453d05318751e3e5e2810306da116c7ef4673838a2312239c39307c9040e5fb847301923fbc339877102062c3459a8b47084e0d7472b8b03088e11bc4168fa5117e2c0c22385f115064954954824f0e4203f436e81bb1aa62cfc1f691351a920f545aa85b721863ab2081c6730ee23fbc23980c90856034c4d2897b175625dc5ce8bb71cae2d74223846f105a20bc7d287cb134e3dc411b82df05ba172c0be818704a2040c3c788a7117e0c9454192a90d021b8a4d2c6731fde269472b8aeb01a610ac3b8835d1a8e11bc41787cb046e05e47b885cb147620b445f8fa501922aa46208c4b16ee402c7564c4b9032093c0dd821d0b8216dc6354c4196fa312c845824e95d731043b88b85226a317c2f880c90856034c82f844d15d627243e48a3b046e316c69dc17919171c4c7d44aeb81a6032467c8df723662bac9388c5a971b121c69d49a59cae11cc3398fef134a34ac22e829f01a610ac3b88c01191643145c6844708de20b441789a705b233d25c6cd2b01a610ac3b8844908de20b441788bf0f963dc411b8b8d0b9605e41d3871320163af2862c0d31802432c645508b83764312805c771171a4a1c38985c10e42088c16587509803032461d49a59fde395c2398673170a03246148d2b08ba0a7c069842b0ee204cc22a8c012016269416c8cf50f9228ec11b8c5b02f20e9c1d187130b823a4460e8582a01730a43b8900b02f2062c62d87130b823b442c183a9183a3a12805cdf708ba08dc72187c9009622fc759908b2552105c8714c0188aa032461480d3085604cc5718c010302269411b82d90f9233d67d288bf24aa4aa407e90e28ce72f145ac86731fde402c72b8cf51a56032461d90451d5933d60698d2b19ea37d421580c9170a30a46208aa90be23ab457587d70f9628ec11b8c5b074e1c4c75e500b8ce63fbc72b83551552034c21580c918c6402c86583ed1875402e1aa80c91846402c41787cb046e434c6254aeb889a093c40c81bb18be17e42db91b30bba08742ab804b036d2aa6069842b0192417c61d80d30856402c416882f1f4a1f2c51d823702f206045548adb15d620643898fa915dd417e5c28c2918822b8c5d881810fae1f2c11b500b8892402c822c3ed18a526960698227134919ce7f79045019230ec09980d3019234ac7568df520be44a472083a707463af43398e8286731c4c19c5129a51e012c07d8021004606dc3898c090b821d7435a874f0da2337a822c0c9208a30ea890c1bb0e421b747ee50459fde395c8228472a1c71b741a95045a0be034c21590cb18c62e5450c8a15089217c480981bb049e1f5c3e58237208a0e9c1d1871318120b1c74850d382f230242e082cb0445404e8098a66a197034c2158c63172a11242f88a49105a20bc7d287cb049e08dc82281bb02f243162e0821ca0bf034c645c0c90266322c829cc6307e62bca645cc8b03022bca566c6fb1599404e961840b1fef1ccc60b4fef8ef23fba339c673009a0a4a5b7cb9518a631bc89a8b6e876309bc1d84fef88e610cc7038bc49caf09642394e0788b23fba239c47317ed313e36b87110eb9305e3b187610da21b5c8714c1388ae11e2239cc1308e62d62609d1eb183511ce0648c3b18360b6c2398453134e1f5c69c8b9488e711cc5fb4c098e26313a5f0c7130eb926965f089a498032b8c0c08c8a959b1b1c3ae49a781a63fda4d2c0d30856089c829823688e7032461d879116b211cc3b884271a8208bc0698e07181226944d3844908de20b441788bf0f9617f451d8237182605e40c087131f5217745668c170aa6170452885831802) (ReplayFast.packedGroup 6 0x13347f35377826a022a9bac059027a134c047537380b64dca697c05f006634ba9b9c033040e024230bc5f70c2d49a638f9268a2c319648b053719dfe3bcc2638ee6a6df196c99e536d8b82160a9b5c0f11901220627986671101330634584c9028e33029b4c0551906481a987c67f028e4c3a82ac06f20a94d9e270815d1a9d2156032813910a94d9605f80daa6c701948875361911a40e433e84aaa6bf017c018820901214d7603588a2a6b713dc10b935982ba02ea9abc8952215165e7f9859718e54d5602d820723ed4d4e8b58092a6a3212c887530f8d524414987534f8b7a06d28e8c05d026a4742891d12306f50ede02a83b6a69b00bc0a1808ea3ef13448fb534ba17a31ea9a3c64f0d4d4d1639885a284c30ca435d8260a6831a2c64f8fb5010d4cf617c9034853b018c193829ca67701c402382bb016d4cd63b99286895f01a42c384aea6671a3435c53318d760bfc365429d8cfe0a72996d1b318e5092e2238421070611a4125882ca657060c67191a4a64f111c2f58e5ea51b10e49465325838239941f7923ea07f198481f427d807a197c13e5323a01e479a990c7e323cd4c7e39f87431e093e562928f94a63b327c66487a90fe1207640e90cea20f00bc8834d3f858e34fa98ac033011d4c461888c80a61f01740474d3f862234fa880c4f922014c361d282f904ed4c2e7958f671f1e4c1e02091e6a5fb0e947bc52fb9162187a6b2cd651f3940fe81f849aa5f3057405e5187885e461a831d0630c3d4bc643686028ebf10cc3af52d58382113418552c1a1aa093a95ecca921aa236a339c3830ce549a61c69268a5671de495651eb8e2a47aa235c3ed08d50b3e3bc82ce861b4aa41868608a563178451f44fd8b7a1ac427e46c58da21b1238dc6d70e361d92953c42904754a8e03b9308a48b491429852a188a621ca945c83707f532fe1168cbea4af055c92b4d75832635d2563c437158d0b4601e82d0a11310a49785079824e41e2372c6e52111106e20d80070d8e103c18f4495890a1252086c061021949362f892d4a25f19e48975129889e2ff2890c42524993d0e21591290fad1e2e2f4878b0c0936ce2cc8db29c5f3d0c7178e37065238ca7a1cf4322423cda940c42b047949c63e591b0a4d710241f252538b8e16dc25e524da39a08f2895c1912255438e08390e2a48f111c46d503d80f642026f6c4472079379e5fe9135180d35b60838d6c9b2b33cc09d8137027e36526e4c5f90b49363e0a381451b1d36ce03e84bc8033006400780fa9b3f17ac3e487cb1f4a21f4128813f0c0d361e6d98d871b3205046f34d979b92365c6cf81411bd949168d084bca48717a472f5239884a397a914c6310979365e09b813b1b2d47d6215823aa3d710e43b251df882210241dd51bf9ff607c4639431b84ce0c6a693c4371a4d45162a9914499d708bc6754317862e4b328dccd6708e146c6212823c863709ac18d4cc380be330a8d4c6c7000d44ae2ab912a962f46a458b835b162146a61ae8359164546163328669077545a622b84591ff51c3e21c870f0ec921ce2f488729b0710dc6c183bd0776099c6b3516383760c2a6c8c26704d20b4a46ec2671b2123668b188dd06ae23628b1c35d06b62602075c0eb005545161c79168a2570e3c8dc40118022003c09851298f9608f26c8c2690599361e09d81371b21353e0398047016d0c2e2f5830b049d29d67468ea11bf63c047648e690072361a523cbdd14ea4b7c59c40a380ce028a520ca41148d2d9621b822d1fb2353c20e4a4796ca2db41ac8a469e870cac1938f42a2430cc47ab510981de0912520d10916c20d6c520510986ae0d7452147d58bd6111c30387d504a143ae4c18250a1c7114498c50d98d0a0f0a869cf4b1e7a0ca47b443ff8bd6111c1ff4717917e3e94170836508ba1c5a818c0ab0d6640c2865c9cf21aa2062862c11f25c9430e00d800f036d42fe08f92e684971144114824aa0bf117c4484beb844e062c5f589ce9107114446d43d787ae2f12143c383085206045d882870755205e2fe845b11050f5e82f80bc84973e9440b882304960cb41eb508b853e4a0282fc10306e62a22829c3831a4541160f082ab07cd40c615382d49fdb3fb433d4151806a05421fac78f07ea1932809c29f217e215a805c66f0525401e03d90069fef1acc3a94fef983a0a4c33785129fc335e48fa4fdf8e920b4a7d7c0f31c2f066c1234db39bea36cc09a8e169af3008400d813087eb0fd4012813085431134150488ba572063c44592e68533066c14c4d5d9f5e29426a9c5fd21b1352621d8d789a73114c69c48c583022312695d2d116b1279e22e89e68207040c5e24c4ba56611ea50ad24725461d7a453c43325050b3e219929c850310841d741039896032414082cf02060a04625846518a6229c34a8d2a914f032461d838308424b4437d844914290a6607a824085030a04625846502060a6422e822d087e3f640648a191aa6229a445d2ef02450a6608192d10e121c44140845d045a10fc7ec8c4b08ca286414c8ead1aba34aa14cc0c91876108450c92d10e121c4422e822d087e3f6414f844906aa11a44168fa505322e542f8824f24aa06ec07e90671fb6299a14cd2d10e121c4422e822d087e3f6494e92c084c3098444582988503312c0648281059e040c96886fb0502312c6ad84490192))) (q (q (ReplayFast.packedGroup 6 0x27ec12c848f0052007c24684910a7a13fc7a38121015a06e42fc8f3d03ee15f448c8a091cd24e1c3f94f47891a3d047a2c6db0a253d06246928f0a293cfe13089fa9e7b00a400b848d092245b48ba81ae87f30fe447a4f378bc23c9a799d2471f4e4c1276cd38b091e123476c8ee509863bd2798c5e1084a4c9a46ac48d11aa3b8a6eec5e10bbe24ca6eac8f50a7227ea6e6c48f091a37546ee84c3099637326eac48f091a3dac6ea8f7e9d1b00a400b848d09221c4c7464f2f9c3a11b2702ce0518f13cb6301886d23493cae3e591a49e5306149924f278c0621b48444f2388a24af278fcc01003e009494c880f0262191431f848f0dd248dc7f24f018e2a3bce3bc92d09d43117c0ee91dc99cb1c642e08ce494eb067c2e08a749d1b3ee40d7858090cb273c43285629cff03bc28a4e5d81de349a71dc5c7270535660148017091a12440db81af0e26356271cd0d5139d38de1c68e0e9c6b1c541474e2d88b61c0a123c0ef048d383e38a8439077938367628db509963b2a6dfc4c51b7d2e6e2a0851294eb1234248857c923f08b47e548f99fa608ea46ac48f1de234842618f0a903f114c3c547f391f224d40e1891e8f633c0476483a51d191d7e2f493348d0f0b241484629a5522352241c491090517de1b18fea890708bc2fb43f992c6041c4d743f788b6483a087c7b1021d09862468edb272e1a1c9cb93932712123453a939905920b0c24182611eca3cf47b38f27010e38dc03587e11c6a3ecc429881e84c3120c130939327124e6416482cb07ee3ccc233862887ef4e5c3af806b0906098453a848d07ee3dec7c880871c6e1f8471d8fb310a63e521fbc48304c24e4c9c4939905920b2c53a846707ee0be44f7918713350fde2418467272e1d7c03583f927124e6453a84bf003e005c2468f750e763c3c04a83cb0fde1fcc8078e9b24760fdc706820117351d7e241826127124e4c9cc82c31e92119c1658629817a27ba1fcc48327264e249cc82c3059229d424683f91e7e3cf478f8f411e8a19641d28e0f0fce4c5c45886290e010fe6241826127264e249cc82c3059629d49cb806b0d161d7c3f78c9f07f238e23afc2c9091a403c707875f1e65383e73f8e0f0cbe0be40438277074a3d923afcf2708ce1d7c4f74e0f9eea4c1c7b343f9a72e1a2c2418c9f00d6214c9cc931f07f238d440fc5251ed10fe69cb868b2726120c64f806b10a609849c49399059229d425f801f002e123423388631c1e02d41fc8e2d0a4a3cb21fcc2011cba0fe440f900f1cfe197c8f3827700820be47ba4e7f9ef2021c7c74e5d87460e9472e82111cfd383e97c89ee89074e4c9c4939905963ad2130d39327124e6416182c905964e5c24687450e7e09847a88f4b1e463cdc7ac8f5b008201ac7504261a7321cfc3a2939327120b0c16482cb14ea4e5c2468e0f0d163bcc0358f2b1c721fbc80782611e523d947bc865b261909869c9938927320b2c161873f272e29d416487451c1e1a2c779806b1c721fbc807848d1e56120c32c80871c5a3c9c7978f310dda0f2c29282611e59021e17c80869c73214c14d8e39012a434c2928e349c733e4c2928e389e573dd47958f0f1ece3e3c0208ea19d420252779d397272629d49c4939905920b0c3a2873f1c1e1a2c2468c9f0fde403c779930b1ee93bce9cb939314ea4e249cc82c905861d1439f8e0f0d16327c3f7900f091a3bcc32d82f904ee38dc97e8f649de74e4c9c4939905923a3271bc2f92681383e2468f3f1e7a3c7c7a08f451e8e1984020933d074a1bb49c74b9b82b202d22fbc5f70bb929d62878ef327261b1c5cd9389097e005c24684910bba29d42a085211f12383c16582c90f5e3d5c796939b0a4638da9cdc03905ee33243d587e9206a021c30d931d1e7d29d62a0849127261b1c5cd8ef30bba17e429185fd1dfe005c25f801f271202d436e939300520b2c16487af069a1b6c53a81ff114e3ad46fd8e21026e35aa53acfe50df208040148017043a06dc38a8a749de74e5c2468ef297374e24247848d17360b2c00353478cf24d1a9ccc48d1db64e5c2618efea72f123c7735393891e3b9c25f863f0c6e1ae49c95395829a49129c9c48d1dfe3bce2618eda8d0f130477944af8d0e12ba51dc99b128228ec47a53918ee627ba98bc65900820be498b933c8df31c4c37c503f808240fa9c7c7e7271b22c43805389891e12348abcedb1dce13146de50c9a1923b4a7dac4611f5531de2fa8c769a0317d42ee4611891e3ed43088d071a0213049bc4611a2ae124430893890c1e17729c4c48f1a424dc2308c4910c2217728abd38926f23c127dac48d1dc633f49c08eda9a43123c6908ef10e963b9a690d38d097e18fc31b84c51a423c146e2931f0e923c7478d86b91daa0b241618e951d56455c02090cf1d433ed48f34d21a71a131425f863f0c6e4c7c3a2874b1b7a3c047818ec90d0e1ae416482c31d1a3a84020806b079634848f3538d891a3b8c3a58edaa717123c246938b1dae131c76e538b898213347745389891e123477184c11de14e1e0c18e4a9bab13446ea538584c609943c45379a6f2340c9c08efca6fb15149be5383891e123435b80b10a054e063078fcaa6fb123c2fe937ca6ff1f3442f8560a6fb047c297537b889211b29bcc6131a3218347e5449b8aba126a7f6c03f0cc23fb424d4fe7a2ca) (ReplayFast.packedGroup 6 0x1924314854313f5005e00b8a1924ee4de400b8a19000e183200bc611002e007c47a40298bbe388a00bc4490bd2007c00b899b06ba108c6068e23106a177c42c860914121be46ea4017802e0d6c2f4827f135e00a443d8fa5117e2504003891f123225fc5ae89d714a2399450885fb12c500a64e386090bbe14e401489330df224ba014c5371e91005e22485e90d9e005c71184211385005e0148017134a37740da8d48891b17844e38e1d08ed09fe012801f046a00a400b848d036209fc48589df11ca060c2f492df1c9639544c684918e8e3f5213fc2350052005c24681b10bc2007c2f489c710fa22143e58837122611dc24888d3120a4b7c38a83bf120209fc47e4491884a46941f889bb1c6e2732246c90f0bc2123424887130b0226b40bc894fa2e621f2487c025003e23942f4871325be3f544c6434f85c20d941a748d588420fcc23647f388c24922241c3ff21360cac3c5401fa576007a059c5fb0fe5007e4a080b31432007c130848d092208d42f084830bd2337446a86050e8e21f43e586111f3a05e42c04611804a27ba241c0b3143208d400f8025091e00a400b848d0362120c48589df0306391472384c31c9a4e446904483816628643b980b3003e12fc13085c91432001c24788d50e964e2c304887b0bf2493429a811f12c502ce00f86110ee2151a00fc025000e00a400f80b3143249dc2e185b30b72276448789f713ea1534241895303ee111c0e1848119c239ac9c087671cdd02ce01280b313b24df4012894f08aa242c003848f0052007c2a291490a6207dc4f08c7701fa070c46d93191cd239ac3ec87670b7a1e4c65e89de8167304c4fd8773091e001c2a2853101fa1be437885e90c0a21ec7d280b2982717f46094c778df21bc63788ddc982708bc7e546f98b7a1be2378c5490a55183629b8c7688ef10949bd40b3804a258c68f89ee804b009405983710de211dc05980250c1a28642f087c381da250223bc47712c611543068a190bd6304c01280b306e2001c24786070f8621ec7d288bf04a2093c54180fd1c2226bc19592d31422161c7584c1388ee00940598371085e001c24785370a5a17e44b18a11182644d494189d69827009405983710de31dc405e40b3804a1bc405943f588aa4b6c46d40b3816611dc3bc83f4816702cc01249478ef21a5223bc45b004a10bc23b802506da25fa059c3630ef202ca31fcea91e2a0cc471440b3804a10bc60980070c7e11641708e071a9900963068a191ab225042f080b3004a14dc8ff8919128e270a6f2c36b114d376e21591a498971de43fb4913a112273c4894a3b88aa236a324c01f002e13dc05a43f99bfa3a3c17f8f0c81670fe4059864588661de431bcc4b01790fe66ac8a3a87eb18fc32286490c6e0fd41fc8e2a9ab300947f2850f256528ee6ac80b3004a14dc3068a19000e191431f8637091e192416787911bba0fd429a85e50c0621f43e58a3b141137361148455241135662198fe2816702cc659c779249502ce3bc802524de056c0ae86370052007c2198fe5247a32dc3c8841123c238d46ac4025891e12346e68025016602b42e384fe816700946e68cb70ef238ec95a40259336123428a8dcd1966005c01280fb01663732659c48f000e14c407e9149223a033c3068a19101e24645088963128232cc2f08f42816710cc247801f091a1de49688f1f1c0e02cc27f87490a0137364fd863f0c6e09846e68ed91bca1ae26e6cddb04c2183450c8f411baa10c49978dcc9bb7098400f8ddb1e8243b48ac4de58e96492a6edc0070c7e007c24693950a29184e21892828c1f17a496f460d800e123c93b860d0c1e184c296460d800e31dc21992770c1a3f2c20a847a92b34aa43b685ed12b1374e08e81f099bb1dc474649478bd23c9a290cdd30a42376a3f9c11d1f691c76224835d179515de06781648a57123473f45218986379218ad2d10aee4ae2186c44508dd001e36e86450c7e123437485211e7a251c1868f490a5628642fa900d0e3a0c5436380068a5725044b184550bc21bc43e1430d928e18fc32286e90a423cf44b185f10dba123c246899b0a5614bc28a85f5019e28643f98cdd06191fce4a0842b0bc21fca4a3c63f0c8a1ba42908f3d12c6115436e848f128e14ac29785f5143238144a08f410bc21e2c3b8925b27213816322863f0a42123c4a3852b0a5e17d450c85f91422123428a86e91e7a258c22a86dd092203bc6ea8cdd25521e2c46485df0fba282446d85bf1231337632285210c7e123c295852f0bea286479f86e88a57148431f86450dd214ac090891f1e81251e290848d1e891fce978823c800f001c7e545218a7e1482314c48f091a3812290c6290c7e1914374852108b214dc3f9877124b91fce50c860910f60964247924d12c518a631f86450dd2096450c85410a4214dc3f986dd091e12349c8860910f622fc314853d1eae1d2c48f87471f963f5466e928f128e24bc0698c969eaf4e4446a89fa9ea310cc23e4f4b830635924a3c48f249a251a7a4c48d01f2145279ec48f0bfa04bc29747f3a4ee2864322863f0dd21fcc79e8f3f887e1dc43b989ef08b211ea79ec6dd0c8a18fc37487f31e7e096479e4f478ef248f279ed2771432247c2fc8f3d2552258a79ec96311921f74246849108aa284446d89190b7e1e2c2ef8a088fe7191431f86e904c2)) (q (ReplayFast.packedGroup 6 0xdb453d85c3188e02240e68c430b724a349778c2518b60fcc00d80b51b690db63bb8546849b17cc94b41cd8ef22ecc6a58b7f086211ec22c8c03088202f40e6837306da29ec5f1824d184a18640678ff08c33109c16d80bd06aa478c76a8dcd0ff22da2126cd4b16fe29ec08381cd19d2313429f8c530bbe4c620e6c61918a64a343b8843108f61dc405e845918061dc494c8ff1184a033c3638355195a2f8c21382db060e1fe47d2880118061dc430c8c53195a2f8c16d83551a962dfc2f8845508ca49443ba8c51119a3ecc5f28a7b020e093419a8333039a1b8488a4be586e62eca30cc7710c3229ec9258bb28c333f94067877125321b1c6a58b7f0c322b747df8c25196e02f422c8355195a300c5f182db23c6109c90c46198402352c5bf92b902f217ac3b8929925a219ac37d843113aa11546978c4d23f61c242ef8c5b17ca2e640b98ccd18a21864301887b1f4a34e492a8c0301fa12dc4d792d28c3314e462385b5214114fe2fa853f0c31352e3bc8c009a5f1dc494e49678bfa3eac71889669a3f179c2c040218042006c4ec4ce181a635a4970468f884a034c6c692808adf1c6c11785fd0bba1544299852f0d1e1afc2b7876499bf10fc0d492d68d1f14cc29786bf0a2516fe21f871b045a275429e849d0c2a144c36885bf0bfa17742a8855319c116fe29e849d0a261b4473380e501de185411691b318a2179c21f871b13aa2dfc34785d70b7e2b741678cde8d1f14f4733849d0bba15442a9864d00562634259868f03721a349644ced99da08b44ea8c4d0bbe34845f184231a3e20d484d885916fe160430485fd0bce14dc29c85dd18a2311c2ab84b10c2a26540dc4d21887e1b6c7ea80f91a364b6428c4d1f99da11246064ced86aa0d6c1ae8c0317c61b6c6764ce18c9a265425981b899bf310c0e192b919d205e461283f3182533763b988d497334b3c5cc88da999b1c843988b9d18a12f963bc843f13aa26ea47cc77317c90d3e2588dc88633446c2b1401785c20d3c1b283491fae005c18c412785c2038c09380cc88ef109447c847698ef15fc9a1857a8f8b083c3e2846c982f09646014c13888e48fc1274be5889221ca432c5e3031621925cec1c3238d2e6642f87d8972f133c3e1472b806601746bb91148d13479c37687e10d121caa5b2c3cd07923ce21a2ce7b079639c2053c34522f5027e053809f005529d639a81e522a12866329805d243a47da508c035099e017499440c785f6036a003c0c70096001a504cfab081209124dac9b5030224b24fdc06d029a43b24fbc68d228521d602c887493eb442c82d92348d7f1afc34b864c93df3bec714813d1b85185624f80f50a2915c629f8615045a17d42e185b30b8a15c42ee90b10a5e451c0ba845f244507860eb81e1003d2786264922e800f001c7d649df800e46e24ecc0071b051c3e003870e93af001c5b249cd800e359a4e4c0071b35271e0038fa89387001c6bf470d800e1c324ddc007182d222e003888a935f001c83349ad800e371a4cdc007212904a60038128932b001c6b9498d800e4232091c007024525fe0038d4a92cf001c5cb4963800e2f924acc00719bd07be00381ee92a7001c8004941800e400a06fc00701bd24d6003906a8c9b001c326402b800e00aa499c67f00ba19540198933222a24d404883ef233a486a49ac65520f924ce33f8655223d24be02e92250e2d247e0aa8d7a923301cc26d84bd236616aa489c13d209523f60b882130b32488c03e908108be322481188fc921f0144820490b8572481a482c14726a5240616293668d0f011c34348fd8aea084c8c148f580e20afc87b48ef85fe2e62472c3ed1179234e1f88b9c907b01c416190f68f87328441e934c8e2f017498a46f98742348c41746f18cfa463a324c4c91a5d18a60ac91388c2304dc130460d808a01bc10880b48ae3001c29f822d0bea17742b880f51ae605cc7e7840908e115c611685170a2a15c41204587888e10942f0823d0f96367c6c2454387e63cca11cc183047114ae28b85710a290a0e25b92d284c30bdc14140eb817e333200fc00701c203aa00bc0070cde4cfa003c00704c220b400f8a19002e177c37c86f11bba23bc2a189950a7a3d2200bc26110f6007c50c89c70c21001e130887b000e007c50c86110ee617a400b852b125e29d44fa85818bbe1812295c26110f6184400f8a19091f1dcc2f4896684c3001c13089fa84ff10847114261802e123c308801f143222fc3af87211f4a18347cd81bb22a228442c380170b8e4e5a076c7152599001e2c0801704c217042db86110892007c50c8773182617a430680070c1221ec7d288bf04a2256413f80ed13ae1c5c4d7832b1e621f0a076c6110892007c50c88bf0ebe1dcc39489c9091a03b449a427f8c22007c50c877304c2005c2e085810b6e1834003860910f622fc3af8885106e18a43948a10800f007c50c8611000e123c29b852b1bba09fa314c60d0c22112400f8a190ee6182443d8fa5117e3e6c3af81bb0e42266c60689d706ae0f9c4d7829f12fd183660989628b03184400f8a190ee612fc6ea8609110a20dc47a858107fe09822c0c99b0a871844224801f14321dcc248c35d18190ffe248869484ff14c407e83fe804b21f442e92912571007e9428017804a005c00f93911431007e2fa9277002e1dc400f8fcb0c32) (q (ReplayFast.packedGroup 6 0x7f448841fb8e0e07ec4db494b9e9e09a41338e7d1e763c9472d806707920e8c01e90fb203e3d8439d8f5e920f27ac47f88f287730ee44d889c507e6241a496c9ab13320d5c4f54345925a252c1a28e7292970f545b28f34925b3d345b28e7a924b17ac6b648f7823a0d22217c4cd23250c6e135826d085e0c6c8d4841c8d5f1b6c21e831a8863025437d89250d5e088c2db87491b2210c44ba873d8a9a2192357c9250d5e23dc21887070e92392a357c2690bc6062c4e78e431c7e36843e6885f1c96017437d87490e7a15a47268e5309a21aba492c925125a1d241119387120524b66c8896a921b08bc22d8d4c83fb24344814095812a07f4496863904d2005413382d30d6e128c4a5894d1da21574761494d874626fa4a5ce910aba3a1a496c96b031624820fec97d04ce09a471f8da11c7a00cc7288e43203e0e9416983cb1206394c3a18222812b09a43838e3f0e0e25f413482671c7a3684728803300ba24b40fe91e705a61f843a18fb3012a394a496c7071c8524360c588f683f7060449841f784d20074013826d03ee48cc0fd490984d2099c11f8ec11d5a3a5c74187450e7e3af499b8ebe91ff0d744cc48eb84d209b487048e781562372150c729054123861348015003a099c586897687b31ca41ec436d8d6e1d4204dc36d01351c1e0c181851249170e2f781c31825026e93b85b90c7200542e184a3004e17140da877704ce316c47f8707121a26d4473892d1c8a37bc71e80d301351c1e93b85c5004e16e462d85c3002a007405a88eb0c8216cc25e8639094606d41338707120623dc0c588e08e0f099c383818511c3238472384c51c8923866d48da71b46130c6d587491b4a0e946d6470791c22494044870691d749dc2dc85b3002a17142e18777003a24444db89f1121225544c189db07e6151c05a88eb011236d2484c9fd122200740138249038607dc2a389f11222005400e80b511d602246d7420f8112083a47fc01500461a5407d48fb83ca439a419c77724a120763c488328df310a44bd443184d2099c169892087730ee41f783ed12110ee648183f113650dd600a802704da099c1dd83b90e3206c211fc26d04ce08fc37d837508720eea1bac9bf0266099c676823f103a10c41ba86f90df623ec011801501f64ae400a80b10732009c9a748fb84ce1ec240ecdf3074a37da37cc431047e1bec099801504ce1be481987b08df309a413684310266005400e80b5107208fc320825d04ce0f8484284570f1e207437c810701fe26044cf90e706ba12f44d188fb074a09c474c8e631d8a07245c648fb84ce23ea37cc267047e04cc134826d210a0f8422b8441128a25344a48a410df20e9447dc37b1d051be67428cf70df2292240ece19074a384a218c23f06ea33b4099826704d20b3416986fb002a09b4011843106f611741f1873f0e8637ec96880fa886309a400a826d0046115c1f1873f0e8648f421880fb1bf508fe1ba813304d2099c47f845708ba252c1ba823f11fe115c22e813304d220741f3873b12d120764b98133002a007405a8201078a33b447f845f08ba1024320826d04ce08440f283b9097a23ec4bf8df71bde37e46f983a3103925fe00a802308e203ea47dc1330f1e09a41338e991d02385447d8e3e92e704cc47f845708ba0dd435b896986f625da4a5c37b059923ee1d188fa91ff08fc676813304d20054136802307c6236407d873d1bf52366136826b045a10fc20e423f99da04cc00a826b003a09b413380231bfe34447688e9101f633344ec88ff1d7a236420e823f1ca20e8c4c2835d136523661348ea708be11743c788d91c4d23fe0998015004633b46ff80fb199a344421f8d0b1fb123ee4a581071339236646c8327133d184e4c288ff0302248a1bac96519da09ac1368613192e0dd44b78457086610721bacced0c2637dc64b81330c8218e4325826d08ca0d746fa837508ba25fc7f2843904ce37cc00a802712d60e941d18dff19e637ba309c1330c8218e400a864b04da008c07d822d11f6184c666837508ba10fc4bf46139d5a0d74309896e91f704cc00a802301f608b4320863904d60074325826d04ce33344b7835d12e63a0c6b088fb12d211744bf89d7047e25ac1d18e4091f70054135801d0046117c0ee89d711f60fcc4b5496992d204cc6ac4d61826609a413683e1210a117c4b48d598f1e3ec44a14973802a008c07d8ccd12de09a41368375210a25cc82a92b892e709b4134845d07c61c8484281bb045a356411f843712d60fcc47d8839044607944a185c112ea111c8e389729ab311747ec4ccd845a33326a6c4331fb134be058912699db33b44cc4d0b88ba0dea676d29319d933ce38981b699db034c49e4ccd88ae10c47ec4c4792ca034c49043d987060f6260bc71f23752f9614f902296d333cc6ca8d8f1b3a05046f541b98bf212c40dc498388b610cc95548cd9306093a3fcc2bb21f91dd636d8d0a8d8b111c1ad8d611ad90ba617486c48e3b150428b41cd839a3f9230cc1c3061516fe08f9146839b16fc5bf81cd182d0dce36e8530839b033c1b98c53039a310c0778f9f14f62f8c3b9871d0d8e10fc3c28cec8b7f3e7c2df80ef14f516fe0e68c4317c6108c1b98c53088e0d743b9846f106a21641b98c53039a310c3b9837318a607346218ced0b7e311c2f9c5390c110dce93b85c515ba) (ReplayFast.packedGroup 6 0x1b6c07c8d49240a0df21e7c5df17821dc42f0871325a22c3a196c5df065a2f021c4c19f1a910dbe2238490865b178455a85c106590cd669a8784865b2c3c389843f033e1e142c1851104810bf684f8c8119c90976797860483f710f436d926082db07ec982415ba4aa0cac95440238c8e19040d78343013606bc1408f1706de056c6e081571bfa054c71280bf04ce3a3c01c847500c60f3c2a38d0d06aa008c220840904ba09b419683350eae3c4c1a082fd07aa11bc411882f0b421bbc1d087cb0fca1f9c3f487a91162036438285e3047605e40b683c1119e1e321a0c03907a10cd613383f91331056e1408f1704ce3a3c04d81af08ea008c204833502b60f540678fe5013606bc23a82671d1e0dbc19a832d0a8e34342208388866b099c7478033035e0a0478b83cf0136008c712814f1bfa030404d81af1c4a053c7f283410a8e20041b78d0d06aa0bd42208335133e0e261c483e11045030617980c107a331d481a4389835e0a0423a854710020d542208409080a0ff4237882f0f960e247128335068226aa1c4c2671d1e0a0478b809b00460e240adcdfd02b63bdc01983cf0b961d9478687451e0e134c9ba9105199d0e261408f1704ce3a3c1e780cf1fca0e221e7c65b0cbe0f44786432d85e60cb44b2836913010e2605f82671d1e00cc03182811e2e09742d087e10fce1fa41e788b10f423c1c9bb88d1127a1dfc8d38745070a0e243828f128b4309e413d8f0d07420f463ab8f12879f19fc03187e10fd23ecc3d0911522220f441e784bf09963c5473585a11dd9172e0ab85111b82284476f454781360a041b782f506aa1104204882d0a8e0bd404d85cb131610ac884892a8b97026c88483e08a8f11bc4f544758c8e190413483431d4910c6218895b1f3a246a218c2510b9617ac11d893687c3108c212892287ab0bd44f543b98cc228420d7c2810d5e06bc4be406780ce214c78a90b31e0d08fe00a8027047d0bd63bc82f501350a0604d8771050227ac17ad24b12f90a063b8809b0c8e190431c864b0502151c6a8428188ca238211fc1b708610526884809b91e6008e04d814911d6052401189ea81f70fb41c18280804711d401180fb1f3e23fa07dc0231f3e266401188d9088230344168fa5047e03ec7f286470c820ee438383410686257c17a83e11032275217acc0d105a3e944af8f9b117e20bc21181cd150608a4134826707a60f543c48e9f1d020bd42878ea28e0f20b445f8fa504d224444af43b9847e03ec01188d90292118a07dc02311b20524099846101f63b048ea837a81f7008c46c83b90e0d008e01182590292026c47580fb12791a2613582670d1103ee3c7847501f6161c4af40fb8f1e11d409981490e7609ac13380cf01a603ec481c425088e17ac798846f0272357a3c7c14913d503ee4a2843d0d11008e49e826d04ce008c07d8439254903ee0a4847502661cec47089eb137e2814212844903163592011c14902661cec00a80230e263f541bd80fb1bea034c4cc44758136240a18dc42311b9052618d88d908b226ac04d890d06362364481813308b21e3c32386410dd23f94067843304d2099c4af8925020e1f6c70a8e250f660ca40a48de908ea020c65687610c6e3f7c71049038c8e190431c864b1aa10c6e481831b24de0d9c0998015004603ec21984591fb2311c64b431b88b20d8c18d49038136191c32086390c963544486895f121a32dc4d586470c821ba4099878f04d2249408387d71c2a38943e5893d06524b8423a8695133123de2128d6491d71dc4470810291cf108c36248e3a6021d8a470c77313d52376224877324851cee1aa86af120d026e946809a8773236422d845f0266191c32083250dd21dc432583b913d60d6c4ea85e90e7614dc29c89f9223a12c439b8a0d1f3e1ca41bd8ebe8e77236422f89d50882397c3038421110a26fc41b8fbf1f3224521dcc8d908b627ac46c845b087e177c502824308be1c4c47b83b90b9e11043b8835b07f627544df882f1faa0e0c69189988e0f11844d546898db60c82309c7391fa90f861f085f914190f8629b853286df0dbc4be4375804e192c80685f524ee1774296856b0b2215621a2c227105a20bc41187cb05e64a020fdc82d1f4a22fc48841afa4de18e41348015003a09b41338023035e0804473897711ba1adc48381fb0732427c251837513b2477c1df821121da0f8430983450e7e3d72309c015004603ec49388e320d2261a1bac26904ce1d1439d8f3b1e4a3d3c7b08f530796198402091da83f749bc0d788e712ee241c46e837503f605e430988eb1d69184e93789070402252c98f82150e9d0dd63a28ec083f725dc98f926f035e239c4bb890711ba09a4720821107ce0d1448488e2835f23844b58015004e099c1ba81af0d123a547608e550c2607ec17b82f90ab6380c78885111dc63fb476a468992d60dd44bb86890e0d23ae3a5897685a30ea483182d08e0f49bc1dc8027002a06bc00e82670e8a1d2c756892d0e0e07d472190991d0a3b441d489028d1349bc0138015035e191c320826904ce0f144bb87450e7e23ac1f3892d0dd207dc7208ebb0b0a3ab47418ebd1d7e00f4340868886eb25ac21c837492d74aec47049698bd639924a6c425239a469a488d255241a4aa247bc26d04ce06ac1e0470784d209ac23088f683fb17a43b641fb83f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c4958e6c84bf026475f83291b8600f412f86671a2a121c34582611df614342758e010a4a3c547818ed30a163c3c32d82ff04f21aec39587e1110e0f243758e6d0a46241c25085930bb922e61048ed284c31a2c04c8ebf0652370c13084c9243d214e04c8ebf0652370c0198667001e01d47368f0309de433486384a31ca63c642ad820302d61ee2130c0991d7e098478483291b863b4c42984bf09923bbc78188c10a5243342cc85851e2a394c86c8e6c90a7098478480991d7e0ca46e18ed30b3e00cc02e80910f361e6480791e71e32214c729914f09b22022429c2611e12026475f8ed30652370c019805d0b3e02443cf8e9b0f36403c1d18ca704f60bb430d88b9064a448a404d16f1ddd167e1048f03219a394a194c06d02a60b2c8cc426181323afc2cf8e01009e053c4048dc304c212fc78190b5206627ec1948ed284c301b404c8ebf029e013c33f86550d52223c446900f1f6645bc77784db016a3b4c7ff91c104c1202626989331da5167e07e80991a26167c6e1805d09a6050c404892e8b3f026475f806d02a6167c3f5c4f11e05167e0248ed31e0642d481990ed06533c6473687bf1ca5098672982111cd9043682b91028133345404c8eef021a370c2cf8ee107d23c243f58e290a523c541948853026605341308e0090a7167c770810d1b8602647778049126d1fae0868dc301323bbc68a859f1dc20fa478487eb1df60c9c8858611027e1fc4700880b0a220d7c17c8f0e8fd704346e180991dde34542cf8ee107d23c2433f86550fd64d5c714459f8b3e214c77d459f8b3e38a404c8eef12ee167c714810d1b8602647778685130e23a47008043029a465478484e71259261e2cf8e2901323bbc0868dc31a2a13347848f03229a164488149818a523bba4bbc5291e29214e2cf8e290fd7026428f8eee8b3f01042cf8efb198a3c2404c8eef021a370c8a68d150b2a3c0a2cfc59f1c02018c04c8eef0a3a3c5442987ef201e4dbc2878f0e8b3f19841fec2f7026e02fc1a0410d81323bbc01989771dc22604784869107fa133c7818efb0fd6147c7368e290b3e04ec0868e0087fb25dc77086610066017404c8eef07fa38042cf8e290a3e3bec0a38a108b3f04ec2cf498192ee3b84330803300ba026477784d111524c3c1688f1492ef017404c8eef12ee3c244c0885322163c544c2c5291c51260601987ef201e25fe900936f12f738042888f0e92ef026477784d90cce1a4402e89771c52147c2948efb1e2a051c4298f030fea32346d987a11ca632c473649779e06026477784d90d2200cc6d9891b9cda334c769459f81323bbc330859f26de3c3c2878a111df5167e02e87e10fd23ecc3d0885310ea3c5426782d18a3a3bea086c041064e48ec05f810d0fc1056628e8f14813309bc04c8159097e0b446e180330992131477d8ee11e06143433390cd1c02394c0a08dc306aa0a5476982cd04124ccc2cf8f1485a3056404c868b00d60b44770804109823bec7818ed312361fbc4bad00f12e7479c4b5c7491e31246e4298c9f1e2a149471442d182b212fc04c80490cce128c2ad8f03216a433478c82d11ca505660ac891b1b850566019896b1df60564700814121ad25ae019814721ad05662868ee122de20ec64e40999e122fbc784868b06aa09bc14a84bf0996131c2618dc31df63b840ac896b00920264900806d0fc238a47d98c9e92d73c247008bef09861434770495fa21638a248dc91b17de3c224a5d171198d246e48d8e0122de1f8441d8c9d1dc213cc2888f0f0cb64dbc17c8ed3007a09dc72983a5229e3c6248dc8e91dc213cc8d7835523563c643a2891a82b31a2c0ac81551c0238a417b8039263924b6496894b12b740cc781494b9dde4324736492d852a3b4c49e8e6d07ce0f2453b892d1e2a14742948efb027e38a2496c355052a1b74194892d17fe3bec28f834c925b462c777892d1b861a1409981451c02010c49b8ee1232a3c24769893d1cda47043f789459fea327249ed0a71e0524de039835504de0a5468a83e909b60262496c1470e2e416c98d492b8b323c0a493c679099a44fc4478ff50ca610bc64e8001006a3a4c6e182c505763afc4548ea88f871f0c0a88e011247001c729491b9da63afc78e80bd08ce315a48ac72f072a0f92488c5e30316158a486c5510bb9242621f8764920f128c2b585dc91ff0e9c1048aac91e71a346c048eb866247448548c98802f11741b292f3002d106e844886d12e1037e4e4825a802f11741708349055610f400b80df04622c7a00bc43d08ba0b8420d9029002d23862128e2291a31cd44e948cf8dba0f3a2c1c3570b0520f62d88c168a8710842a142398bc608e224dc03f09351e3e02e91068ce70fbc339447588ba11d2344c43d0d111cee02290548043004c010470789f620f237bc43924d10ea6263936284fb0ea413e46d5839a2d02343c6690d0d1abe36a8d248b9710ac5f545ad884e2dba2d0c4010ded125601f84948b0711145e54547886e277a143c3ef050d11d61b4908a880b19044c643fd807248aa1fcc541236645ec11982310972007c01583d5894214521e7c54123410cb61e783f9065a0f542ef83fd17823e7c6748bb917862e7c5d684230a850ff62f08b0e87f317842ef8b0f045a46cc5e043d58bbe0b3c5e0434f8a9e16b41a743d18e2635c207cc43f1faa) (ReplayFast.packedGroup 6 0x42d478c80b71df6131c03640b7923e055415d90331da63aa43df8e6c80db002478480311e0642d478c865100f23bbc33e86a9007a3a4c33a80311e06410c2ad84f100ca38a403680551ca6223c44687b5018e0a4405c80b7224a0e64100814d1cda38040b580370319031e018803d1d2601e40638eee821b419475440c7857645bc7544079806200f474980651c52002468a80790a4e44cc3a840798cea345408640319b8600247848e53006201e478780c71dde05ec0a381411df6143470040c780123c2412f8f150cf201e4787864f00ca38a472982610a3e1aa477d88930f42031a12fc0791e1e002478480651c52394c7698981099619f406b935e80f3002478480790f42224c28592151df507462b991f280f300247848e5300f2031e26981471172024a01ec0651c5200247848e53007a031c0e8888f201e3ffc76941d19b863c2412f81d11ddd097e6e18f0904c214a412f426189a6147c77d41d189961bc2063cf0912fe403c44780c703a20bec77741d19e1e3c2429481d0818f026475486551a2a19b42858efb198e3bbc34f891880cb002478480651d26195406382611b86136c2768eef1df60ea485e8cc684c3031c25f80651d26002478480590276489c13a897a84bf3c5433c918e818f019474980991d5200247848e53007a031c192832b1e2a097c787936f201e223c1308dc3027609d2130ce53007a00247848d1521e63b4c1e282fb1dde42b413091331cda3c64102901e85f7195433e86a684eb002478480651d26394c01e936f0fd21e8404c8ea9196247f47368eef04c33224781425f80ca3a4c0048f090caa14441fe8e0083c30bdc1a0413f8a3a3bba063c6111c0214440638f0f1dde4dbc17c87e5201e202c447835f027e3bec28e81d1a68e3c52063c67d0caa144478792ff26dd01960048f091ca601940008037006238046e180c71d520c9c88587f10fea3ecc450884b111a078477783a90a1a3bea063c67500aa03f41aa8d15057601c49b490491f863bbc78786991e2a321c12f88a5097e4d42032c67500aa03f41aa80091e1234540e88dc3018e0aec03893691f863bbc34c80651e2a097c25f910f209a212470088a12092321c787425f85764cec9b5929e818f07446e180091e123aa4193910b0fde1fc43fa8fb30f4e2284425888d03c23bbc1d48efb0a1614347878e01026e02fc06341e180123c2433a8d1512321a5c8978f1483a300247848e53117204f609e84bf03a23bbc26a89051df5074609e84bf246a1e6481c8059221d04f691a8799207227d4754813b1a2a47cc9968eef02f60ea478780798a163bea004ce531a2a002471480791d7e04f477783e91b8600c40e88ea901323a4c12f807d1235074668a83e91b8600c403f834704be013c7498e0105ee3b4c2cf8ca70fc648d209ec0791d7e00247148e53027a3bec2868e01006e0744754850d1c0202fc09b84eb0cce142c78780c70f4a1eac44f87e9190e3c5499982bd04f23a4a0e8c50d1c021a2c2858f0f05f64c7209ec00900f23afc333853703a209840f080490946156c09e8ea901323a4c1648c7d0d0e27dc17683990e323c3c78c861f0c3a2264457413d809204f20f0ce5300f23afc0048e29027e098429b8dc302ce00c426490d71d523b4c2cf935f015228a43cd861b0432403c68a81e084c313bc78141e180f647a476991c51d250746004853722f104f621687af02ca0b0c3d780710d2609a487e80b903c2087203cc0090cce394c68a8f0309de01e409e8dc307d2452a09ecf0309de394c0048e2900f23bec09e874b0062020c33381d11dde429c80d87491da6086478c87f711fd074605486770d7104f609e803100b20b1c1608ed31d263aa42cf83a301161e6c0e8900f1cda09ec853861b1dde02a6264891280f313bc714850d1c023b4c01b80a91b86167c13082c700f23a4a130c50d1c02199c652933311661a4c78a8eef11d63aa2054c4ef0cce0b2c82185c126b101e671480590a1a38049bb879b201e09e42858f0e8013394c004807500da01e403b8e6d1b863bbc754820302d600c44298e9301523afc781800f058e2acc1cc91b505da0c4c78784ef218e47cc4798f190ab63c5432b818d21ba22643db40a980ae3c0c27790c71e323b4c0188f03074e33041948efa8013394c68a80091d2647a402a8ea904be3bbc0358f0309de47cc2b98f1904c23afc05482c91b863b4c018859f074e0ca477d827513c10ca62cf850d1c02050404582758f3e3a6c3a5920b1e3902a60048e9300aa3c0c27791f30ae63c641308ebf0ad634548f48ea904be3bbc03591b515660bb413a8f1506523bec286891f1c02370c0a080a886533aa475f8f1505da3454680806b231602a429c80c884eb13bc333933284c3156c163831311e646d45598f0f1e2a0bb41cc86570d761b2c97d889a84bf136446091b323e50026729825f1d5240ac75f82611df6143428f8e011dde3c0c17b803d085a370c0a0805f1da6167c00442619ca6097c754902b1d7e00f433382611e0613bc2168dc3028e3b4c2cf83a3065215cc251804f1c020bdc13a87e50fd21ea43d090368653394c76983a31b8609bc78c83bf19aa288c02f8219214e3bba130d02b1e0604cc29b8ebf085a370c0b4804f0a220d1c7878eef0cb60be4324425f84be3bbc26c88c10a52161478a86851da6)) (q (ReplayFast.packedGroup 6 0x13e46aa4069808601c40188efb010201a4777914d09ce43a405c406980e23c0c27d80b91a2a46dc74980311ca60874034896a810301c404082151e05020602180b909f63c0a034c0091dc21304040404ba2a63c52018c04b0062370a025c0691df600247708d15010600d4267804b1cda016c0548e93121e481476980771e32081c4f7865d23220232054c04b1cda01a477d8ed300123b8433084cf006a46449b9404b8096021e49e8eee8097345403d890f1d263b4c0b880091dc201a477d84cf006a020c13484a500be2e5c3e18e0113de012c054808f09fe1e6c109849880d3028c0188dc300d2161434980091dc234548a18c731e1e3bbc2628f030e923c6405b8e6d01763a4c6c0890f1d7e01dc0438e288177002477080351da64c849b940b78d263c0c3a48f190062370c0048ee100d216146398eef098a450c68a807b0e963b4c4878e93074a1fdc5d340a99df6002477084cf177d01a60548e2900d200c46e18ed30d2602dc46b82b305623bbc736820700123b842628bbd13c62aba05bc69322863c3c7698d15016e3bbc03f90ad18e63fcc487845d1d263c0c85385970e9216442b691bd0816105c1c98f1924620e94700832111dd02de34991431e1e00247708035098a021c75f833f1b023c5435c8e9321b6199442393231e31021e0048ee1098a00d443a879b0f32403c81c808721b63a4c9108f14815301a40188dc30d2600247708d1500ee40ac81792a3121e3afc78a8e9300f23bec28f91431dde3c3c262805f0d06021c81d84ac80f3002477084cf028e31fa034c0691dde138c78140698062370c02f84bf00123b8468a807900ee40bc4878f151d261a0c03484ac80f300c425f8079014713d478140799b86017c0048ee1006a27bc254808e80db23a47004069928a211a018c7071e050026004803100d100e616582c91d7e02647494031807200c43f58dc28063002401880699e124334781403180d23aa40368eef007212fc04180791df600c403b807b1da638a44f78e6d0752411c69440798a1a00e4274849d00d23aa4041800900a600c400d807b044222d40d840698cfe00e425f80091da6028c4998ebf1d2602a403c8e01062226a478c9167111a40e425f906500d23bba054c67f007212fc00487990f423ecc44990df22ce39b478c817113523e7c1db407980ba12fc9a68078814700e425f8ed30d46020c00483550146380405b8ea905aa19fc499878f1d261e8490280a8816f00bc01c84bf00da3bbc02f92271d2600c403b807b1c5239b4103813c814700e425f8009014601b405b40a386aa1a8c0418ed31d520b544998e9304ce481478c865101460a7473680071c5102de7778ed3006201ec736820701763c0a03ccefb09d23c0a018c0791d7e01b4777867d04d200e425f8ed3006238040178141209500c6777808300721a8c0188e6d040e02dc05dc67d007212fc27485111df63c3c06b89e080630024029817100563c0c2ba8213006102de28685048153224c8b38f1880f301b4777867d04d200e425f80091a2a01e478a8699067e414415c8e9300663c0c2748efb015238a405b8133028638040038257056e41da05bc033260501e60368eef1e06017c01c84e91df6332c057864f12f501b601c806989ae3c0a01cc00900a6453c78c8ed30072370c0348e930066479c807888f00da49f478793471e2a1ab426584d305a23bba036c0090aea3c0a034c009229e1a8c8f985750ea100e678180390012453c78c8ed30ca2014c2ba88f523e649f475f8e931e1e0be41d282770fca403c44c888f0d96189435340398012453c78c8ed30ca23aa4036857523e63a4c01c80a3126639b46e1821100d100e6004806d0aea47cc7498ea91da6453c78c80391b86132c0198eef23ce23f43f08e6d1f66437a01ccea9001201b42ba91f31d26026475f805324fa3c3c769821700d239b486f87ef201e09e401c8e0102ae02ea034c053094618e40b8806f00d200aa01cc00900da085c754857523e63a4c04c8ebf00a649f47878ed3229e3c6413c80391c0202d4286807880db1a8c004914f0ea100e616281571d26380401c91e680d3014c018ccbf1dd500260638eef00da02dc736806902aa3b4c0188ebf00123c24729817b1e3222dc3df8dc31d5201248a986631e2a05746658efa82f701b40638eef1da63c0c0048f091ca642d42b98dc323e6132c9af8d7d1d2501b60638eef1da63c0c0048f091ca612fc2788dc300be01b205bc0b702ab3c0c0048f090caa194474981d11e3102de0638eef1da63c0c0048f091ca605547498fff0fd21e8405b8f19216a370c265935e816f3b4c0048f091ca605547498fff201e223c0638eef016e3c0c0188ebf116e459c6e184c7009240cc0ae8efa82ab031c7778ed31e0600c475f80091e12394c45b8dc3058a4492063c0b71da63c0c0188ebf00123c247298d1509ae031c749890b23e63aa42b9856b1e3219443df8e6d1b661a5c881863f1c52018c8ae40c7816e3b4c0048f091ca6195497f8ffe816f3b4c78180311d7e00247848e531a2a19f433f86791dde3aa478a84d7121632246399153067e3a4c73685851b863fec7ff805b040605ac1e283de80f301cc77d84c71ddd01b6889935e80cb394c8d18ed2807b0ea4714403180f23bbc018803d1d2601540328e2900123c247298f0309e2) (ReplayFast.packedGroup 6 0x2ed478e40659e06001478480391d5201b477780791d260afc33e807121ee019203cd33b008e00247709257111205747008e2910aa3bea036cf0300723aa46398d150b2901ae01c8ea900123b8415d8e9300d225144474069800a1ab4784405fa4ae0afc46b907906763fcc1e2869f064638a4639858500e209a40028f0911ea16647298e6d02d601847698597040a0e4c0e9802b0f7a011c8078fff1d2500e601c8e9300be3c3c3218ebf00d23bbc03590b71c5101ae02f8f0f000a3c240048ee10ca600e474986431d7e01a477793491e2a01ac2928efa80d7001478480091dc2194c4a5406980723a4c02f8f0f0c863afc03580691c5101ae0048ee1000a3c243298cc500c63bec454815880d300e4749805f1e1e190c75f80051e1219fc0048ee10ca614a478a88a90002464a02fc0391d26011c0028f090cfe002477086530d52223c4468ff51f66458470080311dde017c1628ebf1da6442c86f8e291cda05344ad405f800a3c240048ee11a9e137c0ab814d1df63afc6628e2880730014784806d111e00248c68ee08063002477080051e124d2c0028f0900d6443a002cf03000a3aa476980311b86017c729804500d200e427d90ab175e39b202fc0051d5202047498069007200c46e180091dc23b4c33d87e11e0640e427d805f00f102060188dc31e06470c73684fb00d200e40028ea9175e3b4a034c03900d23c0a01cc0311b86001401c8ea880d312fc0188dc300d23a4c02380811dde01cc3489253017102060348e93097e002477084c11df600140188dc3008e247c33493330c7e3aa476991c31cda0f241f3868717420d3432191ea80d33b4c25f80311b86001475480091dc209bc04c8ebf00be3bbc2608efb0e924d649ad8f19077e170472983a51751017e0048ee1008200c46e18073214e43dc3a48e6d1ca63c64102816b010100c676980051d5201740048ee1006a017c01887f50f42212c0488f03040e39b4853807880bf017c74980091dc200d40028ea9097e13142678eef1e063bec34890a70a3e36040348e6c80630014754805d00123b8401a80311076210c3d180911e06081c73690a7101101a675f8cd31c5100c60028ea900123b8401a80311cda21dc24b4031810e017c7498267000a3aa402e80091dc200d44318c99219e39b419283c500d221343d180310122023c7818e53040204cc0288171011626547f0408b80be3a4c0028ea900ba020c71489ef00ee04ec27a88f31d7d01a6002810c80bf017c034879b00db3fd40364079a0ca3bba03bcea91e2a18fc8ec406d80123274770406980123b8402f803526e63c0c73690a71dde001475491af12e5017e0028ea900ba00247708035098a133c7778f031df6429c28f8e6d0e920f2478c91e70fc23ecc14b851d0c7d00160048ee1000a0b0c15e82c11b863a4c75f8ed3006a017c26284cf1dde3c0c77d90a70a3e39b47148207246a25d43cd405f80123b8400282bd1d26017c4a2879a80bf017c72980091dc200141618dc3006a3b4c1608ebf057a3a4c134887526e638a4736800700d9017e0048ee1000a0b0c6e180351da60b0475f82bd1d26082433d87e90f4248d471480311dde147c77d80b7099e1b02018c4c526bd001634980091dc200c472980051b8601dc749805f1d7e40ac71480591da6054425f84c50d723bbc7818665242e01fc78c925311fd017e03b8e9300d201e40028dc300123b840188e53027638a428f8eef098a017c0a88ed280ef01a40028dc31a2a022c75f814102763804714804d00ee4102045c069000a370c8158d3f1c5204d4700406980f201a40028dc300123b840188e53007e1a4c046902b1c520164045879b201e3b4c33d8e9301463602046c069000a370c0048ee10062394c01f8ebf011a38a405488430f4648d2054cebf011a01e403480051b8600c4729869300123b840548f0f228612fc27a8ed304461b0450e8e93108a057a054c0311ca60024770865901523c0a05dc07f2081023603c8069000a370c0048ee10062394c01f86931a7a147c1e28eef098a017c046879b0f3e3fd474d8c931e3201a4769874521fe3c7203cc069000a370c0048ee10062394c01f8d151df6133c05b8ed30d823a4c05d8ebf018e01dc81792a320823c5403c804d191e05a47778a1d09c6088a063cefb000a02dc6e180bb0062002477084cf00d2059c5298a1d0b8e088a05dc0311ca6002477080051b863bec26780b71da61b047498069007e40ac69f8e291c02016405f808d0f363fd43d3849701b2188c24a40b79df6370c0a389ef20563afa034c0051b8600c445c8e52800b002477080311ca600fc3498d15236e01c47499309064a01a470080051c5202fc05b8efb027202ec75f91531e2a031c06d82ff1e1e326c25f84e701d63bba063c6610f561ea444e883f2662328478784bf193502ee7148e011df604e40048ee1017e19840f040b789f2450c78782ff017602dc75f40bb80123b8488086651da63c641d1855d207d02de17f80091dc200fc66487ab1e061fa43a4827d1e3100160348e0100123b8468a91b71d26198403893090d2643f40188e53205640bc75f8f15000a3bec27c91431e1e43e444e8f03108202a63a4849b1e31001617b80091dc200fc0a280051dde453427390f504020794736816b1e061d2478c80818aba1ee2034c07100d2))) (q (q (ReplayFast.packedGroup 6 0xc3864077800626ea038c003111501b600189ae80d7000c4d640698006266a033c00302510196001899480c7000c091405d8006258a02dc00312b1016600181ee8097000c4a9404180062502019c0030c9900ae001802a804710844694003800606ba00ece651f4e3e6200ac713209d000e140800306aa09a4135826705ea14fc34a801d002a25bc4bc837712ca24841f085e104b23a54224894308de20b41a28fa5117e33d41e9845d12d90056001809b0c8e190413483691d56005471580330dd23c5a00ac0030136150477e8153029e1c7470185151daa09a46e282671d2a0b4c00a87611e3610e41d289be802b346431c80150eb63f6401180af1de2149c26c902d094500ce19889aa804f03bc2fe811f1411007621f814880070bd404d8541009604cc323864104d20074020814f004e0d0c92284bf004601740018db11b321a14031833110f20a6a001c4bf04d2099c0018e811c2a00cc02c8d42800712fc02d8e1323ae000c655405b897e016a02ec26904ce3a2c6dd8e1f1d3e1c5c03186850662474a013c09b008203bc0a78541009604cc1aa86470c82007402e8fd9083e10e43ac8065019e009c32581b91a6615642ee85f5047e276c498844908de20bc50085e124e1019692286e906d225f202ec63904d20054133840f19e233bc6818c7900ba0ee467e85110f0a128a02ec4bf04d2099c6788cef1a0631e402dc79d0e2d01064f5809b0a82145438e804b0c8e190400e8067008210541a1805b00ba491426c8d9080b7190432380410686110420a806701361c743ab87590a821454032804b06aa007413680fd023e3f941ba83e108de20b44178fa50f9610c40bc83bd00d2399c8d984bd0a5a175c02d857e80d318e400a80270c96128c8a485590bba1794128809512a9010604d806706d21c743ab87590a821454032804b11b23f641f0822f18f2010400e8a4f044a026c09983550c7209a400a826708de325c6888cf119de20b432f80c110460e84377827b0fce1fa445887a10e0a1c5c2ad84bf0945019e04d80650a82012c857406581e21a2202fc54101de145a02dc74b1b21012e04d815702a6057409986470c8209a402585d90a2a14cc6788cb5192e220403180bf1a1219fc37483252145012e025809b02ae054c0ae805d00b6145202ec6470c8214c41a187591fb1016e32086391231012e04d815702ba145a020c445088e252201fc1790afd00f62f586c4807322fc7d285f10072093a01dcfa5117e4a2401cd27b150500d62a785af0bf212dc9a2402d8ef210cc4dd401787ba0f6c20e400982d601843bf400580c202fc3c34001800a3c240048ee10002133477d84c31dde01943298895000a3c240048ee1000213446e184cd1df6130c777802d1d26240475f851d1e0612fc01a85991cda019c754869f26760aec28f87f911ae46f400b828a806b001478480091dc200042668efb09863bbc25f8c731d52147c4af402d9da6000425f80091dc2001478484cd1df6130c77780651e0613446e18d15005a085410b8e6d1ca63ffc3f08fb323823aa4018c59518e500b67698001097e002477080051e12133477d84c31dde01942688dc300e63c0c3148e01005a3afc02f815d1d5243b405a8e5300263ffc3f08fb3238239b42cc851f202900b60028f0900123b8400084cd1df6130c777851d1e2a194c8e482f70fca202c989806a80030014784916b1da600140048001007200ec2808efb005a3afc7708dc3006a3c249ba93551c5239b401e805d1d521a7c19e82b30062249c78a403d800a00e40048001007614042838dc31da63b8478493551cda166401a8efb26ea38a4048934d0402082470081f7124500ee01c803b09ba3c0a01dc0091dc200046e1800500f23c22016c0091dc200046e18035000a3c24034888d112640e43d088751c5200b4292851f1e2a3bbc33c84aa805b00046e180091dc200d403488930f4221d4714888f1fea00b47548269000a3c2477d814722ca023c0498e0100b639b4769800700e100c602c8984805b002477080011b8600d40028f090ca6017498788a91df63c54018813e80030014784803b1d5219fc0168ebf0072002477086530d520a74447888d1c523fd48b78eef09c23bec8128001115225da01dc039000a3c2401d867d1dde1394781403b80ee002477080051e12194c01d8e0100823a4c15d90491e1e1aa44469039111e00e444b8f030d76139427b8f151dde3bec817803c805b002477080051e12194c0368efb00961aa42178d0f111a00b401f80411c023ecc7298e9302ae0b1439d8e6d1da63c0c86f8217233e3aa2025c0051e1219fc33c804b1d5101b6036803880ef002477080051e12194c8c9406d89ee3c0a01cc0391b86001478480091dc201dc036807999863bba03bc00522d63c22036c06d1df63b4c0048ee10072370c01a80051e12194c9ba93551c5239b42948f150cf23f9c7008f030072370c0028f0900123b842cc8db318e619047548007143201c61048e5280db3b4c0048ee10072370c0028f0900da223444993611f663bbc3d093551cda147428f8e2900b201dc4958c7280db002477080051e12194c84986ab00ca3bba035c51f1c5101960028f090cf2056201ccf0300723aa4038806b21ee394c0328ebf00da3bbc0028f0900123b8463d888f1fea324c78c87471da6) (ReplayFast.packedGroup 6 0x234c5bb8c508013033c3638582800f001c0044005800e0012006c00700190af6003862e856f001c3c642b3800e1e0a158c181030630c2054c43b01510a7660c835b11b90a6e2f4860710fa1f2c61c908916ad0a5e1f88d36828b161c4818137826e05143ea40af8eee02ba148c0e302b10a2e7ea86db0bba1bcc28c8517205a19c480b80130ab109d621c86c70eae09d2140c14d013506b638f8439035a019404d427da572063c7f292ef00e60394040427b88aa08a47d288bf07a6208a13bc38d175503e617080f906c21dd213ac3c104de4baa136c4131d6509ae2aa803283a302ac10f40d7887a1e12003c0d70bd2074400385e10916122411390f084d303f48d041d183a21f4c00380d70bc2089c24584890bd217520e8c1d1059e281c00389cf0ee247ec4e041d183a2035a133c3951a590986398872d0065097e06786c70e39095e2fe811f0a8214ca121c77907ad08fe36c8764844b1b4c7cb42138b6205a2108c4b10a7a4502104c549045a17e40dc86150bba045c08d8557005507de2fd822d0a7a06e42ee86150aae01920f7c53d1a6503ee7e680fa836312e407a41af887e07bc96c81f70481056e0f18fe501eb039407a802a8183127438d853d018212cc27e41438eda1b748a440258bf6153c8044007804a283c0a180d7127e06bc0038961045a46cc11485e9122e281c780815b030a27020d7c0d70bd224fc21f81b102f227b43b981af221208b48d988ed1a4208220f7c053229e49f448441b1a57224fa0a1c1ef13da050c06b85e9036224fa0a1c93f01ae17a40a19211035d050e49f8143257108264c98423042107be06b87730bd224fc012820925721dcc2f48179033a067c0d789b908423e7c4c981ef042311243b985e906ba11bc4168835117e21643b686090dba14dc29c914913e506be242848b035d0826242848b25724a540bc81af13fd081e97292b925de063c03242038df63bca0fbc511121107be95d88ec83d31b6c7eb40078bf60fdc22d8fe52572001c70d41e18aae07a40ca915483a705e4123415fa366027c119823119fa046c0af417b8242027a012c93f257600920a8c19f04860a64963840b01ca35d4040802b08121704802825280e711840318252804b01cc0a880250ee205ec2f381b103a31dcc4f641b18ee24a642428c8525723f940bc851119f6281c0adc485091612242ef815a835f177c2b0885d031b21f4302402582a2009450b414f93ce00e414f837e827f4ae47f292ef027d00960a785e7090a122c50385df004a18120a7d29500e504fe072815880e7245c09f81c300e624740e2892908be354a039c13f00e6070c0e281bb029e255c0b889ca829f070c0a7896082e3117c8cd414f838a08b40dd8cdf0daa117c2fe8253029b06342ee41498df63f5209fc13f00e6053449f814f0ee2052460082cf12ad05260a78073027e24fc3b884852572052496889dd062a15e476d4149890e122c2f3858b10de1f1c95c8179041a0fcc0a4414f80e604fc49f814d02e225840a78d4b13b9053e4f6843f029d06362a9806482e301cc503813f0bce121c245858b127e21bc41b844911aa33a44e0414d890e122c2f3858b10de1f7c944413f80e6054449c8a0302a205344ae813f059e27920a6c15119d226f40a689d1087e117c054414d8bda113c39481c5029a0fbc1c1881a829f116c054407380e6035e0a88a1680e706342ef85ed0ab6161431684850916189c310862b090e12240b880d7029e216c2b0855f030a081410190f10ece1c0445788ad1132223c36481af00e612fc35281b109ae136c26c8dde836306c46eb84ef1bb106c627884f31f0101ce0a884870b9201cc7c18dd7009249f2039c0731bc6378489e800f24f901ce03992290b5506be0a88485090e06bc2e48f771eda373c039913c835f12143138621090e12fc35281af1eda373c2738f72835f12142438f6309ca138c6e8418d8ab616140a88485090e341467f818d19f506ae3b9846c831b135c2e4417b820623c20a8c53f0efa05444f64171891612242f6884e81af122c24380d6829f122c243814e82d346cc2a78233046205a40f184b924d905a6025802b094215f20afc4a100550546942891702be258493b85b9012605420afd2770b6604fc50740d781ae16220a8c151127d056e428856082a3245c0a88a06827f17bc09f847f248d05660c7808682ab10941f9911919510546242848b0bc6060c9bf91a6829f035c434858a829b122c24387290b1d052650381ab1381051e3638d328287281c0cf893e828302b40b0413f8916121c0e1858a827b0a7c22e9013066e0d4a09dc5650b9a15a2094c44905b6108c40e412388ba0a7c1a5810d882e2eaa075c0eb1efa13147c340eb89a2132c7b740df9f4a22fc0ad40db887e1c6c66f822d0bba243403682e90aa600cc033922d0a6a12ec01540d9845a46ca06bc489091620a2063c45d257d0306389857b0a2615443688032817f21642c040b99d920f3473440b788223f6a057c5c50c2d00b601680af1532062c57340af830206145a5402d965e2b4c0c18c2c8007000c01640a98006259a051c00301bd027e00183f8800f000c003409b800615ba04cc003013d025600186be8127000c2b8401f8006007a048c0030a8d023e001870e811b000c4e6408b80062722043c003138d020600189c280f3)) (q (ReplayFast.packedGroup 6 0x9a2197c32f0f110f7e1f78fc687bb0d5c56243db888a0d5c60643d780b2386a1e9cc0b079b0d645f6434399760d745e6404d8526014402682408087010c1a14095a0fe0252188c4d114310a8e36d83110a32423c93982a2842717e4109402d805a1a521e4d09d1b790d1e2ed8346878b4964764402d8ef200b21cbd27d0a290cee83b807506750df61308752868f0e5c20e43459ff61d2c39f8693200e16a218ac5e11e590c363b98a7e84ab1dc4909423f8436019a016c6cf005907d61ad830c828b17840a241f397022dd44e78afc82d317842ef8b4281af062c23b402d8bf200b401a80d70b5e3e7c0b481f281af16bc85c872d062a035a0f9c5af0a9e1c4c63b41eb9472273c536402d8d2a08fc01685b70bf2184c0fa8cb903ca078c7ea86f503d6167468385dc83d7184c2fc85a303d6176c7fe81f31552019c231423f805a16dc0ef81f4844b089411f84c31b7d08fe77484d11b71089676b8edd099636da10dc231101907d630985a9069a17e430985a70aaa0c542ed8cb9097207d41a380670a3e0d4c83b851683eb184c1a685f901ee07d42d385190aaa0c520fac04900a6086a0f9c0f703e507ae2fc81eb06f907ce21e86db134d07ae3a28fd4826310f4388823e809f1c44019402d805a16d401684b10bf23f1410881b90a7a1a5436d8fd50a26145c0278711093e039c03a806d00b204c2027c43d096217e47e285a90e721cc418a8764805b3e7c12a83ff1f3e07d47ea86db0bf21cd43888709005a169c2d48557096e12e401986af0a3a14a4027402d8e6a000421e86db11c64ba40d985f903e607ac112802d19a2393c7268e430bba193c2ce8e4706fa4d7488680171c7d08960f581f31faa1c243888735087a1b6c47192e90bf214e411285a326e2176c1be8525221a1abc00b834486fb3f5438487110db610f429a834700da03dc28c908f00920df419082d30d86457a112c5f90b3a12dc2ee80331a061474112425587fe0f120fac3ff1f3e17e434a843d0db63f54388873903ea1c242d385a90bb6155c25b86f500661b9435782e50a52095423141f58d2a3f5439c843d0db6238c0d985f90b0a0f242d1817503ea00b47238e4f1c9a193c25341f5887a1b6c4718fd5079a01d40fa806501ee14640248eff1dce132c6de43cd879a0d1c7db806f22ad0f3607b90a5211e40747d543c98bf2167403e84b71faa1c4438485dd006608bc8529010809f144c28b804f068d0f160d983c31c950d1e1a380e700550f0e2dd8a3d145606045384073887600ac0398e1687830d6c56743b9889221ec4429259106e06aa1dbc6dd0f150d1e1a3802a875316045424395889233721bbc74707790dd6224845322510d4e0328557220637221a6c4b70e6216a2075c0eb0a410d1e49a80cc868b1a840194343808a090219cc42111c9038e0f1833880e7038c039434187262aa219fc3f304b905de03c841102ed0cee25c85a8867307640154159a5c6104497281df024a021c0ac8176866f17ac3cb8924862f0c5c34a43318f2200f2195c7210ed20d320b9c173007a0c5c9378cad1fe23efc956853b065310cc31b8327a572063c7f880031a8e03d218bc779007905ce11692b9007a3c041678c5b02e617742f284330ef248f418b92b902f22e4c5788c39264a314218bcd4b00790c4e5f083390da2016a17cc405006500f601e829d8eee14fa115c43d253907a61158385025103ce2118e22807b00f463840818ff6108422282db1f92348a039c0f3005500f65438041007a31845ab8073064e112411780810a6e14e463385fd0db63f5469991eb117631b461c825b03160c4c47b4081887a178421285e911ba0a74303835510fa1f2c8d880cf03d101063b98c60807b2a1c6308449007a02045fa8c0d106a21642f48041252a0ade2c08c6c8537109c45f92a90d023e94392925907a6071c1d5827384e209cc15b403d81f200f2148c19d0e2a47ac18b8240807b01045438c611f3e04fc01e419ba572066c1488fe480e72d5c2f08b9300e60be201ecbf517263064211803c808331c4543829b18c20104193c77317ea2d5c05fc4490bc21a3a020cc610ee62a1c14d8081017e17a422492b91fca039419385370a722fd45c98c67181a20b441a8fa5117e216412892a90b0203f436e8c6d0a6212d402040bf98c22a1c14d8081064e1dcc29b853917ea319c2fe85e9089218541408c0d18da02fc41a4327950e0a6c630877301022fd42248c0d064720d442c8608850310fc1168280841b061410642f582ea488a15fc1750ab10a6e6388a8705360c4c1708bc306aa10f4630877315e2112407c8b57084a178437c82bf187233ac7e88c51019e0fc4890429b950e3e7c14d82f515de317c08180c9186e2d545c8877107e6111c19142f585363e7c5438c610ee60bd214dc259053631c2191c94d134a31aa14dcf9f150e0a6c29b853918c22bc460c8b5718ce1a5436d8445084a34cc3b88f4b18d90a6e7cf86950db61dc48f58af116ae178414d43158db21b4c01942f596ae0be45c941378d3a1cda040c31517e901ce5ab8b93026e161a031c2e108760bd4191807300c6456c0404323831e11c218ac35d18c10c4e60c835b18c10bee214823c85f3240c2c342f78df6159a17ac43b1f5d0b4607a8ff08593209415e42b7856e0af2160cd6d21aa4b8215fcb931786) (q (ReplayFast.packedGroup 6 0xaa149c1cf0e52471a143c43920b9064e1c9819324e909de86a9288841b0f640e2820c84131b1c184405180a2090c63141cb824217e4290416f88661c0c38a843082db116c461411d88c2047411785fd04b6150428382f4821b3af43ab8eb8810308241234051810201448e7410b85e2208a028c05118a62fdc0858af325762d640868c3b218247ac89a86d10dae31c45e285b70e2a09841c887510d6600ca086c2290892108c1f68383054231c42db810d0ee2313c0b684690b9631bc3898be10e9e1b44130416d905a20bc41187cb139e31bc6458179046e0bc4179410d87da0a8463885f10846284c45e841d105a20bc0e588bf04f61f2c4088a8305be0b744e7829b1a7631ba085c5f10452112421183f111a639943b890c10fae3e9461d8811105a0e0c26c878905de0eb414386fb1a55014604080a301022e540b78b9502164aec5ac808108ba2fdc61d816d178a0da414f80ab25ee40c416686b505260144086877108ce0c4c03b8c6f0816062c1f187431cb105b695d8b59084605b43b8831318de273c3e48fa524aa4a2407e81bb09ea2f120b6c5f108ba11246f68b51083a20b441786dd03763acc01c87cb05d2245420582ad139e00cc38d8c6e82172e540408bf7021605bc5ac8b9515e611742118c3b07e6060413b8355178a0a7c0b68e430ee206cc94e871308163254581908114cd09de0c083f304521124211846902aa20b441785e31f4a0bcc637928914760e0438981bb18e2413c39a85af07d6439485690b882170204085816fa18209da085c43f15e611240408bf7084630ec02683f3021611a446a83550ee22f1403b829f1881042e5798081105a3e949448a3b037613ec63840818102042c5ca92bb16b2089c24f84ea821702046298bf718360b6c211822909d6430426e83da810302041808b9481032fdc60d82db09ee111421182290a462bcc95d8b59010211a4606877121820c4c61d8c6f139e1f243e788230ffa0e6c12f408197ee13dc57992bb16b208a416d8445084620b44178fa510461f2c3fd9255251205bc12f8109021609bc04084390dee46042828c6e81032fdc21184f705b61fec12f87cb0a822bcc509813318762f1404083a1073e09c41cd89cf0156033c0d08c6f0a2a390c2bc8dca8a47306c2228523105a3e9492a8a3b01fa13f463845258bf2086a291c4d9181a430461d4521879e17742aa806c893f47ac0f8c11f0bfa150429980950a5d028e08e81f10bfa096c2a0853303da079c297801f227a41e428a849f01450c0622f811f0bfa094c2a0853303da079c297801f012a1c7213ac38104e9097e975825f0601141e2ee859d0a5d0bd62fe82f48a0b05e436642f5845e047c12985410bba0bd487741a98e2a0e3402d81a88a0305ac0c4800489ff03f446744fd8bf20eae10d85f90a820f3c2978095097213f2189cc4f062502063e58081046d0bfe019811304cd0bde36885130eba124c17b42f390221f2c11b83ab075e0bfc17985ac89fb007c28b42098bf203bc1168541041214aa047c6d7011d13ee39a92c3178913e616d83db0fda4baa13bc38d0e2a09dc962404d887e205402644f786ae2fda27ac36919cd13ce08d802a89e311246ae44ef8eae3622276c1e5225913ae60d8bf71876138462944759c724952086c10d08e909b620b826c8717025c015432f865e3cd2159c1bb044106861598780832306440d0802a828315140a0426584c60994411400d87160032273ca2b06ba2b021eec3dd15c90f5e2fd83d689cb117414f805b1709138e22487c90f96037c6c242a187060a821b9c0fd06e513861ab83ed070604a226fc3ed15290d06170845d0681137613d882c899f0fbc2678ca8897717a422787290976173443944bb94a2071425d44db906e0e5226cc3f3084211a226bc7c910ce32f226ad24b1785133e0c08ce289971ca45ce44c585b6174a261c05b0e9910c62188c4a841b1f0410644c18bce181225ec3431ad50ac61588b33030a2d3a20fc2e7083d10d61f9835d07f50b9622488d485c721f43e584bc85130e3422f822f15520b8c21a82e505110ef620b840d077909d61ab82db04e912f67ce81791c6d06d683d8473036902a622f80a889771ca42c644b5824a022a258c4331e8d12b61678c3486db16f41b644ab81160f92195c369053e0cac80944a98e5221ca144c715051235bc02d808b23b9129e977907b2571128e22a8618893b114430c449b8bbe097214bc447052d081621285e10bd6111c302825d040a0c2a24cc35513ce21ea24bc423052d12563b98ae487bf1bec21383de841b0fbc106448d9c0e2ad2245c21b18b5122617d92a7030e05f400244878ee62fb21b3c3671ea1107e22e90608353107c96241198352065c08a8119005512163b98b8688ff108c57a44718bd63ca2236c2270fa23dc222dc45320a510c62088d88885f12dc1e640b5808602d21e9c7791e090f362fc924c840b08144a740c18b7a03020d5c44903550d0e1a183d2876b0d6c1e6434382660d0a04ac63d01290ece1da83b282b707640ad43d9889e0f62216c77309190c5e016831684cf1cbc13340bb990602ea20fc45d17c9092e1f6824a883b111c46643d9838a0f6220ac42b19c10ff62f0860287f3177c07943f790f6221406f928a87d321b42c043e18bc2109412e426991861f5c95492550dba) (ReplayFast.packedGroup 6 0x2ee2db871508720e3453a873511f635bc1dd80bb0ea10b8e38a84390eca1b5c368830485230c245958c15088e347c1718290860b16dc1c882610ea200cc3598ba485230c2c0e78c02838f3efc01c4175808e05d45b881c704ab1dcc605417582ea0a4401c41758072011c12a809d834a427c2e08ce50e3232047dd821d013a20f40ba86f703fd09560238b7104aa43040e34255808e2dc401c8255182a2f342ef84bd033a17ac38a80ed0482242413780cf0d8e0c143ff88590c090c3e1aa8162838f302c595814514d501ee2f58fa524b23e6c128912108ee071c03d43098bc2177c59341d58846126a061c5df094500e601c8bfa817f10fc0404039a3fe00e203fc53d0b9100e6860803880f700dc0024039959e011c03d86cf00fe2dc405f8b2b0bc210e438a876123d64b54601838d03aa35bc01c407f8d9e12f41bd807f01863ad418784550b5e1784958830916462c4470e8490861f3ad425185af0079030e03f80bf81860814595407f96da290c57b80bf16c101ee023807b086e091c0ca8e5d034e47ec8f58b71182a177c01cc5eb0d9e4b54302887b18060e342778455007101ee21b8f9f19d232fc12284bd06f60244760871523d63af469a85111d5e3ad402bc65d00ae1d2c3a08ead1d6e000426686ed11461c0474b88ab00f601fc81c8e6110e23ac2061cb6d180a030c2f583e881872b245e38c051bb62c8a023c0c3008e1e446054309965625c460c430190da4b82061c0c3008e1e4461542398b6a0df20cfc87d1a3d066655092df1589052e7058e331b2e04e4306853d1ea9030e06181410295060e5288c4282971e4406180470d9e066425e814b0ee2121c3fb818314fd052e25e819914fe114c2f48bed05b64b8496e814b0f9214dc29c8c43117e315c5288143007906663c88fbf1691052e229838d25ce3a8441c80fd0e420a543b588c70665030e24f8047018643047168ae51692066401e81a70976052c0cf81e18bbe31720ccc1a723d61b4436b839103c24794019845318ba019425b85df076e4b4a0a5c45325421e2c36a87210dba117c8118cd9096a17f429985350a7a46fa061c49f2182030a035c35900d5034604485390295030e02380d10185060e16d86c70829030e2fe85e1044e08bc2f4845303320c042ee878b254218142a586df10fa43c43e5885d06121c8c18780c30d9e2b12061c18304724b3c2b080c30cba4e34413430f8d9e2fca184c31717e90c060cc871f1faa0b3c5f641998bd217840cc85e91f724b7c8bb40d18bfa08bc8d985dd0a960342179c87d10ba0b7e2b182c98df61de43b040d1805a178411385e908a60b7c5f9878b2542181487886df0dc221f45308ac5132e1f2c42e81830472158c2b080d10dda197416442df8bd217840ccc60525be21f43e58a851bb628b2023c2f317f6011c0a0877305be0bcc02392bb1526066459984bb06022cb216fc773088a011c08f85fd0a8214cc36e82de8333011c2fd811f075505d68a2819902ea15fa13ac7fb04e90bd61ab8b2085e7127c02342eb88460d5c8f841db8daa29445ab41d58e32154c0cc83770afd0506862811f0bfa16fc0ea81db0a8214bc00f8533028244f216fc5e10f150a268d9803c840f4ac41778e23084628c20d6cbf301e62d4a0cfc1a70bfa49cc693850f0501032e3948a5110d632f2023c047033e032c3678a628197032c023819f14e60a4414492b10ee6111418b84a914f5067e02380cb033e1b3c5fd419f862e1b3c0cf819b166d067e1ad84450bce1dcc1774047808e29ac02380cb14e63efc51f87150872111423284bd14c20b6c21282270ee6303447b882d02f2336c41140478196011c0cf8bfa81e71784079419f9f7e2cac2f08bcd01e711243b9868e808f032c023877308ca03cc0d6803d17b62cdc1ed92b9106a067c42c8d1f186906b60798207166d03ce2f0879517b5011e3b9804680d70b6c20a4047808e3efc232806b007a03cc2ef91eb16a633946c585c10a1606b2079c5e706b611140798b2080d70d6c222883d16422d4c21185e90051011e1ad844508ca109447b81f502f220d442c804712e200f2023ce0f071e104438a83bf03be16dc10f804700d50aee5288a78819711940658ad7145a2b3c1e084950e2a10e451686cf0eca2b1436383db05b6160c20a85e9106a033c55088591a4e160457640cb88ca08bc16f845f019629cc535838d08721c5414487730eca12f453086c708460f6c3f691ee81971dcc16f80cb17f611141ad85e905de2cdc21f8f9f17b6108c1ed8e23106a177c42c8c350be6030461740cb88be11941c684390e2a1b3c8f58ceb07764b141bd86d70da20c3c17580cb00b6408c15d8d8685df178447042df845e0b7c539877314d629ec23286cf097a0bbc41a85e90976216401e91b307510b7e16f8c2517f61dcc1ad83f108ca08bc1fd883510b217a425d8581007a46cc61a42dfa182119411786cf097a112416f8c031f3217a425d8835007a21642fd85812032305216fc2ef106a216423282df007a25c425d86d485bf08bc2fd901905bd0bbe7cc83db17c50b7e41688bf0be617a43b685810dba084463242dd844626a43aa42cd83ae11ca150c54124fe13cc0b0429b81fa1682136c013001e07fa028c0f100a1001e00391ca81e303c436d871c80733e94136803924aa0a9407e801f019a))))) (q (q (q (ReplayFast.packedGroup 6 0x2edc18540838a72076a01ad0c10186023c1cc801708721c543b286d10352020c555803515e244d456e40358732005c04191ff011e10e438a87650da206a40618aab072200cc0ca803515ba17ac5628aed0846069e1dc8580832b17ac25b8035079a2b7c43d85808187023c1cc801708721c543b286d1035247fc1128ce9232e05e40ca81d5034e030c0e685eb04e9030e11f8c3f018630f211fc96925aa1f742ef88c914a231620d3c5eb034e0e44019823f039a09d60e083f1182508fe2f5823f187a1604217887a847f070413a8fbc83ab020c67481d50bd208fc22481cd07e20a3c2ef825d08462daa147c4bb171507560419197032a069c6748399002e0e44019828f089207341f88b6b171e17a40ea428f96f62e0422785df0f1609d636e84b70bf2019c29a4247a26a2cea112c225011e0e6400b84390e2a1d9436881a923fe091c5a48c430bc24b52123c5eb040a111c36a8497164108fe1cf8b82844b17a40478399002e10e438a87650da206a48ff8083170e2c145bf844907e20f8208ac42b1ad24a02070c2e7022a0384066408f8c6218cc047420b9a0e46ca0fcc1b90bf208fa0edc30107f9074e15a887c82cb105c2069185051d058e21585e10475047645d8908811b028c08e40838732096400b407d8ef2059200bd1ff002d01d608d8117003e0f54015401d8d6e0b5a00bc6cf00ae179c0ff8047002e0074228807507ba2a8424a82ef15c901d622887150872179c0e188db21821d9418587d91f4a1f748fd86c70b9a1784042879310f62324240858b0c121c8403a838d1c6e0eec277817904de082c264807d06da2d3203ec45111b63e9443d81c30616177c2f0816916360ddc27c40758b0a076a00ec5850e2a10e42f38255090a2aac00e8765071a38dc8fd86d10dae13bc02d802120da0db401986b3054e409c1f385752102324403e822517110086242825501022e1c2228090803b179c1cf844505de12ec57d401780ae07fc0e9801d158e005c57683dd08a2430468f8885106e2b946068ac4802f00745638e3703fe074c22890c100ae011c2ff849d11b60da42ef8fa5082620b400b835518ba30345f940179c6e05e40e1845111b61f64042820b010647ac21c8715071a0eec33786d100b600848fd84ef158e08b42c2801707ce398415284bd04ea023200bd081002e01d46c982d50b922c64717401d83fe074c22890c100ae00740fc8ce902c507e62ef837082c744d456c401d83fe074c22890c100ae179c24e88db19d2177c7d287dd105a23240b18355030600746068bde82c7430402b81ff03a6114446d8fa510f6182429b81c3093a1f6404291eb0da2011c231858503f247ec11684391cc212f412380ef02f20d14105874b0106058c69883b305ae0cb20e9d1fb21821c548f586c70872015c0ff804704aa33a40e9838d077609bc5c384f916d5074e02381ff04aa0cec1cb837b03a60e3a19dc5e706750e3e12a838f073e07341f88d571f310e7e25d8b7a872f07fc02382550bce0cec023858503f207fc12a85ff071e39d473c85c90e821d2c25f8e7b1cee1bb43288701115a223c99c438f838a07321bbc49d12e20bd40b443718616073c0e6436988a2161424e81c30b9a120439091dd207a408a1a2c13308a2179c24e81c311b617346f887d91f4a1204042879310f6082c2c58609005e1324868433b954a2a8c553844507f105be407817282cb02f41b8816e812f059c0b28097003d0b0622882e326310a1e1ac909084eb007c93f4057a3fe015a103c5e9149a2dac96f8b0481bf11442f58605040e037c43d410d88a2120a05dc05f01de0e5a048ce2305de11fa040c5e10bbe2bfa02bd0c103fe011c02b8c61172608a422284390e2a1b3c3b2876117ea0d5c16d842307b620b441788230ff60e041434057808e07fc160827500ae17ac21c87150d9e1d943b086d70da2098404885b701760da43a88cbb06f602041a28e9700023ab40a283cb14f5024621c87150eca1b5c1c886d1006612dc36785eb088a02442a084fd228203f436e8fa304a102462f58081028a08145164081947e239c5904057808e07fc16081ff008e02041bb84370e2a1d9436b86d104c20e4401986c70ec21b3c8f28cbb06f63f9465f8d35021a143c28880910bf212dc757852f00ae0cea1bbc4370e2a1d9436b86d104c20e4401985b702b61d44348915084eb0b041bb8b05084a089c22284390e2a1b3c3b2876104aa2dac60688f705b620bc0bc82750f110dde16091e5171e177c22286cf04aa2dac187c4230bd2388a160cb8706ee11441c884390e2a1b3c3b28bed0dae1b441608033006a0c3a1bbcb8723ca31742ef808121c629fa1b4d12b0a821c5427e811b022e064400f802b077e015428a430f89fa020407e81692631020621b8080860b17a496e42c18bd629fc1608b4885c717842ef8b52852317e42a092ae84ab2e1c1ab8b6a83ff2fec01cd1ff0071071e29c860282df32cc0b741a5859e2c9a01cc6cf007105d62f084470bd621ec43e8fa50f963e6c12882911f3900e60ba8039008e071c2e08ce5213e320405592f5037625440d2883d1f721bdc54085e90ee20e3c0ff900516e2379c2238f9b0fae3e943e5882d10f62cac2f084252362181c23780cf0a6e0c3a0e3c039008e071c12a8b70852314048d8425584aa302c14882e31831) (ReplayFast.packedGroup 6 0x2c403411184521384212833900f620b2085c4250bc2111c2f5822905de0f84302887b10fa1f2c11d823d073a042a00dc3ed0351000600d800102ce0442119cbab082e215a005c7ad0f76002a0e8c4250bc200e443d887d1f4a1f2c7cd823b037605e40e88bac82cf10942f084470bd60c2c30281bb10fa1f2c898823a8223044400d4097888e21ec4428fa5106e3e6c19c8c0d0376025a088c247022105960348b04803701a400d816681db09545b8401b80d22c1400d8b8e80430bc4203401b82ca273a000c0010466006c0b485e90c0a21f43e580ec803714dc01085eb088e091c2f082ef0c0a0d5443e87cb0035091e171823f888e17ac210909b061609740dd83ed012d00860348081160a17a422488f90f16024421680210e421b741aa83ed16e22dfc0638b5e846700e40008537185601a408885e1084a059c2f5909b0c0a0d5443e87cb0aee46c20b3c03916f1044601c8b36803715dc17d40018a82182443e87cb0002006c076cb49139e3172056cafd139e2e0200dc54100021824442883710fa01a421080ed088e4c1423783550035025e06f8b0f09ea1b5200dcefd012e059c3a3801b015602b487b8ef9074e3922076c08101da2c12000c039185604cc304887b1f4a01a470f8efd0e821d2c3a385b70b8e000477a8ec71df217a437686510e0222ac7d990390f5a04447cd90df095e3a7c6398ee48223008408840ed8f96089c4e782fb254e03b45b34225836e08c488b402ba08a1174166802a83972cbc53792e117a5069619885c1045e17ec0ef854f0b4a166c85d40ed884e112418d913b0355026e05886b705a63fec28140878f0a142c04d406981da17f411787130bba06742a9814d00d2021c0d28409013506967d5840908261e1428780cc83470694591419d834612849b6416d859e31820a1c421033903b609f81cb044a03b45d1825902da17a40d68be7180a4b8496e84530f9214dc29c88bf028631520b6c22504b2011c21480ed1746089c0e5814114d2297c53e845307b60b6c270882f0f1229e41c0845f14ad03b611281cb01da09640b68791008e10a42f08c0517ce17a422982db25c211b43e48381070622fc61e876b03ba117c920416d84b2011c1128227039605045348a8702da297a076c2250bc2072c0a08465084a00f42f3823301da11240798bc906b6388a076c233008e0894212822703960504534844914be0f6c1ab82db01da20b441181dd08be4b9c400829a846708940e58039046603cc5ea81a71ac62f7a119c1cb028200e453881a71ac629e2112cb530397072c2f4809d07d2273a0fdc87d0b01072e8f681cb03f62e8c5a441fb839609640a087910bbe2ce401e83750951072e2fe8e890bd2096402384490282177c21084651c46097458b83ed146d07265288b38834f29447d08338833b0fb4278416da3da03b653c816d0575037e17a8b2a813b0964023408f839e032a01cc0df0bbe178404e8399011e011c01c803523fe069c582819d048203b494a80cf04de07ec5c041a795ea4a545b340df873247fc06f809d011e015c2f3804700721814442883707b62e1a06fc399011e02740238b6a801b114418581c92632042400692a0813b00d47df8399011e015c01a91ff013a037c2f085df0396069c37b82e2834f0e640478057006a091c2e081a683972c6c37b91351629037e06f91ff0732023c02b81cb0071069e1cc808f0072114402b85e7006a091c17e81a70376093c7d287dd105a23241ed81828397179c302887b10fa221445f87cb106e0f6c5a491f502f238dc0c140df96420e6404780570bce181443e87cb0072114418581cf23fe2f8c71b81791f3a2fb204ed1ff0732023c02b85e7008e00e401a809d01be17842ef81cb1635037e8ff8399011e015c2f3803921c61814112887d1c6e1f2c06f817914ba47d451c422588a2179c8718605061622140e78837148e0f6c52d41fb87b61fb417541cb8bbe05a44738a3c801b1c8c00641a781564bd2047c035011e096404e417fa2c60862047c0351f7e023a05cc4230bd6181484d8499084617ac30283b90da9023e12c808f16d617ac047803502fe2c6c2ef858110f63e9445f8191162a1154439928914a206ec05c8b1c82ff17ac2f0860510f621f444287cb106e1c540bf84251f3a480c0bc835503f505fe01a81910bd61784302887b011e05fc5f18fa5103247fc5f4417f806a06442f0808f23fe2f7401a85b70bd618141e2887a811f09640bf8081034e096401a8191011e17a4302887b117e2e4c5288b7e82cb1f2c43e848e811f00d42db839108ca1c5421c808f0eca1b4401982610ea21a34359869302ca362420884190696072c1bf41a782fe09649768b8682ff05fc1128b53006a064421185eb034e1b52112c22502fd064621c81911c6d01ee2f08145088e01ec131827a844b1c542f084230bd6181484d887b10fa0d543e591f502f207ee70783bd08222baa0bfc17f23fe2d220bfc17f23fe31720bfc42b0bc217ac96f860510fa1f2c94091f501aa05fc2f5860510f63e9443e8229064a11549c28004812317a42248090801b17ac302887d10f608a41859319270a208c030800c817316dc05c4005a512001492a41db85c618120eac35d160d06a60e7841c83230e348c481910466107a0cac36505c207ea01ac6cf0069030e3c588732632)) (q (ReplayFast.packedGroup 6 0xb1416380aa811f00043bc8433001a18da008c5df002200040068779000610cc034803901c6381c0478c2e81c700e45d6408f9fee1acc34d8f8d01f6131c7c2401180021de42ef80bd007201a400685b700021de421980e31c0e07fc5bc8f47011e0d5407d853705b6000c3b187610d8e03b400890b50a2a033c08a40fb83fe2de419b8a7280231acc31d80690bd200e41698ffb0552457c07d85311af200440db91e081f700e429b850b0c0203ac43e87cb039503b616289a906a209b410c40e38c8a000206ac5eb2582273a066c5d11221032e2f581d30c0902665758990801b003400087790b6e3c12006c0690002003404c80cb19662f0a065c001086632cc7a381cd039e032c5e0409999662d7a006c001086601a41008039196e1de46598f47249e110450a85e91a2e3c1476a8e950b8e026400683a3074a395478d90c3229e43dc3a482af01573b8c6e28f0b06223aaa006c1ff011e0b6c2f0842b0616181443d887d10461f2c1e3823b1842307c0c4800c813302045bc8605073621f46918b5a811f2cc4599808f165902462f4809080c3038c896404f81f6110c2354037888e108c241402b8d7a1b8c41288a4800300ac2f48001252a00dc2c08c5c806f00040558099005617a4030887b1f4a35b46058037188644d401e85b7009e1b4437240ab80d200ac5c340998056018453f403788aa053a015c001252a01a4015809916d600e40558fa50fba20b4464803708422f6a01bd305006e0fb406f40ab800201a4030802b013202ac5b584470bd635b412880fd01aa033401e40d58b6e06e402781af0da2144c372853710422f22066cd1f17e502ae04c802b00d221ec442883716d600ac01c80ab06722f6a055cfa5124a111c45f802b00c200e401b8421179e053c0ff4037888e11bc1aa8343173e00dc5f1409980560184530402b8132111c2f58061000210fc94a80ab06de20b47d28f9b04a206ec07e802b007a16dc2fc804f069a06e402e821b0da201dc0d787390a3206c48a8402b8bd6111c1b7882d1f4a094407e883510b222fc21186c5252a206468f875f0c121c8429b853918ca30540e68615245a00aa055c001252a10fc03080ab007a16dc0ad85f9009e0d3402e821b0da201dc39c80bb99ae45440d784b901ea1462055c001252a02640308235015620d442c8d1f150902ae1ed8a8514d602962ef80b88133108c030800100d229341ae80990bbe17a42248e2281334a545c7404f845a17e40ad834d0bba01742aa804e8123112412e406180c2000203dc0cd07160582030d109081a4adc0c7829901de263c2a0927f0542026405d400180f6018400080fd00d200e45f68b87185617ac23a8c5d014a024203ac54100e9029608d81170a82012c055407b9692018606a807b00c217842f5800101fa111c1288fa5105a1f5c3e58f9d02f205fc212846f028a00e425e8a5514e602944e7833900ce2a1404a8a7a81ab01a45b5807b00c2178403484490d1e293203dc061000201ec2f580fd088e09443eb8fa5105a1f7409080d50bd603f422382510fae1f2c2f087d501be273c7ce81790a6e2fcc055c0750aa602aa06fc03917b503562f087cb2362111c212846f1bda3e7411383db05e207fc1ce8406812b075c0c9407b80c20004034812101da2dac2f08449061d018600080fd007201840b285eb088e09447d287dd105a232403d8a311626108419c846f162a0d5458b803703a901ee223842306de28bc1ed8c0d260a28d4519835507da00dc51b406182ca17ac00080fd088e09447d2882d00722cdc210846f0242037a01bd2a90dba048a000c03717da018401b800100f617ac048d2df14fd01ee01b8069170d01865a48037806e018403480f3028a2daa030c061006e0004530803914e6044403d8355097a29541198a7a80f710942f0909a80c301a40008a4c806f2c8401b816506de20b441a8859117e17ac95486dd03b618242e087130a6e14e40898e09169900de0008a3e800f0e1c139400181aa01ec0308133012200042f585e10c0a21f43e5803913122f445e382fb254e114401b931906160424003400180f6024400085eb0bc2181443e87cb02c605e494080cf01aa150438e80ab0226025487740d58122178403d85eb0c0a21f43e5887b1f4a0c94030813300724a2492a8097131212245e8409790f63e94944887d0f9617842158163250203540b5809681571704389857e812f3e94114800588aa0994002409180c22d2203dc069170e018609982010072025c03d82290bd6111c04885e101be2cac49d8b21166e0b6c2118c0d105a20bc7d288230ff63e6c128838500c2042412f827107360cb40d080ab1b690246000807b088e17ac302830b10fa059c0dd87cb047e3e740bc85c1043e042c0558b9e80f701a404b80ed00f6024204bc001007204f40bd85e116422cdc04b86090a6e178401c8b370b821c4c0ce8fef0f6105ee2f5860510f6221445f883702ce08fc19c810b17c60cac5cf416780722cdc2e081d0827b04f4000409180d2024209ec06900722de458285e102f62e4c224878b10e6069c36e872116be04f45bf407b8bc22c12000c00100d205a401c807b18ba17ac302887d0f9600e45a489cf185501ee5c081f30f9617a40fd400b884a111c2f589cf03161f243e584e311ee3e9403d887d1f36094468f835f00c2) (ReplayFast.packedGroup 6 0xa1c259908681a30b3c00c84330ee2055c703815d0ec61b1c0af87610df602f41aa80d325c201ac39e87cf02821ecc068419d859e05740538399014206cc2588e4307de1b54167815d014e006421987710ec21bec0ab847b0882381c3b186c702be059c2f5806b010605020afcb5300d630520aec4330ee2055c70380a120de00645508ac5159e01ac363876282af04ec4a38b9e82a702843b88695158904ee1768433001e1dc431b40a7830206145a94019859e10cc0508399001e1dc403e8a3f25620f0c0669089128e000c3e6876110be1bec39e813b0ac62a1c249854b0ba23cdc29b80bd0a2a12dc2fc8019014e177208bc00f14a903360078a2c81430e640078771022e4bb40668791014210cc3b889470ec6313c3688b2b160a24943ed8803164203560838453084e0d6416d8dcd07020e0c36a833308ae016c8fc40cd8f220b3c219800f0ee2251c0018763189e1b443b086fb019a2fcc39e8bf50b6e09847fb875306f21a4423c85a9088206ec06a8b5e819b10cc3b887610df61d8c36382cf014201ac97087cd0f96217c43e8c150e7a050406681228283303c0558c188143003c1cc87710142045e41580bd25324bbc22c8cad2016037619383788143003c51f8791149a0b3c03e80a10376003c167807d08661dc400187610df61cf454385b70699028613b89ce80fb003c542407b8f960bea030c5e7038d015e02d8752807f1bec39e400f80fa1dc4925800e803f11c436a400f801e01f401f8771017a0dac02b8bac801f01f43b8925b0866003c1cc8695189e0a34167880f03662e9458782270bc210a423d8441003e4a9c7218e3d0f920e6c41182db173d007e0c0818b1561003e03e82cf0866045c3b880bd196e1e442db923d0826110403080030ec602ac39887530d2245440dd81d903c6007c03d800f22ae2d7c58780d5177501ee050815d02a601ea030d2ef1fca03740ab8060822f01f401f877109a901f63b9816500fa1dc41cc8141092a150408b85f90436007c28a849302be317481085df030a09040c990890f9a217c09d85610df6152c82c8760828301f43b885b7189e4aec0c98141022e17e410984850bd2086c62e801f139e1c743e486d11f4a09840ce85a7069a09aa0cec1bb03ca093c2268c4283232a5c57e8b3908e22d0a03ec041007f1dc403e925b2576064c01f8035033a125484487c91f4a01f40c89247011a12120c8d2bb007e00d40c9819d092a42243e48fa500fa28ec0468b86807f01f43b8803f033a06447dc81a9090a1dcc0d7cc5d18861154149419d8ee630aa01fd2bb032601f43b8819d0e26170412c848506261dcc2f08c4308aa20640e787290fae12043e5854b007e4a9a0ced2bb032606a4242877318ba1154865819d188506a612c807c83271dcc5a4416b95ae12b45bc8c2508a6132a090c5e102d501f63b8812124be1dc4090924b2576064c0238cb700fa12b42208b79052630920c9c791161e0b3c5af8bc121962eca090c7730326005c95d85e70ee22b946158b491816422411385e11e6e10a479186950f921f3c3e68537170e2fb43fe885f05b6114c411812118ba07c45f04121885206042a681210ac21bec1d084930eba082428a41938ee6064a0d0cb8f0e7a2de20c9d2bb1692302c0c98c43217e2e1c0b284530ee20c4c0cec5e10bce1dc462e854d139e035439e818b0f9a1f2c0dd86fb10be21f43018537189e0bdc3b0805b081649aa0c9d2bb1692089c60587710896064c5c38819039e1f5c3ec87930e5232f462e8fb9045630ac8298bec83274aec5a48771008e1ca444885bf081206ec94e8c5d09ae273a0c4c3e507ce102c153807682ff16f40d9417b830206145a1416b838a133a0b3c5df173105968608c2a810f08bc2c2811f0bfa096444885bf04ae07c45cd85dd081218f404382be82c7179c3028885106e106c251839515f905861f98090806f00d40ff8037157105361678aa6827b03c4000403b88aa3e9445f803b04a24aa46398372813317a42f08098811b0504046412986ae13e2091c5df038d038e2fe80e2813717f404d41218bc645f208dc63509c9045e08d8290822708c41a0411183fe2fe2085c2ed000103ee1008034802f0e6400b40578732015a076c22f06a503ae1ab81e881c7337c14040df8ee60ee204dc22f0299014e1ab8128802313a4483400d960a293429c830480030004167800d17e6026c0298010813700340008cb3173d004600685df0022037c0008039196e1164071809b01d603b419b853917e103b60478b1081d7023c51840e3800232cc583808f8852023a008c00d00d22daa006c011001a014a008c01101c601a45c785eb25be2d4a071c011001a2a12008c011001a000401c809a81571de42198003189e1d8c36886b10471026e04d87790b8e10cc65b8f470c6e11640588fe90d6e182c16e82d3218641c204dc7790b8e10cc0268fe510564a647a3863708b2144404d408f8bbe062c065401380262be2008c00d0022014e00087790072013419440138c1e2912008c01107a60002008c00124de0004008808f0156014c3bc84331c0e177c2328201196e3b5468b8f0b1d2a11042f4839b235a0e943028e551e3621f410b914f0f96348c00989cf1649014e359800280270b4c8b480ea801f49f4009800f00a64782055c0010ef2080401c8c1d0572))) (q (q (ReplayFast.packedGroup 6 0x2d4427f90ea817b30e42f5800f07e60fdc15b40b1801e04f405f8af0811f203c01c80bf18c100e6007813d0072023c25185430bbe30d2047c00f027a023c210842301e22ae2047c00f15da177c0864039801e2b940f084a2805717ac007818c801b003c19f400b8072002c015800f16e217a40478b050bc226945b5835905b64b7400680d3022a14dc0a38b88811f00e4005802b16e210fc7cf8b6b06b203041678b890a72041a01cc00b001e00e45828207062e3f5437d86cf034100e60058b8f0bbe00ac0078b7108a617a47cf803900022dac5bc8aab084e0d640c28581103e388c43f86dd170e02140588b9304222e2410783ef011d02c6555800f0ce6023e2588b7e810710840fa402b949a002e0058015801e1b3c01c400b801603440158317179a023c2f58c19002a015c60780831655023e068800f001600ac18b8001183207fc60a808f01ba2caa015c02b182a07fc00780b10bc22cac05e8acf0a860b3c60540b188aa003c30c80b1159d00ae22a85eb0452003c2ef854d10e64c643c590f10e4e03fc0154107887e0dec19a40dd8a4a316a06ac00f07e90346005800f020e32bc39080d101aa26940058925001e3e9443d85f301a2041c657872101aa20b416784bd06f63ad42de8c5706de2fc206ac5df124a003c7d2882d0fb6200c3eb810708a208a41718c351f3e2fcc1ac82db06de348c22d833318ba0e04626829508ae0f8a068c00b001e438a02bc22d00ad033600780b08017002c53540bd801e0e24000400b801629ca058c9a50001002e0058317150e298421380b10bbe4ac406c8a84816b060406540b1801e114440f9319021a1b7407e8a7f0506000a005c00f0016177c9588a85008228b42a182cf14fd002e00784a3145a042c0008947134a3e7c53f8a85001628fa055c5dd0a960b7a053c00f0a862c12050c00f011d01f62ef800f1a3e153418c407986ba2daa03bc00f03360002020c00f008101be3e5819e80d70bec067828a80c328b41ae8ac480af46cc0b940419f3e000201fc00f00022af496f8a96803f07ac53e4019862e0002007c773001e00640b2400fa3fe003c3c8801916f1003e3b886950ee2003c00c84331c0e2eb2007c01903fe00fc020801f124a3e9443d85eb0492006400784ad024612c4617816b015605ca020c03f009a003c3b880dd017900fe00f801903fe24943eb87cb00322cdc9708bda803f00640078a72803b00d451140198ee2006400e8695090d00763b98019003a1dc401f843f253a028403b92d1045a01bc00f85e900ae0104030812303ee315a030c01d00de00fc00c8771087e4a740508057045a4b4403b80410bf612540c285df0df621f442e8fc10ac5010600c84950ee201041068c430bfa117c39988bb0311015e00c8771087e01dc94e84950732121423884a718860a9c39983e6807f007c00c801d092a109c3b881930bc2060484487cd102600fc1ae815507e6100c2008415159a0eba01fc019003a12540c990890f9621f43e6885f03021784037801f0ee2313c21383990bd200fc0d980a1270e0c54091853718ae1adc2da80410e7a153409086fb05ee130c621403f8032007424a819321121f247d2800f003e1dc45f0929d0d8e103c0358c0b007e0964242403f94760a2200ec01900ae12143b8801d03264b4495c815125de063c11785fd00f2056445d401d80de007c00c8057090a109c2f092e10f9a1f2c409887d0ee617a401f8c430706113c23682db1816006462183830bc2007c3b880610142062c0918c571ff21bec1d88019003e178403080a10246315c2e387710d6e1d4c89b8c4f003a1b446978239026d018600f8019001e1dc438981a51ff2018462b401d88c2007c00c800f0ee22f843ae80a10df6048c39e8c57007a02c46978e9d067a007201fc06f0032015c24281dd08be00643b88c4f06260624050805b0e6a1b44020803f0eb9015e17683990ee201f421f92d125320134335806f0ee600643b8929d001e1b4403b86b300ae06bc01e85b706f9015e35982a700b6015c1f3821505a5028600c877318b901f600f85eb0032064c97087c90f963e9443e807d024601bc3b9928918ae171c05882b280fb007c00c819325c21f247d289250ee201bc3b992552512302c62e80fd03764a742e08c090812103411082cb05860d22037c0190ee62ee200fc019001e0c3200cc019003e251c6a58b6b00de0b3c00f894717e611c42588be280df054c00fc77100324b4437d8235059e10cc03e8d4b0276381c258801f084e1b545c78b7107060fbc22585df030a131200fc01900fa12c411a801f08661dc409d8e0700324a64368806f25a219ac11a82cf014e305203ec06f014210cc3b8807d1c0e2b3c00c8c0125324b4433582350da22aac053cd39100a035203ec0a1156901be1cc801905da013408b80a1019a003c00c877118022934167807d08e2000c359818525a21bec53d845508ae1ccc15381671fee06241698a870b6a01bc05a40198ee2055c83780a716420574167877102ae41bc0538bf308661d8437d801921121cf443287cb17ea174443e80ab02462fc2053c4330ee205743b086fb0ec61b1c00182cf014e00640ab80bd06aa381c0af819d01a22c1411785df084e2cac2f4845305b617f42ee854b0ac6216c430885d10021ff443e83070246180c09c8b4d0a6e) (ReplayFast.packedGroup 6 0x11c0078a65072a20d442c8581005629a2006c00d0f22001a006c00d0012001c0168019134a003c0348ab7152203cc5644019826600240078acf003200240038047182a002c595402d8012001c016808714d500b60048007001e00b409e811f09fa2b2a016c009001e0064510400d8012001c03b8ace801300341678008801b001c0048d4b001a003c2f481da801b001c01680091a9617f4023822f10fa1f2c42e908905c62d4c0c2843301550026003800d026600b4023822f001e014c03e91b3007a106c007804b0be62d245a689a503de34740048b2080fb00b402980658bd2001c023800f03b6012e43e88850f9620dc844804a80a7001c029800f00ca00aa029c00f005a17a40328581001a17cc11a80070bfa04cc22980470c0a18242e7853718ca31747cf81f70c2a10841f9839506b62fcc01e8b5100a620b427886dd070222fc36a85330ed6117c0928721095501960168007001a011c43d8885117e20dc1ca8065001e04cc11791b3007a060c22f80a9076a0dec035c5fd026608bc21f80e319be1e14287809b0482094c2b6814a80cb17a4229800f10f622fc3b686df0dc2001c023802d110a20dc1ca887f010a21f442e87fb0bfa003411789e918ba177c0c28f9f0bba0ed45f6854b05b6109c2b185610df61bf437f8909057a1b1c4208303074a083c64e400d805a17a40038047045e003c0068d4b102e019454391b3147e42243e5887d07510196007841b147d003601684530bd2001c023822f001e00342f0841b21121be43e5887d0b0231848d98c5c801b0034003802d08a6011c0078a3f04ae1b740fe88cb106e012e1ca8b48801b00b422985e9000e011c1178027009605cc8d98a850bbe003453f404b800e00b4013804700ca177c542800f01c614dc025860880cb003c260804b910a136c53f402d800e1e44025802d00ca003c0038047010620bc3e5835b0bd201f42298aa10bc21a3c91c82fb139e14dc29c80cf15da347428b86db157d0196572802d809601f4099800f00020c5c003804700ca020c41788350f96216468f800f000200b44d280070bfa011c11782e300d62d4a032c007008e04cc0078001062e26945a4800b18b9012e03e804b0bd2001c023800f00ca1084516808704ae1b745a883ed15e24ba456e4065944e021c08f84fd15c1012e007813d00020c5c003804714fe069c51f8a7b25ce04ac092800b150a1c4c2e080950096088c032804926d9002e007800a80fb001c6a5800700ee01f409984530bd2011c117800f014205cc8d9808f084207d44168835117e21643b686dd04222bb40918ae88143001c03b807d008e003c050808f084207d441a88590be62ba421f80c08143001c03b807d008e003c047842103ea20d442c8d1f15d9023e03b8ae480fb001c013806f808228b202fc5e10df100ee1bd8e40806f061403e402b8c1214dc07140178bbe0032005c06f139d001e0038b71000e003c005813d002e2de401d802b000e003c01b82e5105e1f2c8448b04806f002c003803b006e00e402f85e1059e2bf202fc03b006e00ac00382cf001e058c5c1403b8016003c09e8017000e2de404785cf006e00ac22985e9000e003c005803b05ca20b44178835117e21643b58721007610841f9800f00be1b1c2a080ef13424b2c68e8039101e114c5c98b89048203c436886730c1205e48a7857516d609545bf87c522fe0b6c2698b5f006616b43598f8a811f002c007802b000e00ec03ac42102c100ee4078b86806f00ac003800f001604f400b8037160a2de42f4800f21121f2c43e8581171d00de0158007001e002c09e801716f2203c01b85df171d00de22985e9001a2e1a015c0070016003c09e8aaa800f001c0ff800f005600dc2f08429016900de0058007005600dc2ad81ff001e00e401d8b290a86068a01dc00b007200ac003880f183207fc0078543181500de22a80370076177c18480bf182100ee22a80370bd62cac40780bf03fe0034603403783fe003c30c85430bbe0c244078c048057001c005800f027a2b3a003c00b000e023c0508037005601d4007820502d900de015800f027a01d4578402b8bc2003c24e813d002e03c40158037059e2b42015c00f0a82178401587cb027a0bec0678d1d0bc2003c24e91350b0a17ac4b8887b00762b72050c00f027a005c050800f027a005c07f80bd056230e42f0800f0852032a07fc00f027a02f457840a1801e178409e849d15ae003c2f0849d027a0284576408f800e002c04780ff00162d5c01cc09f007246ca07fc08f001e04f400b80b1166e0b3c06ac5431691023e007813d011e2d5c00780bd89fa03f416040b1801e04f4550408f801e2a8417184a280eb46cc27e8039846201d2003c00b0072023c007813d002e02c405e80ef045a1c748d986c718723e7c22885eb0452003c21082e507e620bc20e8b5121d6282c5fa81bf037a1b8436f81090252001c69140bd801e04f400b854311063e9441683db1f3e2f6a058c00f01de203c09e80b10a8244d42f5800f1a3a08b48d98f9f07ba2b5c228842108de073401d882c811f08b404791b3101e3182047c08f001e03bc2f584a31106070c06a85cd0fb23ef429b87930dba162c25282410a62065c03a408f801e203c09e8ae4801b108400640398016003c407813d002e00e404780b1017e02f2068c42107e6)) (q (ReplayFast.packedGroup 6 0xd3c2f98b4c808700645504041800e00a412c8019014e2a8201bc9a50005009e00c92b1006a28e2005c0cd0007006400785e9004e002c00480410006108401581ab106a21640ed402b87e6137a001c5e9004e002c020831700120064003800f0006173c2ef816915362d3c59d8b1b08b210cc2278383084e076c43d8fa510462ec416c8081068e08bc83a40038032009c0058009036617a40208317000e003c302887b1f4a00b401b8043169e2cec5d88aff000604bc0154043886617a4007860510fa204400c80270016010418b8007030a1de4703876116120f7c5834037801e0064523817b07de390a016c019000e2a5c21987791c0e2a32005c00f005a069c01b800b189900de00781a70da900b6003800f005a178420d800b12e221ec43e88bf0f96294417d8c3d15b2033c0298000805b17a400c800f008621ec43e88bf005a21740e48a51152a10cc59d85df006d010e00c800f03b500b60078001003222fc4a381c8804f17a400c802700120c5c020802d006a177c0d692b080830c5c0048019001e1784302887d0f96422495389cf07864b7c560402d803200b42588168805b009c25885e9001e181443e87cb0032001c01e92e9015a1154061829f1615009e2f4800f004e1084224802d0002010420d800b09ce0bba020c019001e000400380350bbe2a6c2a18259010100d622484210bd20064003800f11f202443c58e230e420fcc54686dd06aa031a016c01905c6001c17084490bd2003c3c58e230dba0d545ae8284804f17a40078027005a106c0058a2b15be4b7c01a8ac0805b009c258802c806f0b2472b40358866001c1b19282805b0064003800f02d22a5c12c8162804f17a400c8007001e0004013843d05c21b6c0b4860510fa1f2c01682fb019e0c7c1908361054500b6013802980322d22013c433000e1164007800106c611f200cd2bb00be009c7f280e5005210fc839871b19be006407d8007001e036c02b85d709761e14368850f080a00cc1338c248053009c07d8201006a3e7c2f48449006e00a400c802701f6003c016887b110a3e9441b924709222d8a01bc02701f600647cf8235000e003c5228a71014a296201ac02701f6080406e80270bd2006407d800f02e612ec016887b1f4a28ec5ba84b116e500b600c802701f6003c2c08c3480571b9c1414019a576006411691b3000e003c01681730bce009c1f9842116a21b74174843f00321c6c66f8395106a21643048537105a22fc9438721048a41cc0728067080a0304298803318e6011a00cd2bb004e016c00780270bd200b41ca883510b216040158201000e05cc3398c4d08ca17fc5428019171d00ae01a800f005a009c1f98421260a20b445f85eb250e1c845a886dd0056012c00340358056003c013802d0a86015a015c00f004e17ac01683f308424c1441a88590b02111c87580fd052e150c5a886dd006a00ac1e78c488057009c01a800f005a0fcc2109305105a22fc2f592870e422d4436e8007088e43ac07e841d03763f7415680ef0056001a01ac00f005a009c1f98421260a20b42f58447106a21642c082970a861194003831702e6053c53c92ef0be607e4622402d806e001c12c8035000e00b422c836716bd00d601a802d004e01040b785e9000e003c021887b0b0217cc304853718ca18540fc40438bf2003c1e684b904360b42020c007001e19cc25185df189a1dbc5e04035806a00de167802c806b001c12c8041005a203c013822d006a05bc2fc8fc1006d0106016880f149900de01b8455045217a40038325001e43c4185878b26321af40628509037e043a01ac02d101e009c0078035094600de2ef8a84806b203c0138a4b040600da016c02d006a010c0998027001e03640208172808700b4099804302e6009c02dc0fb04020372021c035004e003c020c673039900d601a843f0e36337c00390731fca039438987850da2143c02d917f05f100d602f8034803304cc00c822d025e17f412d922d0bba07b40f3808b023a156407a80430da2046c1bf8d9700fe2da201ac02d004e0804099800708ba03ec97792b918b6129c1c9803502e61cd40da4035800e299c5c3800f065a128a016d2bb14fd00ae1748541005900a606e8172804f001c015813300320194224843f008200d400780610052009c034853901822ba2013cc0d004e11ba034c00f064500a60208065000e00ac099801900c211242f48035001e2b5c576842100510196020843f000e2b943bc848c80bf096400340538db617da006c1310019012e21f87850da203bc120819702321c6c66f80e10a82036c68e8531080a42b40198047816e1c2a016c9a105fd00ae95d806e804f108455c401981d203e2006c12705c210ec116845d022640a4554807300da0aac09680b68013003c000813d062d001e0068019000e17f42f48027059e001c023822f001221f43e590891f8200aa004c009001e160460a402b886600241848007008e003c593818505e61602013c019001a00240038047045e003c01391b30056106c595402b801e301c594844900bd009e00c8065001900660068007004e352c117802b236600f4023800f0ce600640048f9f01c60d0c1bd85370c12221441b839517fa117c035402b8032001c6a585e90012011c0078f9f0686305460585df089209fa00cc007001a352c01385e90012) (q (ReplayFast.packedGroup 6 0x29ec995886503761bec93c8761097a29542058a6680db01a4543406b80261ddc03585b90025019e009877700ce28b400985c500d7498c009406780ce01b40358a7f07e601a42e18a8680d701a45438067059e01aa036c17903024ae451f406b80261dec2198a85041a48f453d40699066004a033c00f251a004a032c7770ef2000a031c1c1049501863bc805c80bf1dc402e8012801f0a7400740018002231202ec0010205016e0008ac280af0004509405580022cfa029c001184501460008c70809700045ca404780022b8a021c00117b101060008ad4807f00046194039800230a201bc00115b500d60008af28067000454f403180022fda017c001168d00b60008b34805700045e2402980022d62013c00118dd008e0008c5280430004634401f80020322008ccf91c1a3b240188db51d96134c7638e0d0022147c70c40119d3236d47658ec909a23b0c2698ec71c1a33e401087ef003e0b4c33a80550a360042010cca30a3a3b3a00fc7a7201e0084742801f0a163b32010d311190237dc1768135005e4d9200fc2790a1a37da00ec00100a1006e2f180d6800b0064000800502e616dc1268a88803300140b985b7049a000400281730206056c1e885b70bf20d3410d805d0e721d5c05d401780023502006c0011ab500167df800524ca1ddc002c001187600349768004801b000c002800d003209f4000801302061dc400b807902862df200bc001002d0066000800500c62e540008003001a005e00981030ee210842f6801b18a500360008003000a01c40068013172a005600081030ee211240a7882d06de2fda009c001151100360068005a50a00147df800f800230ea005c5ef0d89001609f8005250a00260008c1a800b4a140008005172a00042f684211512000408187710d8900160029267000a001e0008242800b4a14001cc63000300540008007011a005c0028003000e003c000819517b610ac00580090a8200e41348f2b1869002e00780050bc2002425185e9001600040998003000e0c940ca8bd7012e16041678c308017000c0048b79000a003c001820518550026001800f000204f456b400180020b3c0044001800a002400180010016004c0798c2a8003003c00089a50011004e4d28bda8017000c007801d14da081404e8a448013000c00c800b0012017c0078013128e2d8a004c00b001200142f0800f0bd2181400184a325aa0c5c00f92df09622f3a00fc003000e0c9404b8a588017001400480070016096400b400b8bc2003c2f4860510fa1f2c0018019040a128c00f831725be2f42004c00900062b5a004c0050bc2003c2f48605000e0004170800b08b20d8c04c800f0002001c1b180090006096443d88bf14a2229c5b9400b800600142f0800f0bd2181443d88bf0012294461280071ac6000c0078017001629c40a28c26802f000c5bc400b8006001c192800f0016051446f81748017000c61540058006006459b4003802e17842f4800f0c0a21f43e589cf211221ec2148227000a002c001813d000e00841b58023089e0e0c3c588230dba0b643f9814c80470b3c56c4021802e17842f4800f0c0a21f43e592a702f2273c8448885106e21ec45f800b000604f40108a5106722b7c6458ae08043003c09e8adc802f00140058003000e4a6c00b800f0042008c25d80270032001c04680390101009e0038019011a2c02011c019000e023457d4021802e003c00385e9003218144428837072a023457e4005800604cc01085eb0452001c192800f0bc210a40658605030e05f443d887d000a01ea010c003000e4a6c001800b0042001c007819508aa17ac124813d003200a4011802d0bbe009c210802b21d6234c07e809f1675009e007813d0032009c0c8402d8032001c00792d5162a02e459c402380522cf40118b44805319cc2a18b388043003c09e8019152a00b4007813d003244d454e8007032a2a3c21385eb01be00e42c08a9a8017003c0038325000604cc2f4800b044e1784214860510f621f43e582fb254e061c0be80052112003c09e80071556021c6e98af0800b3e940024017801e04f400c80071516021c0598a9c8017002c16780168017000c00380a30006008400b800b0032009c210839507e620b40148713117e1d7c390917f000e003c2f48b510dba0ba4224845d21d6107407e81bb1fba0ab4019871b08163aca014c0391601009e00c80391689008600180070146008400c8b048043003c005801901a9005e00380031bca008400585e90006006400380271ba62d142248016804f00840078003001617a40138455002e03440144027801e000c09e8019010200d457e401780322d3c00b8b448043000c0038de50006002c00380a30032003c0b181690a860202005c003003202c2001c003059e002c2f480030032003c06680210bc2181443e88850f9620dc844802725be269401f83391575009e513833914490086001800b019a00844d286d5004e00f42d7820a804f003c33985e90032003c54a81a7007d008600c800f2562286c03a8a388017000c167800b0bd200640078037004e1784302887d0f9642240cc85e10bd2003c302887d0f964a9c17d9089110a20dc42c8429044e287c5138449085a30341ce8020804f002c01380190bd2000c0078041007a4ba401484210892010c1f988d5160a107441a81bb10b2) (ReplayFast.packedGroup 5 0x29d000e00340058035000a008c00780090002004c001805f0ce602cc0284003809600340018421001600d4002802300be234a000c00d000610840028023001600d402e87710002234c0254001801600d40028023001a01743b88000801f003400180050046002c01a8011001e012a008c00d000a008c005803500c60d6c037400f80be0006339800100a10036036800e80170014011800b00a20074009805d0ee229444658837000e01743b880050046000c00f8339001d002e00e801300ba17e40128013003e003c02e8771000a008c001801907da00a400d8cf92032009a002c01d0026001c001800d0096017c036800f08420014028800b001200545bb802a800b00740368011000a17e42db88d109da420c0228224802301b4007805f000e000c006804b088e00d400e8543007a0fcc67c801311aa005c0148831010a1cd4008401787e625348d980268023003c01a83f301b2009c0c2820f094e335c010400d801a47b401a400d801a417c00992e90021003682f801308be017c036800f1a96000c00c8421089200d41f988d5105a20bc45f82590012003400081730bda2d449438721002e0f8c1c0802d1f3e0dea016cd45065d005e82f805f1a96000c224806d001e004c00c803511aa20b445f8259001200040b985ed250e1c8c1f9842116a21b8436f800d1002015c14a8f9f00620dec02682db01d63c841998101020a09ca008c2010052017400f800f030200440448021002e390c0bf8ec8802f005c007402588ca0192008c01f001e0174008801787e60192008c029003e003c0c0820100a2390c6da8045212e398c0e1817100950006000801100da01ac2fd848a80230094000c06900da01ac1178011005a00cc8d9805d036600043b8807104b24ba40178055084200340278149007500460348061002e01b4008806b045e03dc07391b307ae01640d98176802301a402e806b25d20964036822f0ee20044020811100a600e48d9844507e2253401f4011802e01b4035822f236606cc974843d1faa1b6c68d8519211e019c024831d07fe1d1401083c90022011c1f68036802f01a4036806b0bf608bc02180d3002d010e034806d00d617ec1178073002f010c02d8181203201740d9877904b2005c01dc0690266096401d407380d600d4215806900da01740078771030208dc3e5882f086a0192038c06100d30074034406f803a004a02fc01d00bd01b600e801f002501ae0ef85b725ca088410e804501d9019e93e8fb70ec9004e0098067149a01ac0498a3e80d7004c0338a4d00da260c53f842500d62a142f184490a9a4a340578777001e28b4106815507e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33328 : (runProg 6 (evenMask 217) (s33328,get4 s33328 0) p33328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h63 h80 h92 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s33328 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z565,Z4654,Z565,Z565⟩,⟨(R u29 Z1473 29),Z5527,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2456 u44 44),(R (R Z6944 u16 16) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z139,Z3762,Z139,Z139⟩,⟨Z921,Z4861,Z921,Z921⟩,⟨(R (R Z1658 u80 80) u92 92),Z5990,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2586 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z303,Z4064,Z303,Z303⟩,⟨Z1116,Z5067,Z1116,Z1116⟩,⟨Z1867,(R (R Z6314 u16 16) u80 80),Z1867,Z1867⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7471 u16 16) u44 44) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z471,Z4314,Z471,Z471⟩,⟨Z1254,Z5261,Z1254,Z1254⟩,⟨(R Z2187 u110 110),(R Z6630 u44 44),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3318,(R Z7776 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z616 u80 80) u92 92),Z4737,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u29 Z1501 29),Z5592,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z178,Z3821,Z178,Z178⟩,⟨Z968,(R (R Z4917 u56 56) u120 120),Z968,Z968⟩,⟨(R u102 Z1756 102),Z6062,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2626,(R (R (R Z7416 u16 16) u44 44) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z336 103),(R Z4126 u20 20),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1146,(R (R Z5098 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u103 Z2011 103),Z6362,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2999,(R Z7501 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z499,Z4382,Z499,Z499⟩,⟨Z1316,(R Z5328 u20 20),Z1316,Z1316⟩,⟨Z2235,(R (R Z6749 u16 16) u80 80),Z2235,Z2235⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z4769,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,⟨(R u113 Z2514 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1022,Z4959,Z1022,Z1022⟩,⟨Z1819,Z6134,Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R (R Z7433 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,(R (R Z4176 u56 56) u120 120),Z365,Z365⟩,⟨Z1182,(R (R Z5134 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6442,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u124 Z3084 124),(R Z7613 u44 44),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z518,(R (R Z4455 u56 56) u120 120),Z518,Z518⟩,⟨Z1358,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1358,Z1358⟩,⟨(R u124 Z2284 124),(R (R Z6789 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3712,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4809 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3998,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1070 93),Z5006,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,(R (R Z6234 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u63 Z2805 63),(R (R Z7451 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4239 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1228,Z5208,Z1228,Z1228⟩,⟨(R Z2158 u44 44),(R Z6542 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),Z7687,(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨Z546,Z4532,Z546,Z546⟩,⟨(R Z1407 u92 92),Z5449,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2333 45),(R Z6864 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z579,(R (R Z4660 u56 56) u120 120),Z579,Z579⟩,⟨(R u93 Z1484 93),Z5537,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6974,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z159,Z3773,Z159,Z159⟩,⟨Z927,(R (R Z4894 u56 56) u120 120),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6006,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,Z4078,Z314,Z314⟩,⟨Z1120,(R Z5076 u20 20),Z1120,Z1120⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6326 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7477 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z477,Z4325,Z477,Z477⟩,⟨(R u29 Z1273 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R Z2210 u44 44),Z6658,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3323,(R Z7819 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4741,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5603,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2499 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z183,Z3830,Z183,Z183⟩,⟨Z972,Z4932,Z972,Z972⟩,⟨(R Z1787 u39 39),Z6078,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7421 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z343,Z4143,Z343,Z343⟩,⟨Z1155,Z5109,Z1155,Z1155⟩,⟨(R u103 Z2022 103),Z6382,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 Z3018 63),(R Z7524 u44 44),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z503,(R (R Z4405 u56 56) u120 120),Z503,Z503⟩,⟨Z1327,(R Z5345 u20 20),Z1327,Z1327⟩,⟨Z2239,Z6755,Z2239,Z2239⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z724,Z4774,Z724,Z724⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5687,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2518 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,Z4968,Z1031,Z1031⟩,⟨Z1825,Z6150,Z1825,Z1825⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4198,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1195,(R (R Z5144 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u102 Z2069 102),Z6458,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z3092 124),(R Z7617 u44 44),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z525,Z4474,Z525,Z525⟩,⟨Z1368,Z5424,Z1368,Z1368⟩,⟨Z2290,(R Z6822 u44 44),Z2290,Z2290⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4819,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z5779 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2552 113),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z4012,Z285,Z285⟩,⟨(R u93 Z1083 93),(R (R Z5017 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,(R Z6266 u44 44),Z1855,Z1855⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7455 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4258 u20 20),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1233,Z5217,Z1233,Z1233⟩,⟨(R Z2162 u44 44),Z6562,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 (R Z3232 u61 61) 63),(R (R Z7714 u44 44) u92 92),(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨Z551,(R (R Z4537 u56 56) u120 120),Z551,Z551⟩,⟨(R Z1411 u92 92),Z5458,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6889,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z593,(R (R Z4680 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1489 93),Z5566,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2469,(R (R Z7053 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z165 u20 20),Z3797,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z933,Z4907,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z324 u39 39),Z4094,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1133,Z5088,Z1133,Z1133⟩,⟨(R u102 Z1969 102),(R (R Z6338 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7482 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z488,Z4332,Z488,Z488⟩,⟨(R u93 Z1287 93),Z5298,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,(R (R Z6716 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3328,(R Z7826 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4753,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z5632,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z7110,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z3847,Z187,Z187⟩,⟨Z984,(R Z4945 u20 20),Z984,Z984⟩,⟨(R u103 Z1796 103),Z6094,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2662 124),(R (R Z7425 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z347,Z4162,Z347,Z347⟩,⟨Z1167,Z5120,Z1167,Z1167⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6402,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u124 Z3033 124),(R Z7550 u44 44),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z507,Z4422,Z507,Z507⟩,⟨Z1332,(R Z5358 u20 20),Z1332,Z1332⟩,⟨Z2272,(R (R Z6780 u16 16) u80 80),Z2272,Z2272⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),(R Z4785 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z249,(R (R Z3959 u56 56) u120 120),Z249,Z249⟩,⟨Z1038,Z4980,Z1038,Z1038⟩,⟨Z1834,(R (R Z6174 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z383,Z4214,Z383,Z383⟩,⟨Z1199,Z5173,Z1199,Z1199⟩,⟨(R u109 Z2115 109),Z6478,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7645 u44 44),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z533,Z4495,Z533,Z533⟩,⟨Z1375,Z5432,Z1375,Z1375⟩,⟨(R u45 Z2302 45),Z6842,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z900,Z4831,Z900,Z900⟩,⟨(R Z1631 u16 16),(R (R Z5853 u56 56) u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2556 113),Z7320,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4031,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1098,(R (R Z5043 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1859,(R (R Z6298 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2921 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4274 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1241,(R (R Z5231 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2171,Z6578,Z2171,Z2171⟩,⟨Z3264,Z7742,Z3264,Z3264⟩⟩,⟨⟨Z557,Z4562,Z557,Z557⟩,⟨Z1419,(R (R Z5469 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6925 u44 44),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z612 u80 80) u92 92),(R (R Z4696 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R (R Z7071 u16 16) u80 80) u92 92),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z173,Z3813,Z173,Z173⟩,⟨(R Z958 u20 20),Z4911,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,(R (R Z4108 u56 56) u120 120),Z332,Z332⟩,⟨Z1142,Z5092,Z1142,Z1142⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z6346 u16 16) u80 80),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u124 Z2988 124),(R (R Z7486 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z495,(R (R Z4354 u56 56) u120 120),Z495,Z495⟩,⟨Z1307,(R Z5314 u20 20),Z1307,Z1307⟩,⟨Z2224,(R (R Z6733 u16 16) u80 80),Z2224,Z2224⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z693 u16 16),Z4757,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5639 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2510 113),(R Z7156 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z191,Z3866,Z191,Z191⟩,⟨Z1016,Z4953,Z1016,Z1016⟩,⟨(R u103 Z1809 103),Z6118,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u120 120),(R (R Z7429 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z357,Z4171,Z357,Z357⟩,⟨Z1177,Z5127,Z1177,Z1177⟩,⟨Z2048,(R Z6422 u44 44),Z2048,Z2048⟩,⟨(R u124 Z3079 124),Z7576,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z511,Z4443,Z511,Z511⟩,⟨(R Z1354 u92 92),(R (R (R Z5369 u20 20) u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u124 Z2280 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z4800,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),Z5732,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R Z7231 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3990,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1042,Z4995,Z1042,Z1042⟩,⟨Z1847,Z6202,Z1847,Z1847⟩,⟨(R u126 Z2778 126),(R (R Z7445 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z392,Z4232,Z392,Z392⟩,⟨Z1204,(R (R Z5183 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2133,(R (R Z6506 u44 44) u92 92),Z2133,Z2133⟩,⟨(R u126 Z3199 126),(R Z7670 u44 44),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z542,Z4516,Z542,Z542⟩,⟨Z1383,Z5438,Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z6850,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z906 u20 20),Z4842,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1654 u92 92),(R (R Z5970 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2576 49),Z7340,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4052,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1108,Z5060,Z1108,Z1108⟩,⟨Z1863,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1863,Z1863⟩,⟨(R Z2942 u125 125),(R (R Z7465 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z459,(R Z4294 u20 20),Z459,Z459⟩,⟨(R Z1250 u120 120),(R (R Z5243 u56 56) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2182,(R Z6602 u44 44),Z2182,Z2182⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7751 u44 44),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨Z561,(R (R Z4574 u56 56) u120 120),Z561,Z561⟩,⟨(R (R Z1439 u20 20) u60 60),Z5516,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6937 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z567,Z4655,Z567,Z567⟩,⟨(R u29 Z1474 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6945 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z922,Z4863,Z922,Z922⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨(R u49 Z2587 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z305,Z4070,Z305,Z305⟩,⟨Z1117,Z5068,Z1117,Z1117⟩,⟨Z1868,(R (R Z6318 u16 16) u80 80),Z1868,Z1868⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R (R Z7472 u16 16) u44 44) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z472,Z4316,Z472,Z472⟩,⟨(R u29 Z1255 29),Z5262,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u110 110),(R Z6638 u44 44),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3319,(R Z7777 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z617 u80 80) u92 92),Z4738,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z179,Z3823,Z179,Z179⟩,⟨Z969,Z4922,Z969,Z969⟩,⟨Z1762,Z6066,Z1762,Z1762⟩,⟨Z2628,(R (R Z7418 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z340,Z4130,Z340,Z340⟩,⟨Z1147,Z5104,Z1147,Z1147⟩,⟨(R u103 Z2012 103),Z6366,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u63 Z3011 63),(R Z7505 u44 44),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z500,Z4398,Z500,Z500⟩,⟨Z1321,(R Z5330 u20 20),Z1321,Z1321⟩,⟨Z2236,Z6750,Z2236,Z2236⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4770,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1554 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1025,Z4961,Z1025,Z1025⟩,⟨Z1821,Z6138,Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,(R Z4190 u20 20),Z366,Z366⟩,⟨Z1183,Z5141,Z1183,Z1183⟩,⟨(R u103 Z2061 103),Z6446,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3086 124),(R Z7614 u44 44),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z519,(R (R Z4456 u56 56) u120 120),Z519,Z519⟩,⟨(R Z1359 u92 92),(R (R (R Z5404 u20 20) u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u124 Z2285 124),(R (R Z6791 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4813,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1604 u127 127),(R (R Z5743 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2549 113),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,Z4002,Z281,Z281⟩,⟨(R u93 Z1076 93),Z5007,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,Z6242,Z1852,Z1852⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7452 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z402,(R (R Z4240 u56 56) u120 120),Z402,Z402⟩,⟨Z1229,Z5209,Z1229,Z1229⟩,⟨(R Z2159 u44 44),Z6546,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R Z7688 u92 92),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z547,Z4534,Z547,Z547⟩,⟨(R Z1408 u92 92),(R (R Z5450 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2336 45),(R Z6865 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z4677 u56 56) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z6975 u44 44),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨(R Z162 u20 20),Z3774,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z930,Z4904,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6014,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z317,Z4080,Z317,Z317⟩,⟨Z1121,(R Z5077 u20 20),Z1121,Z1121⟩,⟨(R u102 Z1962 102),(R (R Z6330 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2975 124),(R (R Z7478 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z478,Z4326,Z478,Z478⟩,⟨Z1278,Z5292,Z1278,Z1278⟩,⟨(R Z2211 u44 44),Z6662,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3324,(R Z7820 u44 44),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4744,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2500 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z184,Z3842,Z184,Z184⟩,⟨Z979,(R (R Z4933 u56 56) u120 120),Z979,Z979⟩,⟨(R Z1788 u39 39),Z6082,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7422 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4146,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1158,(R (R Z5111 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u103 Z2023 103),Z6386,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z3023 u60 60),(R Z7547 u44 44),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z504,(R (R Z4406 u56 56) u120 120),Z504,Z504⟩,⟨Z1328,(R Z5347 u20 20),Z1328,Z1328⟩,⟨Z2240,Z6758,Z2240,Z2240⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z745 u16 16),Z4777,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),Z5688,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1034,Z4973,Z1034,Z1034⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R (R Z7438 u16 16) u80 80) u92 92),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4202,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1196,Z5150,Z1196,Z1196⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨(R u124 Z3095 124),(R (R Z7636 u44 44) u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z529,Z4487,Z529,Z529⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨(R u45 Z2297 45),(R Z6836 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4822 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1628,Z5838,Z1628,Z1628⟩,⟨(R u113 Z2553 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4022,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1091,Z5037,Z1091,Z1091⟩,⟨Z1856,Z6270,Z1856,Z1856⟩,⟨Z2893,(R (R Z7456 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),(R Z4262 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,(R (R Z5218 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2164,Z6566,Z2164,Z2164⟩,⟨(R u63 (R Z3234 u61 61) 63),Z7733,(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨Z554,(R (R Z4538 u56 56) u120 120),Z554,Z554⟩,⟨Z1412,Z5459,Z1412,Z1412⟩,⟨(R u45 Z2386 45),Z6893,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z595,(R (R Z4693 u56 56) u120 120),Z595,Z595⟩,⟨(R u93 Z1490 93),Z5567,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2478,(R (R Z7068 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z166 u20 20),Z3799,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z934,Z4908,Z934,Z934⟩,⟨Z1712,Z6034,Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4096,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1134,Z5089,Z1134,Z1134⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R Z6341 u16 16) u80 80),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7483 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z489,Z4343,Z489,Z489⟩,⟨(R u93 Z1292 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,Z6719,Z2219,Z2219⟩,⟨Z3333,(R Z7828 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4754,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5633,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2507 113),(R Z7111 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3850,Z188,Z188⟩,⟨Z985,(R Z4947 u20 20),Z985,Z985⟩,⟨(R u103 Z1797 103),Z6106,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2663 124),(R (R Z7426 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,⟨Z1169,Z5121,Z1169,Z1169⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6410,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u124 Z3034 124),(R Z7551 u44 44),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z508,Z4426,Z508,Z508⟩,⟨Z1341,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1341,Z1341⟩,⟨(R u124 Z2274 124),(R (R Z6781 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z771 u80 80),(R Z4789 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5698 u56 56) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2525 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3976,Z261,Z261⟩,⟨(R Z1039 u92 92),Z4981,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1837,Z6182,Z1837,Z1837⟩,⟨(R u126 Z2769 126),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z385,Z4216,Z385,Z385⟩,⟨Z1200,(R (R Z5174 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R Z6494 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7651,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z536,Z4496,Z536,Z536⟩,⟨Z1376,Z5433,Z1376,Z1376⟩,⟨(R u45 Z2308 45),Z6847,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z901,(R (R Z4834 u56 56) u120 120),Z901,Z901⟩,⟨(R Z1632 u16 16),Z5954,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2557 113),(R Z7332 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,(R (R Z4034 u56 56) u120 120),Z290,Z290⟩,⟨Z1101,(R (R Z5047 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1860,(R (R Z6301 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2927 113),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4286 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1244,Z5235,Z1244,Z1244⟩,⟨Z2176,Z6586,Z2176,Z2176⟩,⟨(R u63 Z3274 63),(R Z7748 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z558,Z4563,Z558,Z558⟩,⟨Z1425,(R (R Z5490 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2409 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z613 u80 80),Z4733,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z174,Z3814,Z174,Z174⟩,⟨(R Z959 u20 20),Z4914,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1737 u38 38),Z6050,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2615 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4122,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1143,Z5095,Z1143,Z1143⟩,⟨(R u103 Z2008 103),Z6350,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u126 Z2989 126),(R (R Z7487 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z496,(R (R Z4356 u56 56) u120 120),Z496,Z496⟩,⟨Z1309,(R Z5317 u20 20),Z1309,Z1309⟩,⟨Z2229,Z6736,Z2229,Z2229⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z694 u16 16),Z4758,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z7157 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,Z3868,Z192,Z192⟩,⟨Z1018,Z4954,Z1018,Z1018⟩,⟨(R u103 Z1810 103),Z6122,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2682 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,(R (R Z4173 u56 56) u120 120),Z359,Z359⟩,⟨Z1179,Z5131,Z1179,Z1179⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z6426,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u124 Z3080 124),Z7577,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z512,Z4444,Z512,Z512⟩,⟨(R Z1355 u92 92),(R Z5375 u20 20),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2281,(R (R Z6785 u16 16) u80 80),Z2281,Z2281⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z776,Z4801,Z776,Z776⟩,⟨(R u93 Z1582 93),Z5733,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z7237,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3991,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1044 29),Z4997,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,(R Z6206 u44 44),Z1848,Z1848⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z395,Z4234,Z395,Z395⟩,⟨Z1209,(R Z5194 u20 20),Z1209,Z1209⟩,⟨Z2136,(R Z6518 u92 92),Z2136,Z2136⟩,⟨(R u126 Z3202 126),(R Z7671 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z543,Z4526,Z543,Z543⟩,⟨Z1400,(R (R Z5439 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z6855,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z907 u20 20),(R (R Z4845 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5974,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2577 49),Z7341,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z294,(R Z4058 u20 20),Z294,Z294⟩,⟨Z1111,Z5061,Z1111,Z1111⟩,⟨Z1864,(R (R Z6309 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2946,(R (R Z7466 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z460,(R Z4295 u20 20),Z460,Z460⟩,⟨(R Z1251 u120 120),Z5247,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2183 u110 110),Z6606,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3306 126),(R Z7753 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z562,(R (R Z4576 u56 56) u120 120),Z562,Z562⟩,⟨(R u29 Z1468 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z568,(R (R Z4658 u56 56) u120 120),Z568,Z568⟩,⟨(R u29 Z1477 29),Z5535,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6951,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z146,Z3764,Z146,Z146⟩,⟨Z923,(R (R Z4885 u56 56) u120 120),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5998,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z306,Z4072,Z306,Z306⟩,⟨Z1118,(R (R Z5069 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1869,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1869,Z1869⟩,⟨(R Z2971 u62 62),(R (R (R Z7473 u16 16) u44 44) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨(R u29 Z1260 29),Z5263,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,(R Z6646 u44 44),Z2189,Z2189⟩,⟨Z3320,(R Z7781 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z618,Z4739,Z618,Z618⟩,⟨(R u29 Z1503 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2495 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3824,Z181,Z181⟩,⟨Z970,Z4926,Z970,Z970⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7419 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4138,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1148,Z5105,Z1148,Z1148⟩,⟨(R u103 Z2013 103),(R Z6374 u44 44),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u63 Z3012 63),Z7511,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z501,Z4402,Z501,Z501⟩,⟨Z1322,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1322,Z1322⟩,⟨Z2237,(R Z6753 u92 92),Z2237,Z2237⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4771,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1555 29),Z5665,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3883,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1027,(R (R Z4962 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1822,(R Z6142 u44 44),Z1822,Z1822⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R (R Z7435 u16 16) u80 80) u92 92),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z369,Z4194,Z369,Z369⟩,⟨Z1184,Z5142,Z1184,Z1184⟩,⟨(R u103 Z2063 103),(R Z6449 u92 92),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3089 124),(R Z7615 u44 44),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z522,Z4470,Z522,Z522⟩,⟨Z1360,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1360,Z1360⟩,⟨(R u124 Z2287 124),(R (R Z6792 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4815,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R (R Z5770 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4008,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1077 93),(R (R Z5008 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z6254,Z1853,Z1853⟩,⟨(R u103 Z2829 103),(R (R Z7453 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4254 u20 20),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1230,Z5211,Z1230,Z1230⟩,⟨(R Z2160 u44 44),Z6554,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7690 u44 44) u92 92),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z548,Z4535,Z548,Z548⟩,⟨(R Z1409 u92 92),Z5454,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2382,Z6873,Z2382,Z2382⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z588 u16 16) u44 44),(R (R Z4678 u56 56) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),Z5546,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2466,(R Z7017 u44 44),Z2466,Z2466⟩⟩,⟨⟨Z163,Z3793,Z163,Z163⟩,⟨Z931,(R Z4905 u20 20),Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6022,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z321,Z4082,Z321,Z321⟩,⟨Z1122,(R Z5083 u20 20),Z1122,Z1122⟩,⟨(R u102 Z1963 102),(R (R Z6333 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2976 124),(R (R Z7479 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z483,Z4328,Z483,Z483⟩,⟨(R u93 Z1281 93),Z5293,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2212 u44 44),Z6666,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,(R Z7822 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4747 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5610,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2502 49),(R Z7088 u44 44),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z185,Z3843,Z185,Z185⟩,⟨Z980,(R Z4939 u20 20),Z980,Z980⟩,⟨Z1789,Z6086,Z1789,Z1789⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z7423 u16 16) u80 80) u92 92),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4150,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1160,Z5115,Z1160,Z1160⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6394,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u124 Z3028 124),(R Z7548 u44 44),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z505,(R (R Z4407 u56 56) u120 120),Z505,Z505⟩,⟨Z1329,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1329,Z1329⟩,⟨Z2270,Z6761,Z2270,Z2270⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z746 u16 16),(R (R Z4780 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3887,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1036 u92 92),Z4974,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1830,Z6162,Z1830,Z1830⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z7439 u16 16) u80 80) u92 92),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z380,Z4210,Z380,Z380⟩,⟨Z1197,(R (R Z5153 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6470,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7641 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z530,Z4488,Z530,Z530⟩,⟨Z1370,(R (R Z5427 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2298 45),Z6840,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4827,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1629 u16 16),(R (R Z5839 u56 56) u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2554 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z287,Z4023,Z287,Z287⟩,⟨Z1095,(R (R Z5038 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1857,Z6278,Z1857,Z1857⟩,⟨(R u49 Z2895 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4266 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1238,Z5224,Z1238,Z1238⟩,⟨Z2166,Z6570,Z2166,Z2166⟩,⟨(R u63 (R Z3235 u61 61) 63),(R Z7734 u44 44),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨Z555,(R (R Z4539 u56 56) u120 120),Z555,Z555⟩,⟨Z1414,(R (R Z5460 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6894 u44 44),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z600,(R (R Z4694 u56 56) u120 120),Z600,Z600⟩,⟨(R u93 Z1491 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7069 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R Z167 u20 20),Z3800,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z936,Z4909,Z936,Z936⟩,⟨(R Z1734 u38 38),Z6038,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2612 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z329,(R (R Z4106 u56 56) u120 120),Z329,Z329⟩,⟨Z1137,Z5090,Z1137,Z1137⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R Z6342 u16 16) u80 80),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7484 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z491,Z4344,Z491,Z491⟩,⟨(R u93 Z1293 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2220,Z6723,Z2220,Z2220⟩,⟨Z3337,(R Z7829 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z671,Z4755,Z671,Z671⟩,⟨(R u93 Z1531 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z7121 u44 44) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3854,Z189,Z189⟩,⟨Z986,(R (R (R Z4948 u20 20) u56 56) u120 120),Z986,Z986⟩,⟨(R u103 Z1798 103),(R (R Z6110 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 Z2669 124),(R (R (R Z7427 u16 16) u44 44) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z354,Z4168,Z354,Z354⟩,⟨Z1172,Z5122,Z1172,Z1172⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6414,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u124 Z3035 124),(R Z7567 u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z509,Z4430,Z509,Z509⟩,⟨Z1350,(R Z5363 u20 20),Z1350,Z1350⟩,⟨(R u124 Z2276 124),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z772 u80 80),(R (R (R Z4795 u20 20) u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5710,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2526 49),(R (R Z7201 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z264,Z3984,Z264,Z264⟩,⟨(R Z1040 u92 92),Z4986,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1845,Z6194,Z1845,Z1845⟩,⟨(R u102 Z2770 102),(R (R (R Z7443 u16 16) u80 80) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z386,Z4226,Z386,Z386⟩,⟨Z1201,Z5178,Z1201,Z1201⟩,⟨(R u109 Z2121 109),(R Z6498 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7660 u44 44),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z539,(R (R Z4498 u56 56) u120 120),Z539,Z539⟩,⟨Z1380,Z5436,Z1380,Z1380⟩,⟨(R (R u45 Z2312 45) u61 61),Z6848,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z904 u20 20),Z4838,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1641,Z5958,Z1641,Z1641⟩,⟨(R u113 Z2558 113),(R Z7336 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4036 u56 56) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1102,Z5058,Z1102,Z1102⟩,⟨Z1861,(R (R Z6302 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2928 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4290 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1248,Z5236,Z1248,Z1248⟩,⟨Z2177,Z6594,Z2177,Z2177⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R Z7749 u44 44),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z559,Z4564,Z559,Z559⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5495 u56 56) u120 120),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6934 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z614 u80 80) u92 92),(R Z4735 u20 20),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5588,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2491 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z175,Z3816,Z175,Z175⟩,⟨(R Z960 u20 20),Z4915,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u102 Z1749 102),Z6054,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2616 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,Z4123,Z334,Z334⟩,⟨Z1144,Z5096,Z1144,Z1144⟩,⟨(R u103 Z2009 103),Z6354,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2990 126),(R (R Z7488 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z497,Z4370,Z497,Z497⟩,⟨Z1310,(R Z5322 u20 20),Z1310,Z1310⟩,⟨Z2230,Z6740,Z2230,Z2230⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z695 u16 16),Z4761,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5656,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2512 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,Z3875,Z193,Z193⟩,⟨Z1019,Z4955,Z1019,Z1019⟩,⟨Z1815,(R Z6126 u92 92),Z1815,Z1815⟩,⟨(R u49 Z2693 49),(R (R Z7431 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z360,(R (R Z4174 u56 56) u120 120),Z360,Z360⟩,⟨Z1180,Z5132,Z1180,Z1180⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6434,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u124 Z3081 124),(R (R Z7581 u44 44) u92 92),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z513,Z4451,Z513,Z513⟩,⟨(R Z1356 u92 92),(R Z5376 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u124 Z2282 124),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z830,Z4802,Z830,Z830⟩,⟨(R u93 Z1590 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R Z7275 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z275,Z3994,Z275,Z275⟩,⟨(R u29 Z1050 29),(R (R Z4998 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1849,Z6210,Z1849,Z1849⟩,⟨Z2787,(R (R Z7447 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z398,Z4235,Z398,Z398⟩,⟨Z1215,(R Z5203 u20 20),Z1215,Z1215⟩,⟨Z2156,Z6534,Z2156,Z2156⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7672 u44 44),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z544,Z4527,Z544,Z544⟩,⟨Z1403,Z5443,Z1403,Z1403⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z6857,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z908,Z4852,Z908,Z908⟩,⟨(R Z1656 u80 80),Z5978,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),Z7342,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,(R Z4060 u20 20),Z300,Z300⟩,⟨Z1112,Z5062,Z1112,Z1112⟩,⟨Z1865,(R (R Z6310 u16 16) u80 80),Z1865,Z1865⟩,⟨Z2956,(R (R Z7467 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z465,(R (R (R Z4298 u20 20) u56 56) u120 120),Z465,Z465⟩,⟨(R Z1252 u120 120),Z5253,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2184 u110 110),Z6614,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3309 124),Z7758,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z563,Z4650,Z563,Z563⟩,⟨(R u29 Z1469 29),Z5521,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6942 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3545,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z573,(R (R Z4659 u56 56) u120 120),Z573,Z573⟩,⟨(R (R u29 Z1483 29) u61 61),Z5536,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2459 u16 16),(R Z6971 u92 92),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z148,Z3765,Z148,Z148⟩,⟨Z924,(R (R Z4890 u56 56) u120 120),Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6002 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z4074,Z308,Z308⟩,⟨Z1119,(R Z5073 u20 20),Z1119,Z1119⟩,⟨Z1870,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1870,Z1870⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7475 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z476,Z4322,Z476,Z476⟩,⟨(R u29 Z1261 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2209,(R Z6650 u44 44),Z2209,Z2209⟩,⟨Z3321,Z7786,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4740,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z182,Z3825,Z182,Z182⟩,⟨Z971,Z4930,Z971,Z971⟩,⟨(R Z1786 u39 39),(R Z6074 u44 44),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7420 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4142,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1154,Z5108,Z1154,Z1154⟩,⟨(R u103 Z2021 103),Z6378,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z3016 63),(R (R Z7515 u44 44) u92 92),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z502,Z4404,Z502,Z502⟩,⟨Z1323,(R Z5342 u20 20),Z1323,Z1323⟩,⟨Z2238,Z6754,Z2238,Z2238⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z722 u110 110),Z4773,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1556 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1028,Z4966,Z1028,Z1028⟩,⟨Z1824,Z6146,Z1824,Z1824⟩,⟨Z2734,(R (R (R Z7436 u16 16) u80 80) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z372,Z4196,Z372,Z372⟩,⟨Z1193,Z5143,Z1193,Z1193⟩,⟨(R u103 Z2065 103),Z6454,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3090 124),(R Z7616 u44 44),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z524,Z4472,Z524,Z524⟩,⟨Z1363,Z5420,Z1363,Z1363⟩,⟨(R u124 Z2288 124),Z6821,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4816,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1624,(R (R Z5775 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u113 Z2551 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4010,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1082 93),Z5014,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z6262,Z1854,Z1854⟩,⟨(R u103 Z2832 103),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4256 u20 20),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1232,Z5215,Z1232,Z1232⟩,⟨Z2161,Z6558,Z2161,Z2161⟩,⟨(R u63 Z3216 63),(R (R Z7713 u44 44) u92 92),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z550,Z4536,Z550,Z550⟩,⟨(R Z1410 u92 92),Z5457,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2383 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z591 u16 16) u44 44),(R (R Z4679 u56 56) u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2467,(R Z7018 u44 44),Z2467,Z2467⟩⟩,⟨⟨(R Z164 u20 20),Z3794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z932,Z4906,Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4084,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1131,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1131,Z1131⟩,⟨(R u102 Z1966 102),(R (R Z6334 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2979 126),(R (R Z7481 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z486,Z4330,Z486,Z486⟩,⟨(R u93 Z1286 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2215,Z6713,Z2215,Z2215⟩,⟨Z3327,(R Z7824 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4752 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),(R Z7100 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3845,Z186,Z186⟩,⟨Z983,(R Z4942 u20 20),Z983,Z983⟩,⟨(R Z1791 u39 39),Z6090,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7424 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z4152,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1161,Z5117,Z1161,Z1161⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6398,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u124 Z3029 124),(R Z7549 u44 44),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z506,(R (R Z4408 u56 56) u120 120),Z506,Z506⟩,⟨Z1330,(R Z5353 u20 20),Z1330,Z1330⟩,⟨(R u124 Z2271 124),(R (R Z6764 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z747 u16 16),(R Z4784 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5693,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2523 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3923,Z247,Z247⟩,⟨(R Z1037 u92 92),(R (R Z4975 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1831,Z6170,Z1831,Z1831⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z7440 u16 16) u80 80) u92 92),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z382,Z4212,Z382,Z382⟩,⟨Z1198,Z5172,Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z6474,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7642 u92 92),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z531,Z4494,Z531,Z531⟩,⟨Z1374,Z5431,Z1374,Z1374⟩,⟨(R u45 Z2301 45),(R Z6841 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z883,Z4828,Z883,Z883⟩,⟨(R Z1630 u16 16),(R (R Z5843 u56 56) u120 120),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2555 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4024,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1096,Z5042,Z1096,Z1096⟩,⟨Z1858,(R (R Z6294 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2902 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4270 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1239,Z5230,Z1239,Z1239⟩,⟨Z2170,(R Z6574 u44 44),Z2170,Z2170⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7740,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z556,(R (R Z4540 u56 56) u120 120),Z556,Z556⟩,⟨Z1416,Z5466,Z1416,Z1416⟩,⟨(R u45 Z2395 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z606,(R (R Z4695 u56 56) u120 120),Z606,Z606⟩,⟨(R u93 Z1493 93),Z5572,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7070 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z172,Z3811,Z172,Z172⟩,⟨(R Z957 u20 20),Z4910,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1735 u38 38),(R (R Z6042 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2613 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4107 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1140,Z5091,Z1140,Z1140⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R Z6345 u16 16) u80 80),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u124 Z2987 124),(R (R Z7485 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z492,(R (R Z4353 u56 56) u120 120),Z492,Z492⟩,⟨Z1304,(R Z5313 u20 20),Z1304,Z1304⟩,⟨Z2223,(R Z6724 u44 44),Z2223,Z2223⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z692 u16 16),Z4756,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),Z5638,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R Z7154 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z190,Z3861,Z190,Z190⟩,⟨Z988,Z4952,Z988,Z988⟩,⟨(R u103 Z1808 103),Z6114,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2674 124),(R (R Z7428 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z356,Z4170,Z356,Z356⟩,⟨Z1175,(R (R Z5123 u56 56) u120 120),Z1175,Z1175⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨(R Z3051 u127 127),(R Z7571 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z510,Z4442,Z510,Z510⟩,⟨Z1353,(R Z5368 u20 20),Z1353,Z1353⟩,⟨(R u124 Z2278 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3415⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨(R Z773 u80 80),Z4799,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R Z7227 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z268,(R Z3986 u20 20),Z268,Z268⟩,⟨(R Z1041 u92 92),(R (R Z4987 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1846,Z6198,Z1846,Z1846⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7444 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z391,Z4227,Z391,Z391⟩,⟨Z1203,(R (R Z5179 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2122 109),(R Z6502 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z3195 126),(R Z7669 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z541,(R (R Z4500 u56 56) u120 120),Z541,Z541⟩,⟨Z1381,Z5437,Z1381,Z1381⟩,⟨(R u109 Z2318 109),(R Z6849 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z905 u20 20),Z4839,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5962,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2575,Z7337,Z2575,Z2575⟩⟩,⟨⟨(R u102 Z292 102),Z4050,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1107,Z5059,Z1107,Z1107⟩,⟨Z1862,(R (R (R Z6305 u16 16) u80 80) u92 92),Z1862,Z1862⟩,⟨(R u113 Z2939 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,(R Z4293 u20 20),Z455,Z455⟩,⟨(R Z1249 u120 120),Z5242,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2178,Z6598,Z2178,Z2178⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7750 u44 44),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨Z560,Z4568,Z560,Z560⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5499 u56 56) u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2412 109),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z615 u92 92),Z4736,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1500,Z5591,Z1500,Z1500⟩,⟨(R u49 Z2492 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z176,Z3818,Z176,Z176⟩,⟨Z967,Z4916,Z967,Z967⟩,⟨(R u102 Z1751 102),(R Z6058 u92 92),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2617 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4124,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1145,Z5097,Z1145,Z1145⟩,⟨(R u103 Z2010 103),(R Z6358 u92 92),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2991 126),(R Z7494 u44 44),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z498,Z4378,Z498,Z498⟩,⟨Z1315,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1315,Z1315⟩,⟨Z2232,(R Z6741 u44 44),Z2232,Z2232⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z714,(R (R Z4764 u56 56) u120 120),Z714,Z714⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5657,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2513 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1021,Z4956,Z1021,Z1021⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z363,(R (R Z4175 u56 56) u120 120),Z363,Z363⟩,⟨Z1181,Z5133,Z1181,Z1181⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6438,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u124 Z3083 124),(R Z7590 u44 44),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z517,(R (R Z4454 u56 56) u120 120),Z517,Z517⟩,⟨(R Z1357 u92 92),(R (R (R Z5378 u20 20) u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2283,(R (R Z6787 u16 16) u80 80),Z2283,Z2283⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4806,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5738,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3997,Z276,Z276⟩,⟨(R u29 Z1051 29),Z5005,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,Z6218,Z1850,Z1850⟩,⟨(R u63 Z2802 63),(R (R Z7449 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4238 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (R Z5204 u20 20) u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2157 u44 44),Z6538,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7686,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z545,Z4528,Z545,Z545⟩,⟨Z1406,Z5447,Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R Z6863 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,(R (R Z4855 u56 56) u120 120),Z920,Z920⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5986 u92 92),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2579 49),(R Z7380 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,Z4062,Z302,Z302⟩,⟨Z1114,Z5066,Z1114,Z1114⟩,⟨Z1866,(R (R Z6313 u16 16) u80 80),Z1866,Z1866⟩,⟨Z2966,(R (R (R Z7468 u16 16) u44 44) u80 80),Z2966,Z2966⟩⟩,⟨⟨Z466,(R (R (R Z4300 u20 20) u56 56) u120 120),Z466,Z466⟩,⟨(R Z1253 u120 120),(R (R Z5254 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2185 u110 110),Z6622,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3317,Z7770,Z3317,Z3317⟩⟩,⟨⟨Z564,Z4651,Z564,Z564⟩,⟨(R u29 Z1470 29),Z5522,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,(R (R Z6943 u16 16) u80 80),Z2435,Z2435⟩,Z3533⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33328 ok33328)
