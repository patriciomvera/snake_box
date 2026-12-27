import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s37453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 1098986069003108379) (lf 57349)) (node (lf 88255274414894044026257412) (lf 918828892922937388) (lf 891802890870849572) (lf 88255274414894044026257412)) (node (lf 8657575993) (lf 7896125283639350624284) (lf 8657575993) (lf 8657575993)) (node (lf 8523620447) (lf 8265060184905422045248) (lf 8523620447) (lf 8523620447))) (node (node (lf 92919001325703) (lf 3522881) (lf 9002641686692668473352) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 918844280247222339) (lf 1062958370958917680) (lf 1044936279962468516)) (node (lf 15638012103) (lf 6715398561528040243240) (lf 15638012103) (lf 15638012103)) (node (lf 15906676901) (lf 138552693194836) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3309933) (lf 9076689871766028861448) (lf 1220629)) (node (lf 1482805) (lf 7084261376612771282968) (lf 9445795934007196483672) (lf 1482805)) (node (lf 64327135158341) (lf 864785691690139692) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127393965) (lf 1044920335097200652) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14564139161) (lf 878296495806578716) (lf 9076680866765797359628) (lf 14564139161)) (node (lf 101716973658265) (lf 116558433779736) (lf 101716973658265) (lf 101716973658265)) (node (lf 12691792317210438565960) (lf 9371909855430677545006) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310323415) (lf 1044925283906158628) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597579) (lf 3522845) (lf 1130538759688732742) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 900827139535339566) (lf 8560181053094384680996) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 6420223629252828135454) (lf 1663171) (lf 1663171)) (node (lf 6510321753) (lf 123158187999296) (lf 6510321753) (lf 6510321753))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 9002677715489687502856) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 116553870327875) (lf 7305793459875714990136) (lf 59926672416781)) (node (lf 1663051) (lf 100066832859176) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 129752774959212) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235077) (lf 3187075) (lf 6051171644292049518604) (lf 117108257235077)) (node (lf 134702591025301) (lf 6641602569237720039448) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 9298077842039919706156) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144045712696983726) (lf 1130494775464869902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946329101) (lf 1135014318951071772) (lf 9076861010750892507148) (lf 1946329101)) (node (lf 1007659) (lf 7822131141761518780444) (lf 1007659) (lf 1007659)) (node (lf 1008925627905638552) (lf 8265060178308352278580) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2056435) (lf 1044926383417786406) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 1130534363923857512) (lf 11074084997)) (node (lf 1384489) (lf 1008905279020490804) (lf 1107976775717486630) (lf 1384489)) (node (lf 8412670170696942895236) (lf 8264961087021922041886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 9371954905720602493000) (lf 1892581) (lf 1892581))) (node (node (lf 918828892453707914) (lf 3424599) (lf 8560036922513145774088) (lf 918828892453707914)) (node (lf 26941189316623) (lf 1008923977362178134) (lf 8707755023276515573828) (lf 26941189316623)) (node (lf 130305886871693) (lf 8265096200508301541416) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282128667113555558440) (lf 1130511267736879112) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14429708441) (lf 3244417) (lf 6125057699778824273932) (lf 14429708441)) (node (lf 11437512784544503578662) (lf 7084360455804573614104) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65427317907527) (lf 98967723868206) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443662547) (lf 1130493676355878932) (lf 16443662547) (lf 16443662547))) (node (node (lf 6509813789) (lf 86866653634590) (lf 9076680867865308987406) (lf 6509813789)) (node (lf 8389140541) (lf 7084324429206577840156) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 9372080995515052818484) (lf 1826971) (lf 1826971)) (node (lf 70927023792239) (lf 127553751547952) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 1153059509289091182) (lf 9597689991)) (node (lf 57727112224777) (lf 105558351306816) (lf 9076861025044543668262) (lf 57727112224777)) (node (lf 48933166964805) (lf 116558836432926) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 1008922871206674510) (lf 1876069) (lf 1876069))) (node (node (lf 1006739465) (lf 3490145) (lf 8560117987306438590472) (lf 1006739465)) (node (lf 3288719401) (lf 17047249022) (lf 8781623065464292442182) (lf 3288719401)) (node (lf 12322920488879339945998) (lf 8264925065921484406828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941613) (lf 698136016963354636) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 954846689523949592) (lf 882782497342357516) (lf 1253401)) (node (lf 35737953542169) (lf 105563317338136) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068487) (lf 7896107279136445759534) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980628) (lf 1130534358286712852) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 794689) (lf 878307491728326696) (lf 8707691946493453205524) (lf 794689)) (node (lf 16980091037) (lf 9371756723147742019612) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 116560447045686) (lf 6241755165) (lf 6241755165)) (node (lf 70927023611969) (lf 1130533261190987832) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 1153029267149291588) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 107213927071788) (lf 1071946878650023972) (lf 99517145063557)) (node (lf 12953551032) (lf 1008892084881047580) (lf 12953551032) (lf 12953551032)) (node (lf 6376054815) (lf 954868679756595264) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261243017) (lf 3227973) (lf 6789041405042750504968) (lf 110512261243017)) (node (lf 1044936279962452104) (lf 13422362691) (lf 1044953867785797680) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 9297942731852075089960) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 138552827412566) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801187861) (lf 3285391) (lf 8781623031379431981064) (lf 46732801187861)) (node (lf 64324987297813) (lf 7895918115857467949080) (lf 9076897092324469669996) (lf 64324987297813)) (node (lf 64327403610133) (lf 105564659515436) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291535) (lf 1130533258238197772) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 119309428007049) (lf 900805692213452828) (lf 8707754992490189996044) (lf 119309428007049)) (node (lf 864792845495992472) (lf 117657945423896) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509781) (lf 139649654702126) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280365750) (lf 1071946881670430756) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1130531064315183192) (lf 1089541)) (node (lf 100617059377319) (lf 963865983540813870) (lf 8707836070477622345764) (lf 100617059377319)) (node (lf 97926681115943860034904130) (lf 92369580261406) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345490649) (lf 139650862661696) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 5167751181) (lf 3539277) (lf 7305649318299359805448) (lf 5167751181)) (node (lf 90673421238059478307651596) (lf 639043) (lf 7969885253729721565240) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 8265006128515753967656) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 698136016694919176) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136348821) (lf 3416479) (lf 7969633027961332547596) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 8264916047727113371672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 11543363628) (lf 134705007206597) (lf 134705007206597)) (node (lf 1958121) (lf 882790748645785614) (lf 1958121) (lf 1958121))) (node (node (lf 846763051944411276) (lf 774708756708950046) (lf 738668407435853838) (lf 846763051944411276)) (node (lf 1548443) (lf 6346436651858344083484) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 1008905279020580916) (lf 761931) (lf 761931)) (node (lf 68727329366109) (lf 1071947981182058534) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 1153059508886437992) (lf 13221601413)) (node (lf 57727112241189) (lf 1135006070465912884) (lf 9445561719338782097446) (lf 57727112241189)) (node (lf 43435608825863) (lf 864777995108745246) (lf 43435608825863) (lf 43435608825863)) (node (lf 1876131) (lf 954875276826361932) (lf 1876131) (lf 1876131))) (node (node (lf 3154370575) (lf 3211609) (lf 828737101985349640) (lf 3154370575)) (node (lf 91277957943850287122169894) (lf 1144031961552699459) (lf 8560262135479863541828) (lf 91277957943850287122169894)) (node (lf 14832738445) (lf 117659019165736) (lf 14832738445) (lf 14832738445)) (node (lf 15638257833) (lf 1130522262853320712) (lf 15638257833) (lf 15638257833))) (node (node (lf 12282224787) (lf 711652308504789016) (lf 7969732107153134878732) (lf 12282224787)) (node (lf 16577405111) (lf 8264952076524132401176) (lf 16577405111) (lf 16577405111)) (node (lf 12618104419557713788998) (lf 100067235512366) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9224480056519836713138) (lf 137998641790996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 532511) (lf 963857187447791646) (lf 8560262105793049591822) (lf 532511)) (node (lf 4094009373) (lf 7895981168451274506268) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 9298023804341949300790) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634616894) (lf 130852286480432) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1171591) (lf 3506487) (lf 1153059509691744372) (lf 1171591)) (node (lf 57728185999369) (lf 963875879145463872) (lf 972878680487821360) (lf 57728185999369)) (node (lf 48933166964745) (lf 9371954882630858309662) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 1144031961552699470) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288457225) (lf 3195235) (lf 9445561702846107680776) (lf 3288457225)) (node (lf 4362477609) (lf 6346382606463792283672) (lf 8707908146763358076998) (lf 4362477609)) (node (lf 1679561) (lf 7527082324569524437036) (lf 1679561) (lf 1679561)) (node (lf 13429788191944845590604) (lf 747682759690207244) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 31337759285257) (lf 10939990040) (lf 1062926485121531916) (lf 31337759285257)) (node (lf 11511056563710617616408) (lf 109961363914776) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9076798002144061571270) (lf 7822338317239982850094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298262528114529304756) (lf 1153059503249293332) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 352291) (lf 1008898681950502947) (lf 8707908119275567382548) (lf 352291)) (node (lf 4362592287) (lf 7379562406379015110684) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 9298167919530025418806) (lf 16980386013) (lf 16980386013)) (node (lf 17249067261) (lf 1153059505665212472) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1044943975603830854) (lf 1335429)) (node (lf 125906229502117) (lf 11544059948) (lf 7969822192339821985828) (lf 125906229502117)) (node (lf 17181450424) (lf 116558702215196) (lf 17181450424) (lf 17181450424)) (node (lf 15101321431) (lf 1144019866924728384) (lf 15101321431) (lf 15101321431))) (node (node (lf 7379454317793297612932) (lf 3162439) (lf 8559928836122088685576) (lf 7379454317793297612932)) (node (lf 11745452171) (lf 954875276826345539) (lf 1108004263508508720) (lf 11745452171)) (node (lf 128107668906181) (lf 7379508369780556333096) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 9372081019704308629600) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190675) (lf 3195253) (lf 8707908112678497615880) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 6346436649659320827928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632900) (lf 900814488709169196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503516619794991923246) (lf 1130537656284774412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253979) (lf 954848888547205148) (lf 8560262104693537964044) (lf 253979)) (node (lf 516157) (lf 139648178307096) (lf 516157) (lf 516157)) (node (lf 123709622509721) (lf 7527136372163099492404) (lf 123709622509721) (lf 123709622509721)) (node (lf 9372058511608756486326) (lf 1153059504323035172) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 1098997064119549979) (lf 4630585349)) (node (lf 127005875314855) (lf 13087653934) (lf 8707908128071660404772) (lf 127005875314855)) (node (lf 117111747322053) (lf 94568603549726) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821469) (lf 963880277192065096) (lf 17248821469) (lf 17248821469))) (node (node (lf 112711552835723) (lf 3490127) (lf 9002749773083725561864) (lf 112711552835723)) (node (lf 130303739076749) (lf 1008922871206674499) (lf 8560262128882793775160) (lf 130303739076749)) (node (lf 59928551661581) (lf 7822320299542938452008) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 738675560167014408) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230218758660702340) (lf 3539325) (lf 9076437672385918910476) (lf 7822230218758660702340)) (node (lf 1499191) (lf 6715398552731947221016) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 117659287601196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105581) (lf 1044920335231418382) (lf 2105581) (lf 2105581))) (node (node (lf 8117414155484147122316) (lf 878297595452440606) (lf 891790796242944014) (lf 8117414155484147122316)) (node (lf 2056371) (lf 7084306414808068325404) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 116560312827956) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672121417788) (lf 1153059504457252902) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7231862348606289805445) (lf 3506479) (lf 1130537662727225452) (lf 7231862348606289805445)) (node (lf 31338833174537) (lf 900819985864613942) (lf 8560181054193896308774) (lf 31338833174537)) (node (lf 98531217821735768159698950) (lf 9298023791147809767454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 9298113888429124780108) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911371) (lf 3391835) (lf 1044909887320358920) (lf 96217938911371)) (node (lf 131403384938639) (lf 1135030259721961539) (lf 9076770969544670511172) (lf 131403384938639)) (node (lf 61028197556295) (lf 138549740404776) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 1130533257969762312) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429708423) (lf 878296495538143256) (lf 6789149493632830849036) (lf 14429708423)) (node (lf 1515577) (lf 7084369463003828371480) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 7822284274044454305838) (lf 14564384979) (lf 14564384979)) (node (lf 13724936101522781798484) (lf 1130511268542185492) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 4362313753) (lf 10603749406) (lf 9076897040647423164430) (lf 4362313753)) (node (lf 12953559213) (lf 7084333436405832597532) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 9371846809433940754486) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 140747891277872) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1630343) (lf 3359035) (lf 6124949611188743929864) (lf 1630343)) (node (lf 101716168335497) (lf 1008913531800387648) (lf 1153022668266995760) (lf 101716168335497)) (node (lf 57729259970569) (lf 6420241649148895789096) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 16912449614) (lf 7852564517) (lf 7852564517))) (node (node (lf 401421) (lf 3211625) (lf 8707745983091911983112) (lf 401421)) (node (lf 7717953587) (lf 702645109988229144) (lf 9076897071433748742214) (lf 7717953587)) (node (lf 1728595) (lf 98967589650476) (lf 1728595) (lf 1728595)) (node (lf 15906726061) (lf 828747552983023628) (lf 15906726061) (lf 15906726061))) (node (node (lf 5972893705) (lf 1135014318682636312) (lf 1152998479011119116) (lf 5972893705)) (node (lf 106115288719541) (lf 112160387203096) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 11677581358) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975260727) (lf 137999715532836) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1400995) (lf 1134999473395925027) (lf 6789149506826970382372) (lf 1400995)) (node (lf 8523341879) (lf 8265006121918684200988) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 9372080996614564446262) (lf 14832803997) (lf 14832803997)) (node (lf 17249067201) (lf 972885282054144068) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 1071965573368102982) (lf 1335431)) (node (lf 8412526037914533249156) (lf 810743601377476654) (lf 7305793448880598712356) (lf 8412526037914533249156)) (node (lf 614467) (lf 138548935098396) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 9371900858127027437632) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476770955) (lf 3342663) (lf 666607514862911496) (lf 11476770955)) (node (lf 59926672416811) (lf 13690830915) (lf 1108016358136594480) (lf 59926672416811)) (node (lf 14564270217) (lf 9297969753449839362088) (lf 14564270217) (lf 14564270217)) (node (lf 7449927719) (lf 137998641618964) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321931657349) (lf 3252619) (lf 9076861008551869251592) (lf 86321931657349)) (node (lf 103916265447589) (lf 8264898033328603856920) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 7822338316140471222316) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040911023) (lf 1153059502712422412) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302683) (lf 10940022812) (lf 9445705820233207054348) (lf 1302683)) (node (lf 516147) (lf 6641539521041959993372) (lf 516147) (lf 516147)) (node (lf 119311307448473) (lf 7896107282434980642868) (lf 119311307448473) (lf 119311307448473)) (node (lf 1007731) (lf 882796796832153638) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 1153059507812696152) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 98961281540148) (lf 828753594659766310) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 7084360459103108497438) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 117661166649416) (lf 876647) (lf 876647))) (node (node (lf 112711552966797) (lf 3424597) (lf 6789149491433807593480) (lf 112711552966797)) (node (lf 1062952877763674252) (lf 14228676692) (lf 9076861034940148318264) (lf 1062952877763674252)) (node (lf 12249124504285601153036) (lf 9298059825442386935848) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 57731139051561) (lf 85221278351368) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 12282175635) (lf 3441023) (lf 8559955859918876213260) (lf 12282175635)) (node (lf 93696104730989123407855654) (lf 8264925054926368129048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 138550008840236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913395) (lf 1130534357884059662) (lf 7986913395) (lf 7986913395))) (node (node (lf 122056462254222) (lf 864777994370547742) (lf 1107963581577953294) (lf 122056462254222)) (node (lf 1126003272882405530) (lf 9297915703657241051164) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810587) (lf 123157382692916) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 108862053597232) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 1130538762238869612) (lf 4764803079)) (node (lf 26940786647049) (lf 900825483422752832) (lf 9076770953051996094502) (lf 26940786647049)) (node (lf 1035937878814244998) (lf 112160789856286) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 9371954907919625748556) (lf 1990851) (lf 1990851))) (node (node (lf 95667109314694) (lf 3375457) (lf 1152996279987863560) (lf 95667109314694)) (node (lf 130853629116558) (lf 16912449603) (lf 9445777908613570691140) (lf 130853629116558)) (node (lf 61028197523471) (lf 7084333445201925619756) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 1130537656016338952) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870386419859602) (lf 900803493190197272) (lf 8560036924712169029644) (lf 963870386419859602)) (node (lf 35737953558569) (lf 7379562404179991855128) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577667287) (lf 9298023799943902789678) (lf 16577667287) (lf 16577667287)) (node (lf 134706483601589) (lf 1130531059751780372) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6510092317) (lf 774711505823563816) (lf 828743699055116308) (lf 6510092317)) (node (lf 12685058205) (lf 7084360458003596869660) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 9298077847537477845046) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 1130522266074546232) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4899151881) (lf 3350935) (lf 7305541231908302716936) (lf 4899151881)) (node (lf 128105521160357) (lf 1135012667535679552) (lf 1062957271447273520) (lf 128105521160357)) (node (lf 119310502125765) (lf 7527046293573482151976) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 9371909876321398472788) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3342697) (lf 7969885227341442498568) (lf 12013707411)) (node (lf 16308936883) (lf 9297861658262689251352) (lf 9076843038133824847960) (lf 16308936883)) (node (lf 16309215443) (lf 8264961094718503436332) (lf 16309215443) (lf 16309215443)) (node (lf 16980484301) (lf 891797947766325260) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393365) (lf 756694358065217564) (lf 7305793435686459179020) (lf 12416393365)) (node (lf 106115288719513) (lf 1008889885857792024) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 116559910174766) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386390102) (lf 1130511269615927332) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 88253503491431971867082756) (lf 810742501865848876) (lf 9002758795676143108132) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 109961632350236) (lf 1581121) (lf 1581121)) (node (lf 9298167940976408625308) (lf 109964048269376) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224555201) (lf 1062957274601717828) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 1130537660042870852) (lf 286725)) (node (lf 99517413531813) (lf 918828887084392492) (lf 972867685371478052) (lf 99517413531813)) (node (lf 8657575985) (lf 8265060165114212745244) (lf 8657575985) (lf 8657575985)) (node (lf 6510338079) (lf 112163071557696) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187370119) (lf 3547567) (lf 9076428662987640897544) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 963880277192015939) (lf 1098987168514752560) (lf 1044928033423917192)) (node (lf 13490512009) (lf 7084333443002902364200) (lf 13490512009) (lf 13490512009)) (node (lf 16443547845) (lf 139652204838996) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004497941) (lf 3162479) (lf 9445624753240890982408) (lf 29139004497941)) (node (lf 31339638464533) (lf 7526983234382605828120) (lf 9445804941206451241048) (lf 31339638464533)) (node (lf 46734814781461) (lf 7822284272944942678060) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298226494919463764140) (lf 1130531059214909452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094446217) (lf 878297595318222876) (lf 9445615748240659480588) (lf 101715094446217)) (node (lf 106115288604825) (lf 9298113859841822457880) (lf 106115288604825) (lf 106115288604825)) (node (lf 12691760790363645214744) (lf 123156980039726) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204310323383) (lf 1130531060825522212) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335443) (lf 3408159) (lf 1153030366660919366) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 918841538044854318) (lf 8707755005684329529380) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 7084306415907579953182) (lf 1728707) (lf 1728707)) (node (lf 8657838169) (lf 9298167925027583557696) (lf 8657838169) (lf 8657838169))) (node (node (lf 1155085) (lf 3440973) (lf 6125057697579801018376) (lf 1155085)) (node (lf 59926403915789) (lf 117653516173379) (lf 7969876246530466807864) (lf 59926403915789)) (node (lf 5302231115) (lf 7379562412976084877352) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 138005084799003) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136316053) (lf 3219847) (lf 639588116121894924) (lf 117110136316053)) (node (lf 134702322458773) (lf 7084324427007554584600) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 9371864818334892130348) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248936173) (lf 85221681004558) (lf 17248936173) (lf 17248936173))) (node (node (lf 85837127663780156267462668) (lf 1144000075715338268) (lf 9445795892225754628108) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 8264852999531353325596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 977398781112287384) (lf 112162266251316) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2056427) (lf 1130531060959739942) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 1099005862830047336) (lf 13221568645)) (node (lf 26940786663461) (lf 12080930868) (lf 1153012772662280230) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 100066161770526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 138551887888456) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980775231620) (lf 3473751) (lf 8707610875103090622472) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 14362001475) (lf 8781541999571487998020) (lf 61026184060967)) (node (lf 14832738501) (lf 116559507521576) (lf 14832738501) (lf 14832738501)) (node (lf 1621353597059530792) (lf 891797947497889800) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 12282175623) (lf 3277185) (lf 738667307924226060) (lf 12282175623)) (node (lf 12416639155) (lf 7527082313574408159256) (lf 12416639155) (lf 12416639155)) (node (lf 103367511432038939215151174) (lf 7084369475098456277038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 747682760227078164) (lf 16443662515) (lf 16443662515))) (node (node (lf 253977) (lf 107212987547678) (lf 7969885230639977381902) (lf 253977)) (node (lf 4094074925) (lf 7379472334386467536924) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 7527136373262611120182) (lf 1728715) (lf 1728715)) (node (lf 69826975227999) (lf 138004279394352) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1122439) (lf 3408183) (lf 1108019656671526939) (lf 1122439)) (node (lf 31339370061833) (lf 107215269249088) (lf 9076897053841562697766) (lf 31339370061833)) (node (lf 57729259987013) (lf 117658348077086) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 14227767374) (lf 7315726437) (lf 7315726437))) (node (node (lf 122893) (lf 3514795) (lf 8707691939896383438856) (lf 122893)) (node (lf 4362477615) (lf 1144052852273938499) (lf 9002983994349209714758) (lf 4362477615)) (node (lf 12322920488879339913230) (lf 95669054717996) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68726792478797) (lf 698139315498287116) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1677893641) (lf 954870333587488792) (lf 891789696731316236) (lf 1677893641)) (node (lf 31339638497305) (lf 9298023787849274884120) (lf 31339638497305) (lf 31339638497305)) (node (lf 14967038151) (lf 8265042160611307880494) (lf 14967038151) (lf 14967038151)) (node (lf 1135041812513980596) (lf 1130537656821645332) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10625756967207314882584) (lf 900812289282998307) (lf 8560181044298291658772) (lf 10625756967207314882584)) (node (lf 9298023808193998979228) (lf 7084369465202851627036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369885) (lf 117659958689846) (lf 8389369885) (lf 8389369885)) (node (lf 70926889394241) (lf 1130534360702631992) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1153059506470518852) (lf 1106053)) (node (lf 125906229469349) (lf 954857684640227372) (lf 1098968476816900132) (lf 125906229469349)) (node (lf 140750441906360) (lf 10469621788) (lf 140750441906360) (lf 140750441906360)) (node (lf 8523604047) (lf 1008911876090347584) (lf 8523604047) (lf 8523604047))) (node (node (lf 756688309476966532) (lf 3260741) (lf 7231763262812585050120) (lf 756688309476966532)) (node (lf 3154485291) (lf 13423370312) (lf 1062968266563715120) (lf 3154485291)) (node (lf 14564270277) (lf 9371729708147047514152) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 139652339056726) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840614172431630340) (lf 3342703) (lf 9002983960264349253640) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 86871619387416) (lf 9076897093423981297774) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 9298023798844391161900) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826438291503) (lf 1071941932861472780) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 972878684850651272) (lf 918820090991370268) (lf 9002902897670079692812) (lf 972878684850651272)) (node (lf 833265998702641304) (lf 123155503644696) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441764553) (lf 9372080992216517935150) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050111280234678) (lf 1130534359360454692) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 872488965) (lf 3522847) (lf 1062968269717995608) (lf 872488965)) (node (lf 96218610196615) (lf 1008901984982138926) (lf 8781623046772594769956) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 6420241643651337650206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821471) (lf 9372081002112122585152) (lf 17248821471) (lf 17248821471))) (node (node (lf 42334217805837) (lf 3359055) (lf 7969732104954111623176) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 1597518) (lf 8560181064089500958776) (lf 90673421238059478307602444)) (node (lf 1053954476615417994) (lf 105564391079976) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 1130481580922486792) (lf 16040911047) (lf 16040911047))) (node (node (lf 6641530511650192507012) (lf 3441021) (lf 8559928838321111941132) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 94568200896536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 8265096202707324796972) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105583) (lf 1130512367651176462) (lf 2105583) (lf 2105583))) (node (node (lf 990878240020267148) (lf 774706001822973982) (lf 747675606690611214) (lf 990878240020267148)) (node (lf 2056381) (lf 6420223628153316507676) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 12080234548) (lf 761883) (lf 761883)) (node (lf 68727329366077) (lf 1130534359494672422) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 1071986464089030764) (lf 11074183301)) (node (lf 31339370061863) (lf 1144013269854871604) (lf 7305793449980110340134) (lf 31339370061863)) (node (lf 98531217821735768226848834) (lf 7822284265248361283614) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925351) (lf 7896161338824648720460) (lf 1925351) (lf 1925351))) (node (node (lf 5301854223) (lf 3277145) (lf 882780298319101960) (lf 5301854223)) (node (lf 91277957943850287122169870) (lf 15033720928) (lf 8707836088069808390212) (lf 91277957943850287122169870)) (node (lf 15906480269) (lf 123156577386536) (lf 15906480269) (lf 15906480269)) (node (lf 15638241449) (lf 1044920334828765192) (lf 15638241449) (lf 15638241449))) (node (node (lf 14429708435) (lf 878288798956634136) (lf 8560027917512914272268) (lf 14429708435)) (node (lf 16577388723) (lf 98966247473176) (lf 16577388723) (lf 16577388723)) (node (lf 12618104422856315822150) (lf 7379562416274619760686) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2007157) (lf 1130504671472320532) (lf 2007157) (lf 2007157))) (node (node (lf 794655) (lf 1008893184392585246) (lf 8707836058382994440206) (lf 794655)) (node (lf 8389107757) (lf 8264916049926136627228) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 9371810780636921724982) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186097745982) (lf 138004682096688) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208351879) (lf 3178809) (lf 1153059509825962102) (lf 11208351879)) (node (lf 101716168335525) (lf 963877535526600768) (lf 1044936275599491120) (lf 101716168335525)) (node (lf 57729259986953) (lf 138549069316126) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 15033172046) (lf 7315693637) (lf 7315693637))) (node (node (lf 401423) (lf 3309923) (lf 7305793433487435923464) (lf 401423)) (node (lf 11215908654132681343016) (lf 7084252369413516525592) (lf 9445777909713082318918) (lf 11215908654132681343016)) (node (lf 1843405) (lf 7822230229749414133804) (lf 1843405) (lf 1843405)) (node (lf 13429788191944845590572) (lf 1130494775330652172) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 48929945329673) (lf 10201096216) (lf 1071933684510490636) (lf 48929945329673)) (node (lf 11511025036863824265240) (lf 9371846792941266337816) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777753) (lf 9298077843139431333934) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 747687708499165220) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 417827) (lf 11274616867) (lf 9076861015148939018260) (lf 417827)) (node (lf 8523358271) (lf 7527136358968959959068) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 9371954895824997842998) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002337) (lf 891820483057057819) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1130531063107223622) (lf 1597573)) (node (lf 125905692565637) (lf 11543273516) (lf 8560118002699601379364) (lf 125905692565637)) (node (lf 1597507) (lf 9298113862040845713436) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 8265096213702441074752) (lf 17114603743) (lf 17114603743))) (node (node (lf 900812294652502150) (lf 3211591) (lf 8707502788712033533960) (lf 900812294652502150)) (node (lf 15772016811) (lf 963882476215304259) (lf 1153040260453302320) (lf 15772016811)) (node (lf 119310502109321) (lf 7527082322370501181480) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 139654889193596) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235091) (lf 3277173) (lf 9003056017858387312648) (lf 117108257235091)) (node (lf 101716973740197) (lf 6420223625954293252120) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 8265042159511796252716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718443) (lf 1107970729880502284) (lf 17114718443) (lf 17114718443))) (node (node (lf 221203) (lf 954870333855924252) (lf 8707836057283482812428) (lf 221203)) (node (lf 499755) (lf 9372080980121890029592) (lf 499755) (lf 499755)) (node (lf 119311441666201) (lf 864790089736650804) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056315) (lf 91269867372582) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 1130537661385048152) (lf 2483134469)) (node (lf 100617059360903) (lf 1135002774548742190) (lf 9445777891021384646692) (lf 100617059360903)) (node (lf 112713432342661) (lf 7084333437505344225310) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821465) (lf 1008916274136858696) (lf 17248821465) (lf 17248821465))) (node (node (lf 95118293049477) (lf 3539279) (lf 9076536749378697986056) (lf 95118293049477)) (node (lf 846771849111306380) (lf 1008922877850550356) (lf 8707836081472738623544) (lf 846771849111306380)) (node (lf 12249124504285601153092) (lf 7896107275837910876200) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15503777959) (lf 1130493675550572552) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957683957892) (lf 3359103) (lf 9445372553860781031436) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 7084333434206809341976) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 123156845821996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105577) (lf 1130531059349127182) (lf 2105577) (lf 2105577))) (node (node (lf 1302559) (lf 810734798842003486) (lf 972855590743572494) (lf 1302559)) (node (lf 1400987) (lf 7379454319987958022172) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 9298113875234985246772) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 138001057775664) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3522863) (lf 1108015258624950299) (lf 1105927)) (node (lf 57728185999399) (lf 900827140072210486) (lf 8560262118987189125158) (lf 57728185999399)) (node (lf 127008023060679) (lf 9371810767442782191646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 9371900864724097204300) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911367) (lf 3440987) (lf 1062924286098276360) (lf 96217938911367)) (node (lf 96218677297294) (lf 1135030264486920288) (lf 9445705851019532632132) (lf 96218677297294)) (node (lf 43435743043599) (lf 139649252048936) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 1071941932593037320) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429905055) (lf 783715955561054232) (lf 7231871351402665394188) (lf 14429905055)) (node (lf 35737953558581) (lf 8264961083723387158552) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967054551) (lf 7896071250339426730030) (lf 14967054551) (lf 14967054551)) (node (lf 13724904574675183108148) (lf 1130512368053829652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6509797401) (lf 13087522846) (lf 9445840929321540042766) (lf 6509797401)) (node (lf 12953559197) (lf 7822203199355556839452) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 7822338321638029361206) (lf 6510321741) (lf 6510321741)) (node (lf 1153061709118619886) (lf 140754333728816) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 630578717843881992) (lf 13356032135)) (node (lf 128105521160359) (lf 12886237248) (lf 891820483057057840) (lf 128105521160359)) (node (lf 57730333745161) (lf 6641602578033813061672) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 17046683726) (lf 6778560549) (lf 6778560549))) (node (node (lf 401417) (lf 3228009) (lf 9002893888271801679880) (lf 401417)) (node (lf 7717969971) (lf 7822122132363240767512) (lf 9445840960107865620550) (lf 7717969971)) (node (lf 5839167571) (lf 9371756731943835041836) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639757) (lf 1130504670935449612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5973155865) (lf 1143997876692082712) (lf 7305739392490930634764) (lf 5973155865)) (node (lf 101717107974313) (lf 9298077831044803428376) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348809) (lf 1135002771931119662) (lf 53332287348809) (lf 53332287348809)) (node (lf 65428660084791) (lf 828752501791981604) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1466531) (lf 1144006672784883747) (lf 7969741127546529169444) (lf 1466531)) (node (lf 4228243487) (lf 105563585773596) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 7527172407557188288576) (lf 16980353229) (lf 16980353229)) (node (lf 141304358772929) (lf 1130522266879852612) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 1130534361642156102) (lf 1597575)) (node (lf 8412526040113556504708) (lf 819750800632234030) (lf 7969876235535350530084) (lf 8412526040113556504708)) (node (lf 680003) (lf 139648446742556) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 117660629778496) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624254603) (lf 3408201) (lf 6789068426640514777096) (lf 13624254603)) (node (lf 59926403964965) (lf 13691805772) (lf 1108019656671526960) (lf 59926403964965)) (node (lf 15638012041) (lf 7084369471799921393704) (lf 15638012041) (lf 15638012041)) (node (lf 7986798663) (lf 137999849668635) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339658901) (lf 3277175) (lf 9445795890026731372552) (lf 99516339658901)) (node (lf 103916265447573) (lf 92369177608216) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 7896125292435443646508) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718383) (lf 698139315632504846) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269907) (lf 10469531676) (lf 8707908114877520871436) (lf 1269907)) (node (lf 516139) (lf 7084261378811794538524) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 109963242962996) (lf 123709622395033) (lf 123709622395033)) (node (lf 1007723) (lf 1130511269750145062) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 1062977065811017832) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 954862087988478004) (lf 972868784883105830) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 7896017198347805163550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 9298122893429356281928) (lf 942183) (lf 942183))) (node (node (lf 774704907278172292) (lf 3473749) (lf 7231871349203642138632) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 1135023662652096579) (lf 9445840952411284226104) (lf 8707709974640019669132)) (node (lf 12249124504285601103884) (lf 9371846801737359360040) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1621353597059760200) (lf 137997836484616) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14429659283) (lf 3473791) (lf 8707529812508821061644) (lf 14429659283)) (node (lf 11437512784544570728498) (lf 95667712540696) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1761367) (lf 139649520484396) (lf 1761367) (lf 1761367)) (node (lf 7852679251) (lf 1130538755930636302) (lf 7852679251) (lf 7852679251))) (node (node (lf 2080612377) (lf 878307491057238046) (lf 1152999578522746894) (lf 2080612377)) (node (lf 1548349) (lf 9371702679952213475356) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 9371954894725486215220) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 138001997414448) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 1153059509154873452) (lf 2617368583)) (node (lf 57727649128485) (lf 900827140743299136) (lf 9445705834526858215462) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 963857187447881758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 138552156323916) (lf 1990819) (lf 1990819))) (node (node (lf 95668115988618) (lf 3408225) (lf 7231952413996934955016) (lf 95668115988618)) (node (lf 26941189365801) (lf 16913031292) (lf 9076861041537218084932) (lf 26941189365801)) (node (lf 12322920488879339946054) (lf 7527055302971760164908) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943787) (lf 1130538755527983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 963870386017157254) (lf 918817891968114712) (lf 8707610877302113878028) (lf 963870386017157254)) (node (lf 35737953558553) (lf 7527136356769936703512) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 9371810776238875213870) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461525) (lf 1062934734143586324) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 532505) (lf 878296496611885096) (lf 1098959680723877908) (lf 532505)) (node (lf 16980091061) (lf 810733700068573212) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 954863182198456374) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 1044936279022436408) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4899282953) (lf 3375425) (lf 7969624018563054534664) (lf 4899282953)) (node (lf 128104447385737) (lf 1144019866924613667) (lf 1153029265336860720) (lf 128104447385737)) (node (lf 128106595147973) (lf 8264916056523206393896) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 123159530176596) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 3178861) (lf 8560181037701221892104) (lf 14161191059)) (node (lf 12282388627) (lf 9371648634557661675544) (lf 9445777919608686968920) (lf 12282388627)) (node (lf 14430134419) (lf 100067101294636) (lf 14430134419) (lf 14430134419)) (node (lf 16980484269) (lf 1130512367516958732) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877013) (lf 878294296783290396) (lf 7969876222341210996748) (lf 14563877013)) (node (lf 101717107875993) (lf 10201186328) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332377) (lf 9298113871936450363438) (lf 53332287332377) (lf 53332287332377)) (node (lf 13798700558169410289718) (lf 891802896575283236) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414894044227608610) (lf 810742495423397932) (lf 9445480653445977653284) (lf 88255274414894044227608610)) (node (lf 4362575921) (lf 9371846795140289593372) (lf 4362575921) (lf 4362575921)) (node (lf 1826911) (lf 9371846814931498893376) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 1130533261996294212) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 1107993268392067099) (lf 155655)) (node (lf 95119098552453) (lf 918841537910636588) (lf 1044925280483147812) (lf 95119098552453)) (node (lf 96718788228421268288241712) (lf 112160655638556) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6376054863) (lf 9298077853035035983936) (lf 6376054863) (lf 6376054863))) (node (node (lf 92919001325701) (lf 3178821) (lf 9445363544462503018504) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 13422362659) (lf 1107994367903711280) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 7379481348182792060968) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 9372081013107238862932) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3211631) (lf 8560262102494514708488) (lf 46731190542357)) (node (lf 64325255864357) (lf 711652309242986520) (lf 9076897081329353392216) (lf 64325255864357)) (node (lf 64327403610181) (lf 7896071249239915102252) (lf 64327403610181) (lf 64327403610181)) (node (lf 1957999) (lf 1062926485121359884) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 864776894858919964) (lf 7969885229540465754124) (lf 119307280490633)) (node (lf 7084382990303170461848) (lf 9371900836136794882072) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12691792317210438467608) (lf 9371954891426951331886) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310192311) (lf 1062939682415673380) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1153059506604736582) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 107214061289518) (lf 9445624768634053771300) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7895963155152276619294) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450695256) (lf 9371954901322555981888) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 3020136461) (lf 3457357) (lf 738665108900970504) (lf 3020136461)) (node (lf 90671650296583557193433100) (lf 123151745400899) (lf 8560172056890246201400) (lf 90671650296583557193433100)) (node (lf 7181295691) (lf 7527136365566029725736) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 698134917183275016) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626117) (lf 3375485) (lf 7231763265011608305676) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 7379472332187444281368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 954857684640317484) (lf 119311307415701) (lf 119311307415701)) (node (lf 1958125) (lf 137998239137806) (lf 1958125) (lf 1958125))) (node (node (lf 103914386137229) (lf 756694358199435294) (lf 9076897039547911536652) (lf 103914386137229)) (node (lf 1548467) (lf 86871887822876) (lf 1548467) (lf 1548467)) (node (lf 1008925627905540248) (lf 9371864822732938641460) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072701) (lf 1062940781927301158) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 1130537662458789992) (lf 10000375941)) (node (lf 31338833174565) (lf 12080144436) (lf 7969822193439333613606) (lf 31338833174565)) (node (lf 1630279) (lf 7379562407478526738462) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 139651399532616) (lf 1990885) (lf 1990885))) (node (node (lf 918828892453707908) (lf 3490135) (lf 9002758780282980319240) (lf 918828892453707908)) (node (lf 61026184060943) (lf 14362894422) (lf 9002902928456405270596) (lf 61026184060943)) (node (lf 15906480325) (lf 9298113868637915480104) (lf 15906480325) (lf 15906480325)) (node (lf 1621353596925313064) (lf 1130512367248523272) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 14429659271) (lf 702645109250031640) (lf 6789140486433576091660) (lf 14429659271)) (node (lf 12416639143) (lf 810731501045317656) (lf 12416639143) (lf 12416639143)) (node (lf 12617996333166656897094) (lf 7379517380278345973806) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 16577880275) (lf 1130494775867523092) (lf 16577880275) (lf 16577880275))) (node (node (lf 4362330137) (lf 954849988058832926) (lf 9002902898769591320590) (lf 4362330137)) (node (lf 4094074909) (lf 7527046286976412385308) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 7822284278442500816950) (lf 2056403) (lf 2056403)) (node (lf 69826975227967) (lf 129752774836272) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 1130538762775740532) (lf 11208302727)) (node (lf 57728186064937) (lf 954868679756505152) (lf 882806686598234160) (lf 57728186064937)) (node (lf 40136939708425) (lf 9371909846634584522782) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1135023662652096590) (lf 7852597349) (lf 7852597349))) (node (node (lf 3288457229) (lf 3539297) (lf 8781478916191355863048) (lf 3288457229)) (node (lf 3288703017) (lf 1144052856904466556) (lf 9076770970644182138950) (lf 3288703017)) (node (lf 100949364644899552838074382) (lf 7084360466799689891884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792478765) (lf 738675560435449868) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825410069) (lf 963853888912908312) (lf 972854491231944716) (lf 3825410069)) (node (lf 35737953443865) (lf 9371810764144247308312) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577716439) (lf 109962840309806) (lf 16577716439) (lf 16577716439)) (node (lf 1135041812513849524) (lf 1130538756333289492) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 303139) (lf 900812295390167080) (lf 8707754996888236507156) (lf 303139)) (node (lf 4362592311) (lf 7822239228152575868956) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 9371909859828724056118) (lf 15101305045) (lf 15101305045)) (node (lf 1729453183866765376) (lf 1130537659237564472) (lf 1729453183866765376) (lf 1729453183866765376))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 972886381565771846) (lf 1138821)) (node (lf 125905424130181) (lf 963864884029186092) (lf 1107975676205858852) (lf 125905424130181)) (node (lf 140750441906360) (lf 7896161312436369653788) (lf 140750441906360) (lf 140750441906360)) (node (lf 6375989279) (lf 12885540928) (lf 6375989279) (lf 6375989279))) (node (node (lf 900803497552822404) (lf 3293509) (lf 7305550239107557474312) (lf 900803497552822404)) (node (lf 11745468587) (lf 1144024264971190339) (lf 1071975465952673840) (lf 11745468587)) (node (lf 15638012101) (lf 6715425583125804515368) (lf 15638012101) (lf 15638012101)) (node (lf 7449944167) (lf 138553498501216) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840616371656237060) (lf 3482023) (lf 9076770936559321677832) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 9297870665461944008728) (lf 9445840985396633059444) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 9371810775139363586092) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438094895) (lf 1130534357749841932) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269787) (lf 918841536836894748) (lf 9076689873965052117004) (lf 1269787)) (node (lf 864792845495894168) (lf 9371954879332323426328) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311441764505) (lf 7379517383576880857140) (lf 119311441764505) (lf 119311441764505)) (node (lf 1112522164304265398) (lf 1130537657895387172) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3244321) (lf 1130533263338471512) (lf 1409359877)) (node (lf 127005338443943) (lf 11678277678) (lf 9076770951952484466724) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 7084324430306089467934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305049) (lf 7896125307828606435400) (lf 15101305049) (lf 15101305049))) (node (node (lf 95118293049483) (lf 3408207) (lf 8560027915313891016712) (lf 95118293049483)) (node (lf 95119232770189) (lf 138546787237955) (lf 9076689898154307928120) (lf 95119232770189)) (node (lf 1679437) (lf 9298023796645367906344) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 698139315229851656) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822122132367603810436) (lf 3473789) (lf 8707502790911056789516) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 9297933715856727310360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 116559775957036) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248919785) (lf 972862741193359374) (lf 17248919785) (lf 17248919785))) (node (node (lf 990895282651873428) (lf 878296495940796446) (lf 7969741115451901263886) (lf 990895282651873428)) (node (lf 1466539) (lf 6641584557038233780252) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1144013269854961716) (lf 680011) (lf 680011)) (node (lf 114852675792889672658419772) (lf 1130537658029604902) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 1130534364192292972) (lf 13221666949)) (node (lf 26940786663433) (lf 864791194952532022) (lf 7969876236634862157862) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 8265006123018195828766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 8265096220299510841420) (lf 1990887) (lf 1990887))) (node (node (lf 5301985295) (lf 3293529) (lf 891787497708060680) (lf 5301985295)) (node (lf 96218744414351) (lf 15033172035) (lf 8781623064364780814404) (lf 96218744414351)) (node (lf 130305886822541) (lf 9298167911833444024360) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638012073) (lf 1130531058946473992) (lf 15638012073) (lf 15638012073))) (node (node (lf 14429905043) (lf 774708756306296856) (lf 9002749775282748817420) (lf 14429905043)) (node (lf 16577388711) (lf 9297969744653746339864) (lf 16577388711) (lf 16577388711)) (node (lf 12618104422856248672326) (lf 7527136368864564609070) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329415253) (lf 882786895388696596) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6510092319) (lf 1008913529518686238) (lf 9076770939857856561166) (lf 6510092319)) (node (lf 8389107741) (lf 94568469331996) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 900819986267308086) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 138005084799024) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355835527) (lf 3211577) (lf 5239505895649074839560) (lf 13355835527)) (node (lf 92919941079177) (lf 1008911880586788928) (lf 1062950674377408560) (lf 92919941079177)) (node (lf 57730333745221) (lf 139648580960286) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 1135030259721961550) (lf 7315693605) (lf 7315693605))) (node (node (lf 106505) (lf 3342691) (lf 7969876220142187741192) (lf 106505)) (node (lf 1466419) (lf 7379400274593406222360) (lf 9076861042636729712710) (lf 1466419)) (node (lf 1843401) (lf 7896017206044386557996) (lf 1843401) (lf 1843401)) (node (lf 13429720636300764741676) (lf 85221546786828) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48932092846101) (lf 13087473688) (lf 1098955282677366796) (lf 48932092846101)) (node (lf 11511056563710617518104) (lf 918817892102406168) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 53332287348821) (lf 954858784151945262) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1130494776941264932) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 11275624488) (lf 9445795896623801139220) (lf 1351843)) (node (lf 4228309039) (lf 864776895597117468) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 138550679928886) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002305) (lf 891820488761327684) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 1062958374113345606) (lf 1138823)) (node (lf 6641602578041397330052) (lf 13087637548) (lf 8707691955289546227748) (lf 6641602578041397330052)) (node (lf 565315) (lf 117658213859356) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 116561118134336) (lf 15101321375) (lf 15101321375))) (node (node (lf 900812294652502148) (lf 3260743) (lf 9002650693891923230728) (lf 900812294652502148)) (node (lf 8633859947400709554314) (lf 1008918473160097859) (lf 1153049056546455600) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 7822230227550390878248) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 137997836312584) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626131) (lf 3309941) (lf 8781713103371979554824) (lf 99516339626131)) (node (lf 101716973740181) (lf 7379454317788934766616) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 109962706092076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943791) (lf 1130538755796418572) (lf 16040943791) (lf 16040943791))) (node (node (lf 221195) (lf 963856087936163868) (lf 9002983962463372509196) (lf 221195)) (node (lf 499739) (lf 6198817663272125448220) (lf 499739) (lf 499739)) (node (lf 123709622493385) (lf 105565196386356) (lf 123709622493385) (lf 123709622493385)) (node (lf 1024123) (lf 137999849750566) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 1130538760896692312) (lf 4630618117)) (node (lf 127005875364007) (lf 1135014320159031342) (lf 9076861023945032040484) (lf 127005875364007)) (node (lf 117111478853765) (lf 95668115193886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942040) (lf 13422411848) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112710479093893) (lf 3375445) (lf 9445471630853560107016) (lf 112710479093893)) (node (lf 1062952877763674276) (lf 14228414548) (lf 8781623057767711047736) (lf 1062952877763674276)) (node (lf 12249052438445024641036) (lf 8265042157312772997160) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9076870068535266164902) (lf 747682759421771784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 666609713886167052) (lf 7822230220957885309060)) (node (lf 65425170161703) (lf 7527055291976643887128) (lf 65425170161703) (lf 65425170161703)) (node (lf 9002984002601856041108) (lf 9298167914032467279916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753462198504) (lf 1062934733740933134) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10551960982613777399822) (lf 819741998096760862) (lf 1044913185855242254) (lf 10551960982613777399822)) (node (lf 2056363) (lf 8264898035527627112476) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 117659824472116) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 107762541953072) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1108015261108060268) (lf 1006706695)) (node (lf 57727112241161) (lf 12214362166) (lf 8707836071577133973542) (lf 57727112241161)) (node (lf 1035945575462789314) (lf 109961766567966) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 117661435084876) (lf 1925315) (lf 1925315))) (node (node (lf 783713206178758790) (lf 3473755) (lf 1071931485487235080) (lf 783713206178758790)) (node (lf 130853629149350) (lf 1144037459110920259) (lf 8707908145663846449220) (lf 130853629149350)) (node (lf 61029271330887) (lf 9372080988917983051816) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726091) (lf 1130534357481406472) (lf 15906726091) (lf 15906726091))) (node (node (lf 819742003801768070) (lf 864774695835664408) (lf 7305658327697637818380) (lf 819742003801768070)) (node (lf 31339772813353) (lf 100065759117336) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 8265006131814288850990) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576213) (lf 1130522263658627092) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 532509) (lf 1134993975838007326) (lf 738671705970737172) (lf 532509)) (node (lf 16980123837) (lf 95667980976156) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 8265060179407863906358) (lf 8389402717) (lf 8389402717)) (node (lf 1153061709118619870) (lf 1130511270958104632) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1122313) (lf 3506491) (lf 6789032397843495747592) (lf 1122313)) (node (lf 128104447402121) (lf 12885450816) (lf 972885277557686320) (lf 128104447402121)) (node (lf 12101460469257547055112) (lf 7084324435803647606824) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906709733) (lf 1144052852273938510) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225005487863463944) (lf 3260777) (lf 9076680864566774104072) (lf 1225005487863463944)) (node (lf 12282405043) (lf 8264843990133075312664) (lf 8707908156658962727000) (lf 12282405043)) (node (lf 14430150867) (lf 7084369473998944649260) (lf 14430150867) (lf 14430150867)) (node (lf 16980484325) (lf 882790748511567884) (lf 16980484325) (lf 16980484325))) (node (node (lf 48932092846089) (lf 1144021517937393688) (lf 8560117989505461846028) (lf 48932092846089)) (node (lf 101717107974297) (lf 9371864807339775852568) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348761) (lf 1144009971320078382) (lf 53332287348761) (lf 53332287348761)) (node (lf 69826975162423) (lf 1130504672546062372) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1351717) (lf 783720904101576748) (lf 8560036937906308562980) (lf 1351717)) (node (lf 8523341871) (lf 9298023790048298139676) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 7822320312737077985344) (lf 14832738461) (lf 14832738461)) (node (lf 17249050849) (lf 1044942876092203076) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1098987168514752539) (lf 1204363)) (node (lf 1368103) (lf 864786796906020910) (lf 8707745998485074772004) (lf 1368103)) (node (lf 1614019) (lf 9372080982320913285148) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 9298122889031309770816) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3457353) (lf 7969660047360073564168) (lf 11476787339)) (node (lf 26941055082509) (lf 1135019264605519939) (lf 1153055653616320560) (lf 26941055082509)) (node (lf 128107668906121) (lf 7379517376979811090472) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 10402881584) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525703317) (lf 3309943) (lf 9076897037348888281096) (lf 117108525703317)) (node (lf 101716973625493) (lf 9371702677753190219800) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 8265060173910305767468) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203773485231) (lf 738675560569667598) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269899) (lf 13087506460) (lf 9003056020057410568204) (lf 1269899)) (node (lf 516123) (lf 7526983236581629083676) (lf 516123) (lf 516123)) (node (lf 1008925627905638600) (lf 9371846808334429126708) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2072827) (lf 1130512369261789222) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 1130533264412213352) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 954870335466537012) (lf 1044926379994775590) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 98966650126366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942187) (lf 9371909869724328706120) (lf 942187) (lf 942187))) (node (node (lf 918820095354028164) (lf 3359063) (lf 7305658325498614562824) (lf 918820095354028164)) (node (lf 1062952877763625100) (lf 1135023667417153620) (lf 7969885260326791331908) (lf 1062952877763625100)) (node (lf 13758980293) (lf 7822338313941447966760) (lf 13758980293) (lf 13758980293)) (node (lf 1621353597059760168) (lf 1130504670667014152) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10671562887) (lf 3506559) (lf 9002677717688710758412) (lf 10671562887)) (node (lf 11437512781245968695334) (lf 9297942723055982067736) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 65426915254343) (lf 9372080991117006307372) (lf 65426915254343) (lf 65426915254343)) (node (lf 111830139851395719213236274) (lf 1152999578523361294) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 253981) (lf 900806791725080606) (lf 7969876223440722624526) (lf 253981)) (node (lf 4362575925) (lf 6420241642551826022428) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 138550545711156) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 118757658394672) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 1130537662861443182) (lf 4764852231)) (node (lf 31338833158153) (lf 918839882200670272) (lf 8707908129171172032550) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 10603839518) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1597603) (lf 139651667968076) (lf 1597603) (lf 1597603))) (node (node (lf 95668115988614) (lf 3440993) (lf 7305739390291907379208) (lf 95668115988614)) (node (lf 35737416622125) (lf 17046986878) (lf 8560262136579375169606) (lf 35737416622125)) (node (lf 12322848423038629232654) (lf 783720898397323308) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15772246187) (lf 1153006725885853704) (lf 15772246187) (lf 15772246187))) (node (node (lf 963870386419859590) (lf 918841536568459288) (lf 9445480640251838119948) (lf 963870386419859590)) (node (lf 31339772715033) (lf 864774696573861912) (lf 31339772715033) (lf 31339772715033)) (node (lf 14430134471) (lf 900815588220796974) (lf 14430134471) (lf 14430134471)) (node (lf 139104664461493) (lf 1130533258775068692) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 794649) (lf 783718705078321192) (lf 1153002877057630228) (lf 794649)) (node (lf 12684992669) (lf 8264952078723155656732) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1008906378532208694) (lf 6241820701) (lf 6241820701)) (node (lf 70927023841377) (lf 1130531062167699512) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 8559919828922833928200) (lf 40134926082057)) (node (lf 128105521160329) (lf 1144019866924638272) (lf 972886377069330480) (lf 128105521160329)) (node (lf 110514274869385) (lf 94569274638376) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 9298167936022699835476) (lf 16443613413) (lf 16443613413))) (node (node (lf 1466515) (lf 3195245) (lf 8707754990291166740488) (lf 1466515)) (node (lf 16308953267) (lf 6346391613663047041048) (lf 8781713147352444665944) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 7379562415175108132908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906480301) (lf 972862741059141644) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393353) (lf 774708756574732316) (lf 8560172032700990390284) (lf 12416393353)) (node (lf 106115288703145) (lf 1134990677303214104) (lf 106115288703145) (lf 106115288703145)) (node (lf 48933972287513) (lf 9371900848231422787630) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310421719) (lf 1130512369127571492) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274378863047984037892) (lf 864785690951942188) (lf 828752495148138532) (lf 88255274378863047984037892)) (node (lf 4362543153) (lf 918820091125661724) (lf 4362543153) (lf 4362543153)) (node (lf 6510338135) (lf 918839882334961728) (lf 6510338135) (lf 6510338135)) (node (lf 1157564759124213952) (lf 1071964473856475204) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 1130538759554515012) (lf 548871)) (node (lf 125905692598437) (lf 94568939372588) (lf 1062939679261065252) (lf 125905692598437)) (node (lf 141300197728441) (lf 954848888547295260) (lf 141300197728441) (lf 141300197728441)) (node (lf 8523604055) (lf 9371864829330008408128) (lf 8523604055) (lf 8523604055))) (node (node (lf 110511187370117) (lf 3195205) (lf 639585917098639368) (lf 110511187370117)) (node (lf 1044936279962468488) (lf 13423108168) (lf 1153030364848504880) (lf 1044936279962468488)) (node (lf 119310502125705) (lf 95668786282536) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 123159664394326) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 3244399) (lf 8707836055084459556872) (lf 46732801155093)) (node (lf 64325255864341) (lf 7822131139562495524888) (lf 9076861061328427384936) (lf 64325255864341)) (node (lf 48933972254741) (lf 8265006130714777223212) (lf 48933972254741) (lf 48933972254741)) (node (lf 61030076637231) (lf 1062934733606715404) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 119309428007061) (lf 878307490923020316) (lf 8560181039900245147660) (lf 119309428007061)) (node (lf 864792845495992488) (lf 8265105198911463276568) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12691792317210304249880) (lf 138550143057966) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1144050111280365782) (lf 1130533259848810532) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 1044953871208480856) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 954870335063883822) (lf 8560262117887677497380) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 8264898036627138740254) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 138551351017536) (lf 15101321433) (lf 15101321433))) (node (node (lf 5167620109) (lf 3490125) (lf 6789140484234552836104) (lf 5167620109)) (node (lf 90673421184014633310388236) (lf 123158389325902) (lf 9445615772429915291704) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 7822284270745919422504) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1130480481410842632) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670533) (lf 3391869) (lf 7305550241306580729868) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 7527046284777389129752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 1008900880974069804) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248936169) (lf 1130504671069667342) (lf 17248936169) (lf 17248936169))) (node (node (lf 121506572181645) (lf 878294296917508126) (lf 9445840928222028414988) (lf 121506572181645)) (node (lf 1548459) (lf 9371657643955939688476) (lf 1548459) (lf 1548459)) (node (lf 1008925627771322520) (lf 954862082686828596) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 70926889558125) (lf 1130533259983028262) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 1130538761970434152) (lf 11074117765)) (node (lf 22542605918217) (lf 13087703092) (lf 8560118003799113007142) (lf 22542605918217)) (node (lf 47834058006599) (lf 7527136360068471586846) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 9372081006510169096264) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3178841) (lf 9445480638052814864392) (lf 1171471)) (node (lf 61026049777679) (lf 1135024762163740739) (lf 9445624786226239815748) (lf 61026049777679)) (node (lf 13758931085) (lf 9371900844932887904296) (lf 13758931085) (lf 13758931085)) (node (lf 15638257865) (lf 972862740790706184) (lf 15638257865) (lf 15638257865))) (node (node (lf 14429905049) (lf 878287699444989976) (lf 7305649320498383061004) (lf 14429905049)) (node (lf 135802102669479) (lf 7822230218754297856024) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856315822162) (lf 8264961095818015064110) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577880243) (lf 85222083657748) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509813785) (lf 954870333990141982) (lf 9076689875064563744782) (lf 6509813785)) (node (lf 8389107765) (lf 7822194192156302082076) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 105565330604086) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186634747998) (lf 138004547862576) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 1153055655428358260) (lf 13355786375)) (node (lf 57727649128457) (lf 954870336271843392) (lf 891813885987192880) (lf 57727649128457)) (node (lf 57730333745223) (lf 123155906297886) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 14362001486) (lf 7047258181) (lf 7047258181))) (node (node (lf 122889) (lf 3162467) (lf 9076626821371245559816) (lf 122889)) (node (lf 4362477613) (lf 5829873772398985314328) (lf 9445705852119044259910) (lf 4362477613)) (node (lf 15101173961) (lf 7379508371979579588652) (lf 15101173961) (lf 15101173961)) (node (lf 68726792233005) (lf 1130493675819008012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5972893717) (lf 1008913529116033048) (lf 1044912086343614476) (lf 5972893717)) (node (lf 11511056563710617616424) (lf 7822320290746845429784) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16577650887) (lf 918829986730311726) (lf 16577650887) (lf 16577650887)) (node (lf 1103514964915290292) (lf 1153006726691160084) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 319523) (lf 900827139132686376) (lf 9002983966861419020308) (lf 319523)) (node (lf 4362592303) (lf 100066027552796) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 123157516910646) (lf 15101305037) (lf 15101305037)) (node (lf 1729453183732547648) (lf 1130538758749208632) (lf 1729453183732547648) (lf 1729453183732547648))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1130522267014070342) (lf 1204357)) (node (lf 99517413499013) (lf 1008913530458210348) (lf 1153011673150652452) (lf 99517413499013)) (node (lf 17181450428) (lf 8265096193911231774748) (lf 17181450428) (lf 17181450428)) (node (lf 8523603999) (lf 1135012667535769664) (lf 8523603999) (lf 8523603999))) (node (node (lf 900812293645844612) (lf 3342661) (lf 7969633025762309292040) (lf 900812293645844612)) (node (lf 11611234443) (lf 112155421147203) (lf 1098997064119550000) (lf 11611234443)) (node (lf 13490495625) (lf 7084360464600666636328) (lf 13490495625) (lf 13490495625)) (node (lf 7986815079) (lf 139653010145376) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321931657363) (lf 3473779) (lf 9445705818034183798792) (lf 86321931657363)) (node (lf 93091568025196665124454420) (lf 9371657641756916432920) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327135043605) (lf 7527172396562072010796) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584176538450182190) (lf 1098955282677194764) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 237595) (lf 107212853329948) (lf 9445624755439914237964) (lf 237595)) (node (lf 864792845361676440) (lf 138548666662936) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622509769) (lf 100067638165556) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050110474928310) (lf 1130538757407031332) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 1130534362850115672) (lf 2483101701)) (node (lf 100616656707719) (lf 11677491246) (lf 9445705833427346587684) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 8264916051025648255006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474265) (lf 112163608428616) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112710479093899) (lf 3457359) (lf 8707601867903835865096) (lf 112710479093899)) (node (lf 130303739125901) (lf 139646433083459) (lf 9445624779629170049080) (lf 130303739125901)) (node (lf 42336231399437) (lf 9371810772940340330536) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 1130484879457419272) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309074) (lf 3506557) (lf 9002650696090946486284) (lf 7822230220957885309074)) (node (lf 9002857885867424645268) (lf 9371720692151699734552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 9371900847131911159852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941737) (lf 1130522263255973902) (lf 1941737) (lf 1941737))) (node (node (lf 990895282651873420) (lf 783715955963707422) (lf 828740400520232974) (lf 990895282651873420)) (node (lf 1466523) (lf 6715371533333206204444) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 8265096207105371308084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672658288700) (lf 1130538757541249062) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 1099008061853302892) (lf 13221798021)) (node (lf 57727649128487) (lf 900819991971561526) (lf 7969885243834116915238) (lf 57727649128487)) (node (lf 98531217821732469624815622) (lf 105563719991326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 116561923440716) (lf 1892547) (lf 1892547))) (node (node (lf 43433863667727) (lf 3359067) (lf 972852292208689160) (lf 43433863667727)) (node (lf 131403384971407) (lf 15033983072) (lf 9002983993249698086980) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 9371954888128416448552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 1062934733338279944) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282224775) (lf 774702703288090648) (lf 747674507178983436) (lf 12282224775)) (node (lf 1107986675685277862) (lf 9371756720948718764056) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 119311441748167) (lf 864786791201767470) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 882790749048438804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237593) (lf 10940039198) (lf 9076861011850404134926) (lf 237593)) (node (lf 12953559221) (lf 9371720694350722990108) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 109963377180726) (lf 1810525) (lf 1810525)) (node (lf 141304358953199) (lf 138005219033136) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1368199) (lf 3277113) (lf 6051162634893771505672) (lf 1368199)) (node (lf 128104447402149) (lf 1008911876090257472) (lf 1098979471933243440) (lf 128104447402149)) (node (lf 48933166948361) (lf 9372080983420424912926) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 1144037459110920270) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288440841) (lf 3178857) (lf 8560172030501967134728) (lf 3288440841)) (node (lf 3691421747) (lf 7526974227183351070744) (lf 9445795924111591833670) (lf 3691421747)) (node (lf 15034056904) (lf 8264952087519248678956) (lf 15034056904) (lf 15034056904)) (node (lf 16980484331) (lf 137998104920076) (lf 16980484331) (lf 16980484331))) (node (node (lf 3825410057) (lf 1134990677303123992) (lf 1107962482066325516) (lf 3825410057)) (node (lf 11511056563710483300376) (lf 7822338305145354944536) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 48934106603593) (lf 1008901980485697582) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260759) (lf 90170355744804) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1368227) (lf 13087604776) (lf 747687701318516772) (lf 1368227)) (node (lf 4228309023) (lf 7822284264148849655836) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 139650191573046) (lf 16980353237) (lf 16980353237)) (node (lf 17249067233) (lf 1130512371275055172) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1130533262130511942) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1144008871808360492) (lf 9445561718239270469668) (lf 8412490009117514285188)) (node (lf 581699) (lf 123155772080156) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 9298113881832055013440) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 3293511) (lf 9076437670186895654920) (lf 9597722763)) (node (lf 1417261) (lf 1008918479804039244) (lf 1108015258624950320) (lf 1417261)) (node (lf 15638143177) (lf 98967321215016) (lf 15638143177) (lf 15638143177)) (node (lf 7449927751) (lf 85221681618958) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525670547) (lf 3162487) (lf 9003074032256896827400) (lf 117108525670547)) (node (lf 134702322573461) (lf 7822176175558769311768) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 918828887218683948) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718439) (lf 1152998479010947084) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286299) (lf 1008913529384468508) (lf 9076770938758344933388) (lf 1286299)) (node (lf 1007677) (lf 6346391615862070296604) (lf 1007677) (lf 1007677)) (node (lf 123709622493337) (lf 9371810779537410097204) (lf 123709622493337) (lf 123709622493337)) (node (lf 1040507) (lf 1130504672680280102) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 1153040262265569368) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 864790088998453300) (lf 9076897052742051069988) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 9371729702649489375262) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 116561655005256) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 3391829) (lf 747672308155727880) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 14227767363) (lf 9076770962947600744504) (lf 1062944631225090188)) (node (lf 12249124496039062568972) (lf 109962437656616) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1908841) (lf 1130494775062216712) (lf 1908841) (lf 1908841))) (node (node (lf 10671562899) (lf 3408255) (lf 7305577262904345001996) (lf 10671562899)) (node (lf 11437260579666835947558) (lf 783709903281045528) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 9003002017000365523092) (lf 9371954890327439704108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 1071941932995690510) (lf 1990771) (lf 1990771))) (node (node (lf 14966579343) (lf 878301993499017246) (lf 1098956382188994574) (lf 14966579343)) (node (lf 2056347) (lf 92369446043676) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 9371909858729212428340) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 138001863180336) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 1108015258960576620) (lf 2617319431)) (node (lf 31339370061861) (lf 13087719478) (lf 8781623047872106397734) (lf 31339370061861)) (node (lf 963880284776317062) (lf 7896125284738862252062) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 123158993305676) (lf 1925283) (lf 1925283))) (node (node (lf 86871016292486) (lf 3318163) (lf 1098953083654111240) (lf 86871016292486)) (node (lf 130853629149326) (lf 16912769148) (lf 9076843027138708570180) (lf 130853629149326)) (node (lf 52232104501263) (lf 6641611587432091074604) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906726059) (lf 1098953083653939208) (lf 15906726059) (lf 15906726059))) (node (node (lf 963857191877623942) (lf 878307490654584856) (lf 7969741114352389636108) (lf 963857191877623942)) (node (lf 31339772813337) (lf 9297978751853001097240) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384967) (lf 105564793733166) (lf 14564384967) (lf 14564384967)) (node (lf 139104664576181) (lf 1044920335634071572) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 794653) (lf 1144001175226966046) (lf 9445471637450629873684) (lf 794653)) (node (lf 12685058221) (lf 6715425576528734748700) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 112162400469046) (lf 6510321693) (lf 6510321693)) (node (lf 1153061709118554334) (lf 1130512370469748792) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 2751668233) (lf 3522875) (lf 7231754255613330292744) (lf 2751668233)) (node (lf 101716168319113) (lf 13087801408) (lf 1044942872669356080) (lf 101716168319113)) (node (lf 13490512069) (lf 7379472340983537303592) (lf 13490512069) (lf 13490512069)) (node (lf 16443580645) (lf 117661971955796) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220755) (lf 3309929) (lf 9445615746041636225032) (lf 1220755)) (node (lf 12148170899) (lf 85772107743256) (lf 8781695132953935151192) (lf 12148170899)) (node (lf 16309199059) (lf 7822239236948668891180) (lf 16309199059) (lf 16309199059)) (node (lf 15906676909) (lf 1130511268005314572) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268876937) (lf 878288799225069596) (lf 8707691942095406694412) (lf 10268876937)) (node (lf 106115288719529) (lf 963853888912998424) (lf 106115288719529) (lf 106115288719529)) (node (lf 48934106505241) (lf 8265096203806836424750) (lf 48934106505241) (lf 48934106505241)) (node (lf 69826975031351) (lf 882795697320525860) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078370853) (lf 878297596391964716) (lf 8707610890496253411364) (lf 29140078370853)) (node (lf 8523341855) (lf 9371810766343270563868) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 7896107289032050409536) (lf 16980353181) (lf 16980353181)) (node (lf 17249050817) (lf 1130531062973005892) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335435) (lf 3490077) (lf 1130537660177088582) (lf 1335435)) (node (lf 30239724216359) (lf 900815593925050414) (lf 7969885242734605287460) (lf 30239724216359)) (node (lf 1630403) (lf 6346436652957855711262) (lf 1630403) (lf 1630403)) (node (lf 6510338137) (lf 9371909865326282195008) (lf 6510338137) (lf 6510338137))) (node (node (lf 13624270987) (lf 3375437) (lf 8707529810309797806088) (lf 13624270987)) (node (lf 59926672416805) (lf 1135019269370642508) (lf 1153056753127964720) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 8264961092519480180776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 138003205521435) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516071190661) (lf 3449251) (lf 9445840926023005159432) (lf 99516071190661)) (node (lf 134702591025317) (lf 6420241640352802766872) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 112161729380396) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 747682759824424974) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 1134992876326379548) (lf 9445777877827245113356) (lf 1286173)) (node (lf 352283) (lf 711654508266242076) (lf 352283) (lf 352283)) (node (lf 8265118743802991411352) (lf 7822338320538517733428) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2089211) (lf 1130522264866586662) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 1071984265065775208) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 963869282075697204) (lf 1098969576328527910) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 7084369466302363254814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 123158724870216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828891447050372) (lf 3408215) (lf 7969741112153366380552) (lf 918828891447050372)) (node (lf 1433647) (lf 1144030862041055299) (lf 8560181070686570725444) (lf 1433647)) (node (lf 13758980237) (lf 11274928168) (lf 13758980237) (lf 13758980237)) (node (lf 13282128667113555558440) (lf 882790748243132424) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12282224793) (lf 3539327) (lf 9445399575458545303564) (lf 12282224793)) (node (lf 11437512784544570728486) (lf 9371729699350954491928) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426781003847) (lf 8264952088618760306734) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 1153059502846640142) (lf 16577896691) (lf 16577896691))) (node (node (lf 4362330141) (lf 918821190502998046) (lf 8707745986390446866446) (lf 4362330141)) (node (lf 4362575917) (lf 6641602571436743295004) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 139650057355316) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 138003205521456) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4765048839) (lf 3473717) (lf 1130538762373087342) (lf 4765048839)) (node (lf 57728185999397) (lf 918841539252813888) (lf 9445777892120896274470) (lf 57728185999397)) (node (lf 1646665) (lf 1144001175227056158) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 9372081008709192351820) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206178758790) (lf 3473761) (lf 7969822176946659196936) (lf 783713206178758790)) (node (lf 3288719405) (lf 17046683715) (lf 8707836089169320017990) (lf 3288719405)) (node (lf 12322920480632667160590) (lf 7822203208151649861676) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9224444023324234301610) (lf 1153059502443986952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963870386419810438) (lf 83568118751256) (lf 828739301008605196) (lf 963870386419810438)) (node (lf 35737953542185) (lf 8265006119719660945432) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650899) (lf 7822320302841473335342) (lf 16577650899) (lf 16577650899)) (node (lf 139104664330421) (lf 1071941933398343700) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6510092313) (lf 878297596123529256) (lf 7969822183543728963604) (lf 6510092313)) (node (lf 16980091053) (lf 98966515908636) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 12214452278) (lf 8389369933) (lf 8389369933)) (node (lf 70927023841345) (lf 1062950677531951160) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 8707493781512778776584) (lf 79791760605869319544422404)) (node (lf 828755251310133384) (lf 1144021520621748288) (lf 1044943972181000240) (lf 828755251310133384)) (node (lf 14564270279) (lf 9371720700947792756776) (lf 14564270279) (lf 14564270279)) (node (lf 15906676933) (lf 9371954912317672259668) (lf 15906676933) (lf 15906676933))) (node (node (lf 1728659) (lf 3244397) (lf 9002902895471056437256) (lf 1728659)) (node (lf 8929043885775664726162) (lf 6641539518842936737816) (lf 9076861052532334362712) (lf 8929043885775664726162)) (node (lf 1744981) (lf 7527136367765052981292) (lf 1744981) (lf 1744981)) (node (lf 139104127590605) (lf 1130522263121756172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14563877001) (lf 774704902311346204) (lf 8707745985290935238668) (lf 14563877001)) (node (lf 106115288703129) (lf 8265096191712208519192) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287234073) (lf 117659421818926) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310421687) (lf 1130522264732368932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414891845003001860) (lf 878307491996762156) (lf 882795691481890852) (lf 88255274414891845003001860)) (node (lf 70922862534705) (lf 7822338307344378200092) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510338127) (lf 7822338327135587500096) (lf 6510338127) (lf 6510338127)) (node (lf 3187075) (lf 1130534361507938372) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p37453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc99e5477893218d2a3ac3ab0fd61f5aa39c7950bbe02a43dd86e7055251c64968849921a2122a37c1ab01ee4cf2426c883109951b634886c0a8d70a2c16554698d0e086aa33c34d06920a02a32c51f0b99518e04b80baa8c31cfc3b1545f8e7e5176341876283730ea430a81b8a8b7228449488aca65f0b2c3cb932ea78b4f141b741fd83ca00cc15181fca8b34c84a2bc0f70261515604b80d8a8a7025c06a5443812e02fa3c7c79f0f3a1ff23c5c78b0c9a1e3a07fc19901fe1732a20c117288108fe358823e9603510c0ee8b00a8a3514457b81bd161551460e181cf1749513e0f081dd16c124fe49f944d83ba076c710493f96c207845c54877927e0e8c4418876a8970ceca24c93910cb247c43247cf8d521f3c3c4544783ba51160eb8af6a8872c040e18c66a88317c4988543f869a1e22a1ecb010386076c6274b019616072c5c54aeb839e076c5f941af832e06ba573caeb03b607240ea8ae695d750f457581bd160150f60e181cf17352d7e5af943b83c250e60eb8bf2a86f4f8c60b81cf171550d604b80bca86706740cb80bca863224c488c923122150be04b80d6a85b07c41478026a8574c841c1812aa8530ccc11254278032197aa12c69f2847105c2265421882e017c227541f906a244e4848912a83b0bd41dc541b83de1ab432f541981ba2032a0bc0ff0aa213f2a0ac923101d216648c8858a8271afca08c223281f0374477485592422152a06c89112422032a05c017003a035aa04c28d05a5501e7f283031ec550162889403925622e648f88b8a803107424993ff808611029fec65f0f421d142e653fb87ce10129fcc3c10f594fde20a842aa7eb105c22553f3924222429f8c33319394fbe0f281fc8f5b1e543d653ed80c602323a0c7a10e8217329f5c3030cd200dc0ff53e98cce11b4360486b86d620ec490886aa7cf1d7c3dc53e581ee04b2062c61b0fad0306060800d01891e163cf86170f0a1f523aac75b0eaa197a3ddc3cb0dce1ec22d4c79f0c261fcc3ea86a907aa17a43dd86d3026912ee30993e4896f12dc2d484baa7cb1e7c3f987d6904b201c41253e383ba075c0e58ae696bf4f8c57a81d516bd4f8e0e781db17e14f862f987ba826b1e743dc87bb0e7e19f432f412f825e003c09a409583da0104342831f04ee0862049c0950016024a9efc04d08794f7636c84aaa7b7026c25f80be88bb01c422e53d99266236222ec41f0ace1abc22e53d78cf210ea9eac1ef068a09cc11e53b58d1a1b0a58ec66903f92c4e589870d163914a620f93b48a3b147429485cca7a70d349dd53d18e7e4ec61a4878c800f001c00093b0a79f0bf41dc53cd809a04c2436c83110d94f2e1ed83df04354f2649088eea62b4c5460280a917994f1e07b815a8fb31e7c3ec53c591ea21be484886e88af107c22b53c3883a07b40278026a78313d42e6410b851a0aca002c0050002042a48ac8ef1207248448148039006245279bcf391e6e17329dfc83111e14ef6343804f087d205e46b888c8217042c40b85829063248c41853bb8e7e1e3222bc55708fe115a9dcc481276f1a949d653b58aae11fc22d53b381f20ee241cc0f700960c8c0984805900a20e2050c19d01414ec633386c126de10b2465c90911954ebe20f8456a75b107c22c53ab8d564ea635982d4a74b107c9d25333874e0b5a413c4dd1012209a457d333115d4e9e3cf823f0d5a1ac43ec53a58d6611629d1c6b104794e860f7823ea73f03dc0aa53178bd64c5a9cec3dd035922ae455893511b104860938117004d044e0898121004d06b62f881aca73717b42985399883e11729cbc38326c14e5620f86b308b94dfe0cb937ea72707bc359823ea7230f4c207538f8fd21fc4711538d87aa103a9c5c5f1023a14e29bec19726f94e2649a88aa9033242440c48ff923223fa9bac73f0ec1205e9ba8816928324644a053878f3a1eea9c2c923110d4e0e359823c917b24d445e4809901222ba423c929108d4e0649388da918b238c4624807900e2302434c8c511c621a29b5c19726d54dfe2fa937d87a606ba9bdc88d11ae20da9bcc3d126a94dde2c1888726eb248c46453198bea4c629b5c5f726d51f4e3cf87d2a6e7001c000866708564dc6360936f910e248c478536d8332067406b536b87c206ba9b4c85d123e24aa9b3c28d05a94d963208788a6c71aa43c4536187a210229afc38308114d761bf931ea6b7034407b80d3004d4d6605a81aea6af07c40f983b8a6ab0a3415c5353874e0b5299cc79526714d46030808f001a035a99dc3e526754d3e9a18404a69b034c0dc485b9252216a9a5c421084617329a4c4f30a8d4d1e17a9345851a0f5c1dc5343924e21f29a0c3d9267f046c9884aed83b60754576533d835e06ac1ec8130a6770bbc19d53398bc61eba99bc12303154cd6341844091cf20bc06ec9211075036e06d801501b9220649f84051017202c44048539016214a3ffc7ff11ce18fa997d32f0f954cce486893aa6630b2c997c93b109f2434427532d81ee009a995c19903714ca627a8532924f24a4493532780c2035a992c93d1053238c4144933926a24ca991c5a909c14c861be931f879e102298ec3d705694c6e31f88ef1242239a98cc19701724c5e1ee81aea62b02940538d1e835b065c08e81aca627194c3258141027e1e32988c19703594c3e36f83b30b99) (ReplayFast.packedGroup 6 0x4c3a486c41d2a512426233950091d7079458e47bb8f2a1eea471c79d27cd16a62d484ba91c31fbc9c748d78bea4d623d9c7950f6507ee0f281fa8403079410041f983ca07e20ffc1e503fd068e0c781a288531054214442f882a10ba46ac353267506d60c881b4844f079c113444f882e113a111c1e7044508860f382208f9b1e5c3e647c98f2e1f223e3c7970f8d1ebe3ca87ae88a3105c22847b18f2a1ec23e5c7970f95220e236951e9057220c415482191062082458c8e311c1229e47188b090f3238c453481390f2204a004c8d70011233646b88cc912f235c44b48a5921a229244ec90d11392056486881490bb247c42e4801925220021d1c9290745228649488a090e724d44394861926a2182469c90912852346484891a905b2464416473d921e1cf231fc8eb0c7d16be46985ae919f23542d74873919e16ba400c8d10b5d0e8e43983a28013200400454db832e536aa72c05d29c952060c49480a95f017ca5754c788d2531a197c41f065d51a60f6946883fb19b40fe54178846505aa12c05f284951d63099474a7bb10849ee53e18f3a4f829f5c25f27d54f7e20e93de88af01c422b53cb83da4f2a9ebc41d27ad4ce60388528a62f065c98b47498f421d2214ac1f105291f463cf87d08fab1e7c3ea47d78f3e1f5a11dc1ef047508e60f782388957108425541a9832e06a20d5c197035506c60cb81b0843707b410d421983da086210bc1ed042d08de0f78236887b107421e4443883a110a36fc7a30dbd1ee63ce87b88f6f1e743db47b58f3a1ed222dc41f08b50bfe0f982fe89fb108c27e421583da08523dec79d0f790f361e69338887f107421f443b883a10ea9d1c06f2745159e3578566a7ab01bc9ea40c58f3e03129c9c07327254ef620e93bcaa53131c21f5527875a0d3a225c691082e527c2255525826e009aa91c30128f51136236844c857b09c4a8442258d26079ca078224856f0adc1d382bcaa4311f49d6549388da524aa8fc039292524861278920a997019ca45c6ab27594f26243841f0aaa522a41dc69110764f24a3648758cfe532a40fc81f0746238c43a551d860204c2a09c06504e252f2422c8791089504613286be912316cc2b4483b83ce105c41d8891044a113c9e2c3310a76056a491c24f03ce4ed416194109243079c1619412910f010c249948c889b00e49f4936f292510b69e286bc885700e420b88f111de248c4908887112210ac216844f089a14342818605094623062d788c10a8d546e1299429281f503c3605519801a03629d1c1ef069a4e8aa3cc5f528f152f60f794bcaa2f236c45bc929116d524e20a86672925545629e8e38a8cb1ac41a393baa72b01cc9ca452b8a565192a89c4150859544633286c0aa1f079c11254a983ce539416394a8847f01bc0f7834d047d54260f79508aa1b00b40b5807ea933079ca4c550b8a4a061c2d1538383de0d1c9c148c19182247c4695509868a4e0aa83c06d2731541633395038d1a1afaa80c66528d952f635894bca9ff4dbca3654f1830653c22adc5610ab523b6422863f10f223b2242c0710909146e28d85cc8acf107c038856708b553f63528459883e019c22c54fb8af22e0247ec92311f953e6337850f0ea521ae128833310d650a2483c919120d53de150866b0962534aa7ac01d01bd53ce0c294f1807e0242a77c5230b45242e388884510f2242aa56c6790a4a52b2438c93510e20e8aa76c7f1081d53ae0b585090b0553a61eb832ca9cf1cfc3c354e58d2e1364a1154e3830a538601f808c918f224449088c70b05537e20f86a509121162a6ec1ef270514e601f808a8a6b14d42d98538a9af017ca6b4441883a1102a6dc5f10355215642a883aa9871254a6154d98692056aa65c41d0092532a18dc38f062b0c6c18a83b8a9af529ca51942983ce50a2a6ac2c3191523264438507124623242c354d38da21bb2a68c7470771520e29d878a890b1a9420f84852905533e3278651004d533615f80d8a947528c44b54cb899a10fa2adc55b0b9953264918887292d531e02c94a6a98b1d0c1dc48e9924623a431f423d83de08f2446c0310a0a525c3a888039006223248bc921122d530e33c86cea9831e9c74954bf83ce015ca14c69d285152f61a3823ca9771054018842ca97305e49e354b78f82334aa56c41d2959158e2b185cca96b0a4c1dc5415a82a221aa59c14716d152c60189496a95b0134a5654af83ce1a7c11253d58d4e4f52a56c491088152ae15f80dea953225ca518222a94f105c34d853d089d52960c4809291f323e442254a391ae210aa4ec897293a1aeaa50c6630d81154e35487910ca61c822a8c5530aa21732a4fd49b0d81527646b88f6a9374fcc47754998586088aa4bc4150cde141421653ff883e11f49ff549580e64e92a49c50708595006341852328014cd620e933491f321e447c86bca92351b402c948f91ee01fc408c8d7102152360bf80630121522e357806708b5522601e9442a90f19dc36753eb83ca4faaa42c76105f21d92a41c55708b550660f382510446506403f4455883e1152a40c27d093a024a197c06d08b10cae19783a506554e0e0399382999b04742f8853282bb05743f187e119a9057666687df199d05660ae801702b151fe0f68047042951f65a583651b2951ee07b812a8ed71d3c60847658ed619143b25479803a)) (q (ReplayFast.packedGroup 6 0x124e96d9401261110ae086842b25b6124cac2442ba0aa498402f8693252e092c086856b20a6415c333846328da10ac0bf8063107603dc8f55055821a1264acd810d29e609b491a9055060a0c0c98491eb007e06142939456a0b322e42d75055a0aa4c1ca79826d246a19a482c95a323d54166a79826d246a4a5c82a930704ca416403293eb106a21bcad2808ca9e74a5c82a930704ca566c032810d29e647ac64b830706064c2491a8041274b1a1410c50598086010496d93a524694156acd8065021a4a5c82c9055093a09d4ac486a729e648d4a4391eb04ae4c241848c96ab370434acf959b260e127413a86a7290d566e086959f28024b6c1808065252e099433393a5246a0104136959b25da118ca3688f510de5694ad08090ab4b4a5c0b083fd06dd4e96333806525fe56949d2559f86020d44984959f246a0cac33895a2a74b4e9497655a380ca043491a929704ae568c13a93072b4a538a97fc03b08c64bfc0ff55a5821a117c243849325da4b6ca36803b2b0f561c47855a3821a53ccad0c4990219567e136804100ca043424c808eab3b1264a46559b84da0104243948cab2f19049d6559187ae4d52ac4c27b00820194aca557b8cf6085a9e2c83111e21afa97fc83111e251b240cc8f70d85201601d86732b520c0c447880503fd18de13e8090821b4bfc94b959d25da565cacf9235021a00a4021803f007a4b6c8f591a108c2141c14e9598821b4bfcace92ed2b3e55ec9839297021a117c23095a725b5043697f959d25da567cabd9307246a565c0319297278a18dc33086730ce24b6c98484952b464cd40469539088247ac0b0926109fe00dc02f958903f220bc41a80dd1032551408691cf034255cc04b91a0ab130a74ac453c5aaf64c1c91a959700c6566cad593c525b603dc01d91eb2b52223c40281ff2b420c0cac8808aab3755ec98392352b2e4a5c18095a502c205dc0be91eb257200dc1fe959b03fd56be437836eab5b017c34f9498ab53141ca8955a580c6126c04653c5ab2e018cad4883d112656ac96d803b2b4a223c40281ff2b42022c13a926100be1a7ca5793c5089d56860bb817d2b4156ae94b84952b4f19e4ad355a9ab2e018c9c288312b4a4b6c24a95a3011a07fc0bb803723d5569601d951309fe141c8f581770261568e03184952b06023413e81772b434ae418191eaaaf748d4acb80630d22119c33495a32af64ae436088f1270a20c49f591eb02ee03dc046951d2b41568e94b8029008600fc01e92db23d64684283829d2b4555ee0be866900c6562c046827124c2017c23386912b2e018c247883b25b603dcabd559fab3a4bb497f959f260e1a4402095a52b5209b493055a98082119cacb806300be56a48f5817701ee023441d848f0cce4b6aad4c0410d22565c94b844d25b61a1c24795a7921a03c48d055a5ab2e018c047808b02ee47ac22695a1891e4b6aacfc04100c609ec24d808eab2f018c94b905920aa0904acf92350082562c95c82650496565aacfc25b0486095c983926127aa4ae2acec06325fe4a5cace80290086010401f803d25b648d48f591a10a0e0a74ad0829d2b3e568e12d846d2b31568694b845f0912566412d9306ab3b018c97f92972b3a0904047958b09124ae41329306ab3b120c031959d2b3f4edc983559d80c602340be817723d6023cace926120b2415435b86930502113496d8687277a11042f684bd2a66158e2ae8562ab3b018c35984832759566e436836eab3319cc9f7937b2a25565e98392612b2b1a9c33d9347847a08ec10c9347042d564e3438218ab2309f495c558f8086123c047558d8d0e085aac5c06302fa022aac4c90d234156160319584a9fb53f49765587906207faa6fc06729bd5616021817f0119560e0218495011d56062938130aaff046c1ec957d8bea4c42abdc44d23d5547601d951303fe13fca8e55798d260954111557790c60ceaabac05704aa5432aa6c0dd2ae652bc00e954caae71a7c02f957181ba533411153e785a21ab49d0452185a24f9a28dc5210a354f4e35893d2aacb0de420442af855e1b5cab2556f85ea0c92ab6c2930cbd55ae9b786c2aad323c435d55678db6559604c8294aac74dbc35d556189fe1682aafc52f026155762fa953caab7232c44a553ba94e14f4a9d55598bd21ed21a1c34302b523264648882aaaf1aac9cc55558bca14c2aa9c6912846199ca4f55518c364caaaa7c4ad08515536198815aaa9719bca895549aa1e528c22755478cce2482aa2c2c10445550e02195418cf210faa9fc6a30d9d54f61e99310aa7722544658584aa7309d4032808ea9cf1a8ca735411a822484c8f8824f23f954de2fa81aa8d8b10fc21e86830a651b0e36286370d8554d647786baa66b14b499a553380ce4ebaa98c4a9014154be7bd8f7d0b9954b6a8f8667007223c49c29512aa571a44a11552980b60b043498222aa3f199c35f551ba94652baa54c6650d89524633f843ea8e71fec208546f8c2a4caaa1fc3310f2150662f581aaa8235044902824b23e95046129826523dd4f9e356823aa74f1acc22d538f8d4a116a9acc6b1287d4cf603093ac911b11bc446533b80ae5062987c46b29212c760cb946e9287065c99e49218d26248249ac6632821248e349892292531a4ca8d491f8d2e52a2435c05710d5246e1e59472923307bc9d3490f8f46) (q (ReplayFast.packedGroup 6 0x1374b47c80911854cbe16f83f50e1a4cba1c9c6f9099d0aae05a81b0854f0aac1c982a6acf31634b3c4b9b83ae072c5cd568d8daa12aab45c3e10f7157862ef95e12c9559262fb9648ac4717dcb115689877e0b74b415231a15e48c412a91f6ad0f1a1410d56738bee59cab42c11d29b559661ec96588f77174cb0287baad070a2c1545677850e59dc13f568189e621cab3fc7ef2cfb1c6c3eb567b8a0a38dab3cc11d0a61549e114952705a959de33d821aaceb17ac9a056738236588e1f09310ac2b0f849b584cb27c1584e62a962318aa58541e99612ace30dfca39566f8fe65982b2ac5e92ca94cc638693310f99585662a96150ff6103a11cc6b1047159b605181a892370a2c16f891aacd71fecaf6566987a65592b33c03f011d59961ea9386acc70f543fc840ea64b183c1fb8777264958b62f583d326221fcc309962d081959861e7965f86fe1032b2ec06b046d58feb1f892aacb7184c31a5659823606a2b2bc681042d214e165885309c120861e495f10e9e2084498964aacab1fe49c356538e8a13f2b28c3cf081d4c963e69325036957a62f295e8ac9f04040d4564d84520b52b25c6e70bbe1ecab24c3e1270d591e2ef87baac031bd49ed9600ac8b0f840d65643894612e2b20c5270b4558fe45c8514ac7b1bdc378865eac770fac3e45639878e1d3c3d7563786ee1022b0fc3df2c3d21a69a787ae867721a419d5635abca12cab19d4490f9158be2f5962eac63184c3f58634ac5f4c5c9888045015a043c013562d830e18d2afec3c72bfa1ebab0fc5e92c3d58ae341843eac531ab411c56278bd64c42b12c71b05aa01ac16b5623839237e2b10c2472479587e3fa9606ac3b249c3d7561b856658663408218ac2f1fb42074dcd8e1a373219cc21f067158560e58e3eac2706f45fc56118c22164431a560f89461382b06c06b004d582e3fd960987a2103a433c84f10cd581e37d9386ac0b24bc458862490ef1e5c3bb82ef10ed22ce35784549057033c306870d09c222cc41581b4ac07182c25188aeac031d043b355ff8e1a1f2a413c60d088e209c0da55fda6d20c32457c7cb115e1382afdc32d075a0ad2afcc129262157de45c851090ef21dc3e655f58bd654f2af9c7770f9157a630895e8abe30f0c2ec80ab034704240d155ef8bca18d2af6c383082157ae3f99390abcf579c0d155e98b1218d2429c8531165579e452881c918b231449e55e590f224baaf1c4ab0b99578649688a50971577e1b8931eabbb149c3b255db80960852aecc22905a5575e2f5937cabab17ac0d755d380e24ebaae8c3790819503602b84690d3e01fca06844eab9f141c2c388cb0072222cad4537782da141c01c93772a255736020821690db4984182886cab0303dc0bd80452b014dee01d926126f6525a0d3c0450266065c0d385cca65b01a499655cb8d3e088a9f3c06b27cd53d603494f502bd572602280beaa1b01b4a455415805a5434a0a9492aa97143caa555498a760cc4aa4452180d61482ae3c81111ee1a4c36055c587a61022ae1c047042d567e343959ea60f012c983551d8ce65472ae0c619265556fe3a182feab7b01bc1a2823cab77012c3428323043156e645f8542ab6f012421e55b5898e122c9de55b38cd24c22221c687009e110aad8c81110311b6e36d8294ab5700c403f55a78ca6190c3b355a58cd21a349e29308ab4703dc18e8130ab4309aca8444798aae11e49d3559f809e1102acdc2c72af1562623b890ca52f199cac451198a4a4f7a048c091223203cc94b55958cf212344865335809a4cd2486c04912195626a8993f72ae3176427994fd8972529645288cea93309bcaca548d8a764e629b8c69929314c1e13c867b25db0c7410c5261860a498296dc071276d4ae633993f688571a9421552618ce207fa91ac17100fd129e25386de90db21b41b551eb80d255ca8e7c5072b31415633c84910d9d414e33d86ce88571204197410d8d6608ea048c10d0932024412093710219024682a803d021a10ac95c818901224bb403384870119024682a803d021a10ac95c818920a61a4434f930724c2127413e80650121414e086842b2572414ca409306a0a7415401e810d08564ae40c49297291a0054032806124c2473ca94883d106212640498277246a414c23192db098e10f405f8525052e47ac01b88eaa0a74a5c829948d00ca498403091cf281e54a2a46d055007a043421592b90312568404653edaa3202328d0c4990125415608684992342043482a93718856529495c505588564ae494b824104ee09f41389235260e49843348693261220bc06e9529239e043424c957108ae4bb2249c17f27d912169b893f68857043482a926108564c1c24e84850d3e53f2242c49309094c26019829d27dd124e0869309246a19c43398492a61310ac983948d021912162159307252e4154930824b021a05fc24292ed00be56248e79545107a20c4acd92db291a48d4acf803b23d607fc01f80f706020c1409885272611567e01c830303fd523624e804104f65232acdc42b260e4a5c82a926104960434a0094ad110e4c248f5827b060e48d401b81feab1310ac983810d090a4bb424e929720aa4984125957180be018c086817f252e02340068029008200f491a91a1053a4fbca79d571105d10ae086842b25da415e24385572a65414e08686670cca) (ReplayFast.packedGroup 6 0x10c12089831eee12c466d82c3135a3daa4c1c2410086096c1218a0109623fd44c18f9894030b8466d49f5940e172c2dc8f0b1f1228045028ed30086133c7fe84b118f2096c12189f4940b280478585cb032e16e412c8ba9140a3d7c02684cf1ffa12c463c4a0583423c2a500c66d1e1609040fe8837102e28040218ed30b9617042dc85c7033a066407480df1e6d280678580290b96065c2dc84cf1ffa12c45e2842f01de3b4c01f80851ebe0414593463988f60ea41d982b90b96066c0cb85b9033a4f0c02584cf0c723ff47858f5f09620a840d08bc493eb3ea481f89838d4e08ea31cc5b90b9606740cd93c3099e11ec02083a907660ae431c96ad033a066415089830962336c4d680df140126b666d85c104761ac43ec8d230e1a345a31cc04b008206740cd93c300520824b568639130703bc75f46398542065c258866b29ee336c5e28ce912020b0c40b93f7085e04247a18ead04de11c47ab44af81d23b8223dc3a907660ae42e5819b0b72067423d84af03da07d49e18639140a009c267841f135a260c15096b31e163bd477c8ee92d620b541618f0104f61b3475284651441260e2dc85cb099e0ecc0cb8f0720965b0c16a8fa50586288c0558982935b0ea41d982b9095e06740cd81ed004e191c10d8639032e06644d696b9130112be23d83a907660ae40cd819d095e28d450389f505aa07bc50a802693eb281c0ce819913ea282482582c501aa3cd2504c9f5033a066406f819b033a28040f78027083a2822750c2c501be3b82503ca072d5e3c1a51ac4af08f60ea41d982b90b96066c2dc819d099e107401381ef05aa26a450089f5140e28d47834a07853a0a847c24a0194020b141608fa89403172c2e085b90b8e3c7c1618f36935306740cc80de895f11ec1d483b30572172c0cd85b9033a06647e28eed1f923dbc50082a3099e107401381ef05aa3e4c4fa82c701be3c8a23dc3a907660ae42e5819b0b7206740cc84af1f8a3bb45028f6f05462804267841d004e07bc32889a91f263a84120847b03fa3ee4417869f00be037411182bf01be281c0678f229d4307bc7c989d904921ca47e04a019ede0a8c0cd819d140212c47da841d004e07bc3248f93087e123c2468eb90506091c4ec4a059dda3f141d483b30572172c0cd81970b7206740f693c3004e133c7da84b1140a02944c64a359dd23b8477282c1053e27d231cc19b033a3a82257c4af07520ecc15c96b50336067431c829f05423b940f68027054206740cd829f1dca4f0c2dc85cb099e3ba41d9936d05a63b8451a82c10dce288a51acee907660ea42dc82d31dc20b04395938714693a8610b81ed0c8e009a31cc3a907660ae4b5a84af0c7216e42e584cf26da3a82b5cd321037e27fa500c19b033a280450280269d430ecc0cd819d03320b4c4fa8a09004e281c4d48ea1140128260cc8a09140a26b4750c0cf1e5212c4770463987520ecc15c96b50336067420e93c3004e3a8431c54aba956090c12c8eb4a9573dac1268eb09d431234247828313b227de4fb825b049e3daa4fbcf8104863e8231cc3a907660ae40ce819b083a009c25796b51d4252ac31c8ee926da5a8c4fb8ee0a957096c12187291f413a860ce819b27863dac9b6819d0336107401393c32d463c744fbc2c113e918e60ce819b083a009c324843f095a06644d48a070cda07f4419883111fe23c4394936d2d4627d406786ed1e6218e435e44af87520ecc15c96b5033606747838fa5095e009c0f686511f0a0a7412189d91d423fe423d901513ee20f441895b32d7d11ee9d6847d08f60a0a750c3a907660ae40f68f851e0e0a740cb897d0b9616e421284cf014e28024fbc19d03321a7c02f89f6895f0ea41d982b92d6a3e947838705033a066420e841f1ff2405401a869f00be12bc7c2829d0ce6090c9f78ea1105d12be3238217095e40ec13d96c09d4303744fbd545295512be1208fa5083e405402f869f083a3fe401a8ea1076606340cb84630cce5ae440b88972a264fdca11844f0bb212bc2798605100222b427080c705820b4c4c180ab13ed5ae602f869f033a066442195292957088ca558f34ad6b172c0cd85b9033a07bc013841d0c8e133cb5c8f072d6a3e1410b96c384da5b060778ecead6b065c14e96b4ad7f1ca481d56b98b72172c20e84cf083e5acc14f866d140a5ae477a8ef900761ca4780869108c65af612d96bba78a23aab5cc41d006612c4b5c87291fe95ae614f841f083a3fb4336869104b623acb5bc83111e21af2b59c647083e10740cb96b305425ad650280a713015ace0cd81971dea3be4772866b042e0904135826d04de3bc47528f01006211c402c86910d7e23c447b93851022544c03f84ff02c205a40968ee2ad633c2c783866307520ecc15c8eed0336067477482d5058627d414f8ee503da4f0c0138ef5083e3be402f8463124127d60cd819d13ee27d401356af853e3b92b56c0411d4a5aae0ce819901d2035c77048e38bde0f6c47148c78a7a231ca534b9b83c22e6ab54c22906f60a1ab53c67f0cfa14ba35ac22d0d6921fe432887ead4b1b642e656a383e207bc16956a18be2027c04b85cd075606bab4fd36b008a588ab4ec14b02a2009ab4dc4f50b1614c2b4cc29105ad5a5e2e99642ad2b1bd4377865e8ebb1d5c3ae865ea65f0a2c066932ead2719343208766ad23)))) (q (q (ReplayFast.packedGroup 6 0x123481d845f00fe203406e806900de3cd47d295291f8933a67528f85009e28842478ecf005611dc80a8059091640ac246903b08be066c0cb8f6b1e0201fc40888f71212413c2968ce89e031a1c0278a21091e3b3c246903b048209a478082189ed7013c510848f1d9e122c815819b032e05840ba812b1e030c747ef4ea59442123c767802b1d4a3d6c0268a21091e3b3c0158ea51eb6123481d82610cd211dc80a848b2056065c780904f121223c4987883102c2548c0ff4f019d4a3d6c510848f1d9e123481d82610cd211dc80a819b032e14b40968161261d3a96510848f1d9e123481d82610cd211dc80a848b205605ac9874a2194423a940348f349d4b3a947fc8ef901c63c1a752c1992c263a947678465202a28840368f351dc703a47e24ea59442018479a80eb1f89288651080d4921f1a0c4874a219dc640ec0cc8ef91ff2288401e8ecf08e2584a510cee320763c0480a948b20961a3420f8ef91ff2199c0cd8197033a288405d8ee1004e0cbc14b8fa503da3cd47c2805b058e00ec1248ea49eaf239c9f74f019dc640ec0cc8f012c253be60248ef89e0311ac2318ecf1ff200f477cc4c728653bd61d983a9032e067405e80c1008e0ad2774c46528453b8e7718ecf277240540cc897b2b2a3fe423296129dc73b8c06a8ee5807a023a771c3b30752065c0ce827b12f60ad401e80ba9dc3066c0ce81ef00e6009a752cf6b27dd323651093ac978b198c12a86be821b01cc0864a27944e3e4c1338fa0944f093412a8fc09413131415c49f790e223624d4c97b13523bb407680e31d72018479149a981e603c40758ea500c23b824bdc901135203544ec897b0112065c0cc8ae701aa0ea44eec731081d26a664689dd135203c47fe49dd8332584c06a83b312021c944ec897b191a0b5c16a80df04ea03c477a8f0108c63be24edc9dd13b6118c236900c93bb3fb47fa84671fe1276e7ab901093b319fc021848f178925ee5048c8d07660ea44bd81ed03de0acc4fb89d913b60a749b681ef1dd25a8c77082c113b9276e0cb897903da0294772497b920232344bd804113b603c477249db920225ec1d483b300820acc5138fa9007e32344ed829d1dc5276e51383a9076624044bd8041056600fc4ed8c8d032e06647b98ef51fb6021cb0984631df2522c06f8ffd81d63b827edcef50b72171c04984990a623bf40b38507162d3ea60cb8199183e06f45d44f73853a3dca513c90112f601044ed8c8d04b63b940788c8c92f728244808c8d0336065c0ce8199004e191c4bd808b05d2289c4c381bd13753e262828ab8944f28841d4935d2aca086411e89f692f706644d38197037a25ea4edc90113b63e2451349db94123c0464683b3075207b400881ef05663e044fb829d13b5289e06a8725144d3d5e2309026944f28247808901191a0354513936d141240fc64683b305ae3cc41628a09207e3c044808c8d07660ea44d4810d04763cc48088a2109b201041598f81053a3372513d03f1fea0ecc0cd85b90b8e06747d082d505863ea44fb824b0d02010410c8fdb004e025418e90430a6e3d5c2878a269f53066c0cb819d1756277c013803f03423d5a7ccc47d2a193e260cd819d083a010c01349cd92ce265c0dd89cc93b7066c0ce89d913b6009a7b9c1a11751243e245890e9ed7239c1114f5f9ebe11a42328ff09ebf3fb4237900c9e17117ca458f4308e611c42358f0a9e873b0c2318ebe81bf0ecc0ce819901be4ea41974f1380aa4ce47964f0b9fe227ec7f6490f8a4610ea480c90f191a24047524ef180be2482750c25b2b65243e4878c8c9a4701642274ce9864604ca66dc6d328353236776936d1919335e34786c0991b038c7914c2b8cfe122c5e2c4c5087d288e02c825d144528d61288a2382ea01fa510c19b033a533a446c66f1119282639780d4940f36f4502c7df1b7d28061998c8c88f714f4a0640d588f603547768a011f6a010c5024a0181aa3bb47e2847b14020a8c7b78041140b03b475c4a018b72172c21284cf01aa3bb47e284b107520ecc15c8d1e81ab035478380e526da3cd24fdc47f291527d69b68f1a92034db40728ea881ab11ec06a890f01e200a47528043008200fc77a8a071dca3b8c480866b04b623ac41b8831102e23c4a498efd0932522c77c89ad88c651b24c1c45f0d85243e07796aa92031ca4780470ba6da3cc234ac19d03320b4406f46399202205c9fb44af9062215a06ac3b301aa4db416b43af833606640b081691ee60d140aa40d5875e03540ce819901ca12bc06f8ea8895f03bc1d7c0d507520ecc15c847b0c7227d450385b90b82172c2e3890f00523b94752866d04b24fbc41780dd13060ebc774847980ae4dc21d7c6d11dca19b4014825927de20c4478882f03ca004400984791e021a9c13993a1075e3bd420a84af0ffe1cdc365865e895f1a5c77c842b095d0ebe7788ee503ca004400983a9075e013433c8ee3064a197c181873713f6335c3ff86950e163c4c3bf8cf288f31a3435f847108d611cc77a8ef908f23bf24c1c3a907660ae40ce81991d4231c206ac3a907660ae423d863913ea281c06a8197033226a477082c5177a06f461540d58b72172c23d8043099e0ea41d982b90c7227d4503819d0332260c4d681fd106623fca7b80e501aa3ca24d6c043033a06647bb84b119b60b1406a8f1c9307) (ReplayFast.packedGroup 6 0x56a21a1c0fd06851e6602d95448e7b1e6439e4f2387e23c8a646c06719193fe601d92b89feb017cae54ff18bb658e27f6c46f29613f2601c954a9f8b0f2cb254fc18be257e27dec5e92c613ee62ac93d29f6b093ca9448d7832e235a7d4c19926990e661e981ac862f1a041cc40f9862e03e27c9c04f2b193dee1ea96549eef17dcb454f73892a550a7adc073274d3d3e02794689e8f0314765813f0d521e327a1c6150b2e18d279bc1af2d3e02fa796d311035e025c0904f2987b6048c3af83289e47181caf94f1f8c261f5278ec3dd2c5d3c6e789865f0f420be49a24f13845a1c649b34f0b8fe21f5a77eceff1dfa173277cd35308153b863fb938c9da715b49a44ecb8c361f52761d32b2c253ae61d683a504060ad275ac2d505ae025cb064eb18dfa0ae2380c70127c13ab638d87d28733011c158821a867f00c4333930f0d22199ca36803111e223bc9c293f32a2615c4691433d867e0e6419e4ea98da21c3a3cdc7990f361ffa1cbc397072a233a752c60509e65a442a24e9d805e19a498740f981f256fa74bc0572af135763339563296132362418ee4944f4e14418951c944b198c35d4a2180c603dc0bb815a93f746a48d58247210d247e64382e3195513560cd819d09a9172e2aa878a8b8f0c240ff45b98ede23a21d7c00b2759037ea07822280ab323406a83b300aa1c9416b405581aa1cbc2e581ef075e01542e38c8d1d52037c7638eb91352288406a8ecb144e3b4c162868d123e3b0c20f8ee10b72011475f844d1d59247e0cd819d088a119c26c8a251aba009c024849e8b9701542e38c8d1d52037c7638a2101aa3ad402d89fb1d86172c7658467123e1c9476949fb9d6a26a475c85b90e4a3afc76989fb0cce11b449043af875e26a2646c9a91fea0352385c38304fd037e06f870b00ce121c7528c8c99d3023404781890501037e385847f01bd27ee3978eca81bf01544d480d51d721c2c674800b13f6037c0758ea88e17015406a81990e163a5c2e389a910ea3d0cb0945c79d4a171a74bc5cb00aa03547658ea51ee527d602f891e8e17117c2e5805501aa1c2c24c89a91d723b0c7658eb500be3be43928ebf2a8e3b4a385c0d50e1601947ad470b88be172c02a8a2101aa065c4d48ec31d961a4477c84cb19d23afc06080472a3e0a5c75888f110621a5601d867327dd172e39780d48b831bf405e405581aa1cbc02a418d8036509a02ac07501aa26a402a845f10ea3f140c6846b08e23fb47f8800b1e16037c2e0418d80aa26a406a845f10ea3f14674800b0319171e7f889a889ab07b4023802680ab01540798fc0831b03a43854055935201d406a818d083e01540148031005e00b477085b909a901564d4818d00aa0ebc06a85b926da3ed42e0c0e91e5116e633f9588875f0ebc06a40559352035402a83af801633a202ac0d50e4a0154333818d135201d451083b305aa0ebc7c98fc900ae3fc402280471e8e0a0ca0a8fbd08fe037c7d48c84875f4db40748f1f0b72015c4904055831a107c4d480731dc201141d780e900aa27d21d7c07326da039c791405580aa107c77080470d6601cc3338a2101d216e42e0868d11e223dca9688311022141c1d7807f26da3c4a02ac41f1dc2011c02280730d2a171c51080d5032e132c4fd80c1052e172c02a80e9282a3ef22e5cf1d239e3cb22e3cf4701d23c6a2e0d5050b73172c2e085b90b8e4db479b43af875e041c0ff44d59eee3d3c3408f6b0562086c18e8286831b289c4d480d51d2e3ee47e4805919d200a43488e9d0146288406a818d032e01240238fb51ede132c060829711d620bc41b93f3102e508c22784d509a24a5a74bc0d50b9617042dc85c701d23dec74b8f371feb3fd46744e978d22288406a81971d2e132ca1980c10052012402382971eee19a4b5d4e978d2201640518a21031a066401895050cce23c4477938527e64fdca11844f095a13542689433252e002ca178e969ef7288406a81972032132c6748ef9018200a40238fed052e3deca8293bf11d53fd6005936c9fe333a406a4fdf895a3f6e33393f69f8b3f042388fb49f530b1c7914f8188ee3cc626293bc944f1c9406a4a2181aa09043978a211f023dac4bd8a2700d63cc27c0cf811f8209847b74f8184ce09647c04a218e5e288412089a91d723b2c7b5825b1d613cc63978fa904ce03a47984fa98e5e09047e082611ede26a47b5c0471ed53e96a558f931ede091c75c4fa192261d4a401c80329f13e160bb808a944328840058f7399d226a27b5c6810562085a783c19703323c1a7adc97b007a33a279ac49b0d9d3c1e78089bb03aa25da780c1bd0392261a771c19703322e6a674c4cb28652886771824119d2021c0cb819d144225ea674cce9011d3b8e031824112f63b3e01e808a9d4b002c674c03d12f52886a1986fd0175035651080d51f0a3a94767849b207633a412d8fc499d328847528ecf0906405424d903b19d23fe406a8f850ce6117ca7f8a211d4a3b3c2419015093640ec24c902b19d23fe406a8f850ce600ec22f819b032e544cad484ff1eb600fc099830125fd3a967718f3500d24db206acea50016011c06a4ea59442065c0ce84e9017a26a2674cce91df23c1a674ca21091e3b3c246903b19d2099c7e24ce99442123c767848b205633a47ad816b1d4a3e140ce819b278600ac23b901500b2)) (q (ReplayFast.packedGroup 6 0x303abbcc01702610c361de830caeef012c1595775816a06aa476c1e711da0882b4cd36b2d3e3cdca219698aee70124a215771a19e434423390cca7fb1abc9fe557b8b7a55ea1d1c28b07860e8abb7c70d2c1d1c061ef8700aedb081c15b576b840e0a02b6ac6cb2da95da600e801701b15d6e710975b1bcd5d9e17e834eaecb0bbc185576384524d9ab5fc1410f1552d60cc94b52d7e0ee2bb0c74f0bb6041cafe57238c0e5c8a607c107181d081610296f3810a0a22376d6f30dd95d7e0f681ef05015d7601e80bcaeb70d4c6dc4393883a1084b9f8392aeab0a04baa82868db71a9432f42cf859e1b6abacc37708215d5e16a83a708115d560209686a8970fc43bb944b1e455d4e3f89654aea3011cba7c67b043158a63208762847308e4b1487d8ab27013cac9574d8cee1d8aba5c00f002e022a9d2c04727495bb61ed96ed08195d263f49654a81b379c74787771d0d1c7638e940cad8b5d0cb6280beae8f1b341445745877e0aa2035c2d705aa01aca175743802a002c05f57418f164aeab9fc021002602eab9ec3db0ebe17bc3de573987b25ce2b9dc0632dc15c9eb93804106495ce608d95c32cb15ad6b5a8b8aae6f12dcaf29646ae6b3b643d38ed0aa630a44057953085370a6c3d657338cfa1c0ab98c6530c961e32b97c2e519515cb603782d8ae5707c40f782d4ae5349b48fe82a322bd5c9e192970b042d5c9611682d8ae471ddc3e654b58f4652d2b90c4f50b1617b4218852eae3f053c0a48026ae3b5c6c03782d2a99f1e84a67432b808a011c195571b85ae0b4c356823ca78317b49e05719879e53b2b8bc00b01b15bb6b768f768db7027436d571595ea01dc5da5713ad6e07fab88d7111d195bc62fb81972c925bc436980c4855717d41ec82aaae233a3cb87c7df1c415a461ec81252d2155169d483d9032e17d4abf88d7207e551497f55c3ae16570c192570da04e382ab85c3250d0a0ca2b84c07102b55c1e1fa80cd0e1a182c2518852a663182c99842a781521b9c153570585020a2403293a09f8b3f1472b5703807e04b2b80c5f30df21ef2b45c11f2d1551c63c6940e9f8b0f2c7e2947126d95bfe3578788adfb097c91e4295852a0ee2b7dd0b92146097c86056f98fe21032b7bc5c50b6e14c2b7ac61b26955b4635096d0addb0c84b115621adda4814b1090d0addb5bb412a826123dd22be30588aeade723fc47956f18f3a3b2c062861b0d525a82b77d0d92486091c90756eda14a092485b56b987ae083cb5c56c787ae083cb6356eb8b7a02b405056e984c6099c1269246adcf0a0439684108b83170415956e580d24caab71c3d7024a02cc0d456e181163b3c01f81a8adbf2494b6ec9331e455b6e1238ccaadb35b5c75e82651d995b5e75d8fb304d23f0ab6ac6c90cbd5b4e7d98f9504a23aeab68c6a30fb15b3e01e808ca74f17c49d356cd8d6201ac11d56cb8d461e22863d249218e09748fd56c9843e0d7485c486580c6056a19ec86506795b1e01e82b2ad8b003c0ad56c3a2ca433c07091b2ad83117c36056bf8f42197a95cc6f725715aee2ef8e56ad7302cc159471f8e361c7caa153498ae24d22b5ace3f0afa39ea3bac7710eea1ffca9a423780de08dab59c7bf0ff95ac6a0f87529233186c48c56af87821ebab56c45f0d755aae37082a8ad47046cb118e8cad434d2c09a569184120c92b45c20906551c7e38f82d52d131ac4a0753e18df24f82b3cc7050eda503aaffc60b2bfd597602485308b8716cc2e184ceacab1c6c062533f87ae596499f80ad016616c42db8fa905ee009aa92c13d2a49592e030808eac73031caa85631888e1372b17c18b2c1b018c0474ccd8b1a13d466655f9808e510a17bc19b05ee4d12abac0d32ae957ceb2395e527850aae09282aaa35f46bcb2e9238ab9756ccb2c55c9841e50d2ad9d32b012e524a2fcc5f90b9956a674385711cf5569604e9492ab371d841945599822a0494013558d914a590a9e9c6cd27a54f0e2ef86e7278555ee2549492923324640359550aaf30eb41d383b32a5155d60688026aadb03fc0ad555385f21d22401c8031f91552e19383290096085aaa3c48b099d21e617b802690970b7c14583cb0bbe1b9c054936d109621e4b218e0a9f8317d41ec8fc111ae4c447d4903f2a8b04540134c7b85d20b9c63d554385aa53fc16b5539a62257240d75529a6ae55b41dc4c4187d20f946205523808e55eaa8ec04728c553fe035823ca9f306bc98880452885533e17c83b8a9631914320878ca95723fc4195493a65651e603480d8a8d300740ad54278e8a197a14ac09d0529505621885990a690c4e18983b8a81f186c3ec540d8e3e197a796c5f11e594f4e1148089050d4f0e0549642a6db1b9c9b653b990925a2275cc2031d720c929d4c3d91f814e9e1eb8129017206c29b6c0a905514d4e15484b9269b21e4425532f82360f640d852ff87b24c4295cc3d704224a5e14682b48e2b1c5438c865e904f0fbc4134f4782823d1a19fc463067d35762398d5ca39f126ca9c4bc58d262f12827c1972d4128d602b8a34944711a4511504b8ce64bfa464c46d1191410e2319552a07f0034a3c4ed38bfa3b4a512c68d144940ee3328cd68b8f19c42e34ee980b23ba2815c4f52cf1409e305932e872717cc1c9501988e655d280ac25b2b49404602b959aa01b00ecacc4ffd8072) (q (ReplayFast.packedGroup 6 0x1ba447487a705e61dcc39e4b2598ee2f0c0ea81cf19fa0e0c5924bbd8d064ca25d4c4eb018213b4a4a8ba901e6458a5d4c4ed09d61cac39480c1175203cc63a80e7177a448a63ad17108d6457c20884011bf12ea60799166962313ac06090730e521cac27680eb20da2c445d4828905062ef61a293e697530904060907d20e603ac836950d20f21a448428403277a41dc231951f11de03749f98ba920e24f9c168826b027e10445ac81cf17792ea61208615043a3fd4a5792af050e0afc16f83310a7633f41c1946929252c4627580c109da41cc075906d2a1a41e4395908508061c9483f872920fa198c2909071049e017c588829f05be41bc06f93bd08c641da588cba918ee31d40e7846728e62c440c0907ab05304b4b308132935b199c4d6582787a606a2b87c4ad09d65c3c37458258a0a19bc3a95823860e200a06fc69301bd4d6e9ad932aaf7300c43359512984f5ee4613582189323b929d2c31f2749523e01882690d22523ca8f554f8b3a13bc27f954eb03b018cb33581bb036607488145618ac222ca863d0c704a2091485a581fa5264a1c230927ab03b4b1c23792e6b037606c887846525a5606e230846921ed215602f82c326e221541755819848a490ac0bc33101ba52baa10c06101194abe34f94208c7312c401a863929ed4a9e9578461254d507ea0f81fea1bb1a5c3ff50bda5524a8423790dca17742f423090bab02b17b4297581387a2102ac08d2cf25a61e9c965580fa20e443c3d3910ab01b14bcc05c5bb0c694e063fc87b8a65317942c49328879b178c312938107996026177944ab00f0f44ab25805aaa204dcaba580387aa1fdc9f057f786a61012379c6a508a9129e37984a6ac7f3fc43a7963e836b0fdc0da57a3afee11c42359272ade30f84b78570f8fba5c3a9e9c37b27a53a761308e9c944700bc511503f832e40fa1f7c3ef2f455a2e1c0968aabff0fd4aff4f438bca3d0a2e3c0370b8d0ece1d980550dc20ea415c483b80be20eaaa6c0692a993ad6b958eb490ef0fc443b482b87ee20aac00c3f11a8525dec00897703a6252ac00c1c1038e251aa7dc55708a94a362bf94faa4af0c9c99a8324a477495c946923aafff0f2c3d74c3f987e3c8c62957fd843e4902bf8c6b30cbd387670b856d1c395b0eb6197f1211e03bc89457fba74615a2bfcd0db08c64372bfbd27708ca49fabfad2a508ca4aaabf4d7e7220b43b4bf49104afe7434486584632199116e320845aafe30394074907aafdf0b7c68657eb81f604b2bd2c1ed2fd55b660f097a4ab930f5c15a95c905711ef62fb87bcadaf09547ca49e1adae5b6413182671fb9277e4f082e313bd5ba6acc9310a16f5ba485b57eda9561baabf3d7e72592119496e57eb83e20ad2bf4c46321f15f9e235847125795ede2e985d11bfd307ebdb82e9183d5f96340870286570caca214bc18dc201525ded7e517820b8c5de57e585ce0b7c5e857e39dfe03bc76457e18bee4dac04b8f36afbf19dc33d8326afbb5f4c21e56338eee386a1a0d63306815f6e630856d18c55f66745856d1d055f5e1ed875d0f795f561998ca0afa70f64092804903515ba6b7497d3049e099485c57d3add2430412590e0af9707b4be546578c92195c38155cd8d025732aa5c1d917491d663ac954aafa307840eb8be8af9f07840eb8bb0af9b159ca0757cb83de09faafdc3d72bf55d9e33f843a8eff1dfcbb357c98962343ab7dc0670082023a18cc0412c950c4e18c8312a4271e7ca0e4be383ae2f8a8fad1f52f92484c12482612df55f268fa826904a65bea909d0a704aa47c28fad1f52426091412e96faa427491c12390e0a3eb484c8fa825121595f1ebe397c90492098485f57c9a15609548f957c7a44e44141239252af8b18745af57c3af5e2e242b68b80a47b0eb41d3832ca16f5f0c91c923d04d242dabe1d7c321a2094c86457c384aa094493557b1af62386abe0c64d09f95efe2bd857f1c6d5eb633d953e983f0b9c60f4c83af5a320abdec5d50ba6381243cc3d9032e4d5c43c83b89907320c17082df18e9320e66c82e51905495e16282c124ad4a36163928caf771934320876098472c2c2bd8c609843308c17182e91841308e61982e118455ee60f081cb18455ede61182e518595ed61278ff486730fb419c57b38baa174c2e88e50af6315b470a570b8c3a50f2acdd70b2b355ebe2ba857b1ced5eb617382e305d231c2bd5c6cd27ad5ea62fe8542a8d30054a3455e18dce0f2caf057a78cb2193c3c657a583ba255abd1c609036931a632c86470ecd0b6e1f583e918d10b2616d828b059130be61781bb1651309e65481c9184d5e86a3f95db03515a860cb85f72d415e7e3428762a05717c4815579d8be206babcdc3d308195e663428768af2f17c42985795832e1e7c1f093572de15e4e059811903515e261a4838886970d2cbc45717801a5c5abc8c00d0016035abb8c07b2ee15e3eba58864af1b0104045578b8c2e1f5aa13d34b284e1732bc4c0fd2edd5e1e1c08209010a09fabb7c74705fd5c8e30580cd2edd51261f887772e46512419c57858bde4e1a0d1c3c50bba068abc1cc17037a319abc0c1c918cd5dfe33e8768aeeb55cc4174bf18bea0464bba4ba397e207540e48ba297e32fc40de8c4c91032204791534387820d4c7f8934327f55df61af8e20aef70fc4b914c0f8206) (ReplayFast.packedGroup 6 0x1aa463a4ce99f460ed416a904113ea3ccc03080d9012e31de0788f0298eb1e843cf8786978709ec823826d1f461e8c3cf82bf05864104598c6a90e412c963d187a103da1074343865e962309ec1368fa304ee1e8c1da85c9076e16fc2db85c503da107c5888ff7164a411c9fe93c90cc21a1410390290a5e41142829497085200d42568f032912120c1698f330582357a592c27b04da09dc5888ff7082a107c7d18fdd04821e8c3d0879f076207b43b6869d06660d3c592865f0cc21a04342903d208a1ce4476904116620afc3904b319f460ccc34e80670482088442088d1291a1dea476c2c30da223b2592cfa306660ed435582d520820b0c6a284530112121c598902902da28847ac4b11883e3e8c7ee87a3076a17243d083b70b7e16dc1d881ed0d0e11f49fe865f208e0d3c355833305aa41041618d4490a7214c7cb8fd50d26547a429c41f0f461e840f688530cbe1a2c355951f276a3ffa473d04d2a0a3fea429c6810d0a20b434994a91f5920b649a951120a11f9e34886931f391e6e4ec90168e7b2764816458789ae3cac7908ef11e71135e9f980dd1f6a3eaca728f9c89a7404c7fb84651d990f16333866520050dbe34f82430f32239c34a42f387aa4e020f1c4eb0e5203040f1916705e603ac89542f38e52078c27580c109da0bcc83e94cb230e459c392919b0e56467c30e806110a62c948be866b06de464423083c5053e452c020808d02c2573c0bb9138878b1184060915900c2459c269914b04860f1463b900d105e0a0427f85072ae644e4006818327c9134e8b3831904ee45d41ff947319f90dbe27684eb00c22c948be919b22ce0dbc14f8f0522950dbe8ac805f0d3e3c148ac806122ce452c6748243001a0d36a79869483c70bcc27580c10e4a1cac276834d03c6421483f836f01d641b4a86907908c6119c83b907b277a18b4487906f21021ed45e1436f89da584c0f182f31621078e27580c105e60d3439487250e5613b430e94cb09a61cf40308b2518ea078c8d1918922b645fc12786671dda135a0f1c0c118ea0184592866303c6463c8ae91830d22017c12780df0d7e0afc47880d9270a0034046836f1dda46621b7cffd02ee44fa0f1c663018231d40308b250c3a448c26b91550f36455c34891410806584c02083190d7606cc046824104ee23cc47a816122a21044416894110de232c2c381e306de33f46f988210fcd135e03080c1049e1a4c35f88f111de23cc47a9385128221bc465912f09ae45e48c28ffd226e00fc0c1808c89af037412780612ae65ed4006964b011a0e0c26b512f81ba093c0608411225e5ed426bc40309ad44be8c29173080605cc1b787e719fa37cc5f488210b0d448e33180c118ea018459294e3225e093c77686930d7e45e489b88f5080654b44379123082245cc5f4816502120dba776c0610d221afc4778eed2ae544be060879b22823c16020849298eb01845928c75225e3c148aa846322a544be8c7846323053c161278d111e0a45e42019123092605fc02082810125448e03081890126023413b800d228e036414f82bf0d2a12be25782eaa243198c47c4f058d26093c33188f900c25ed415f80d91ddb00342494d119a22118c233917a9a2345e423691849a1f1794c064b25a77a010c21f843d2b1e2c9404686830bca0a040c1980b0a6531d68c4846308ce45fc59291928e7b13b4a6584eb01820bcc1a687250e561cf40759127225a44cc2318467224a44a49de890f0c5a44843da912f17870a7c776479b8cd2096c8ad9155053e1a449e283c48e7b13b4a37961289af0b7c67e44d389da532c27580c105e60d34392872b10a62ea463a912309a603ac89044d38d22105c06081e504b619a435f88f111de23d49c2883127e61e6c46583c5053e3c14896805d2a56113c26984d70e7a00eca8995711ff11cf6032861d0e7a45fc8c98043087a023427f81610b0d0f166878bc31a2207ec9f78695094617841e280372bce12d2891cba9231e46248939147053e096c3618c771a2223cc066827110b245cc1ff82ea98eb2ea463a846708da463c8c4914722f20a7c021843f087a1a0c2f2918b0f6a3bb63d38d3898eb2ea463a84630e7a464c8cc917b008610fc21e86830bca1ed48ca87a71a720a7c8a44c7581d6449a5d4c065008209b4047473d9752010c39e4ba980ca02342cb843d0e7b03ac892434d8e521c9439584eb09da41cc8b486632996458c39e914f00ca0d34231846722c24594592c043011a165c21e434d89da532c8b184eb0e561ca439291690cc61cf48a78853224601741a691650c4e3b0a1a6c6910d7623bc9f9844f294e14ec8b7823f069a1c6c3c5485380ca4f9c16880db027e4fb239ed4cb22c6087439e806310a64594249817f001e024c120883a90a7532c8b1869300c618742b586bb11de584c30a8ec30c6a1794429808d087a05840bb91612b9e44d2429c00d008255cc12491428e7b532c8b18eed1dde118c233916122ca4ef402186270c5a33a421e80150a324f742e642f389d6030439487250e5613b45d480f322ce453c8b482f308d611c4239916322c24594355948b08aa1624005843c85e71c14179916300e2522a179c2550d26015c5e288ef01ba543c9f988f10cc6037c0f39171082e50949578c750c0a0fb447e8663019a2c9414582cb10a6213c2d684a3094a))))) (q (q (q (ReplayFast.packedGroup 6 0x11947f94c7798ee3b042348fee98ef11842378ec498eb1e843cf96ca97d33f642338fd69747149c3b04553839206f45f942c197362e8a02ec05d08be154c16085838aae574a160c05d08be154c2b38063058209dc136824117d2160c7cf8693291631d22c1c3b1069e0eac23690071f363f547db83330b0531d67cf8fbf1fb240d48178ff306660b0c33388f904412fa62a98b250d56017422f80410d0e10fc13b827b075627642048b5189d61e3c39a479986660b0c6a44553876a09b4020827700ba0b04120879916a22c942df85c50aa615a435482d508be1a1c20e80630b9207b4486808d0276050401380db01412d4622f849316211e6622f80410f32124c1d8834f0fce117c1da83ab16221a1c5a88fd71f763e74810833313b22434204901705723bec1fe82a119e92d462338f9f1fb240d439e805f224250a23ccc55316222c943cc8fbb08ce3efa588cb1108c6119c7f94b11a01e11b47f7479980820ed432086a905aa1e641da82d508be0eac23184671f3e3f648178ff305862764486873d08120ae477f83fd054233623ccc45f1f3a403c80d846d05863fbc6bf843f0ae613ac6c1455388be3c1223ec9d920a10b0602e827704da09ec3cf8fdd1f460b04809855306620ccc823847d0c821e2c7e1845f0ab240a42308ff7121a31da23ec7a10f3e2c9423e87908aa73f0c7ee83ab0aa6160e20483fd1b8d154e7d19013076a0ec41a785530d520b548208fc305863f741d5840907fa355a2a9c7a10f3e2c943c3847d9fee15642309028858309ec1368fa304ee3f7402e845f076a0ec42b39047069e0ccc160855305a63f0c7ee83ab08f9154e160827b04da3e8c13b8fdd00ba117c2b3904706660ec41a78fc3076a0eac67e82d508fb10241fe8d42858309ec7e1826d1f460b0c160904119fa3cca02ec27b00ba11f46a2901288fb017413d8241162203741368fa31f864fcc3cf805f0d3e3fd4a5792af26e21e6415f83310b0614ec2a9904080bb090413686c311e24e1402e868b0d2637343f3405d848209b413b8b1116a203743d0879f00ba11f47da82232a1e0afc19885832dfe4fcc12080dd26e2543c1988223057e1e7c3c587a30f3e14ec2278f988b070cc41208b1101ba4dc49f982770b063f9c7938fe319fa3f5c95794a70a763f640bf954c8b07090458880dd26e24fcc13b83ab0b7e16dca148f3b20be33f4204902107fa4abc29d8a2129ea3d94988858301122fa4ad981a11e29160e9f992af0a760904aa6447d80ba0904136827716222d4436188f1270a4fcc3d183b507561e7c1d881ed08fa3e74227853b19d231d41a78faf1442160ca538f45164a1c847cf8f9b02fe3f2443281591f5a009434294b499d30ed42df82d509ae3c846fb80da8b0709b45108f451f3a09dc7cb824116221b0c4788911270a4fcc7d794a71f3e12643ce85831f36199c7e480391f5a544c27f97ba8b07567ca0084ff1f5a199439c83070ea511f613682771f2e090436188f5119623c49c28041076233a41a78dcd0c8237447a28eed1f3611f49ff84ff2ba614ec2ab8f9f02da160a776c44d20ae3e7a6e8c063144205dc229808c9b9b0ec4136827719d20d3c20f80410f461e842db85c503da2c9432f8f9b0d0a082c7d68fc91e8a28840bb80f70aae557a02ecdcd08ba3734000824104da09dc5888b510d8623c49c280dd0f461e7c02e805f1dda37441618f999662406a6e8c05f1abe09041d58221066210241fe8dd102e605948078f530ab22882776c3b50f421e7c15f82d504421aa41988b250f223fbc2ac86672a26403c27f8883292e3d4c80f81771071017613682771abe3734000824116222d4436188f310b223c49c283b51f3a01747908eed057e0b543548b251f363f6c25683fd05d603c414b94891dd53bb67ce805d1e42036c2df8df69bf703c47754df781e256cc7754dd19a9602245994dcd848209b413b8b1116a2037402081ed1a8a357c1208dcd057e374402f8221066640826e8cdcd1f5e357c1d8834f00c60eac2df840907fa371c6e8816102ca3d149cf8a7726b537463cf8df69b9b357c1d8834f07561e7c20483fd1b9a3ebc6e38dd11bef37dc0448b609bef584c6fd8b590eee05046fb4dd180c605840b981651f3e3d14510939f011a16fc2db858b2b662c749f24dcd80be40841998dc69abf3f5c02f8f969a8b09b402083b51a8a33f416a80630906036c04681412ba535162df84831d8533f6241950c97871aac3904b5181ba0ec47ca8fb30d262d44478938517860d3c7e78333285252bc110805b1f763c9482b879f1f7e33f47db847d1f3237446e68fca99fb0004020844d000e525c7a484ff1f9a0c8c5fdc17728ad2f0e06e8b5111e24e149f98bc31f7e2fec7dd8ce98906159a5fdc3ab0b6e1e7c7fa94af284a4abc15f83310a76154c5108fcb1e921c344418fb7091e10249888dfb03aa2fea5e1c0dd0f3e4f242ac817f1f763fd4a5782bf0662154c7e589f52a9a3c92588c26d04f609044778b111f863e545a8c6930d8252843338fc713b23eda588c8ef110a09dc136827b04820ec43618fdd1f462c44809805f17861db4a6b833328520d3c814884302fe225c957853b14423d647ee83ab08120ff40b28b50978709ec136824111de1b0c7d188851622404c34f805f208e2f0c1118843112e4abc29d8ce918eb) (ReplayFast.packedGroup 6 0x204c47b807f01da24d40168ef71ff63d4419183168ef314ec2aa9003032a11ac02c824108a6401ca638ff301da3bdc36188f7102201fc0168f51064656022aac5550b9703cc7db455584820654135846b00b2540447b88111e0a05bc0798fb288a71e843cf86b10f0d114623884531f3e3cbc7d684cd1f5e40ec4789385227213fc22844cd8f421e7c2aa4453883e11c43d185c9076e16fc2db81ed08a63ebc9fe86851f5a55ac7f6445388e2199c01887a10f3a1a3c66b844d11e23d149c2831d2272525c27f97991f5911467f68fc91f3e3d1419ac04b063a061ca2b4195832a3e5402e80f31d6d0656120805d210a1a4c26681951d762d4447780dd1e2a0cc49f988f11e5e3b6433283351d921144762845308be11b47608f311e41114e76c8331094a3b6c39c841f1d924e140f387a30f4216dc3ce85c503da114c592865f1d8214bc34084150a0a3b444748e810dc610a2229c331094a3b6c75d83b50d560b5476a91570586114c6b244a58f421e7cb7f44518f3e017c23394a7255e520c76d4335a10a017426681951e5e3b6433282410d263aec5a888ef01ba3ed47558f15122e4fcc4788911270a079c3ce85cb1db61ce419a915b1d8a105c02f88e926e2457c29d844f08a21de422f8463094a3b044578f3122aa100cb9a837d1c4d457e762806903023cbc76c87390cca0cc41d585b70f3e52e4757931122ba3b048af92af0eee2e4460d8103020a1d4a8afc45f277a13ac2d2515d88c63f228adc0690aae555c8abcebb076a1e7c16a8ed5058636243bb8d7e9e2b0884a5782bf05863b145e18ed48b970d243d0879f0b964d8c76295ad1da92d46266805d032a421434982410d7a19947978ed88aab1abc2aa8786899b0654797908516a203744778f1508d609042668693078a1afa266d0851e2a11ac5a880dd11de06541208f2f099a54047e644cd832a42145a880dd11de3c542358f2f048203bc5e2915712123c44266831720a1455e8428195048251b43329033099a455289cc66708e252ea790c687076a0eac2db85c52b3e243429982b922713c565a880dd11de4214349819504823cbc78a91530d793c560ca8f2f16a2037447790850d260f1412086bc96a3015c842819504f2090478a845f08e611c42358f2122b608241be8b511f6e3fbc9b8915696a34ef461595b522ba2d4489080ef1df545767dd912116a1456e8ad91551f6d456e9b891551fde455e8908ffea2ab3d3c74dc04f076a0eac74d51538cc619948288f81203d3c867df93711e413c561208195210a3c54079915097871e8c3cf8bc2a2a31a4c02b8fb70cce3cbc7e686c10cce23c447b9385102252ec7e48f0509fe3d240b090118096568a797c7a10f3a3cba78ad085032a09043d185c90f420edc2df85b70f3a07b420e86871e2a40448a993fd1f9e40ec8a85153a0221e843ce8fbb2a0245467978fcca0232c9447793f320223f2c35586a91f763f3ca638fbf0302454479280e12b6a3bba8a8d3f3255e14ecaa65011a022452e79288ef2296453e0768eeea2971a1cac4809723d63eea8a0c80d27e6520c95744cd8d0e1e8c3ce831f0406414478884cd0e053cee03493c69e5f0c7cbcf4f158482015c9b890851f6a2c9474b82bf228223bc0778f390d563c547958efb012e51e278acb25048242143498fb500ae4dc48a088ef11ee20440778f390d524fcca878331032a01743cf92af1e763cbc24595b51e2a1ddc7224f2f9f6a5f8c797809723d53cee957853b2032531c7b28f3b00d252e279cc6871e723c34ac4809723d6406a8a0c2410d86421266ccfc301de3c0c343958919b2404a89cc31d1e9d44863d183b50f3e1aaca8682d30e4142160ca827900ba3b34837c0f31f853a6eada8c2b057133667d18fc3076a0b5482089f51e6601a407794551e05294e3438a532b123c0a529c3b50756028c7c082b88f3305bc03f46db8f421e7c3c387890a760cc43cc4195832a017414341958d9207b433d81930db6421402e87a30f420ec4592865f032a3fbc7ce803114a631dc74d834f19b2408274dc7a10f3e44da529c2410f421e7c52987870f1215640a38e9b201d294e7ce83b1069e4084a5f83331086294c4088a35092e403a0cac19508ca448274dc17512d91e66a8d92ae832b09043d0879f1f361a7c0ca90070f0e1e2429d8559066231dca5794a31a4506560ca8f9a8db741bc842805d03da3b3433d8799164a1b6a3ccceb71d760ed41d886a30d420d3c76d82d50f323b5236dc1931d8a3adc3d187a10f3e197c36d8edb1d3631dc89bc5590f0d3a6e34f805f04821e843cf87872a921e2236dceb7032b0ec43b68333069e295a0c9c7a30f42107c36d40098326065474d81e7001144ce3d185c9076e16fc2db90071fde107c9fe512f82ea05a47aa51238d523b52842d0851faa2c9483786c91fb9421602e828700ba3af48428fd708ca07b433d86c90f461e8432f91218d9a2a2a842c7a30f4207b420f906f1fba19ec36d506f80ba1adc14350578a461d82806cf9b1f3a3e047d34f9980ae24a2790d00f1fe640bc3558b249e0b11c4ad54effa0524e147f64eed88d611c47f74df78cc61af26e8d02908d63b226a2c3331a89373680584651dbd35163ce879f1b8e37b43ef8dee99fb3b6c8108465200d33a675b8f9d08ca3e6a66cc33314ad31de63b8ec9201e)) (q (ReplayFast.packedGroup 6 0x54fc67e87a30f421e743cf81ed0e521ccc80d90250f82148c353865f290e1cbc572901f0f4e405a291c26f08be08349de805d0162000c33d953f19fa3b14394901b0e6640943e08ce920360ed43cf82d51f760934a6a420d81620834aca8522841b09bc02e853f04191dce39990248a7f13ac13780b100ba31dc3998dcd0756103c001845f0cf61ca4a9f8cfd0b6e14fc3b9931926825e823b9c79f03021bb476a8ebb1d7a1f041ff8e2503ae2fda376c79f08ca3ffc7db8fd50f820ffc1318cae841b08347624523800617242db85231f261cbc2674523876a0eac75840b1816209bc02e84d31d9a404c2348dd12b6a03b478140b184de017422f800307560ec409495932b3e02c409186ed08d611cc291900e8ddb048c09483ab07623b142338ec90a47148c0c083288163000c02e826f02523e4c22f93bd2b26567c9d384c71e621e7405886ed1d8a3a9c2338ec90a4614943198eaf1dbe0684b9a8c188ddb1e742358473202e3bec80785230a4a18cc80f8f53204a06840b187a715f104a67768ec508c63b02058c53f02524c64a1b85bf04de017422f8003076a0eac0f686fd2c120ae4204872b008e131c05895b318ee0b542d295bd0c9e5a72094c53f000617242df85b71f2604a437684cf2a3a4caca1b46ed87562772094c26f00ba000c7c98c7708be0eac2db93112f4204a42d3453f80060eac2df85b703da2d7c9889319035e235c05797a1042e045432380272dca50f2294c0031d363e4a137c0630082117c001808e80bb117c02e826f0a51017602e81950a7e3fdc0ca800314a63e4a2e5c16b10d514fe02e845f08e614fc2e5826704aa1bb4a4a8f9a8ddb07b434382071f291ae639c8fa08b97172c59286ab0d72115c81746b9964a1a2c35e93bd095a000c7c9829711e223f4a698f8108ae40b2356c6d10dda37da2e5c4571fe514fe02e841f088a117c00187a30b920edc1d585bf0b6e0ec40f686610d72198c10393fd201a14fc1e291331ff63cbc398834f1faa402c2058fb706660ffc64d453f80060ec4ac9959f22a60c7c291834f1fb25f5481a452980ba3b0422f80031f261a1c1da83ab1f020d9e48682b880bb0174238845f08da09bc22b8ec884df000cb7d426b80e2565a02ec003032a0174766845f2df506560f6867b0325017623784572051001e1618c8080070654001845f292a000c003819504de0174762901308e611c480787791fdd000e13580071f7603cc001426b84d6000c0ca826f048207b435982070d0a41bc01880f3062f3f3499c86c31f7e5324478426b84d6172c001426b8006001c0ca81ed0d0e081c106c0f31f75082e8228ff7208e3d6439c9822840f1e8c3d0841f2fe1000e003819504d609bc02e87a30f4207b47668ec5083e1acc0398b250cbe19843408685040e0834768852904823b6436188f1270a3b0420a85b70b8a3b242978505292e10a40018035095a3a9c18b8ed50d1a082a18bcebb1d7a0eac395840b1dbe0ffc70a420b8e0a1b4447487391db608fc1da944305ad001e0ca826b04de017412087a30f420eac2df879f0b8a111418b8ecd1d7a3aec3488839000e3b2436188ef27e6082c760841d0d0e2c94a0d822d0d623b5476d85690a7a4fd420483fd1aa5082e02e8317032a09bc76686910482001c764826b089a3abc0258445084a127c41c806f03da082c3988ed11d923b3434882411d761b0c47793f3089a3abc07b8445084a127c333872b1daa539431c8eab1d4e025c545802684173af475d83ab08163b7c1ff8df8800f20e40ca826f00ba0c5c766869104821de47608667293e065413583ab081207b43d087a3041601740ca826b062e09bc76688390ad61de47608d651db6199c5a880070cbe3aec4168ebc800f3b0412089ad11ea21bc47786670d223aec75e841707561e743cf822d04621ab476a840907fa1dcca9593f5000e4dcc29f85d91c221f043bb8dc906da0d9c0b2963e8ee7354c6a18a7b1b96356c3b987070ffd350e3bb870d1a85354e70f870d1aa52d4675d8ebd04821e8c3d083ab0f3e14ec2258b510cbe08b420483fd28363b546ab870d1c512d4675d8ebd07561024416c3fd14ed082e0ca826f00ba0c5c76687791d82199c41c86911d7609ac75e841704821a04342820d04163b4476c882d11e24e147e48eaf16a2113c29d93851f923abc488845302f603dc76d81310e7213fc3a884292a263c56371800311d12d46348800709fe05eca2b4779832a09ac1d583b109161de241cc19504de017418b8ecd04d60eac1d8845f08c6119c7608ec90ef3567c29185250652455218bc317032a09bc837455587560c8e31984090f1d0c5e120846b0d86065418b8b250d6223bc9f980f31f9e531c7df95b5229d0c5e2358691032a09ac1208555062e3ecc7ea8fe50ef20824101951f006223c49c28fdb095a03bc0748ef328863c9a18bc55508d61a4402c82410f260c5c018833f06463a8c5a88169107135962ac845296a311ac02c948e8647016412087a10f3a1a143bc832316a23c1440793850ec213fc89c4b51867e00c4235869100b21e4c0b48e99107326b482188f111de4e149f991391fb6348c2ec84f30a2a128c30290588ef31e843ce979e862f1554801831702c205d40b48ff31ea2149c41c43178aaa400c7db846b0d22016412083170ef2348a18bc899112e) (q (ReplayFast.packedGroup 6 0x1904ade8f9b0a17095465b45038a7606042d145019e5e1a6c02e8003135a06044f8866713e613fc80885011db23d8c018850d0a06150447888ef270a4fcc2858fda8a83017435d450b9d461a6c3c985bf0f3e348c774853b0a82128c2cf88010c6622b48348ec302c6031c5b38b6a8a0313fc333869b07561e4c2df85b70a16140428786bb11e223bc479938527e625047578e990062348c7748fdb0a761504251859f1002187431988ad10724c447618aed018e1f945b3c7c109c127ce4f886670302000c4d68f2f0d36105c02e85b70b8a2b94416853713e63b647578b51aac63f22572c66700ba000c32086812b7a1d4476c90511f5a52ec9b78bc48ea3199c39c86bb11e24e1448891392a2610a43a88f151da127c60588181000626b4797869b082e01742db85c5208a3b34337873913d62214445891313e227cc29b882d0c821a04ade903d1f46079c3ff86d120821cac82487a70ea127ce658807716cd27c627f850f20223d624f5c66f00ba3f24a5d8f59125313fc80847a99fe602c481481e914a63b2402e800303d616fc222876d0b8a15a434d879f2a3e32ec65988ef0eee0374a578c9d068a3e7a0f5c2671f7d07a634d80b1088a017400181eb03d240a47ec866712521aec7cf88f1270a01bc3d48cb713d309947df47a980ba000c24f978d02ee3d547e485b9a0660836342820c83d302c400181e90b721ea427685550f8b3f0c7ee83ab0f3a1e7c824840b07fe14fe29f8cae8f5302c40f485b91f863f7402e800307561ea4395904908161f0e1ff8ca28f5307a405880030b7241042aa8fc31fba0eac3cf904908160ffc3e08cae83d307ac0f485b98162148649a89e083d3199c34d841700ba000c3cf951f11e223bc47b93f3102207a44d68ebd00b2348c78281dd0a421dbc2dc8fe90e621cac3198fe11fc627a436888e88a4332ec2768cce83d3000c3cf8cd300ba199c49489350a421f040f487a91dbd07a634d805d0cce24a429087c30f8224d420b87310c661f140f44935800626b20f4c05d2a3e23c433380030f420eac3c9879d0f3e0ec474a8ed11d7618e40f48ea71db2011c34295bb04323abcacd84ff2a591f1634d951f11de4fcc478938500b2523c691913902c214ecab045218cce000c2dc85210e5626b43d48ed48a43000c8308fb1135a14847e98edf01d23cfa2dcc05d00060eac3ce87db0b7232e43ef840d194516e63ed800307561e743cf84ed02ba102c29fcca90fba32b20f5c0b100ba000c1d5879d1fee3f540f5900b0a7e16e42058fb707fe328c65684ed0fba32a22dccff71faa14fc001879f19a514fe1328fb683d702c47fb8ff30d36105c02e80030f3e1cc43958ffb1f6e3ffc33186d1126a099447888ef27e626b47608d2313d616e466941e98da21ce447481e903d627cc4f489f10f8a14fa53dc34f04a24fc2494c05f1251294e0208ff30cce1a6c02e85b70b8a025429790330d7623c49c2915d1eaa0c745fd49f78cce3eda4d6c0412b3920e6834900b22ba3da2416c04b25d91eae7f082691da11ea6134803102de4c3a29fc7a90f5627dc31240b18a7e125c058867b088a000c3d187a10b7e16dc3cf83b10b8a07b441c876d0ad2083429789df105a3fcc81989ad1eaa4c1c7ec826319a633244f787770cbe3284353834e935b143c4d68cc2905b14fc24b8839016219ec10689df0b7e11142e2876d0ad20174001853d298e224c44a93851196294c4168fed29d63f549838f50905b000c05888390b7e111429f84970b8a1db42b4867b041a277c29e8a53298e224c9c2805d20063f9441693070a0e3d8a529c263199120b6bdc872f1059277e2e285b70a5e16fc222876d0ad23edc7df826f1f9926b612682631f3e4f547ec48398162017441c87a10f3e3edc80386a326b2277c7cd48398a7e125c2e285b70cf6083429780b100ba000c3d183b50f420eac3cf81ed10721a8c3c493590cbe1ca4399834905aa102c4d68f891f5a3f344efc24d0db526b67df8f9f049a277a41cc53f092e17142db867b041a14bc0f6903520ca141436387a30f422ae432f482d8b8a16dc29785bf088a15a48288ffb205a09bc048420d80061e843ce95bb04191de682e95bb1ec114fe05887790006017465b87330e5e01d429f86a70d4620e44d68fc72da63f3c4168f2f1f9926b635186a7049a098c7d38faf1f2e20b47978fac90733ec41268fd28ef302c439480f31f951bb61618c8481631cbc29180b11da1148e001804109365832137c5050a7a39da106d6f70ec102c6760866b0cf6017400187a30f4216dc3ce879f03da1ca43998ebb1daa18e4753975101623b6c351865f041a56eca7386cf2d361d82106c7331dbe1e74b9a8ada81633b7c76085b70f3a1e7c2e287c101624c1c18f85371d5e3b64b9a850f1d0902c676f8ebb07561e7c75e840b07fe38a202ec00307560ec422f805d04de02c433d820d277a54fc67e85230e521ccc3bc8dcd0d4e33a43768ed50e5e3b444168ed91e5e0d3c75e840b1a8920b63e0882c8ddb09bc22f820d277a148c058805d0e663734001867b0e5254fc67e84651ffe1f0437690030e5e20b47fd46ed84de117c10693bd0a4602c402e87331b9a000c33d87292a7e33f41d58f2f08161bb2416c79d0f3e53023bcc45f016214fe00190528a4709bc22f820d277a017405880030cf6) (ReplayFast.packedGroup 6 0x1da21b4c0090ad617142db852f016205a4222849f00ba59ec76c82671f99082e76882671f8d05a6004856b041a05a2002c16d0a7a0014463416980820024058805d00061e841d5879f076205a47fb90450cde07a47ee833506523d6410582191ffa05b49bb83070c82222cae7853b0f2221bc19881e106d10cd6031800302ee5e320b4c0410006562c0b483351fc909be001850082d305a40f481eb83d63e5c1328f9483d7094c1278fb283d30104001958a82d30104001958b001215ac2e285b70a5e05a40f5826503d107ae2df84450ad617142b48fe704de3f520f4c9df1f9d05a600193a2801301740f481eb02d214840048ff31fb227a481a8e9f0cca1a443d087930f3e544447888ef270a4fcc8ae85411eaa3b243d4805f044a4abc29fc331072314ec51040098a4205a40f4805d00060e4424c85b90a7e1e6433286910f3a1e7ca888cd319a223c447788f7270a4fcc39d906b0012402a3ccc79d0f3e3b7c6698cd10e771f742768cca8a7f0e4424c81eb01622782268c4d110e505760ae853e8013016420b87930a8200c46b280088b7307ac2aa43918a4205a40f4805d0f261e743cf85b90c6638fc7228e430fb6199434884170baa180431288d911b624cc49387c90f8e0e441ce83f50f621b4451288ef12061c4426888730e762a143ff45b98a4207ac0f480b100ba000c1d5840d0b723f9c65b8d65135a42da2dcc05d00061e743cf8cb71c8a390c6fc82690fbe000c4d68ede8a4307a4058904720521e843cf85210c8244da290c1e90162411c0f590291fee05a42908d651fba01740018fa30b7226b476645b980be00c412886db0d5241044fa8f330b7220343cc45b981ba4fcca5792af066214ec0bd8f3a8a433f747fb874b00061e8c3d083ab0b6e0ec42e281ed065214dc7ac8219060e143c0098041192a197c76686b104a23e8a0b4c1eb016205a4814852102d202c40f59029208a1e7434287a103d2411c3b085b9207a5e7c00195bb1fee01747e184ff1eb200e433595131112216444293f307560ec43e190490c661e3c39583f9208218e4a728f031e66570c14b82eb057e0b0cb668fa28f873f741d587db07fe102c3e28595194516e67ee805d00060eac3988fc30a421f14824840b0b2a1f0a0b4c1eb00060eac0b486670cc627dc7ea8ffb04ca1cc4205900b0a070ffc655416983d2017400187930a0623c447788f7270a4fcc40885b902d23a8c8018541135a3b622a0c691006252ec6918ee927ee13cc30284a30bb223020b4d3f303d607a402e800303da1a14add85411072401c7ea8f51125212647608059005a05a403f4929a7e603743d187a10f3e279c65d865f0d621aa47cd8fff284a1c347fa4839800656ec342869100ba1e843ce876109fe544c89c80010072113c757853b0932553c2cb91a08a0716e434881eb00ba140c360854183d607a42a08fe71f72000c7cb8255135a3af22a0c00304d2094c2a089ad1d6d150649a8fb91db5140e02e8fe50d820cd61328fcc83d707a4058805d1e5e07ac82290650d220f144888fad066a23bc35f824f1f990cd64888fad00be1a443d0879f27e6113c29d87870d5241747788fcc83d707ac79781e9016201742819047200e1a441e289351db61aec478938522ba52ec7b284ff0669140e0f58f2f0162017400189110a823e8c41c8f59105a061c32091a10db6140c76648399fee24447d1805f0d3e16dc3cf85c50202143c7e48537110a03749f98839255e5094354853b20821e2c19882270e1a3a0a2a0c9111e5e017434883c50a823e6c4948b511e8924a62a089110006061c8d08eb701e63e52488c7a10f3e1ac41a387888a833cbc1e2869100ba1e7c2a08929255e14ec3c58331122252bc1278f491f6e558c8ae4929878a1a44a4e4911878a1a4402e80dd2a6920e63d0879f0f0e1e2429d8347255e3e8a2a0c003063a061c286c3490715140e1268fc283d702c422290290d223cbc8198ff320520174281850d0a823d540f58ec88f534d647cf41eb80ba000c2db879d0b8a56ec18e852f206607ac2cfccb919621d3c64845419fe6017400185b70b8a010404a852f206614347aa94f1063a060cbbc450d8cce2d42281cff32052199c02e80030b6e171424f80950a5e40cc2808b511ea91406020831d03065d2c09841e9816211140f485010a0640a4529849e8a0714040f4869b0162105c02e80031e5e1264281850d1d9a3b6433386bb11e24e148ae8eaf105a061c80884ff15c914360f485010a061a6c058805d0006143441681870cc2167c2a088f1270a24a4a5d459f9e5e4114001882d0c820c740c395bd13d63e8c442838b01ba0cc47e1824d295d14360f485010a063cbc276869b016201742db85c50a6e14348228f591f9222149f98d230a7606042d0450d80b23cbc34d8003075616dc333854111e223dc9c288110a1a3c140b081dd039e4c44b8a450d80ba099c2868fc91f9914361338f488a07126479784ed0d3602c402e8ff71d820f1435d88ef27e6348c29d81812ac2017479780b11fee0f1434d86bb11de4fcc0c084991d82348c29d80dd11e22444801873909da16dc2e287530602140c29b85a08a070604001882d0c8256f41c58f9b06620954a57450183d21a6c058805d000616dc2e287a91e5e14047fb83c50d7623bc9f989ad1d82348c2818537105a)))) (q (q (ReplayFast.packedGroup 6 0x3342137c0091fae09a47eb901b00060eac3958fbb0816140c812420d83d200d4331805d00060834797826f20ba00c420a86630f3a1e7c18b8fab03ce1a4c12a8057178a357447888ef205e4e1406e847f099a3f6ca878cb91976417c3718774862f5374198834720be1a3c39c86bb1aba23bc817891708fe1dec29d8f5a84d70954135426f8f461e7c3558721057e568413782672dad09be02e845104d7015c06f420d83d200d4331820d08fe0cd402e8fe326721acc3578fab1f32417a106c41f03d201743d187a103da0834345865f0d0a03cc35b807513c200c418b420d8d6e01d44f0803500ba08349c288f129410836079841f0f461e840f68fcb1f7e1aac7f6865f0d0a3f320f4c0350cc61adc02e80030da21a340f4820d04d60f147db8ebb1f66278420a803108521afc9c288f7102214047df8d5d110628d41378fcc8a031e7c23f85571976278c2b38cb311d21dbc7e7426f800607b434295bb04dd10a6346866300ba55a21e2c26b041a017475d95a11f2a09548a8426b80123eea106c0091f76082e001820c83d3000c0f4820d03d2107c34680350e0a198c02e8003076a07b41058ec104ce1afc47788f501ba232c1358f9b021a1acc0398207275a4e64342847f0a76400c7f994eb1ea203b40258ef701ee3ad2135c2c31d2d082e0f4868d006a198c370805d000618e410580f31d4e4e9476c9563082a1a3402e80031f923abc416826b0a0a525c3a880011db624849c18eb684d73b2423f826a8417140402e86b713c25414479885911de240c478938503d21a3401a86d10e0a198c00183b50b6e1e743cf85c508525ee4a9683c51d5e1c44add85211d52082c23f852e8a431b846628cb10dce1cd427682eb07f21ff2280c05d0d6e2784a8288ef120623c49c281e90d1a00d43688003076a03cc1e28ea90e22082c23f8ec91106141475795bb1db10f1615f82c3021a3ada137c2071e89082e382870d292a0b5464241e9806a1c14331800900ba3fbc31c8efb03d2541447888ef270a082c0798ec4841700247f780350cc60174001809504166084807826f110656ec7a9426fa01e3f5c7f783ab0b6e171480f852f081214141fe8ca6841701840328586812b00247f7805d000616dc2e28095203e3f247a9826f0306468429741e9801200d402e86631fde18e477d8047000609941338fd72b163b1201ac00900ba000c01a8fef202e1a047dd872f2026082c762804104320c041e282651fae025418e901f03d23d4a1e2c0031ed63bec7dd820b1d8a1a04020821907561e743cf80e51e560184398831901164094276965f02b9082e0018f6b1df603bc7dd40358006065401a903d1ed63c0c7e180ef041a3b3201ac41f00061e8c3d085b70f3a1e7c2e281ed006a1aac32f86810d0a1cac7fd905120b60cd423f848309da40b4297850504160da66628cc70fba330219ad4952241084ea4b936f27d100d60f680350426081c34094950906082a109c00304223e5412a820d1d750846001824f04ce3adc106c4832df500d619a8211006a3f1c109936f041900d60018035209a3dacae68f0d01de3b5201ac05d000654144789385041a0da401880351da232347844369841a01740018369042e19043429051292e4ce481643698082011c76880ed1e11083602e80032cae08340148fde866b017400183b503da3fec7ff8fb70d02081c7cd82d50586248c642805709063b02108c41f00ba1e8c2e483b70b7e16dc0f682110426239ca828681040e4ff4429905f1e5e40ec82e42138cce0174a818fca8423107c00187a30b920edc2df85b70f3e07b41088fcb1f8e1a049fe8fcf0e6252dc7e9421191e24e1402e8003042241347b58f0d006a115c8178883292e1de2108c68d11e24e14333841f00ba000c3d183b50b921e841db83ab0b7e16dc3ce81ed04261abc9fe963d0d0a084415c9051191a3b446ae94bb205a13fc23f859e842723cc42c88ef01ba0a5c00183b50f3a1e7c10982d5066a3ebc04882c30e62322c64482eb0fbe41aa109c41f00060ed43d083ab03da043435994dd00e6081cb1e821327320ae40a68eb4866b000c1da83ab05aa0cd439882b91f4e32341618e971da10cd602e80030f3e0cd4a5b8fb0866b1e7c1618e97191632143e084831dbd08363d1879d2fc907a63338fc910064e1431d956882d3143c55c40b18f461e8465b86c713de197a004c0090ad608340f4869102d200242b580b1088a017400187a10b6e1e743cf85c503da14bc1e2836920061b0447788f527e621bc28085091ea20cd424f8ec10b3e531c6918301063a401c29d85711faa24a41b58641287d1406801856b0b8a16dc297805d00060eac1d88cb1093e0cd47a885210a023f52290c17d02ce2c5a1b4c1e902d2002419f83690a0a141c76c83351ec50da6004856b0b8a16dc29781690006330a0f4c169001215ac058844500ba000c2db85c51fee0da429790450a0a32c424f81e9066a3f7482283ab07623d64280c329060e32521b4c0090ad608320b4c0090ad602c402e80030f421e740b483691fee3b3402c85010d0a56ecb7b8f590ed205ac283831f118e3f74823825127463e8a280c0b106d23fdc0b480090ad6111424f805d0b6e1714297967b20890da60b483691d82099c7db4369816200242b5816900061e843ce89e106d21a14add831f2dee) (q (ReplayFast.packedGroup 6 0x3e2487f44d7883a107c63b84cd09ae107c28080f324f9140620e80130042119428085e70bd602f4076917a8a03108421185cd0c2a119400d841d0042035c07391bc89af107c20e8c77099a10a400d8013004213ac867815d01e241ec10580bc899b107c20e8f5f1d8d11e62ff898e88a3193c32c814128e110a621084230c5618c42e643cd80be0b0c4859370878b52aca69436b8c5e18a49a54369903622e428943678f3e184c9a54347883a604456d43178da61b5c16b42f386660b0c110426f8ce200eca0f982484d70194a7842638cd21afa129c90301ba1a5c0f3805f05861ffc9b882270e1e09043b8953f221908361808762841717aca1781e98c2a18d20aec15d032b03cc075908e82bb46cc07390ce829b5e8cbf9410d87a63cb2058c4cb25d102560b6836a80e714c4b158532809f00eca8940098bd20bca002c29f04ae4fba001c00903d2000c23b80048007013c08686b7041a000c004959300e60c7c1d5879d0f3e3dac39889e10816057476f805d9fa603bc78c4005809e043404a820d0162000c004959300e60c7cadd814d164a01743d083ab0f3a0ec4acd868b06021e743cf84ff000a332c6698cd10fba06548978262832b3abc7688edf02da52843c788f507f256ba002c26904a63abc7628eb7000a1ac476d410d800600243438f93076a0eac086848f13b20d9a086c0950162000c004959300e60c7cadd8301164a1a1c20e805d0f4617241db85bf0b6e07b4105810d032a081c9fe8f591d9a3e8c2e59046821b3b14809848d0219082e00180091f260ed41d5820b012a02c400180092b2601ccadd8b250602017427f81e9091a3d647668005208e1aa43588fa304a2336204ac0b100060024ac98073063e56ec592805d1e96013c75e809502d63f740ca86a30d4e12340868fe71abe567c27f88c6809f000c004804f091e583204ac0030012564c039831f0d0e01740f68ebd012a3f5c10384770a163e5a04ac00300e656ec0049593063e3d2c75e802d016205ac343841d00ba1e8c3d08059012a3f9ca6388c71132225c27f881311ee110c80c807f098a3e5c3d5941b144a3f8a04ac00300e656ec0049593063e3d2c0588b2500ba1e7c04a420d801213ac1064263a66e2c6a04ac6b11f2e406412a8094816302c42758262841b13b49de40b180e6000c004959301621d2c7c9805d04c64e9c1064263800601ccadd814d1eaa0024ac9831f1fb201749de848f091a11dc7649029201e44bc016826900b256c403f420d8f3a1e7c2188bf91c7e391472186010fba0f32058c0030012564c039831f2b761e841d5879d0762566a039c00300123e4c0a680b10d0e20b42db85c50a66110c26384c500e502c600480031f260ed41d580b10417110c2638a08816305340048b250006564c180805d09fe07a4247848d08ee082c75e8fdd1fb23f947eb866500b202c47f386a90d623f8c7cb89231f65082e0048b2504161ac435481e9091a123c02e89e1041a3364766420d801207a4247848d13c22c9410586b10d5211dc001959307560ec4194812300ba083436188ef01ba098c7ce901b08f23eea131c8ef27e60ed416a800900ba098c7e58f9529ca452a131c009164a1a2c02e88ef27e60164a1180dd029a000c26b82631f5603bc79c42638f3e4dc47cf8175162508367628ebb1daa3adc02f8922841700240f48477091a123c001959307560ec41948123029a16fc2e2856913c22c6c664816f1db63b2429e8ec483d3000c00483ab0d0e3e4c1da8f3106cd0536294800881631ce4a5394310ea502564069817228101ce1da83ab057100d615f8bc28013002404a803500e6404c1058ecc80e706542918ec4806b025401a800900ba1e8c3d085b70f3a17140f680731fde404c20a866b0cf602c49838f2f1ea614dc80f8fc90a1e22140a6865f157a1e9c3b9414d8d161a8435186a7203640847ce86d10e72079c3ff40b180123f5c33d805d000607b4058800904c63eea086cfd707621a8c353902114f63e72039c195012a07a48208ff7006200d4335841f00ba000c1da8fc30c723c0c023820d04d6043435994dd00e63ad40a6939884d73f747e190411f461a64161933b08ae05d4814420d812a08340ca8fc303d241047fb805d00060ed479795a1208a3e8c16a805705864dc4642883d08fe3bfa106c1951f8601d44f0824d2b423e8a0f4c095032a3fdc01880350cd6107c02e80030f461e842db879d0b8a07b4355865f066a3f0c342847f0e5641142979029209214143d39497111a3314444863d05ca23fc3754095806a002402e80030f460eac3ce879f0cc607a404a8fef1ffe082c355872b1d820cd43908fb7201613b415f826702ba09ac20595a11f3502560f4820d012908460318f84812b1adc004805d000616dc2e2809504223b1480d8fd7126a403c18b86c311e24e144418f532b76407c297850504de32c218bc2651f7509be7eb83ab0f3a1e7c39584ed1f764094205826502b9084600187a30f4207b420f820b1daa1aac32f833513c21a1423f84ed0e5609bc76f409580063cbc04a820b1daa0cd475d95a109da1cac1088edf08fe09be76c85b70f3a1e7c2e2852f1d9214141b44095806a198c004805d1d8a02549c288f10d761a3c3f39413204108360f480350012000c106901b04de3cbc80f879d0e563eec81282670f4e) (ReplayFast.packedGroup 6 0x9de002841f083a09dc16283fd303d0d1e1a3846108ce4b621a3c41f083a4b1c23692ea858b107c20e92a68563185413dc5eb0c6909de002841f080209dc201926684ef1074230840324c9082e20e820b08c2119c952420b883e1074955846d2541001600284d70482094c20e82b1041609ec13a827d068e0b1495192452566484413b805f105e03749b8872925690b161a382c509ae094c105827d04f60ac4002824100261074010836f00be1a7c1e29229243648bc33583ff0e5248ac16193710da2215441e883f052e0a8447e890722923aa405f973f2f365c3a1e2c00506de017c1a382c509ae082c1588241083a0f14969930104ee20bc06e93710e524c0a1e2c347058a135c129820b04fa0ffc1e2829f14ee604c50a43c5868e0ffc1b782c509ae094c105827d04ea0ac453b87291df24bf41618a3086df0d1c162825309ae082c13a827b0562090400d841d004249348f9925524b60a7c13b83ff1066216417582bf0e5248ec06c91ac868f0b1426b8253041609f493492930822100453b42c58e66082a13bc29f0d29082e13b820b239203ac94442778416001420e8463237a1074075927484db18542e6420b8026117c00d8253011a0ac400284d704821074010820b095a13ac06c82770d22118c93a92cb0cc60b1439a92cd068e09b490d829f0d590d1e96686d10cc61a4415f8241249a0b5402f8223074e20f441f935f11fa241c374870f0f4a5aca162c691057e0904168924d00be23e411142778042006c06c800504ee1a5c34f92f705a2494a13bc2b125ea135c010801b04a6082c06c9289083a4b2415f801308be02340028241058a1cac16892fb24a6017c111883d107e20c442c8277244e133434a42778482191c009827725620ffc17582970542086c8c8957f2e7d0b1620e92c925ea19ac94482bf095a004c22f801b04a6023400284d70482191c97b82c508920d1c5d4925326ce088c10d883d2afe23f4a3194f723210d1e97a866b244e13341e28694858b4bd43688241058a1c44929890504da23f426694d28417117c216841d083e276c105842909dd0b1634b83cc84170ac4216820b0026117c00d8253011a107420f89db000a191c32c802109de035c30a8f43269617a42c384630ec20d1a158c013004214a4265872f017e1c94398829705620b14105c25300425d7422f801b041613ba162c00509ae0904129841d06de1a4423191bd24ea486c96692d3058a19a435e88ef11e6037442c8fb505d649341ff827125450dbe12092c925124bdc97d922723921a54162836f1066494c42c827105d60ffc95845298a521cbc2c3d19101e24a22294c005083e10742318d1101e249d2216c41f083a2c44814436d92ee2732002c41f083a4af412984d7085a493c13a92dd04da487c339803b24fa09c49548241002600841b68ea111d600148c282970a510db6009845f0036094c20f84d7048210b49278271255249f4136921f04ea4b7420e92bd011a05843398835106221bc47883fd0d7a0db4346833125c24f9c07591c2885b107c129845f0036004c21692a9095f05f4046442d883e10b426b927d06a2107c90f821d083a4af4120828107fa19cc01d87290e5e4b8496f82c3053e12bc0024529817e132c96f442d89ae094c13d82770482117c00d8013011a058420f92dd0d26107495e866724fa4aa4323801307fa14a410d8301085914a620f927d25ba03ac8e18693052e107c954927d07fa107495e92dd0cce006c01086bd11e62164a6682ea8a470f44a7644d78026006c129845f011d1336913829f25e9094e12980f3099a094c20f841d24ea119493e44cd84a611bc234841d083e142c22f864f0c8e1cbc39492c124e64b0c26690bd0d9e107c20e824104e609e4925921900ae00bc336829f1eae4dc2266c4cd083a107c129850b0e66606c26b845f0c9e191c0ba86cf0b0e2b3a266c253083e1074285873330361cbc26b8c770999142ebf3846908e611bc95f425384a61ccc291850a84a7135c20e841f18ee606c29482530a461cbc266c42108462b3c2b98579158a2ae42f793872cca0ea453b85cd0fc2185c57042538a521e9420f841d18ee117c32786470826006c0098021099a43b487c850b0e5e1ca43679649220e433c884866b0da2172c86f8629215652649e590bf27c2094c47d94f7017a41ea314c66b00760a7cbf680048b971b4420e90ed0cd6107c87c8647082609cc13c90bf2156094c14f88fb0dd5148e20f841d0a4616e6230846721dd14a626b8acf083e1074c0d845f0c9e191c00d85290d9e142c2b98ac513de2b6c3f187dd14ee2b843c28617047a295c78590bb0e36087c518459f888e298a294c41f083a606c294857f0b0f2b6c4b687e32bda29da294c41f083a606c32386590a161cbc2948adb0fc61f7453b8ae106fa15061e796f88a531d8cc078ada8a17107c20e91048a07111c55345018a1e0c2451e44d7883a135c280846908c2107c63b8ebf0852432c275841d0036004c07580f12116140c83b450189ae107420f85010a161cbc291d0eb0a4311b487d4501883a107c63b850108521fec783450189ae1404285c41f083a11bc07992728a03107c20e84d708be193c32390eb08da43ec28086ce8a07082ca1a4501883e1074c0d84d7219a100c53b841d083e43ac32386591ef610441be87631a1e))) (q (ReplayFast.packedGroup 6 0x7dc50a423b8c9e191c00d8013004218ec31f80d714ee072c4e189a70af208ec4d882e1019a46ac10f89b70a8208648d489fb0492023c24d91b48af31fc438d8ead0af20b64a5e83a72df118fe53b861b00421fc4b2a94928c7729dc3f897590fe257b400d863b0e36008406c94ed07a655449f1463d8baa174c54f463b8fe23c2c3e986172f4d18e6066960e8c6f107421185ed0a6d18be1b8840c8a830dc42a0462b92da15d456246298c8e19643b193a90ec1172e3cf96f48a0717dc1f0964927c2140a2c7c3df0df61eda2c5c3df2c0d140e37d8f368843140cbfa90e08173108420e86fd0171161e32386590ec61d9c2f7857f8fee1becb3245798e360b5a294c3e10ec514162f885368a075fe423584712541140690591f9049a42c226bc3c110d113361e3934f1fe111e629a8763083a108c2f7853088271e740cb85f72695080632a86470026008426b81690402068426680c30e06468c20981d312a21b9c4b8441395a61b9c5074201932e2684100898108f21eea0b4c4d70caa191c0b489a104021c0c4c086e723d905a626b80130042133420980c303a605a489f44d7952e26340e9895c84031334b0489470402265a266c4cd12ce0744b048a70899b07640e9960912ad104e507801300422a5c06180ab227d08060ef898682d302ac4a8412d84024d2c2098169083a402420f9023032e066400d801306da04b42ca961308ca023476e412d883a40240cb8199004a004c0968f670a1e271c4c981bb12c5104e20e9009032e066421180b10a5e40dc28289c713260704559416984024d2c20e9009084605ec7b3853702d108061d883ab0006133410082270826000c7c8841d2016108c7b485370a01104e0018f91030e3fa41828a46844f0cb40c383268403133420e900b00060eac1d880250026089c27f850f1ed204c419382010a0616843cf86590c9e1e1c83580031f222b84562877714ae0dcc1a289ef1f62091ca3b8ede840314ec1d580030762089c27f802500261074805850f1ed204c419384d7099a19bc20f90250f3a193c00d850308be163c5678adb12da1d34294906b0d3615e41008893255e348c7d88edf04e208f2100c41d2016000c7c8803b03ca1e7432a864708264e1441888e91ff2080437284ad052e1c0c82d45798d360cc41a2877b1f62247444b92ae8a531e7c32786590f120dc40ef8a76844f133455c841d2016000c7c8866f07561e7c1d8864f0cb2089c18083270a52117c2c5804f0f0e222c35c906a8a532a2c20f9025083a402c00d801308c6373431b9048844f291c0018f9103ca1074805866f083e40943cf86550c9e104c012801b0cb20c147f4850308be162c0278787110a205c83580dd27e61a6c39c863f02b60d141988fb100be089ca1282bf0e0e1c8483045039516107c812841d0036004c0468dcc89af000c7c8802500260c0418481311ed1133620e900b084614bc7c4903889931084211906720d2173205cc5f50172133a224c7e315b510b63e48429a7b218921ffcae10fbe2b6a1e6c1d51339092e2f4879d0842108c12543c583d2584a1b3c01b002650cc4bd42c5894620aa13bc27701da03cc8b44277a1a603c483f40e381c6039c83f426da12603b48964253832e17ac1b3424b833209b2058c00509da2a2a002c01308be006c129808d078a092c00282c528e500161e2841d083e276c00280b108c2119c7fb824b04a6117c00d8013011e0e0c13b43c5800a0f342b983c515890f361e28ac10a0602c21e2c005078a2b3c2bf896c878b092c0028141159e15e455c89d3073207044ce436f959e072c4e9420ba50248041519162816302c4162820b14ee1ccc20840b1841629dc058801308be006c129808d011e0e0c9b0841d083e49cc009802101e245e405d834787a64d7a13bc4290821092e1058a768163094c22f801b0026023420f800508da404c20e89db0c9e191c00d801304ee4aac058824124fe095c1259221268e4942058c41f000a11b40589221000a11b4105825308be191c20f8013068e086c1b789ff078a55fcb9f8987014a461a1e2c9ff083e004c0108a5f017e02a48c3436f8026006c04783cf26bd0d1e20f800508da49fc009801b08be094c0479397083e0014236834701e2461a1a3c20b083e00142368253083a108c1a3817723c64e6c2838a66868f082c009841d0846008452f80bd084e299c08e97968163107c002846d202610744ed820b00260084339803b24fe0dbc1a3918701620a5c34a8837102e0f1452f80bd084e4e7453343c5895a02e4264842f1e024d2c2bc89bb0c2a29c2058c41f0026008405889fe86df107c002846d04ee004c93f841d13b600841b783c5052e02c614f80b1017d0f16009803b0ce6107c236901300421a5441b8817082210a49b08a0f017e15e4256842e86df107c8c38347883e03c493f427784a6117c00d8013011e082c1c18a76841700141b78467068e107413b83c5079a082a13bc73304ed0f361fe927686df10741a3841f06de4a841e2c25308be006c00984ae86df10741a3841f07fa49ca1a3c3470026117c00d8253011a001413b873302fa082a1a3c277000a1184236841f07fa1ccc93f42c584a609f426b427789ae0014129841f04ee09f4162834708c211b4201927e868f107c20e834708ce100c9394347880649da162c41d068d) (q (ReplayFast.packedGroup 6 0x4124835868f006a02567e98fe900063e4433482572d6e000c7c893eb29c63da201ac0351f6252543d085bf0f3e171404a93590ad1025681c9025012a114ca8a906a812b00140f787a30f42119c230904920161a9c33c865e806b08740018f911fd23f4c12b83ab08160ec401a884111a202542b3906b069e1a7419982f305023282179c0050f461e849c786a50a761dec39c90690cee197c1fe8a4c812b3fa47e99039006a2104437883d106208740018f9104ae0eac20583b5204a0254179906105aa0b0c21183fd1a95108e0018f9108ce1184824900b2b2a276478c81fd20b5025610e90391fd2000c7c885bf07621714835834f0ad20ccc5108f6906060252179c0031f223f4c12b86a90db6119c110c729209100d60018f9104ae1e8c3cf8035204a017c7fa937128520afc8308b3120d500d60018f9104ae159c835869d06660bcc110803520c1107e01f8063083b05dc04643cd8d521b6a135c0031f2209ac7f482571fa509ae7e9824100063e4412c82431dbe09ac7d84393a016416c0018f91076a17241d585b71e320aec26782a32f910d0627a85890a5d094e58d8c9706c232aa125c0050d02336a05cc00509aa25ea058c0b1172e074c57e40b18382071c5744005800a193c32c83cd032e0e4c20e80b10b22094c2f5967518d21e1c1a0813f0c2a092c05c934b0b3e41921a0c3410392274a20ecacf03c20d021e6c3cd06810e7645c88a287274ea400286470cb206b4294839286df181c3cb84f30ba2189446c8933117a1f243e38543073a1342002c00514ee076c4b6436d8c261f421b3d6232c823dda1a0c00514ed077e30d8216804b16c4a49401b85de0d02009c4232371001600283d106ce2b3c32786470036004c32c81df0a820db4012841f0f124e841b7814126be4d7405c8587043210742cf939d0b1d108e92082c72531107e2a09807000900962a0800507a20094327801b26ce107cab2823c883f00149cb8540883b001414b83f9004a107c978930b24c648dc94d824310a90db62a080050fee59842bc42178fda1f5a100c7dd2c8d0016002854080435044010825704b6090c923402184020914b7e40058c520dbc31b836f027e18ac1b781410026191c314821706ce2b3c00280210732163a010cacf0042167424c84970c79008632a80b90c9e19643c892b7245a496412289ee800b18ac1b781410172193c32c87910026191c314821706fe108c32e800518d206049828ee10b3d00161bf83670c8e196400281870b3213bc770836c800b13fc20f801b083a0084002922d24b24b9496884790ce6060c027910d110a091cab9465d86fe05041b38acf0ad619540bc84798c8e196420e8478884705041b38acf00261074211932b0302562c0bc85b10a6218ec32acab90ada2b1231dd10d01ce473231bc64f003604fc11e436f86ce0dba315c36703be2b3a314c38306ce2b3cae2858e8b3f2b6c523874f157115061b3863b159d132625183f50e1a03344574413a0b60a7c7e94367816218cc1b343ff876a167a1b3c0b10c5a0d9c1ff80b1031251ca1ffc0b12722008400984eb017a189c00d854112024d2a1b3c0b10c4e4e444ce8367033218aa1b5c37928e50d9e0e781bd129502e652b8ae10eee2b12012c0b9159e0d9c012812d8ff64e42012c02501722b3c1b385eb032e104c9a5836b09da0ffc52d402581722b3c1b385eb082600943d284c90fbe1cac314812c89930d9c05c8acf04a60dac0ed8974882702e4567862701610ffe20f801b00261074394808d09a5009656d836b01722b3c1b380250036092c209861102ad0dae05c8acf06ce02c42cb967518d218dc1b58f7715b602e456780b10b2e0d9cb3a8c690c6e0dac7bb825307fe132231bc0b9159e02c42cd8a8a899302e456780b10b2e0d9cb3a8c690bd60dac313812d825a13221b5c36701722b3c2f581970162107c20e872706d60eac269818526210d9e05c8acf09d60d9a1ffc63707fe29fa31bc7df14ed0db63b1863686cf0db405c8acf0ff602c4316862706ce18ae9a585418756103a224c2590486096c860436d879a29da11dd1f123fa09348534201a4720924935416997460c9205cc44901720f3c31540b98a825b642a0823b0e5602e430e8025002610441b6838b0c560f541e9942b040205a40b3896c8c571cac207436d8c3a00940098ee1081e0f4c095836d0402054c315454184761ca4395864f003611242088379070608f4b0480130c8e08644f785410c7f483c282d233049e47ea224c1e114ed0e4e20e8423023a141211dc1df047629dc3f08ae084773b8432a40b983be02e43ed87250c7e59241c940b98b1e02e439584e90e4a4e442248647083e004c0f096d913fe55fc0a0821b04764a1c977829f24491216333803b04b6121232ac1df0c7f2b843ee8ada8c7b47d44f7463b83ba25b22e5cf770a4e588a2cfc0030569134e09484d288a3000c1da83ab0569112622484508b1f075c4ce4451839626ea11dca6b0b3e296a0efc23b0cba163c0ef87e92de211220efc23b0b1e077c0cb85f50b9611220efca9b03be112411d41df8c7a08ec2c781970b962aac25181de889307344e941df8be217fc22481df2aa2031c4b68ab9027e05042288ac50e0a15b427088ab0c49163e11d81d9133915e61ef858f0df65e1463443938e020e4a2a0c9ef148e) (ReplayFast.packedGroup 6 0x5a604a902500be084c0779049006a000c7c8827d1dbe37347e9802f0cf252b44868f691e320a74106882f01ba05a2106c0031f221e843ce85c703f20834834426b84d6084c66480ef20920254812803500063e441da83ab076209f476f8dcd1fa611a433c9039030253bca85890d20d23da41968f1905660c2414e8cec84d7084c0779049012a409401a80031f2214ec9ea8fb104e641ac29e877704d640e4a57827d030220f46e6883129de542c83485c71ed109ce3d0879f0d461e1a135c095204a084c2238cbe842703bc824803504263ec41398cb68427001407790490f461e8413590610d42084c3658a870cbd084e00280ef209209ac83086a1042614ec04a902500063e443d187a10f3a1e7c4f28cb91976521c32f90690cc219e4805818d107a52bc19887770f2241aa135c26b0e0a08741da8fd305aa1bb2135c0050e0a087407790490f460ed43d08fd305aa0b0c50f96d4842703bc8248095204a00d4109906104d6226442293d51f62017c9b88fd284d74abc110d3d51f61084e0778220831b00ec9c28831009e1d3c0ff4169a6e21ca483040ef812a40942df85c501de40e4233818d006a24447d88095204a05a483080ef2072119c0018f910cd2084a0b4c095204a03bc81c87a10f3e05a47d89359012a4094077903908ce16fc2e2818da0d615a4a8a416988ce000c7c886690492017c0b4906b19ae526ca53416980063e441248467079903be04a90250d22000c7c886690d6e00d43d0879f02d203bc4888fb1031a3b7c13584632016276439a9363066223e4a57426b806a03bc4888fb102d2000c7c88669012a409436d86a920c2084e7788fd2831b00d40778169012a4094348879f08d60634691853b06921e2a0c6c0031f22225c47b826281df025481282131dbe11ac0c680031f2205a433480ef1f6251b423580590d2223bc06e93f31d2e348ca95853b019a553479f40ef812a409401a83451fa611ac0018f910cd251b423580031f2203bc78c802f0d2223c4477883127e623ac6918297053e14ec82d946909965b12109d06b006a062410982710125084e04a90251f62017c0318035031205a40018f910cd23f4c135892120c2084cb6787250725084e031818900063e44334940120d240ec41d88f101ee20c41098f6884d7025481284632b0a402a0b4c0031f22096c7e9409580063e440b4826b2092092404a426b82d209ac7b4824100063e441d585b707621714352948720d20cb418482bd201614dc2878db0857b00147b480031f2241a418483b107560cb43d187a10b6e171433c90550cbe40e42998509147509be34182068427000c7c880370f421e740ff85c706025174834418d830200d20b4c16908ae40e20b4c1690ace41ac0c692db209106360018f91201619cc01d80350f421e74347846d042611349f490691ed223c419080f702f24e14513804f008a13fcbbf839282d305a435286ab209206342398edf13b21cd20c6c56702d21acc3528fb1057a09bc76f41698ace41ac0b4904900063e44334818d19ae23c4418826f1dbe00bc47582bd1f6207bc103867f08250af60018f9120d641243348cd7005e23dc4088057246909be038803504bb010c257418d8ace41ac0b490490d1e00d42398edf00ce522c4ec832f20c2416c79f8df7057a23bc7d880dd058e016c11141698f461e8433c818d27590256a4a8fb0806b3fa401a8edf05e605a4824825d012a000c2058f9084bb41ac0b4904905e600d476f8fe900063e44137902504ba0a24a6e425d9fd2000c7c88edf04ba3ec414297d484df19a412e802f08d63a74a368dcf06ae561a0b4cfe900063e4401a8edf04ba0eac1d88169207205d4211906b08f241a419383050e72366c521886b04de11a47d8900b204a19e41034479800a108c83580351dbe3fa40b4903902ea000c7c8825d005e1e8c3d0867708f2197c0c986a7204a11ec7d84479884641ac01a8edf1fd205a481c817505e6000c7c881ef1f620ccc4358a4f060611bc7b493352015108e1798c7482d30bcc0b48c7520d505a60028fe908460bcc01a80030f461e841d583b102d20c9c6cd8d8f14860ccc7d886a729f6197c81286791b990bce01a8edf099e412417981ef08f2409410380031f223fa4017825d0662129443690690d06402c23894b31eb512961798479204a1acc01a8edf1fd205d425244cf85e607bc23c9025040e1acc7f480031f2200d476f825d005e19dc33c90692016498441b88171fda1296a7d903888f3001417981ef006a3fa40018f910f460ed43d083ab076211e482486a70cbe19dc33c86752fbe41a46e6905b1fa60ad4182829f19cd11e60018f91006a3b7c7f4840b82de3a72179c3311fd2000c7c880351dbe0974017879f07623ec41a78567204a52bc41e8843106220449308a2320d240e4179855903fe539c3349048812b1294812403580c63fa401a80950846102c0018f911fa6095c1d583b102d20c9c23c8275192d11e63d0879f07620d3c351913682d3000c3d083ab0f3a0ec40b4442380063e443d0879d06020c14ba690688817025401a80031f223fa47e9825707561e843ce83b1081605a633b81692e99102e63a906b1fd2000c1d583b1064e325c13a8fb10666363a179c0031f221e741808305060641a4aee8f68812b412401a82f327924094348809485e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa040bb803f00ca0232058c0031f063f74003802f050201941818f59007e1072017c00700063e0c7ee8fc304ae02c47fb802f041a084c648420d841a001a058c0031f063f747e1825707560ec41109257016108860018f83060a0c0c82293351eb100be0179013075611841919028805f001c0018f831fba08340178213860660747ac420d80060eac1d8981d064900be0018f831fba3f0c12b94950ace3e8c7ee83b1208e0d3c500400780063e0c7ee8fc304ae0eac1d88ecd051200bc0038327208a0c149308c91105e037410680b1292a134a058cfc300063e0c1108c73053e0a74058420d9d9a000c7c18fdd04ae3e8c02b93710e564102003c00700063e0c1448fdd1f86095c1d5820d08120ff465140078762001ca4a8567069d001e00182891fba53742b38fa3208e0ccc003420d9d9a404c2698469066240a2003c00305123e0c7ee8fc304ae0ed410e872b20820b5400341e5860a366a094d3350d060c943b1405b80ba016c094901320de3b347e181e502fa01840018f8301265b3c046824104e23c0c00680431f460a747fb869f00be0d32094c05b00ba41bc766812903cb3ccc0758fc2825305f410981e481bf0164234953a81633c0c43a903c80b7016c0798129006a017402d80df066a02c41da82d502d2000c1d58eb705063b541618731056a09cc63840b1806a037c02d817d076a0cd416a8067075616fc2db96cf035e079499580b10ff62b9a058c3b50756000c15980b10e6203ba0f2c06727d902c60588c2f179504a601a805b03ca0f3406f8169076a04a410684670e560b541128edb1f5e40d482f818906e60b0c3198ce103c22152112c03503ca016c06f83cd041a119c02e879f06921e2c2ac8dd11622018c12e420d8e560b1c7ce83b5064104a601a805b03ca0f3406f8169076a04a41068225058e1cac190c2d520360b0c67142c780063df414f8731202d089602d803508ce0894131818906e5098e0018f7f053e0c82112c467006a016c06f820d079a1f9c0b48003044a3dfc16386690e96098a112c035079a062411243cd87561cc41ff43738e6203bc03196ce86431cf458842c78b9216fc2db85c5162240cc341890d01e23bf2112c76d0b7e171411285691a62111c69442638f3e34ec23384170eda16fc2e2856920662c4469887390e7a1ddc476872b205d089659580350b6e18cc3c78d3303a6018c5e696cf26f9083600183ab07623db47ce846708c63e7c7cd86330312169c11089d9066214947d3832d1f5a3d1414f830919e1079602d80df02d2017401a81e5041a098c112806302fa5b3c6fd426380c605f4b6780f11df5089602d80df02d21e843ce879f00be32dc72282630eee08946e7866106420dcc3b14263a55e225c40c420d80060a0c65b41e582d2000c0f28eb71d663b6c76286690db63bc489141e582d2000c0f28263041a19a433386631ef227647c3426380061e847b6806302fa0d24b6787cf1dd640547d5420d800617242df85b70b8a0834a9786db1de21aa47c5420d8f420834031817d06925b3c3e78efb202a406a106c5bf0db63bc43548ec300c605f4106808d1e1a0034bba930883cb000c7d78f8f2042017c33489210e56417a0b4c00304b6093c7b640df80b600d4488826301be52541638edb0252000c75985bf1d860d149f38ed5202a3a9c0f2816910ea3b020f2c003076a0eac15a82731a2904a676284170d1e000c759866903ca04a42338ec906621cac3988ed91daa3b4439c8df70da24c6a163c0f300b50af62b48e3881bf000c12d82671d65016e02e803500b63e5406f8ebb04c709c4111c17d0125037e4888fcf0d1e0e4c06f8261057a18cc131846b0445098e1308263030223bc2d293f30a76155c6918fba857b3f3c7df847319ae23bc9f994c7044752547dd405b8006087402d82830726016c75d824904463efc2398cb684470e4c02d8ebb049218cc1118fbb0302155c2d2422388d632d40ee81811629016e395817d01be0e4c124869304460af436088f110623f2c02d87311f8d016e12481fd00b63bbc79280612d9d088e1c982490d26037c0c4872b0e621af47e58fc711e223bc41880dd03fa3bbcb67805300c2088c1638f24857b09243498fbf08ce11b47dd8fb700ce010c4ec8fc71bee23c441881fd1dde131cb67818305790e4e0018f7081bf000c3348f7080b70b1c02d80de86631e843ce868320ad0c8600186690cca3e32179c25b04863e8a15ec5b70b8a1b12139c0031d660a7c768426ba92a0a0a077c00304d603bc7c3426b853e0a74784422180060ed41d582b310ea0ffa109c3b52a1a0b54359933c841b00f425741699daa000c759825b0cce1e8c3ce868d2a0a121447884ad10621a5414b87030cfa05a476c41b189fe1d920c6c66b00760a7cb5e4169831a390a077c2a11dcd02560018f951ee2091c75d405d8e6600d60779049006a01740018f911fa6090c110405d842603bc8248095204a00d43cf805d02d240e42348edf04fa334a0b4c035012a40940779049042605a40018f91076a0eac2db879f295a3da47e995951e320acc0d8829d03422f3a0b4c0031f220ed41d5879f1b9a09f43978fd3056a416c14f8c7e80bb03bc824803500ba0d2463a405d842603bc8248095204a00d42df85c504d64f542b48fb102d20174a408dcc80bb221c76f959500b9) (ReplayFast.packedGroup 6 0x21e213cc0052b3109ce002971e84df0014a924265800a1c72131c0052a89097e0028fc084bb0014aba4245800a54a2118c0052af10896002933e844300147964213800a3ad2106c0051e35081e0028cda83fb001478e41fb800a58f20f5c0050e290796002969c8227001408941b1800a5a520c6c0050eb904860028120826b0014a164129800a1d52077c0050b5102c6002813480bb001432f4027800a009a02dc41721b900d613c97ac80674eb432584aa805f019ca904001806a016c2aa8000803713cc003c5db2c7d00060c6805b00061e841d5879d076204a40778001000e016c00183ab07620c9c6cd80b104821adcc0e89e080030174a4a805d006600042e285c9000616fc2db952f003603bc017876d057900be02e800100061e843cf93591f1d006e001853b0a7a114c7c74001800a016c003805d031a03bc0f780030f461e841d585bf0f3e0ec42e2866900361a0c99a865f064a1a2c35886c10ad223c44188001192236746cc81ff046200dc6c687771ec9000600280070cd2016c02e80ef0f421e8c0f7818d00361a0c32f868b0d8223d446588ef27e623c4418879d00060ec41d59335064a1da427f85c50b7e1ac42b4874b00661e7c01781b1294e14f40008cb31c7a38ec225858111d608b42ea97ff1ac2249449995fe83633f5c1818f52805f00bc7f3401b800a016c02e8033031a03bc0f7821d00061e8c3d083ab0b7e1e7c1d885c5064e06c433f865f0d6215a471c8cb71c8a366c30382310426373c29e83f1003506c600183b10756016c19380ef03623f840f290508363001402d80070cd20174019818d01de07bc2df81eb042602c4a36804d11e223dc418881103fa07ec779806f01ee06c401341fb860a288c76c806f083907ae00183b10756016c19380ef1b3500ce0c680ef000e016c00185c90b7e16dc2e28f7f1fb219a412f81eb201e51b4478883127d63d5499a9033044249840fd80331dfa21d4103418d81de0174003805b031a3fcca4a80031efe3f6412f86690f421e74807904b28da0c0411088f1270a20c4027869509fe1da433e8207a05a0a7c7df418d800a03bc02e81ef000e016c2df81eb041a19a40c68fd51fde097ca3688f111ee20c440893eb14463d44760803f00de03dc0138fb71d423bdc0d8c0971d8506360c68fd70362096c7d941b18d2219a419f946d089a3af447882251e95063633487a10f3e097c9bd818d03620cfc80f825d007619a43d0879d270a20c4027869503fe13fc18087690cfa081c80b41b18cd21e747628ed9209651b418088f1270a06c4027418d84be19a43d0879f031a091412ec8f119ae4d648104245900a08947a9418d84be20149bd86690f4216dc3ce85c5209651b418088f1270a013c27f82251ec609143b4867d0319089607b8177007e289a106c0030b9216fc2db85c51ef254bc0018f710d22000c7ba83ab04ca0cfc2268eb31e8210240b983fd02ee2d620f5d49500b906367ae8f491eca1a3c0c640ef80ba001c12e803500b6001c02e81eb01de1d2c0018665041a3dfc12f8221292a403c34896b7201e1adc6e880031efe07ec1318fbe841b07ac077874b000619942398467292a3df41128ec504be276480b872b20361a346fb88f1106207ec103c29f1f7507aea4a8be881df07bc0778fd917d23f9423682070d063f52077c1eb01de07bc106846708da09cc13782c7060e081c3cd8b10860f1a0c33e8ffa858f11f4801427388da119c0f78273040e0b1c341833520b90b1e19a8ffe84e700143d187a11622407c80d8683283509be106846700061a34a4a8b11203e3df499a825f1ea637dc9df93ea841b40cc106825da92a2c42106c00500063dfc12f866903de1e8c3d08683266a197c7aa868b060d07ae0f7847308d611c4819900f04de3fca077c1ef1d923b64233846d1d8a09bc760405d800e1adc02d803500060ed41d583b103d603bc142825d041a01741638eb31d923b642368ec10d064cd4398890d064a3abc7688ea7057609ca163c003076a17241d585bf0b6e0ec42e2847308e23dfc8198ff30d064cd4398890d064a3d5481682bb1dfa09ce18182a318e508367ec84731d79017600183b107561d2c19386b7050a01747598ec9060a119c10685671d89017600183b107561d2c193847308d63dfc80782210ace017212ec0070d6e016c00180ef050a07ac65b40ef80b6000c00386b7050209ccc0e8063075610240f5825d058e03bc1fe8f711f2a3d243348693060f5adc9f542c780060ec41d583250b6e1e742e28c9b191e0d3c12280b084bb0eac00183b100b60c942048007058e097464742c78756000c1d8832501de0d4c64b40ef9fb23ecc236958f01dd09ce02d8003000e1adc14081eb303a016c00183ab07620c94648825d81621e842db879d0b8a1d8c3b286830a6109163b2945f0a6108961108467042508867ec83052065084e80f83051fad01761d8834f1fb23e7c02e9034841b3b6c0018eb31d7a0ec475b834f00bb0914500400780ba001a077c3fd1fa902c600180b11eea3e341838f408163501c18283091e95019600180ef1ee23bbc1518fc6805f000c7c783031ec9001e02d8035000e00bc0588065000a3d6400183b107560c94baf8fc31fba16dc204931107fa05945ec8b410342021478180eb037a3ccc61c80972a4901960038003005e)) (q (ReplayFast.packedGroup 6 0x7b42cf818102fe09fa294c9ed0dc60f7c33089ce87bf0f7c1fdc7db27210f7e324806507be196c372837d0ec60ddc1c1829707f61bac94e89690c7a14a437446eb8ff625a4374c1dd15951b9603283d12f4a07bc0f696e68dc716a432f8a728dbf1ccc7a1426185ce0fea123d23104c24974123911084c3098412490c28db70f6c3b346d782f6506236ac35f14851b4e8639249242e091c87446c7a4b648bc123910e8c7f18fc539466f8baa58147f846558c92196c26a811b0ec219522e3c6150b3a524a299c181056113561ec811b0a665962203c4d5080e29b211dc1ef03da08ec33785c68d8b3e4c02585348d875374bfd46c1850e0104140442382fe108a35fc00b275d1af637397368d77026c25f93dc8d73588c26985271f7919de1f087bc8ceb19dc33a87b48d5b0de43c546a7801e002c0ad46a199a633443ef8caa864715b4191469d83324d122dcc4690b7115061ab980889a3000ca4c41f38fd21342043c1f3010d084601f8210867f150419f43418bca0d0234cc1792021130633b9460836b183c0da430789820c1a34ac48329951a4eb72956c841b4ae4106468b8f3a5a8212fd57f04bd1a1ea3496c48d0b181c43b430387b20c0a33fc6052c61195e1e5936c8b830fd4998458fa7525f72189c003062508c61da82308af3185c22587d4866b185c1ea82178fda0cd410b4567ab665a121fdca1107be163c50883fb07a20f7432b43fb87f615e451643fb8ace5e94370867f146628740e481db03c226bc4a98a2b027e4e742f5967514364c4450c81010b820fea340ca7303b625a233fc1f12f4a07bc39282d487f70fec3d6892b10ba0c32330c1c914e5163e2c78a1087bf0f7c330458f85c629cc1e889dd2f4915e62c7845103de4d9c2bc8723272118ae0f7862b0cf6490c12492948cf7090c12d925e8cdf07bc0f6823b0486096485c46658b1e01922c3c5410b0d0c361a982ef0619198637d97a48cbf15e4032465d89fa578a32cc519282d161e2c389cf037a26622c3c65703321e742c346578b5229ca0aad7a50e5a055231fc63f15b919560f981ed29d1193eb82808e8c8f1fbc765463f8fbe2b5a2d4c1d51331167e30a801103e2008c00f81e90e56129ca49459d8c2659fa294c019004657a40ad450785de5d82269c7eb1eed101e2698aca85e707bc0f6920f303249c20b4c70d019e4c92061c81f2be1019606183ab081e1cc40618a110756103c3ed80010022007c03284e9017d05560f781ed02aa3f0c7b882491f2905560f781ed02d20bcc7c140c382aa1504008801f003207c40f983d5077225ecc0180c282ab192432d850702aa101c508859d079e0f4c2cf8763002207b400f85a90a52004400c863d011a123c24c85348b3f0554203859d07a60f3c2948a110a0e192432d81890ec618fc31e859f0a6918fe324865b0ec600440f6801f0b5302ec0e0459f880e0e0c0aa80192b1d16760f881f30b3a0ee20d0d16d0342476a294c0110046060c095440788120f4ca39859e8383070415182a1241507068a6829f22d905562838155038210441e983cf0a52101c32481ef0cb607b43b1850113d9101e0f781ed1422101c4f696ef053e42d412691fa8a53192400880230cb607b42d4942b0ec614a450889690c7e475c14f91dc8c7f18fc14f8163216918fe0b190d88a53101c31f852903da193c32390b08c9f0a7c86b864782c625a231fd1db01e64282203c7a715ad0706207815583e207cc20383b903da07bc7d28197033205544d2897903821fec5654155880e10240cc8019004616a41bb8154880f101cbe589ed03de07b439980208c7b2b5c2e08a428b03093c85645018a02160491f824721ad18de27686ce8c5707bc0f6863e8c534854936829d22ed171e8648247247117063a78ab48b5307bc0f6870a8a0f01549ab83d30a0e167e56581d71331141e008801f017607bc0f880190b3e141c07880eb225a078c16a80d88b3f13ac32b45078022007c05d850722d116760088019003e065c05d897a8b1f07c40f983d12f4a2f041dc458787aa4d5a2c0c259048643120b3c58102ce05c40b9909a8b03160486f8165213916060b7816323bd15e61e88567802207c40f6801f0b825e921cdc92d12622124405974507361012136c3ab2621038e071826c8aab064430684a329f915060cb879d07c24d5a299c011003e02ecabe80be8a5327e44a6810312f9141e4cc80a51421135653984d38fc62b5a268c6ef0fae16c42de9387074e1b7a267c78107fd092e14682d7032e0f741dc82fb05fa092c05680b3004d132e38d87d8840f0b5c10382d2895f16e487544a785ae5cac12e42138e46084a252c015001602f2242c7950bb6200223ec293094d11ee16e93fa88f319dc9ba4335866a1f5220ec3d30bd6575420e931088a74cacb72822088971e043be805c884721940078492883b0d34a37424b851a0b4c9aa824b0565104e30987f30fa9102e30a8fa887ff185c3e843cd800a51ba1b9c5eb2cb5021e351874700b9020e0438083004d0956333805704aa571c782434d812e0114002433f8bd20f8498895d52d3e51bc04b8004866b1aa49c386d30161013e3398507009d01b603693ae864713cc2fe854486431e349098786860f1b5404d84aa800b0014996410d800a0432182c00530090c0e00296e8858f0014beb42bd800a) (q (ReplayFast.packedGroup 6 0x266c0c781cf037a1c440538797082a106c20c859f0c16196c31e4711937e05044ad45a989d606fc38885a9133612ec29181e3014e029450145a9934616a40de814113ad1c464c281cf037a25540a089b889ab173c31a81bf09aa1fe44c285e114b9135626a899f0bc22a722d4c5a913451bee0df8a748cab106c20b86548ddf5544a8697cc8ddb1facb0a45318162007c21c8530837f06fc2758a988dd300042e64579913a11d20e2c455275e1904005843e837f07143f786ed038a1fbc0df83730af11b8e21f83408d7b1fbc1b9436d8fde1154459836c838b07140df86ef0c2a134a0e2c6e90d7a27440e2896a8d7b1ba43718adf0af25a149ce80a315b210543ef86fb0d7a26aa37dc5df0f2e105420d84190322183c2cf463d8c1e18f2374c1db037e1b8c30a85e50c6a1f6c37d81d512e6257c4a286e912dd1c3e561857712d51bee0ea899b15b22aa49ce95f314251b8e37786e3157e1bec2f581d513211bee0df861509a62aec3ef8aa103aa57cc4c88a0b07ba4c5c05693110166097a269c5e909a51b8e37786ed0fea1bbc37d86ed0fb61b8c2ec81d515b21c1c4cd967514891bb60df82b10dd91c2e21e843b0016565a383c41508363fc43a794048df71bbc55b868b09da1bec0a087018ade2b0a37dca890afa25aa377c1c913a115e62bc89d089a71fd431a41bf837e2b7c26986ed83aa266a372c3cd2b71134e3f786e50dda134c3779675060e2b621b6c71706d9134e2ef86e50c261bb42b584150836105c20c967d0df659d45618ab7145e2914554874f0c0a033428884d309b91bee37286ed0ddf13b42d14475882a105c03c847489a74e2445a43078fde17ac0cb86130f3e134cb24936b2d2619f43778725060e07f41b641bf837e1bb62c886e28dd31f7caf98665129d06fe3cb856b095a13b420a841b08322b0c30386e50b462adc2ec86e9027e27440c881bf10e6266c45a96750a22144c52281010e9e1baeb118ad88dd32adc56186070f7e1e5c27684150836105c20c878b14aa1ddc2a188bf116e2004289818f200a04044cd95b728311b962cb86e383b625aa36ac60b15451afe82c85128d1713b454446818d7e10f2332d46f0cc317ac1ee931704c64c4232fc2e327f5196e0a0895e8cab0f3445f85448ca322d428846498bc6105420d8513020a25aa31fc8b70a2518f630589c08c6f275c11d89a28c5708ec4cd45a9839e25ca2cfd4a50969112e3048191083610642b884850895161e20d84170eee1532225c8bf089515e60df899a8a1b18343078aae89ab178c2ef898a89131fcc31a41bb8c12071445b8191082a106c1e68795157629e428981bb020257d44cf4453abee16ba225c41b082e151220ec74b0011101eb8884070fc61f847494407ae22389c3ee8e28874b0a341d282fb056a4d54023801e87bf1bec3f49648879b106420d8800869b0f842fb9698866b0cd41ab835b1b290cd65a5835316c10c166dc8e7b0e9e3a32181c3e12fc10bce37087db2c910b1e14582df2e0d0af616f828b27864d3432b401187aa17cc008412b803e04ac09880ad2f3909fe1ee81ae84f300f4030943500ba5b3a139c1810a19085e18496b103fd0046008821684df004419a4265802215e2131c0110699020e008808284c30044225425f80220f32125c0110495097600884528477004420e400580220012086c011021908960088304832700440c9422180220c0a106c011058d07f6008942683f7004413c41f180221a2a0f7c01104e507b6008826e83d7004413241e58022098a0d8c01104bd0636008825c82ef0044112415580220882094c0110419048600881fa822700440f540ef80220792058c0110225025600881b0811700440c640658022048202ec01103f9013e0088128804f00440774023802202c2010c01100b9007e0088026803353143dc4011803e00640f8801103de09fc120815500420194011808b012a0e3c15e86e280470194027402183de09fc0f680210e66008a0aac0230fb60bcc13081ef04fe07b40aa80210482004400c865b0b0e0f7cba68407047649bcac1808f093a05dc29a863c880f0bcc36a827e85e729cc0f7827f03da0554179802087bf0f7c2d484072ce64e7432a440789aa16a21efc06514e50556032804f07bd0196011827f00ca0f440aa866487bf008c13f81ef03da05f418dc7332c41008e2c380232722197c01142f380ca0f4439797a48047008c027c27f05d229ca011c27f048207c4027802305e60f7c1c7838d0f0a18fc7e88fd30629008e18d801900460bcc0ab83df809e09fc12086510c9207bc0f681832dde0f7cb1042f385e609fa18dc27f06360bce24482f286370664027827f048207bc0f881ed0b3e101c7e996ef03060c6a2cfc62b0b3e18fa315c27f0482194432481ef03da18ac79a96ee809f013c13f82410ca219240f781ed080e18fc2cf86370041167e13f82410ca219240f781ed0b3e05f431b9620891309fc0f781ed091200822cfc38d06923c7a244c27f0482194432483df8c6e101a027d1dd04fe07bc0f696ef05e618ac921920f04821944324801900461b3ca61845f093a122493d9293250e013c02f869f110a4fcc22794a70a764a7c0be94d884ff0f7c0f0827e87bf27b437183df14e514a628d85a284ff14a44f686e3159609fc37189ed07be1a0213fc5eb03de) (ReplayFast.packedGroup 6 0x28c20a8417083212d4191889e889717f405184150836105c20c8587152106fe3068637037d0c8e45e8322837f046c08e800908962ac45208a6f0a861f6c3ef8ad5037e272c0c8860908a5112e08e811b020215e42fe844b0c7e19260f08a648c7f17f420a841b082e144c45a88b7117a236cbd4876d0c4a18f63ed87e30fba26e47658a7c8c6f05e4ae2460d8012105420d8417153a2b442fe85d30c1a040408e8abb0daa144a306c00915a21834c1386368c1b002456885d30bfa105420d84170832028c2c3c4b50d16227a2bcc0090baa177c54a45118012144455885d9152914462e885d31521114e0048ab108a62902225c191039a15e220ec4df083a06ec0e5844b073206ec28881e1137114465f8850d2d09112e0dd85870bea112c4e28bf103c21834532444b8376161c31e85f52afe2fc40f0844b146e18344d9444b8baa17f429d84150836105c1e384530e9e144445c892b0f661b843b29031203a400426384bd2a8e112c78780ed1dad18f64ea862b0c6f078453c462b97e2183e2fa860d8a1a4df22c3c1cb037515e65328453146d150e2ed870688a71e5420a841b0832176c3a78452883b10743ed9614883b137c20a841b0a860e64b118101037617f455b85d1083915c646d86248a93105420d84190ba21afa2a1c00909ca2b32286c0af03d913960f08a7489bf25ac0ee81ba8023186c00844b780ca536a242c71b2ec511d61e9825c88b707bc510444b80ce116c9ff441d8a26104ea8b8624878b201c46e8624837f03143828ecb0eda002420d841708322a94302854311862024b1c84e4837700245664027a6d6588c131955080131bec0df84ff08ea13b40048027078a2b244ca841303750f161e2802700121bec0df84170832107431b8aaf01963a921cec415083610641ce441d878a183c37d4413ac5a168a1e2c027001218f40df84ed0ad606ec2b78a8d06e626220ddc027001218f423a8ac906e62652013c1bf08ea13b40dd8a830e0206ec004847515920f140df85dd082a106c31f8026878b1bec0df8475020a04244b2966f147d009e01381bb08ea1bec0048ac909761c144568aa3082e106426f860d018e55444e44027837611d437d80091592009c56384bb0e0a063c0df841b082e106424288ad09b62a8a0ddc009078a182422581bb037e17740c786fb082a106c20b85450caa22fc3ca88b715c6107428841bb8c1206fc2ee818f0df613fc20a841b082e009c209876d0a86167c45f8795116e06ec4b785132cde0424524444b837e13b42b78a88878b13b454481bf00121bec2b783c5001206fc20b841928de031c7528aaf0df651bc06381bf082e106475285dd082a106c209876d0a9222fc45b8513020a04244af966f14710f164eb84bb08261c143b685e3138100260df850d0012063c2ee844b078a181c3cb83cd117e06fc27689bd096e161c2b88a51027e2562225c4ed0366584c004850d037e17740c783c58ade12da004c99b0012179c324850d0c0e18f437d81bf09da105420d823b2a7a04041e289bd0ade18ac28989490af222ea1e2c6fb0012179ca9e81010c7a192428681bf09da105420d819109aa22d41e285128013192428686070c7a1bec0df84ed00121b943878a81131615bc2f5823b0c5626fc225895a8e1f192428686070df606fc276841508361c440c8870f113e228c45e88b90e2a17ac11d953d137a04042b785128e2b06fc276841b082e26242b785448e1f18f437d841508321c3a388c6490a1a18f437d84150832135444f870f896612d437380a32bae58244bf46e58df6105420c8a9d133e575c11d80a313aa12d40c884d5113d0026286863d037e13b42f48009078b15ac2b783c480131bec004874b0c0e06fc20a841b082e144436ac8b50d1722f42a24649837e176431e86fb09d64e444c5450d8f2e18f437d81bf08ea19244ca850d0d1617642ed8a932c2a2b1a345c4750df608ec4e481912bae028c20a841b0832233c45284b509d62a4a324c7970c7a1bec0df8475082e10640c785dd0c920f344568aa309ba136c06387050e1a28a4999840e8c9311d436a462b8df606fc20a841b082e54f41e981012ba2144c45a88bd09aa150c0c887771369135620d84190f2e181c43941bf837e29d426a8ab715be1fcc2f286130c6a15ac23a8ac30c1f104c3b684bb0e0a2aa42f1c41b082e106430284db2d1e150a2cfc41b082e1b9226ac6fb09aa167c55b839913a2070c4b544d589aa266a2cfc4d50c561bea286c4750c0e183c4ca823b1391135626a87bf0f2e1434275859f1531135626a8475027e2adc5618a551e86181c2c387db100e24e479144d58df6063c3cb847509da2a24561870f0c0e598c56c85e30ca912de3cb86070ca90e762ec84b5073a144a23ac4eb15321a2c37d84d50b2216242b58415083219244b084751136228438889912bae028c25a84b70bbe1b847bd8aba8e23105420c80a70bc212d2324c6fb09aa16442b584150836176438a88bb0a260404afa899b0c921c4238ac68b0df613542c8856b082a106444e88a508ea12d405180a72bae2512388c5dd0df613542c8856b082a106c2898511020a1d2c004896e8cb713b4b09459f8bc2105420d8419031e029c2cf44d58c2213542f586350c7b1fec37d450d8a1a27422d4c4150832177cb1a964689ab16a430884eb09aa)))) (q (q (ReplayFast.packedGroup 6 0x1b5a25ac427096918360ea8c1489673a1c0eb8c150c06072c1fd8c630c060fe425984d50c560f4c9af93912cd24d74733860d0be208622ddc5bb1b69183669895f31ca9180e74381e11c3509be365826f2d51150e1f585428be30f74bc944b39c363a1c0eb8c150396318c0e581d70be213541cc844b096618349bf957f2b6617ec6bf86031cce409c698461f87764dfa306cd7f1caa246c69845f198c6135498c83990be2148c2598e671afe17fc30184c91ca9180e6db97d90cde39e22f8c5872cb2178e05681ec8b771d3c73b45a98fe259f210cc28d0e561cc4aa182b50c820862259c4b3089630522cfc59f0152029c5e4459f9a3602946004587823202ccc1344d589aa2e222bfc3eb07ca37922bdc7a1279d080e101931c8af30fac1f48c648aeb1f7c7454009801223b22a6c4350a6913560ed8b8909aa073c60a40b783321bf41eb828d25725644a678451016e044c17b84a689ab13540e18c628a9356dc9ef941889ab135411d8e1a8a870f9c6c044db8e121f1c34d84da8a270a341ee81992572533cb5c811305ae129c06980d10a260bda28bc18d2a61144e2db822082530f5c09482030de24a5a286c2e31afd0ce6177833889ab135474345098bfe2dda0aac0d302a913969bf88d7015e07ba190d4cf064113560ee8b8889671f7474544538bfe39a21eac1cb03ba2c22167cd3105ca33220efc79d03320f540ef87ed1e8e0b3ca688eca86cf185426987f509da0d9a218d46f026e063220ec5eb2baa4c44022841b83de025ca374419adc6596404b81ec882f5794b4b43a582420e9220ac70d2c050f361bb95c4879717dc2bf439da6d65a7c2864397822601aa0f9c61709ea17bc3ce87b5270e1d6c1d482652d4a1f5a0ddc6830875002600481d70375013e2f7804f0f6905de38981f2801300240bb8acc8647098cae0426f810a04e4040801e837f20942a64177933606fc1ce8417037e05dc1ce826f0646072c28889d086472aec2e8857b0ada25bc5638aad0c021e5c1e583cd115a0c8c0658396879706441cbc14113a909be56f81bf02ee0e7456c84170bee09bc1cb8a750282150a1ddc0af016a007a1cec17715b206fc0bb839d2c8a25ac0e396230a9227421cecad9158615d42894177837e05dc27283970be254f44b58575158615240e389d0872f25ac2bd8ab6872b0d4c266417783c2175420c841b0f2a06fc30f839d072a2494439819102ee0f2c1cc968514ba16a44dc439582ee188c2ea8395073206b408e83bb0f5e1d2c66681e114ba29a4a0a857314b10e560bb81e1079505de311861f0baa1e5420a841b08321074229817710e6227c25a80a3086105de0bb861f0c46114c2ea84b30dc210742568191072e14240c883970886188c26a8049015a0e540f689c4872b175431183950f5e1d2c7f88a45023657ea284ca0b135615b40a08a0c872f4e741cc81e113f905de30f862308a6175420e87950ad6105420d84190a2e028c25a889f114a21cc1cb87af0e964e2c20a81910af2046c9a08f4d0b62142450589c5015a05dca4945798b0e2ada28bc61f0c46114c2ea841d08635a14b2c84310b0e5a1450585230c91114e2ea84b30dc210742568795082a106c20c8925125a21cc4528191096a028cb42965909aa114c28b89c488a710543d2845289ab5a1422184d488632afc5258431142d1356b2c96850322175426a8517135626cc218c3dd2c9e10c228bc141082d1356b428a0b138a0f7415d81a9051e04640f64431882a106c3a78ff12806145a1e5c41702820f2c30189d0879729d40a08ab70baa1e5420a841b0832274454c81910bea55fc439953d148a22d42cf439d837e0e741e54417958615b455b43cb95860f2c20b856d0fba10c40f08a6514ba4e7420e89fc88630e6455b44178aea25aa1e5cac30ada15d40f081cb082e0f2c4dc85790732252220bd37f2a6e299408e895487972b0c2ba85730ada078498c85f50fba17542b58415082e02bc2d4896112aa25644a7953d08ea10c41e580650b7660543a587af124a01c47f584d48b5302bc05a81ec8b3f04043a785168967105420d84190966229449683970f6115e64e4856d13890e762bc839c8b0f3fc452245498c3213d409395c1209e03ba20ec6e70b5106fe0df841d0376152456181dd0af2161c0e589488b0f15e42ea87dd0c025704063862511b24e24191895e8af3072c0a089d08a9306fc56185490376266c56c851113a2071c4b5454993361bac0df8ac3083a1e5c0dd86010202266c08e8141156e27440c88548883b06fc20e899a8a8707344e84513ac8a25aa267c717099d1446ae084dfa6d6098cb11441d883a2b0a26ec5ff0f75107656f81bb083a07342258a7488a729143b2874f2001112e3f89390883b06ec4e88141073b07744b54323882e10642ff84dc837f266c0dd84df083a06fc19196230bfa105420d8101023a14445488513116e236c31287db03c24e4452e432389be10740df9623020204749b580a3073a2ada0dfc60d037e0c8c0dd85fd0af2105420c81e114ba112c0c884530c4a1eec46d89fd11420f74b3684b488a726e43ed87dd0c7a29f43b680c514c21c142f1444b8bfa1e541e6859f11b61db431281cb0c790c8e0dd81bf304e0e643068579089615e41918453039626fa229d53d0b62105c20c932b018e3a945474323b04e) (q (ReplayFast.packedGroup 6 0x5a5c706474d8c461d34255476183962c2a3aec1cd16c11d6e38c97248eab032c70647539a761f846844751846a08b41c5474d85260b5205cc00301711cf66de964719e11ceea938c288c7f3d3c141425384a60d8ca3e45818fb6594220ac6170b510f260ee8b3a819f0f24067844b288d0b261f682c8819f033c2c0841503ba2cd22c0c0cf03ba2dd220ac0cf025610540ee8b2703ae2bbc2888b730fba409c5b644158396077458142c9843e0b22067c3c91dc2033a0e3c7f72721033e067812b03ba2cf42c08b1f2be62cda067c3c91dc20f24095874d019e570406381c70e024e4439e41c78792033cae080c70e9a074c9c8873b0c7e306a067c1c71722071c58581c70e02033a0e3c1c718da071c1f9812b08291d3609587db03ba2e3c48d8b2a8e932d541778b4a882b31ac0e38c312c8e1054492473d8e7a2dea3a3c1d715f11cf61d98b2f17262bec055d6470dce02ac20b40cf819e2dea39dcc1b0766302a396c0a9014e2f322b4d5670629105649995ff18b908fe11f856887d35efc9468b68877f1cb470643b387ea105213cc279291104663d2811887370df43b24313a6c20a341d983d106250dbe1df839a84c315b41b741f187c207c20d8c197036102561f383eb07d230da045c7e902ee0f6c393808b0b661edc37a809504c2554a396c7e31ce11c9e1ed808b0f711c7630e84068e0f3724b238cf488f70efc23d43c983c21c1a061c3c9031e0bbc0614715885257fa383c12b2e165f1438381dd16b62ccc5918b5d058e0af45b2979516c51c1e383812b0fb65f140ee81e106062c8c5ad8b3312362d8a388ce0301523422383c12b0fb61c1a384c7091c1d1c1eb8595510e0d1c3ebf78d5a8e1337f448d8d008e0f07740f08b6516462ccc8138b5c84ab11c412a404185020a1c020808c81730a3405c423381121b34119450daede1432380cb8f0fba2e4231fc7dd0c7d1b5e36b8d71019630d237ec6cb004118fe0e98c1885fb4334070916284670e0c14340b984660bf405c83b884975024119824a874b0a341e8863e80ab01544d486e11de90bf617e823507490c4e18982b28df719149b2463fa6f218fc15a428f8df6032414746fb98be033461b4249a4864a54124920e8de34b6c2b446eb851a0f44b0d93788337066c9d9444980ee1122372c5d50ba62dca2c0cb3f0fba2cf2224d62108921604851424fa0fa093c838428f819635d2050c28f01411b66365976a8daf03340648c5c8dab185cb3e422b851a0f5cac882b52b921cd4252820f04551afe1eb8eb88d370ba448f45f38be60832345c5d11821136e26d8c6a8cdb17542eb8bf48cab567c15b46499c06029c5f9463f808e50d22ffc435093d0ae63cf828d077104d62ff960e80970ae415b804b026918f61ee93108c471b641b0c09f09550cd61b083351b8d0d8619a8b5506c2363a306cd951c4e1d3c70a460b85fe193411e460387d60fd4c00457f815a02cc07745798622546409844f989f21d222bac0ad0277051409d4081815a0202187c6192656052c0c6412b8396075c0958ba502560c3c283c61d16010c3e2ba830e89b731843a78c3c861f04ac283828d0396136c9ae9807079631ac0e583dd035a31840e58c3d18861d3c7f883c7125621742f883dd05de051418781a9015a04ee09d801e861f0f74080810f061e007c0fa80ad0565141e283857589b604ac1e5852303960fce63687dd18d5033e1f980cf0829141e283852309b5143609a83b88a0f072c98c812b18b2072c095850d0a0e30d2286c1cb18d9141e09581cb0992317226dc12b096707841b9c1cb189d09fe2648c48825718641b983dd02560a3499580d101de02ccbbb81a882570dcc2598619029657040a0812b04fe571226ac74f170104aeb7283dd01b256cc006812b304d09fe30c814b2dca0664b7181352b664df4c1385b70629028605680a10b6a09fa268c3570a0d12ce0a0944e878313246c943738282511a1b3c0091dc20bc2188c017001604c2178c64905e20c421a6c0af0fea140a178c00905e2180a188c60d1c350bc63fa82b106ce05ecb1142cf9eee19dc391834c8457134416c40818166007a004ce8906e613542598009010251cc1c182ce810315fc70d40098966582c70d860d0a1a12cc2ce837309aa17acb3a866507ba4c649ce805d262e4c442dd87650c46028c0808e1b07820ba42ba85792d5e2494495892d12664e2442e88a501e607241fe8c3b18b631946128c572bfa0c44186860b0946590c3e584db04560204178866d00124312286c50d06e5167e0eb8c148aff0b9c698450d8a1a386a2a1c28d0be204dc0c681ed2dd64caa19ec33d12710dce744811982320dca1cac4a5285d046625984eb02310dce1b981bd18c5046625981190ff60dcc0cf84d52c123d0cb3080c10b3e16ec3b2916c86e73054259812d0233386c0ea811883d310e429a41199c36135425983730b3a046431e86152656034431f81ec823318f42ba813f0afe305430a932b01a207b47d4813f0bd659d42a181192832012401e81e90b2e0e520f4c1e909da1ccc9d7814d1c5a57cc71846498c7a386a31fcbf11829150e3328d3086e7386c0ea8e1b096613541b98c150c7a59d42a18615027e159c2ba83959b6a39dc1ca8de28c47176c2ef8e4a86e712cc60a87ef09aa0dcc311863d8392318a311c6132b66) (ReplayFast.packedGroup 6 0x22c06783d50bc20022067c08b039a12b49ae80ce839b072c0e6440d85be51aa0e6c1d3039a3164abf83f383ae2e920e6c08b0606600c1e7880503a618740959437102e4dfc0cb85f527524c44611840d07e607343d486010baa1c52206c3cf0f3e1fc430b87d70ad2103240bc1dd16191ea60ee8b04839b0774587408b8116074c3d481cd18c51ea60458e1a847f4e4c11f408b8396074c40f87a90fc220640458c6c8f53207c40b880503a6076440e8ba50606316409583d9023606a405187a918612076635881d2a95207e0e98c4e903b59cc1814819989e1f8c635481783a65c2cabf8b9a900b074c0e58c34900730d40e68d568fe704440c547c59aae1f8c6c343c987b64f820e9c1e103a60f246a0935d1aad0f260e983c88e7b1934b1443c1926e0c6e493873d1b45074e0e9831b03c20f043ed96091b290f061e0831b0a46200a1e0c31b02561fcc0e981e107820f44b0493970fee0d9c20495650d5a08dc3e28c97100a36fc406c7771b1d2016170924103ae087c5eb47c5a6324e746df97b30f8a17f438a8daa8fff161c05081ec8783365c40293190782364218dc1d3101a0c6c3ed87f303a6200c225979b0fba05e4b11431b83a6203418d81d303c21ffa18dc31b03a6075c40c431b8fe6205c1e9831b2c46206e3fb817908190c6e40b87f303a6206c09f83d32b8a0e0cbd0881d046e0b840be831a903b31cc64c891b1925206e3f9862b102d0c6e18d939090332efc5f0902717b5205e0e981e11b2e33948138d92901b075c5ef480583ae2f62401c1d303c236523ffc44b1b291fce0e981dd16951f766df87dd1b791fb60ee8b408fd75c5ca1047e788ba555ca0741d38fce4d740f081d30fce186cae594388e0f1c1c42847e78fce5c640e947e783a6186c0cc97c52aa25b943ba83d903ca5da4909830302b50fd670d85731bf1074e0e981e103ae0fd23ecc13f0ee10fd69ae83f48e0f22c445393230c4910b62b68c1087eb18741fa84072ce62fca1facbf31c5204fcb39957f2f7a0f640d6860107ea1c1c09597b10ee210b2383c13f2ce655fc1ec81ad0c025ef40a082f12f62189446c88db1266249c79187071b851f562b685731be91c063bb8be683a7074c3ea87db289e077438096ed15ed1f560ee8b9115ee1f3c3e8cb7b09922dc23e7d31916f6409c59547c986061f1e2fa953d064606ba0e9c19f03a651123e2c56d1b611f0e3f08dbe8f730f6c3dc47bd8e4a0312284c5fd0a111ee63af97008f6f00f4a31468b8bae1a2a3d9d71728851ec60eb8c188f5b1f8c60c432baafe0cacb2c479996a62e343bb8b8687470bbc1f683a32aed14c63ed9655080d0a6e17783c310fa0a6c42d976484cf17b4298424f849e0934133915885371e5443d887d10e2249c14d4791a1c6058c8f04785809a10fa3bdc07102ad133e26788c52ef51bfe35480208d0b1a9ca3d42bbaece0aea2f0c7f72cc1133e303877a85530f0c14582a8809f1fa40bb8ecb018a1aa402741df83be5542179c6ff0be5081e1d682f9040d0aa6386868484cb0a2c16e885f10b6212443e82a905e611ea0d1c1770fd2068c132408b8fd2133c04545cb8dea1d9a187c375061d16361f58880861f0bd4b9c4299aefa332a0f9c82307dd0446088811f003d068e2c684f503e5030e5c5830f16e21eb411d960b01821e643fd95e902a61e4477085cb0f2e1e145be8af916ae2cb45c185e107e2103c1e7812f169a04240d180c3226a207414c958c8f2308ecb0587850f621fecaf48ee12ca21e423d8c1e309751e665b887fb0f62179409687990f5a1854a37960b0f0a078c3d9840f01a251cc1d383ab05aa4f541a287352d1a1a4a3d9cb7b16560af459d467f894619fca2d93c28f632dc43cc812d2c16172e3fd96510b951eb609694508f33598c5c746578eee2d522e5cb2b15ee2e044108b4a861f2d845c5830f16e1110e25185df0f2a1b9c17380a9278653f4454839f109a195a187c4430f62172a032c4f50b12179430a8fa928de034418780652cba12da2e5c7ad0f32110c30a8b8f0fea172c26947ad88861eb43d8c7a50f3214a43c38665165657cc5bd45298b3a14a23d6c7990c2a2e3cb0f84d309da07542d18af70bd21e740cc969f26d64f6c2a847878f0e2e3a3d4c6e70f52591a3d5d6df2c8d1ea69dc892c8f371814b40479983922c2a25ac5d9094612d23c9c37728e51e465978b93169e2bec4108b8486b30d645aa478f874e0a44a9c46ab8d561152294c7ef018a3b2c0cc86130f3e17ac15884ed2b6655440d585590c4614a23c3c7df1721110e0ea8af68577110c15d46ab80da0b62257d7e90a1612ba16cc6ab292a0b623c2c0a9014e2ba215cc19707ba0ae2164c867059119c643f88d4842f19c410b47819e46375a317c3cf0c5d0a161a882848efb31242238c448ef71ddc9a4470f9ab61c3cb41477998321f7460d47758c365694aa843218d520c823b9c29128390ca61d683a7065110a62148f228ee358cc6e342618eee09823b7c8d90e8f24cc6ab8e292bfe383236acf231885114e2fe84528bdf30d43868c5c8607033c0ee8b7083e717bcb5381f2819f0c0c3ed80cf0daa07745c8830303ba1d1c3f08b608e8f077418180cf1dc21f6c36a87008607141c30c812b03ba4cac595874706062decaf98b8e8e8f18745af8ee10e8e57cc0eb8af08ed3))) (q (ReplayFast.packedGroup 6 0x54f408080071b0e13cc2b680070c02174438a8e70854b078415242d19ab21c5470742cb802203d411081e130060a967068d57204e3422110cbf1026e145c0f640f582820784168801106ce17f42b682dd03a608842e882cb0c4a19bc46d88df1c5634f472f8e75108e228440a83c305160b7c05480cd096a0a9407a8e4703ea07dc03a8cd507065d1a110c01105a207841b3936b0146588c08082dd03a615b42fe85d104410b76279856d0bfa174431288d911b6211c45b821305ba19bc7158d3d1cbe39d41e9935f078602a42518cd505ca07dc152839f07421e6a16ec05119e636b46d284dd1b81084eb1185f72d3e4dac1f08101021e54e428a82910e963ddc109867685a305040f0801105fa5f6402882d0844315c42798847116e145469d8d890e960f0c14582df04410b46315839d1b2e19bc71542cb8cde362a155c7151bbd099614582dd077a0d4c132847b061a21f43a5884704435aac33b411185e2077c004401183ae088437c82ab00222ffc60381112be6077c609422183ae0aac0a0867b03d6077c11042ab8556075c60842ab82820d9c09f862e852715b4251862511b24e2445e84e12cf23b4a106c3530b19022e3808c1a8023075c106861b2aa204fc0a080c700222f9460681110bfa10b45e385a91e162f4c603870505160b7c0454011841a050433d801084c31db41e28ed2802305040088221801217f40288bdf0cde3062008c01103d5083660881eb028219ec09f9803041a05041308008841b0504c0180090bfa01445f0866f1839081e0f08bd883d707845f9408b87da022a00dc56d003506c61a9847a822b15b4337408b8e0e0b2a028c0510bae17442e981eb022a022c0d893a903ba072c58341b180a2175c2e885d303d6045404593e2822b077457793a916dd022e0f5808b2752511a045c1eb00a218842e7820707b24c441108301011604540a780cf10ca0d9c06981b10c3618742d0878b03ba18ea103c5d10bae077457941eb80a2173c9a081e10ba6175c0f5935d17d507ae0f5935d00a2173c9a081e10baa1ee42f941eb80a2173c9a0868a80a30a4c028944e823f0784623411183ae07845f74051860201441ec96732752046c9a096590b62047c3ab81d3028204fc9958225079252c4023811126ea0aac0f5832c823f01449a085b12afe59649d4967305261d5c0a0932b28865224be980470222081c0c0811f03c25ec208fc61d0ffa13bc10486c7023d0826a8493d5093d081e028967327521d5cabf9659268216c499594430222011ca448293027e18743fe974306565eec11e86d3023f0784655411187025a44b4586c50d965212028c29306022e6c0e9814105e2014438d9551044a04fca0780d1001e047c08882ab040e15ac2b997d1010611f416881d70cf5081e1808b9b03a6554409f81412caa089438d940f02220aac30d93132962117408f800f01a25d243cf8ee30c3a081c0c0817d041a0824168c31f07e90826b298208841b5f3c1068f93086654fcbe3420d8e6613a43ac4209895617e2103c3011736074caa8813f0282089438d940f02220aacbe7811f040e1c6ca0794b10c361c7c0f583a72e4e0b44b6890b6840f1c6ca0794b12e920ca2088d68b2f0e08b49dd405185262e6c09f82930c3a01443fe83cf17360504178878b067a04442b997d109d203048d381e10c910446149811080a30a4c5cd813f0526014410381119736050408882f0840f0c045cd81d302820bc42b584af0ae6048c09b875f11c65cf4be885350e463e4c21a923d094d044614983cf0bfa10a40f08be280a30a4c1808b9b03a6050409f83810f160bcc0608051026e1d7cb9e8f292d161bd40c6820680a30c040e9814105e60f6c09e813700a24cac3ad820d0b624e1c18b872680a30e04068818d0222082404286c52f560142106c30103a64cac3ad85b104191d661ea97d08eaf0a4c25943cf83ae07845fb433d8fb2076438042f5867a3c8a149c30126ba022c3ab83cf0526186caa88fa901a2511c3e481b103f606a4aef868685271d5c9ae9321079e18743ac93a90f925cec1b38ee12f86168417a878b03ba187417a8293221a03cc948463b852618ea3acd35d288d1d5e9ae85068df3075c5e3462f83ae306c130cc0b04c22f9a2b4c1cb07e5148626e8e0885eb0dc42b4862e82730f641c08139000655ba09cc38107b20bd409c852102865a4400f46c584125bca35acd030ada341233dc42d1829195e698856d1a5917ce0eb8bf48bc30ba41738c7c8b730124b154569a63e1ff22a6c0692e5914860ce87728a1700f4112450583ae2ee21fac61b296211741fa96d12a7e4eec2a643f585e217fc28297c70ae60fd40ea8bf88a0b17fc30e850507aa10e4277431f863e1b12282cca303aa2eca23ec0d101a61fca194d37506521c7a1e4c61b09950bce1ed83c92e020bcc37c8757022613a4399847d0d561ad42f944af85e25ec40ea842c88a72d843f18b8e85e7190432182f2844317d481f822084930924282867b04910f56bf484af0a1616e429042fd8c02114a17cd3ab2a0d0b5e3f08b908527195c5c8420d8e621cac106829305ad0b46a5887590f1907ae1d682f903d60b52155c2d12d1253fa074c2fd01ca03a483c41cda92a0102067c14b05560634a9880ee8117022c0e981dd019e14ecaef8158819f1d74585408b83a6) (q (ReplayFast.packedGroup 6 0x2edc5f382c9067105de0e5811f0fb6075c9c88ba4826b033416f91b309d2169208fc7db026a078408f97952871047e0f0813506021f6cb8581cb17364dacb1183e11eee5924b0a81ad014604043a586e1023e07ac178861702ee3ddcb24969303e21c941ff4135826a077422941358f3e0c043ed8ee303ae07840e5830710320504b2a861b1d96031409f94932b6655443ba80090f8a0efc3b687051232371c1a194b1001a5a141a580c707720bbc1f682cf1c2a04d41ee833b0d9a022410d82848687371c3ed96550f8a0efc0668301070e32ac170821f06aa46ba19cc35506710cf6a3f95db03550cee19d8ed285af0b5c5b042ff85fe38a2194c109084e0da4af841eb8a765f6c0f58c4a826b17f419488c3101204d427184471be50ca63ea85fd0a963b4c2238df483b3076457b431faf861354119431b868610220ecc1d916c10c5e3018d5b07da372a186c76f0c49099e7428e51076635ea0d8c2ef0361013e027826685eb1ddc17a42bbab6e0aea14cc3f905310c1e3d68bf285ff14ec3b84111877a044209cc11b02710bce1e987c885bb5ebcad442a587d25ad214ac3d30f8d085e37280c28403201469f40d18d720c1a00cc7a1003102c601b8216800f072c100800707320bca003c1cb000e30c40e580b1000e014416e8295054a0bf43a78ff1125621740e5820107a6001cb348c4301a24d7c61442fd839631aa179c00707e50b7610087f727220a52152c1cb18790a560038568848b0bfc12242498396075c5cc4233ac0a1eba106cc6d0daa318a100c1e1000e0dca0f5c5d309e6145445d88a50ed107a60e58c4a83bf072c62840d1878607dc068419d8e9e396a088c3e52fed03461aa97648163001c63040ab8dce105c100404f833a0a92003c1eb009e5544058971700a204fc3f88ecb0282001ca58821b0eda186c785891903a604441cc81df0182187427787290466104412483510a0a1e5498a80ab18fa321c78b83a2809f07ac30d80070162159c0a081eb009e01441f180b105ba5da409f879f03320a54132404f83d6001c3f487bd009d02c60a081eb0c36132c16e80d3000e034405882f300a208340f482fd01a61f9c06896550e6617fc0f642fd827e0894a58804328c214d2179d74903d50b76aa881ea83d304440f4420d800e044416e41e98c3a13ba088c1eb022204dc30d96e5000e1e7c0cc81e9054a13dc3f88f4683d307ac00385ed0c361e7c0cc81e92af656cc2e684f70a323d1c39885c283d307acba98111800e07ac30d81e9028204420f4d685044256ca088c05103d608341f1811104ca1e7c0cc813f026e0a54aa8411180a208341f181eb0f3e001c08881e907910446028820d03d604442fe80070ad6554406880d3079202c417e82f311b10bf631281e10cd9020e0688082852b5cc4bb7829483d3066409f813d069652c41dc9461052202c40f481ec85e722f43b685ed027e07b42a394b1087213c4a308536841b07ac1068007027e5cc4a5897490bda186c3cf81992af607f435487e90189083610681ea854b17b42e684a904cd08363f48eca83d7001c0f5820d073205042cf420d83d6050417841eb83d6001c1cc82a5000e07ac1cc9645041a07847018e0d2be6389a16ec61d05b90b2e17783532895083600381eb0732088410642a583c23422106c2a503c238a20f5c1d7059607ac60d8ee1041a0bca16ec59909dd083649b8927041a1ec2165c1d7059650ec16e85d505fa13a45fc42fd8bfa15cc31288d912660bce791813f17cd0b76c018c188597075c60d40ab9bae2f9c67d8ddf015637b2130c4a32bc108366029647179906c61aa944880230ef410640078022001c0a083670bfa009c16797b3036209841658d791c9e0b7449788b10c4a246c32b42cb804e3a02130c2cb0022001c0a08027059e06c409f8e811c9e0bcc22582dd124a21841e4876d11aa098216ed6471a59098616e8260859706c40088007059e009c02882ca84c3148468141b18022001c167813f028209841b39551018e009c22581d305fa06c40f08708836315b42fe85d1052606c217ec56d0bfa0bf46b38cdd0f7635ca17ec56d0bfa074c2e8829305f906c62e886250cde23946908e051bb2202c0d842fd8cde35aa130c00702820d9c2b685fd0ba209841e442cf826e186c0a0879f033217d4110957b0b9a594c132cecb0e56503a003c00705fa0b3c132830d06360c5c731431b800e0b3c17e826519be35a46bd95f31ad90c367428d2f1ca6246c6be42658022588c31b8011000e0b3c17e9623020204fc0e9936b01463a0c18683171a4a376c1328e08862f13248138d18861b07846a842fd800e398c186801117e20b3c003860f03c20bf2186c0071d050bf66a890271a050b3e003801104420b3c6968e4f2be6398a179cddb2be633da16ec6b52be63822167c007002201441558e80859733ac6d38d9f2be636ca155c22103321e74b1185f7027e0f84087953905220ee4adf82ce842705041b340f59cb63fc449289330f01001e0a08367027e001c07a856d0c02174431288d912663c8c1558d48800f001c07a814106ce084c165856d0c021744312866f11b224cc791813f1bd90b2e2b686010ba20144312831b11b5084e008814106ce13cc2b6800701ea18042e884130425001e0a082cb002208840e985f501ea0d9c2b684f3054a) (ReplayFast.packedGroup 6 0x4a6a064c007019603246b741d9800e360a068c0eb01e203cc8e891a501a244720d8c0072819034603094528157034405581c9186903460688c6b039202aa068c1b101560c0406880f92c3e07246368c5d18620b1c62c41d7800e5e020e9c1c918d506c60039781015702ac0d88051039757d40bc947283630f4c29d980326d6588c3fb83cb021e57440c8d74302bd05560038e7a815702ac0808e2701f31fd4b0a40ab8156055462880f91ab10556b22936b01460404b0f87f52c9205546238c33185a0b1c62441558dc21e5c08a8d4d1aa2353c27985d90aa9045608a8e02823f0b7c14585c0822b0b147064101800e388207cce05058a383a055c0ab01f20404749801b0ff25852080c3d32c2e055207cce27000e02ac1f080f91c4a0d34aea40f9800e1bb471040ab815603e40aa8e9281f304043ed80ab2c924dac15783d30f3a065cb1195d101f23dda07ac0071cdd02ae71381010fb60c04b2486e101ea02acb22936b014604540688e191c0e343425185d9078612e49a6870e822b001c7008d551c26341c25185d907860b7c14593528203001c18081010c0a036c08a83d30732047c0aa8e9118de397c742828f0ff6064425185d909e63cf4ae8880103e637c20aad5eb00a1047e1e981970f3a4dacb1187f71eee5924ae882af01f1045671380db26d6591405181150fea592437080d118a63864703828f09e6176479e8554822b001c6268e011c4a384c06588e109e61764b248f3d0dc21552080c101022a047c73a80072bd639b208fc3d3032e1e749b596232d3e1fdc05f8f772ba2026407cc0f90771045670780ab9c220c0406880aa8203040429183cb1ce9040670780f5800e587c1ef8e248157001c7054051800e3a3200dce8f000f07840eb8007288e001c07a801b02020774055811f263201441e9840906a21e943b082850012086c177811f16aa1d24a2540ab83b2047c08a81550156144c5a54155823e092402883d3032e0a3418992b9299e0e5a08ac2330f4a00241e9811f0a0e04545b88b8116f611d4a2081552be616fc595824b02b604ae0379408815701445908b4f16862d1405480aa820307740038b608037001c0ee8b3b023e006c3e7821a8037086c59d811f0fa1001e07a811f000e077c00d935d26c2601c1a8825d17be047c3d2800702560024c048be68037077c08f80f50f4a001c095800903b24e742f893190396085c9cb81d303d2040400d966903e235a465e8e531ba6392438681b083e3047c0ec8e631d0613246bc41e98bc6609a0e5c1df01ea072c08f8007273a31840e5811f0baa1e94003812b001217f42b6862511b224cc0ec96690419077e07a8bf3023e1e94003812b001217f42ea81d9273a07c42a181e90ada072c0ef41f1823e001c98c939d0f4a04ac00481f104ce074c14981151c1213246ff4267823e1e94003812b00124e7498c81f10396311c13f880283e3072c0ec8c531c3204540e941df822a189416b88d9126630fa07ac1f101ea30640f880f50c3a077c7708b5e83bf047c00381df0fee58220efc1f117e603d60ee82f3171e0bcc08f8007273a4c64095836703be59a417e87ff018e085cbd98601023e074c133856d01ea189446c89331ce23c8c2648d4883bf047c0039319273a5ecc095860103be387410b82d085e7071ca27811f000e0f2c179854309650bce08f800702564e741e597b126325edc30081d90619099e0ec811f04ce399210bc11f0a86001a0f8c1d903ba085c1e78c1d15f61fdc0f8421783b23a4c0e3821685df0f4c2724235832e08d216bc543051a0f740cb9669187208d608d83752ade000ca0e40b9851a15ec9b382350172048415a42939ab204546a8428582820bca12ec1d91835086e0ec8b90842f0764714420787ba02049aa41d9840e047c028879f042e07640e982f7043655440c696e32875085e10d84b2840f078408f82d703b2086c1038285042e001c3f64217aaa2031c0ec81d30c36086c08f931902560f742a181dd05e2142412e821716862d141498b4685af076410d8285004e081e0eb8206850b076410d81e1039630e208ac5fd023e04520ecc2ef03b2086c01384b28467047c181812b000d07660ee821b023e0a1416b85d5078e08cc0ec83dd26320c0cb8582f10c3617f412e831e83b3086c0ec423385ae0f1c142830104360bbc0f083dd035a047c09582f10bfa1754bd8860d04650bbe10d943a80d70a3438d806a85af086c0f08e26850b078410d811f000e2d82124c1cb15fd086e22587f1288e07c608f9609000d047e0f8821b050a047c0ee82492ce60b5a0f8c21b049207c208fc21b023d0a16142821b83c2092410d8372823f092408f87c31b290a1638e82499dc21604124811f0fb909261fd821b27c6086c08f935d0491086e08f87db2caa074a08fc11f06720bbc19c8307023e0c043ed861d080e07840e585f707c23ddc281964526d6162cb4995a7012e1d4c0118c4f0556050409f828505e2086c16f82ff019a46e219cc3fb060f047c0f88ee1060d07c60eb81f0860f047c0eb877885df077416b42c986f608a41a79755028e539a142cd890fc2355a10dce730fc238320f8cbf30fc2306a0f5c08b182905de0cc83dd2dca17c409b850c82af018c0ab411f8fb605dc06287051d961db4b2a811f0896148c0ee81d715ee2f5409f95ed179a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cea0f8c13f03a505a6a1795d881f3008c06880191c4e05a49ce80f882d304fc627859d1c520fdc3038e271c2a3fc449289330f961c1405c80f99a1205a42758e028173065c1ee9317015a02e200cc5eb032e0f84b22961f01f21fd43c780191eee172cb2441e999f6375caf98dde82d357cc706410b8eaa0fba068c0071b72001c29d810b07a60e649af816929da3b849c883050eca1e2c0d887db00a203440f897a103d207dc91b41f18216008c0b483d327224d7c2c3821881a3001c1e38c9f1982034466741e9800e0f1c67c8d2b1a6e03463a785db01a1069e0038cca82d359a4085413da7864d34153411185ce0042085c007020204f4011811102160884bc04111800e1e940d3410b800e05a4bad8101027a1e9408583051cae07849ce8d328217001c09e810102d25d6c3d280230a76042c0f481110ffa1e2c0d892bb070e4a7c07984ef0112447a088c00707921db40f882e703c204446ea41f1800e0f1c67c8d1d11aa177cb0e886283d3001c1e38c4103ae0b9c0f084d7080a37542d5829a8217001c0b4975b020204f43d280230a76150c08587fd0f1606c4986939d0ec9042e1ee83c705720bb4035810b26aa07d4370830b26d24fe20b4c007004605a4110815482d3001c09e87a503d205a41828e57273a34ccaf98e6a83d3001c080813d0f4a008c0d3c5312f0105a60038101027a1e94011816903ae0b9c0d382991cae078617386e701520dbcb2341a784520dec0d387fd253a5d5416487430d961d8a0ebc0071a6505a60038023020204f40cb83dd051a150c0b4857b05b6075c14c96bb09ae0ba461341d7aec608a41bd86d90225069e38d822906f6549c3bf82d50f060a44137823082d3008c38d819707ba0a342a182b9090a02e403582fb2c4a081c0069619021504f6003802302ee150c1558e8c822319c40884027800e319a011c023004e59d46a080272cea008c09e823b07a657ac61e8dbf0ff636acae881691b1d04f601396750046075c08a81a7027a28146df81e119e2409c6d541a7804e075c0119675034e36f20f0d6752632368c2648daa83af009c01181d7004e59d401181dd839230f20ebd6751b2904f6013967500463652068d6df0f5d009e0038d830046034429d813d027e07743c581b103ae1e9420387fd004e0b8c94f41dd827a55440ee957f2cb210643d941dd800e008c6dc41d7800e008cb51809482ef001c0aad781020104f601181d7020203469ae8095800e36e2011c023027a034404a81df023a35e2011c023027a034404a813f022a077c0f48ff1124a3624b6e8d48827b04f40f080950046034408a813f02aa077c08e817682ab1f6c7a181dc827b078409e80950046034408a813f02aa1f7c7398d3b09d60af472e415589d60b8c0aa41e18a76025401180d1022a04fc11d813d0f4a0c043c582ff03c2077c08e87650c1a38646e28d031c12418c15441e1812a034411d8023022a077c0f081e98fb605ec15841e19fe21d1c49241df8c2a56cca0c413d812a034409e805c82ef0b8c0bb41dd8fbe3a0a0bbcde100223a0a0aad3431bde375c2648dde81a3001c0688d828157001c0558dea81a3008c3d280950a7603441fc8155080e1ff4171813f0f1606c494f4155800e034401187a5012a0c043cf813f0c360b8c0aa87db1d9656cc0bb96851a660b3c182828b1f89055600382e307f20c0409f975b0c360f9c266856702a9034600380230f4a0c0429d80d103ba1f6c20396092f360f4c1cc86ad06f20e0c0be8765060a06c411b97a1223a498cb6d923683bb001c01180d10f4a0c0429d802707321d9418296690f1606c4ae2929b02fa060e079911c804f001c0138e2481a3001c2258e208047008c6c3809503be001c6c18023804613ac011818303ba078406881e91a72396c1638e7083d3008c0c181e11d2503461719319273a3a4c3cb86071cb63a040688e7083c302540efc301034d07760c18023012a08ec09f830105fe0c5c0d38e2b0c0e383c066870d0f9a24ec4278809081a18e468593191c09069e2f58615032e59149b5969f0fea587c7bb96012c91060e0118095022b554435e85c702f6025ca0c40d189e61764b919707094622b41cf8800815737742648dd4804f009cb868d06804f001c98c80aa8047001c04a80d1004e3a3404a82e3060214ec2fb83e12c8a4dac08a87db2c2a162c7bb94f92e86569cb49813f0e42008c9d081b100250456003809507f20ef4180853b027e06c4bad865f10f624cc00d86072c7503460038e8d2c460f8440d8100815738042648e0a80ff117c03f4027800e009c746409581a202ac0c1811518da30d43ef809518c24e74618902718b9025608a818318da181c05580d10fbe02547f88925126617bc3e5418381561e94180853b0306045435e84ed0b2e036c1b6876518c21b5c62e8c550e9e111c8e24183800e319c08ac1c901a304541cc80d103063182068c0d1022a57ac1e987fb2ba20e640c18d791cc63a0c0b48de08307045406880db2bea51cc0c1818702ba15bc32d4115989e0344055811509d6355c7018e0d057a342208ac0d11aae4c649ce85eb07ba4c44180805d002e4c5c29d81150f3e184c3f787d71e3e1aecb2981a6822b045471440d18202001c1cc830101561e943b2830507a614ecb3481dd29da1e2c0d880d083bb14ec225878b0362) (ReplayFast.packedGroup 6 0x8ec26f810d0096609c0409489014502ae3c8816f02ca427a051c5a105ba059c1b883050eca442c0b191e680970d9c00c8149029e187c061823b021a0b742d084df07a658dcaef8539060a1d9405140258e62012a009d4b903510016a348025047651a435395c50e561ccc3ed80f714420da4b8485b126fa07b4a3486a706d216c4a5c806f144200143c5823b0fb60f4c1b395390156084c11a80f500260334079909684270da42d8937d0b7e0d443ed83d3032e512c17683b9055a0a0c1c593a902b907b698c84c709d216941ea82130462085c813821a82bb07b4077823b0b4207bc51083690b624df4131815d06be13a4152436d8e5615321b4c00526550d7e07780c305ba168422d800502b9066e0568025804a54f207ec3d3032e066c99580fd000a0ee42db953c83370f4c2d885bf033654f21aad31916bd0d4e01182c0869f513415c834d8202008c1a5c1d503210a4614881d504fd0d0ebdd948686731254021844082db05b419c433f84760782003c0070f310cee0038c0e8187001c0614305800e0c1206fc00701bd0ce600388c88657001c594431f800e2ce218bc0071cad0c3e0038584861b001c3f2430b800e351a183c0071ba90c0e0038de885fb001c6f542fb800e393217bc00716fd0bce0038d7685df001c73e42db800e39fa16bc00719dd0b460038da0859f001c5a442c9800e36ba163c0071b750b160038b8c857b001c57a42b9800e2e2a157c00719f10aae0038d348553001c69342a7800e347214dc0071a0d0a660038d2a8527001c58c4291800e32a2147c00718050a2e0038bdc850b001c667427f800e2ed213cc007181109be0038e6084cf001c6ee4261800e2de212fc0071b5109760038e6a8497001c72c4249800e3a4211ac0071b0908ce0038d368463001c720421b800e38ca10bc0071ac5084e0038d12841b18cc24f42078aa62e9c0ea8c5283eb1bdcbb641f38386313a0f8c0972eb907a62528ee483c317ac9a0810a83bb1854a37904f04bd00863d087a30041074e0bd9397037d03463fe840701a106fe0038c1703aa38820dac60509e615bc22385448157001c0558d46828749ac932846324cd02e605c8142835b001cbc14191800e305a0bdc0a100320d9cb2c85f10ae905a6314829f054245120aac5eb25fd04e600c8212823b001c6778d351fe234aa085c01906ce050401184eb0272008c00c83670b2218442f586350fb602840b4811d02aa042a0b4c4ed004505560e48c6b18b23174af98c3082171c440854143a1ae039c8db413980320d9c01186110b22134a08ec11d199a5a1481585b917e254dc057813a817f001c6838e231c02212c6aa409b813602fa08dc4c72b6d04460038c7a821f001cb978d0681f3001c71f40a180ba161c00c836707ba02849af85750dd502e607980eb2129028602e858700320d9c0a080b9021e0284065c019028a0d9a050c01f01b6028205cc5f107ba15d40d4405d80320d9c011814500b9028e94780f32215021e30681c909b5008e003801906ce05040aa401980324d74011406b800e379a011c0192cea008c29d80a300d6032cabf96590a624d0405c85b12656522404381b10f161ff4068d11f01e64a7a043c00701960064b3a802300d602e41ec81ad2cb255fc9a085b12656510c02397d329125d0c051811b0a76132c3f3931329624dd4195832d0302021c24f83d51c7d032e00380192cea055205cc139061d01ae05180192cea0f64011853b051a150c11a9659015a01ac0d884070f161ff494f80eb01e6474c993911e814759cc00cc0d1025a028c01182210031028e00880d10046167405180b90196281c0e48dbf0c0e30f409f880d078258ea065c01101a20cfc0ee40b980223652051c0d10cca006600881dd1b29004600887db272200443ed80d1004614ec05c80190f1613b407c80cb0a8608847a182b10a66574c0bd94190146042c08887df1bda39c472183530eee111c95641119d2639cc69d8e5d1d06181427984428217389c7068d091c06183413040cb8196050c3ef81d28197371c17f8c4f1c5238346fc86090196111c41381b50b5a06fa07cc0d100221f6c00c853b067e588c9b596152c3e043c0c84019817200443ed80d1004604fc00c80f902d2034400887db004600642768111027e03e46558e0d02164e742758d091c0607dc172813c821714ec355810a8223008c0688011017204fc3ed801901f214ec9e986ab0222042c0b4c7df02870724636410b989e38346fc80cb088e042a088c13f0bd64e74b4284eb02861e3c0b4410b8eca18348e2928301e203cc275918b04f243fa07ccc6b0392389a05cc0d10b3a008a00cc5eb032e0f84b228f772c9219f43b3857b051a58543c74011802204b4068401181a2008c2ce80190172072407c810b0022150c11082cb03d1004629d820d188624dc008892705ce3fc4618939d18c1042e6f78c6d06a6150c1108d3b03c2397207cc59d01f2042c1658dec82170cfcb0f8c43022230c207cce93067e31b205cc019004603442ce8dc71c5202e4627854304420aac6848e030f56389a05cc0230b3a38a46e38f23127a20a40854019804603442ce813f003203e40f881c918da181c05c8ff118c24e742758c312c8e316205cc59d18da0fac1de8925126224cc40587cb2c761c143b680b918620b9c202835106be)) (q (ReplayFast.packedGroup 6 0x1cb45ff80a51a3108669d78015002e1972084c5bd0c69041608282bd059e042417b41058676041414541d9887e2ef421e41b98e061cd20dac1d701434e5c0d383d12aca06e405093972c1206d4146971d09d21cc41d241b580d606d49cb82370a4605040ec83d105c2087c20486ad036249020dcc3d12aca06d4b048141272e4d7410c82bf046e06e210cc7db000206641e881d9051a5c741dc80d30e564d9c305800f043106e617085230f1606c4bfe806a836b02840d6419dac42069a050d35d0141063e30d871b2925031e008860d03b60672030c5eb28324c44b678061037100460c784db010e001400881b5018e30420dac0050e9e073c60c418f846a070c008c18f00222e020c7c0870e9e063c5c7419d860a031c60881e11701031e06381cf1701031e008810b04663042008c0871d020c143fd80c709b600442dd86110b2209ec0ce4011802206760de8c10818f13b471b81412c1651bc2758e771a5a031c727867f1cc5063e18287fb09da021c3a78e43031e30642ee81bd09b60504b0584eb001234e40ce84f30ade0ca20c7c5eb002258447444087810e2f7c11d860d036a063c0de84da8477021c0ea8bde810f0c142f580870fb636f411d860d036a584400c85ba84770fe4085823a836b2d2c04387db039e4e445ef4087836a021c0c7860d0477076c5a54235839218320dacdab1b7a0c1411a8cf12be606d211ad60b0609063e182818f036b13ac6d1418f846a00145ef818f1b7a05042dd8dab1b6213cc6de85db0f2a0c1425186050b5e201c0da84ed1b3508d6119810b17bd08ce0ea860c83a30744080423183b60ae210bc0692aa10446a2680c280a3044415c821700a1086e14d81d51799085e770834c84270a34ae4971c840305040d841ef83de0402064c0c9004d07ee0ec82df03ad07be17181d8822307bca26410f8222043a054c72d01520a9a0f7c1ef271a01420f7c7f700a107b604f851a83830b6422c416982d233420dbd3ab275906a63b58c18833704bc28d95ee8307025415c8363034d05a6661874f192d05760b49728815302a4052828e82b7056c37141038206041c608415b86820134994414f8d921bf20a4c62d0aa104d64488634820b0414164412b8026073c15c40a79bfe029c5f7411f82822d7a08ec4872a6503d607a8caa81fb0d941ae8dc681eb0d941ad8ca081df1e6c32840cd8c261222056c4f509f604c2051c77105fe387a040d7670ca9012e0e78190807f075c0fb8094804b073c0e18013804e00140c840078762000c1924005889608ec00996090fb60f4c00286190afe06bc2db81a9000e050414a80c308ea5b94ae0851102a60bf412482db09a20b1c99080812dc20a1403b8313046e5b2411a401387a6103c3ed800504760a5428880070896092c11980f52be60922003c0050c3211d4b7295c102820f4c00996e1000e03bc04b94590351004e1e98005052a570400994f90b6e0504061861908ea5b942888153047657149c887db007e012c01283230e620204182876504ee070415782ab09a20b5a040c19703f6027418a4025800a186400995c500964e443ed803f052a57040a080c308ea5b9428881530476609ca218049004a02040eb81a700ee0b9484c850f2195020604097bb047a069c39984488103069c03b850121ae42c49ea825b2225009600295c1052a004cc13944300921864ae2804b004a4e441e994f9028208ec23a85a70ab21f6c01f83510b6e052c061851102a6065c1be839b0d9a0a0c39886892e2e1d4412284f905da0144bb082d105ae57cc12f404b800a186423a95c1052a1a64afc9826804b4e443998024807f001430c84750a220a5411d829905f60bbcaf9826e804b004c1e98005052a5704a7c85b30282030c30c8153047600fc9c887db2b8a0f4c00282952b82004ca7c85cf0b6e16cc288815304760df401282af060e0c0caf98266807f1b0c22481a6804b0fc49c887db2b8a0d44002861908ea57042888153028208ec1e98197060a0e2c141821d047e0b341dc82ed066e218c493811d2ffe0142009c0050c32052cb7283d30afe06a40129390800f00fc01e9826800b08ec1b380190096020400294692926186c009831f04c20b14003832b019a047a009c0ad01020d9c00c804b28d2524c2fd823b27221f6c07e80a300260c2a07ec0ad01020d9c00c804b28d2524c2fd823b04ce1ddc2a08f2304be24e49d48807269209ba051d3910fb602b4002804b06ce08ec3869027055e150426782d72752028a059c31d067902b604083670032012ca349493036e16c4a9e800502920f4ca9c823b0c3608cc11a82df01ea033422d908702e204d2051c299204e09ba009c7770a823c8c10089392752201c9a482f2800b0f4c20483d30096004c040800504c6066a002c04b06ce0064040823b2aa24e440d880048103012c1e980a326c20a3400980b3015a03f4040818d02550526025836700321a9a051c04b07a657140518012821b0b7415c4013835e004c2d896e48147012c1b38019021a011405193a928d20572051c0a3021b012c1b380192a7a17d434340a3a7220d9c00c804528ae012c1b3801907a651041b6815a8133060c94d401b80360c5c12e84c903b1012e1b3801907a6065c0a7804b265616c42df937d2a7a01140f7809906360ee2025c367003205240a7861f0186) (q (ReplayFast.packedGroup 6 0x480c129805b23fe12342768075240a0bdc02c9205023a480c128853b03ce01d40b0817923aa00b40ce8241050601fca328811241623dc484419d80ea4e8c0ce425180b647fc02c8161023a480c246825084eb232c1484251a40a1a44148955b0509079e0b0811d051e480a02dc4ed006201640b08275110a223c409807f023a111403a8425093e480c9f994c7241a1a8c12080590e521cbc90492070d2e19ac36882850a764e8c8f781e704a2016c8fe873727610a3e06f920c84eb04742228075084a127c9018fed241600c40b0872f240e19ac14784ff01be48341248478823b09d4902811d093211fc24590a5240247fc34880590cce0c1c17d81611e0a204447b96c085f709d4902811d0932429424591ff08fe480402c8307061600c43338f050186203c25682fa8617047424c82f3a14a03b4073816322860bcc8d44307823a1264852807704ea481413491fd091647fc018866708fe480434896ad11e24e1414584ad0302030a17bd1fd051209a40d3411d84ea481408e90a504be160c900411d84ea481408e855705ed047613a9205023a0bde900823b2b0a47fa13ac2f704ea0c1c852849d09d6520406191fd02ca107c8ea42f784ea18cc9078307214a127417b92010312165c2c891fd0822080420091ff05e2034c704823d09d637f213ac307214a52043998411069d098639987292412024c130827509b224fc77c87eb23510c1e17b9201092e08fc8ff8303ab2a03b48a142fba70a0a2a17bd4df214a10ac07391a885e7098c8ea42af87f20abc0f082ef83b6030a16fc07b00f20a4a16ec00505b7070c01342d9838604aa16bc4ed00f50b4e2f580192c220d9a168c72b0c690b3639f86fe85930c843eb42c785562e52152c1bd05490b160ea8182857b060c157c1c917390ab65f781c917410aae0e48bb08543154c1504073808610f42f28072821316d408442a7989207545cf42a583aa312a150cba503aa313a14dd27724fe08b49444299a4ea0914939429583aa2f52148c45f061d0a3e22f95128517117c9fb428588be113a07cc46f01f109ee23880f884df11b407c407b80f603e2136c57701f1099e2b780f884bf11ac07c425388d203e2122c46701f108fe23280f88477118c07c422d88c203e2112c47301f103f69d580fc825704ac49f41dd824e0772110c28d0f1d059e248816684374cbc11d4081ab6e0202105c16104a5001e1d58006840319e419c41fd813e1d320f5ce5d0fbe396a0f2ce730fbe39c20e6c6790f0906fe27a86f0833f15f407c418ba70e1b6c3da4183988e06f45f541678186165c9eb41358c2204d203cc07901f1057627580c282a34d740a84013833e004a0a8c02326ba06fa0a6c14d18f20b9c652414d85ca0ba467f41438316059c061411f8bd2092207fc14d01f103f69ca950705a5034e22380f881a306dc0a886aa8083010427480f881774cac34980bb04c609b2067c5e1014502eea3486a7017501062758040812b082c04a9147053e462204ac29d0542488a020c041012a5d4c06783890282025430d80412ea6033c1c48387099659543cf80fd01a6117c9d794b12e621ccc0c0817d03320f5425e84c303fa3c4c116863e819f025430d84cb2ea6010407e80d308be02dc37781e5023e2d7ca58817d07020604a9f810f2ee20a4204ac45f0366025435580cf028204aa067c09508be1aac0208141019d025604a80510f4a010407e80d301fe050c1c4820101a25afc1c4414383ca2d7c100823f0f16034207fc09500a201043d2824504020504356800904ba111c94280f32201033e1c480cf16bd025602080fd01a6025407f817d071103fe0f2817d16bd02560d9817d0255010607e80ff008208840a084eb00a20d3c3d29753014200243c581b104ba111c94280f301e244043db918c80d707ac0ea80a280830104275893f263e01ac15c8357012903fe02080fd01a6117c355814101fe03d4275931f030503fe9db81cc808303f4069845f09d601443d2825f0fb61ccc3988001008203fc3fe931f26c210241d381b70842131c7a7826681ff117c0cc861b09961bbc21084bd098603fc2e6818d0abe10e4b29404184be1cc4399872b0fb613ac07e80d308be09bc020850b2d9d010622f841f2ea6000427580510f4a034ca9b822502ba0b5402083ad074e0c64192814282bb2ea40ae821a844b4d9c5d482b68287117c37780d303320f8c1dc82cd0082043cac7814280830104360822484df01443d287fd000a4d8420487b7074e0b545d4826782ba075a12fc4eb01fa034c22f965504ce09bc12f814108225384b67953716bd099e208826684df49c407990e884cf01443d2853081fb51bcae080fd05e2117c35580510f4a14c4aa887a503621e2c3fe92f3088e097207ed5c108be1aaca3798032ea600240d8878b04ba111c8e380eb250903d607a80fd06b22d8207ac0f5163501f603e80f884bf06c4ba0424b87aa03e2124c7a500a109160d9812a847f05049ae82c0847b109c07c423ba6fa042a01fc297007e069a11ac6fb2a7d08ceb8b964a81f303e41198df881f303e411a8bf881f303e411d960b1a2908ee11d8e4301f21fec0528e352c2613ac71784a32bc2594400881cf1e862da211dd66301f108d609680f8822b0454294423381f20fe40ed81d516d207845fc421988aa19343258218843f) (ReplayFast.packedGroup 6 0x15ca3784ed2cd608ca02bc14100a6015c044953301e2020c029805701120504018861509a604fc19f802900fe1fbc32387d71e8656cc0be8a210e261c940f1872903ea1afc166860d232a4674122918a80ff03c4075805300ae02240a0803109d604fc19f808b0dbe08043c5806b011a01fc0f891c1045a4732045c0f101d6014c02b8089028200c4275813f067e022c3c5806b011a023c122822d25ad023e97c823b25a102368c681f1238d022e02980570112021401884eb027e00a421f93bd0c8205f4b82408385c600c419f80290529015e014869b0052355c1708029123d014e0a080530116020c1c080312cd61854269813f067e00a400480570fde191c27685c72aa23d0ca589375012e010413380f301e2031c840408b8302014a041c031027e0cfc014808b0fde1fec041408b8062185427584d300a604fc19f80291e8613b40a0800901164d74b05946f046e1d9406097170082085413380110a02330a045c6150332320c1c3805707ae191c3ba82c880a700c4a398141027e185419f802900a6015c3f7864709da08e43eb94b10e2e1b3c85b891e80a700a4018813f00a651cc19f80838282015e3c580f301d603c40359083212e025c27597170179014e30a87ef12321f5c3948286808303cc078907a806300a401880a103dd00c60fd802981e603ac0788141005201443d2800900320104ba980310201010602887a50012006402080a1069d010609b813f008206c43c580c1210644c404184ee80630b9c0ea802103a62f32014c14101e203cc19f813f0862014c2ce828d2c1603f4014878b00d600c401e8049221a440487a84ed045900a6029960b2c3e1674218813f067e050407880f30332165c0c0817f00ae1e2c023808b0042028c04690e72166095c014408b8f1600240798129040a1ccc04681d50806022c88f408d8eca1e2c051860d0131014e275805280ff465c116918080a70cfc060861508620504205813f01e203cc2ce805709a60024029805902fa0214a3980ce80b341ec29e84ed275e41e202bc18102fe51cc83a878b05e20ff417f908280a70cfc06084310a7604fc07880f30b3a1e2c018d08309da010ca99817f23024634116919680530c0401482bf03320a5c14680b725720f5c10782eb2d8e084ca6788570242044c418936703f21ac4859402185ce0b8c17481d508060ff4018827f058e2f345d5813f028216745d782f117760bd4a2582cb043a0bb45d693670d3a4ae438c8020806300640f082f10282309a017c23d1bf900b696d872f005a094c11690cb2b2a00ac86982b704a608b4865959520e60a8c39490d503ae565483986790e6613ac21f8d29262a003400584d90562035c843402da19a03e4939959522c61cbc15b809503ae13ac0e69419262900ae01790a5023a480c016816b02ea475401591fc805b00bc8528053240200b408e9203006247fc07c80c309ce0ae2015c02f214a014c9008059023a480c01891ff01f200ac90293d523de1a7c02b8285112a023c13a4057805e42940299201005a00c48ff802b240a0474901853b0a7a483435193d124163fb44458913011a05643c68737304a0c0434280052f11014e08e9203005e429401891ff01f200ac2409204806300ac902802f06064292015c02f214a047490186b700560904b1082692746023c8fe920d2a12037c900402b8062014c03f88f70056015a03fc03100fe00bc852811d2406089402996c10cc61314903407f805e429408e9203044a1a4406e402b805e429401584c72285015e4668811005e429408e9203044a015c8f7808f052201fc29d939500b24802047c02f05e5015e01790a5023a480c112805702e201fa018c053095a00bc852811d240608948ff816d02f200c433393e926de0a2a029c02f214a047490182250d6e023c8ff849f02da05e422691d500a647bc0b8825480a700bc852811d24061adc02991fd051205d4a6e80c3028e4e52029c02f214a0474029920282f300bc852811d2406089435b82412c4209a410491fc82db1adc017811d214a480c112849f0d1e1174906408f805e429408e9203044a023c06ec4772401014e0bc8052811f00bc852811d240600b4029c171018500be017811d2406126c241848f240a48048ff805323fa05b48ea808f0a7a0e4490694670421023e08e9203005e126c902805323fa123c8ff848324021a4404793e9048205b410891d4811f00bc08e920300a647f447a88cb02e60a42029c053048209c48f7802f0906480402f849b240a123c8ff86670d22047490196c1089a23bc8ea80dd27e652bc29f828480a700bc0be84832402023c029849b240a123c8ff86670d225ab2029c02f0936481424192010d22123c8ff811d240623c4477938527e6220c14291d500a614e208cc11900a1023e0be853b2f1e023608e92030a7a0d24906402f823a480c0179201048a4814046827d04450236046811d240600bc9008245240a08b48ff8f7309d656548a189d9056e09b40698261055200640528278811b0474901802f24020914902822d23fe010c1008f73239e47bc39984eb0e52483c90491fd011a483425e83931ede0d9c2b293c0811b1db429e87c106660d9c1ff806305fa051c046405b8c224f02017c4590d4a481408e920304de47fc02186b700ce00bc359808d011e05f4140402d823a)))) (q (q (ReplayFast.packedGroup 6 0x141c7805c816b51bc011409d8bd6185405a83bb097e106c0a580ba80fb008ca0c80f702220014011936b0bd6185431a801b283203dc0a180f508ae02741c7808d0d42082c03e90c88223008ca0c95d502860e9c30a932b0c66044439981490af104460118143031a1ccc011863301ea04440db824a8223008c31980f5000a0834273971701860be4088815307090526011941903ba13d427695d3004d050e9e6851f03b90446088926902e24322088c16f02e6433a07ac06304223b3ca0c405d80ba05bc0b2909880bb43240b191d880470174002802304610086010800502724c64088405d800a0402010c14300424c64002805d018601dc1ee85eb2622001402e8211083a0e3407a90c88287001402e93190186076c0028caa80430f74002841d004102160428430827b49ec943822d252504ce93c9281045a4a2a08ed223215e08fc90e4113823a044a01dc03b085d04ae095825301f24b1a095d103045a43da08ec11d21e608b487f4129847e4b9a08ec25301f24b12089d2cf25c608fc885410fa4ca499c1169268805b00b4025c04b24f904162ad88b281fb1f6c31886e881bf1e1429580c78c82031c00a93ac81bb037406f824504be441a06fd0fd044a4b7a06ed11125ea094c97440cf819a441c878826f2221033606692cb044a4b52066c27b01f24bd2064c0c921fa441c11690f08193032496582532581032607c823f25bd031e3218437095502fe0f58e02817b074415c40a98eca04140978305227a03c48ed40a18eca041409791e6813b49ec943823f21b1023e0ae82b88097433c11f9274807f094c11690ca804f0a6c14c823b04de49f2012c4ef0037009400d808f09da13a4025802704ba01440da8317007e04f2025d35d004f0b64061402589da13a401384ed020213b41a5401b89da0924025801b004a13b4274809d069602fa04ec02509d213b402580a90182006c3668241011e0afc8b382c10a6245c439587310ffa45ac8b487bf0139012e00d84ed09d2009e01181108037009c1e68027004a1b34120808f09da13a406080a922ce012c05087db0e56006a050d759004d012e1fc87bf0fe20282013c3f9004a1b34120808f09da13a401387bf0fe2012c06080a922ce028605091708097009c3f887bf09da01443d280250d9a023c27480050096105438d8ead29625cc40dc404b87f2090406d80c9236a02848dd402789da13a405e80c3004e012a05ec02509d213b40478027015203040d681410f1606c48b74027800a0f4c01381c326be030a012c4ed017a13a401240a193060c3446988f4804b028401280c2817b13b4274811109da074a00dc01b06ee08a4bab409d8d1a198c75489152d81023e27484ed012a030c16d84ed03660254095408d8f0e2d82032c5e119560b946844021804213b402c810f06aa0442010c021071a0192041c72d03c5019604e8021019a030c03c808d01d6422406381db01e23af4067805501ba023c6419443029a0304bb9969f008a17ac86d814325fe08f4353814900ca12840418d032bc2385a047c0cf01ba023404e8021019a030c03c80c701d6422404b80c300f2073c0ed8665017a023c5f586a704c6436c0a1823d0b122fba06ec0cf013a008406680c300f2023407590890386307c3308ae6819f13bc066c02109d60d5408740c781e602de0789074813b008407a408d8042024a045c91f05d20b846ab4059812a00f40454021812a00f40f0807f0052016407980eb01e2008404684eb016e01048369791013a019c83b842b04de41f204ec0f101d603cc83684eb013a524421f82b70c8219e460f94ff049e06f415540b7a6a207048949127048a08b48958f732249027627593bc80cf41dc83c822d20f5016604a803d03c200a402c839509d6025202cc095007a0784014802109d6023406084a5051a5c6a01ec09500fe03cc07580f1016e031c02c806701fa027401e819501ba033c066403d82fa00f4b17409da0da05f4a394067812a13b404a805900fe01a401480d7013a036ca179791281602dc07880f326a206dc020907909d6057c11681d920ed016606380b701e203cc04a807f0052019c06f942f01fa599ca3987fb06fe036ca05979102663b842ce95e90f16002402c908281fb13b404a40df80ce031c05b809509da03c407580f3012a01fcb33906d032a033406ec73309d6582406040cda1220914137908d21161feca4588750e69019e0638095002e002c03480672ce204ca033c0c701e203ac0798095019a019c067906c819b01fc04a85e5019a03ac07981450f160d9c0318195211a14f484b40cf89d61292063c1cb012902deb358094813302648c89187045a45f204cc09922f608ec8c24099848a09bc8bc4095805206b404a81b505ca0f4c9af81a680ff00a403f859b0b2600640d6407f80fe026405b83d30812061caae84ee816f00a40d6401980320d9a04cc09900fd028e83c823b20ed02660c0947280ff05fc04a85970b2200a40f0805701e203ac079809920da046c275908b047a01fa04cc2f103c200c403680d320f213ac1ca409580520d4a047c049098e50d2046cc21037a2ec41708bd081170784044c0290541020e0b482e90c1901fe16282af0305015e15282ac80630a9c0e481bd17d900a6018813f00a600a42cd8591084500be069802f1c1100a602980310052) (q (ReplayFast.packedGroup 6 0x5d60ba827b047643f20b6c16d185503e60f28e0c805b00b407c4177815e02fc28c80fc82eb4ba411f911082e74b6c00f41718252100c00f402d82e2094c0164171a19a0914868412b887610f43228643001e13f4095416f819602bc27a80fc825702fc027800d001612ac4bd80fd81fa173403b800187560002094c12b25a604a4887416d801a5a320b5c10303da12da07cd289219e097c93e4007800e49dc94480f921a1021604282a082d3042c150401d803a096412190c282cf0504150415789ea055a0b2c0cb0a39004e1b58012813b027400940fd81fa004a028c05100250216042801282bf5564009415d85a2004a0adc2d300250566b35801280e701cc0094157aaaa004a02dc05b002505560f0801282a3059c00941098212004a09ac1350025053e0ec8012829b056c009414b8336004a030c06100250526b08801282870554009413b83be004a09cc431002504de3c9801282631524009412fac16004a096c4d30025048636f801282330ac4009411783c6004a08acf7b00250446a378012821b57a4009410ba8e6004a081d419002503dea3a801281eb12ec00940cb8c22004a05fc627002502f62c480128173165c00940b58b2a004a059c591002502be2f28012815b166c00940958fea004a046c7ef0025021e30a801281071fec009407d89d6004a03bc635002501c63198012809f18b4009404b8bd6004a01fc5e70025001e003927504f6433a003c22504de432a001c0130b8a16dc2df83b70b92000431a801b01f900060098633081e012c00180070f3e00fc000879d15d6023201fc03f0096000c003804f0302004c3ce85970eca00040bf8ed91d7a1004306403f802601c42cb85b70c66584403a803f0096000c00383b509d6103c03f807705763edc13d8fc280ef004c3ce80010f3e02fc2cb876501821cb47888f030c1a097c20081812ba63f5a038c01302ba012c001800700f100fe025800300e2001e009879d0b3612642ca84e70eca030c097800702c63d8c0e781a9010d001e3ce87651db23abc08180868007006c009804b0c66000c1d8800700ee13ac01f82270186103c5754077800e01c60098001009618cc00187a3076a1e843ce879f09d61cbc0a782b5081e1a8406080bf00f61cb4753403f80260cc40258003076a1e843ce84eb00e20acc252845102425eec2cb858901864ebc03c803e80e3004c275800100fa004c275804b0c661e743cf840f0e6a020c05f4007802618cc00183b5076201dca71832d000e0624a4096cf056613ac03e833100e21a5439a407d8f461e74b9940778096000c1d8801700ee001c19381850a4e5c0a03bc0130b7e5b9402586330312103c573407180260004025863300060ed43ce879f29c6001c0c496cf081e0acc27580bf0e5a3bec781823b1ded012e009804b2cea023c00d801300964ea4b3a85b7035e4c4402287a30f42046c2d184930aae013c2758079007e053c03e404f802618cc207404b802616dc98886330b8a0b4c02581dd022e16242ca836702ae1dec207801305a6023c03c8ec503b6070c3be404b802616dc0d79311008a18cc1699456807f3b14766823b1d8100aeb138012804b127c1254023825a004a00fc04b003e00fc939401f809600fc07c90cc803b42bc12691f68027007c00d80130322073c15c80950282046400e80230f1606c405a825c803b004c0c881cf05720d3c9ae879f003a186c10b87f1026e099401295ed1e8e10441398745009d007e0d68013869e0f4c204801300560d3c00f81c7012a0e64182876502fa435a037c28905060e24114822f28a900b6112927e803f042c00f801900570b7415c401f803e042c015802d0b26069c0858077057100b6085807b034d00ae0858005068e2c0200fc01f021600b406580c326320cacaae85f501ea0f34ae28293016600aa016c0f7003f042c012810b00ea071c1e9800526324dfcaae88d7015e4e7c03780710172007c05e838b015a5a1c29682830d9a03cc01640bd87a64c64057955d000a02e49cf806f11ae042c05e84e905bd02f603a96768173042c009c01306fa5712056c0ad00ea02f405c940b0262131cc0a40bd860a5c8405e40afa6fe02bc1e988d70275042e08581cb02b9042e276807881ef01dc00295c506ee070c61440cb828e006200fd37f2aba235c05780f728ae032c00f4101858a0af207ac0232bbe05da052c72d1a2e02945fe40ef8386030a05dc0bb09d603bc3fd82d3262a582c05d40ef8176582c05d947306f200f4b35817d0ff60b4c27580c120e606f416b8bb6817b01e415c40bb83860ae401281bd03224dfc05783d311ae04ec00c40a189e6099c077405da92a4ef4125405189d60452011c023000a06440e7813f011d00ae02e82e50055008ea268101004607540c893a902160ae2011c0bb004604fc02887a502a6028205dc023032204fcaef80bc816b574c054c0d32509028618285a1021a028200ec7f10152594400e40a9b006009200ed7530fe2186c7858005031e56cc006801d305206441828765015202540d0407d802659d4061806583b600840f9401382a2019401080c30386004ca1e4065804255fc58040218042008a02ec293059e07dc195402189d604e4011805d07b217ac01094f928dd01760118115004200140328021004602d4034807d0bd653e40d280f50186) (ReplayFast.packedGroup 6 0x188c39a400f81e203fa006c0c1010e06640618077021216cc057814b001e003410f819f0082433a007c7eb00e6034401380f10131003683e907b1d4e09141379079006641da005c00b0019000603e801b0262000405f91190a320052005c023001500360068c4f000e01f4177400d800e01f4077400ba8a2001e00d800b00fe0034000804f017e02e4003807d0072015410c817f01fd0036005807d001a003c01b8034801f0034003800b06ce1bcc394807100fe0064150813f018a1e2c0359285007e4a7a006c07d00161cbc03880b9000e00640ac935d2c120454009834301824c54008916c8017001c1b3800f00fa005caa0800d27ae048400580d7277a1cbcaca82b71ee6001c37980192d86007c00993150052034c70682e71a5100a60749126803f007c07491b0803f034c12980a520e5005e0038019002e0224009c0130079005e00b8007001e1bcc00c807d003e00b401481e902fa00ba014c0070032021200bc007001e1bcc39487330032005c0ac82a1010e04fc062812d0f1600a409e80f900d602a200bc017007601240be802d011600be003800f0de61cbc399807d027a04cc0878401006213fc1339275005e49f2018c0070de6006403e803101a6458c93980a7096204840804031800e006401881211c11012600b8007001e1bcc00f804381e2019a01dc007001e1bcc00c807d03d2007c02980db01d6422c847822d2119005e003800f0de601d4079801e801f001cae98017001e001c00c803a805b05f408540178052009c09f800f00fa010c9de843f02721904031817d0c9d003e00780530059003e003800f05e2004c01e802c801f001c00c800f002e3172007c0070032003c0ac82a0801f034c0038019001e30a400bc0bb0aa5003e03e8025277a01ec85490fb04b600b2003c07d000e006c00781970096086c0bd8131002e4f6c0b7400f801e020c0b3400f821a001c00d800f01024c5404081172f15003e00d80070876190421e800b275a006c0a3800708761bec0598134800f003c059801b0092001c0a3805880930124041815502cd01260ad8048801f1ccc0ad800f0093050401dc17d02d1003e059801b0e660124094872f001e056c394803b028e032c0968171026a11e40a081130f4e01340ac80f5046901362a98c508093006c96d403b8166055c09180af09ea14bc00d8147019600ec0df84c10e7e1a8c0d18788807702cc00d80cb009204b401d404982ae107c012403b8166055c09180af09ea14bc39e801b028a4eb201bc08d023e1ca4397805a806b047c04a867501660bc405686f302c2054400c80b9017e1cbc0c5938702be194c1d4874b0e8200d41b08110806b00c40808057040e034c251823d0bb21e5c7f580a0802f01240268102801300d401180b9017a00d404781cf016a01e40498ee1002e002201ac03515d6019401ac0b9011d005e097807d0b06302c98a80c101a641e200ac0af032e536c31e85cd0092026a007c01501aa005c01a80dd02ea00dc01d800f018500ee263803b01da462201dc25f01da466a01bc04f017e03540b081630076446429284c7097a00dc07e400f80fa013c05f80b3017210ec21e86450c86003400784ab09fa03f201dd1e904be479201cc07d016602e408d812a806b005c00a803501e649e411f9280806b005400b80ed2b2a46241299193295a44ec0b1807d02a1005e03e8015002e0374064959520fe4ef4aa090af0e66434c15b829d1a3e0394396909302325e4200ec04f017e17340bb86590c8a10ea00bc01700fa030c03f90d2802f005c869827701d6098c8494017802e4444394827700e2005c888801521fa01b4055802b21a64f5486191150586058488d80d50072090400e974f006a548c03e814301221f4c11587c11b1100e6038911b0806215407582972126518c04b944300d2027406b402ba1a602ac9ea90c3222a446c201801521fa017c878909f007209dc023811d003a19cc9b88855107a03ac14b93851062424c0ff9717020e0b5401d83a7095a00ac060406dab2a09da01fc0d301f100de02680fb12865faa00bc0150d6e05d487e869100fa4ef488c890f21a642bc84f911704b619a401b83092e25005600b8425002a160c06740158e661bcc06586a5065e4edc06a80e3021a00fc03b81490a9e00fc005801501fa01f425586dd27b61294321863d0d9e080c188403f809600fc252405b81ee4e1a00bc07d002e02c402d80d500664b54352832f01cd00ce0e280cb00da053c006800b275a00cc320843b0a3a0532058d03d1ff619e40c9405b802e43c488886790d4a016c1d7843e80b719e476880d50de64edc0058441097a016a00bc0d5002e43c476880b1222e031c34181bb087e003400581c500660592058ced101aa02c40488561019a1abc459806d275a002c0a740cd807e12f408240b19da2035439c80b1018f00fc25e85632ba502c676886b701aa4ef4857870b09fe525412380b1213e0714065806c802f033403c801680db037c9ef4017844a005c06381c500da131c8e580e12325031e1128017205a03540658179015e13d42e684bd018e10fc006800b006505e638580cb205a035401f84bd0aba173200bc0d5002e030c05c80b30d01005e02780bf097a05dc07e854f275e115400b97c0819b1adc2c180cc81cf039c8df417582ea4b54878825f2581))) (q (ReplayFast.packedGroup 3 0x49c02285a302a60e2419a80b72191000e00980070016002400180870332012c034826302d62c72009c111001500461c4858f063a09ac012400f85120174143400d883e0182001c3ab00050026004800700fa2bac06140098016020c20783ab074e021cb72807d025e03040888411000e006c006872925b64f5416a80d90fd65c5c04f95410012010c0b940098016021c0cc801b000e013c2a885a30d2604dc004400d8016020c20783ab074e594403e812f0182044420881990036001c006804f0b06004400780930fd604dc138842303fa1542007c00f014641f2008c00b0106103c1d58111033201f400d801d02da) (q (ReplayFast.packedGroup 2 0x574c1a28025277a0a0a001c0050042012c09d8143044259341c440018026001c00d800b0012003402880050042012c03e80c300e20004001813b0c7a06ac0a182212886011c03787290e5e00acb2686a707120cd42ac90a7219243a487290e7053e076c3e08d0c8007001c00d800b001200340028003024a) (ReplayFast.packedGroup 1 0x6c003807d018601e4005808700fa006c003800900960084002800d000204640ae8733001e000c008800f02a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37453 : (runProg 6 (evenMask 217) (s37453,get4 s37453 0) p37453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h75 h80 h88 h95 h103 h104 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z6557,(R u1 Z3 1)⟩,⟨Z908,Z4334,(R Z7503 u88 88),Z908⟩,⟨(R u16 Z1625 16),Z5159,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2385 45),Z5720,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z175,Z3619,Z6728,Z175⟩,⟨(R Z1037 u88 88),Z4555,(R Z7655 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1850 104),Z5328,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2555 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3816,Z6854,Z459⟩,⟨Z1307,Z4926,Z7826,Z1307⟩,⟨Z2144,(R Z5456 u103 103),Z2144,Z2144⟩,⟨Z2780,Z6078,Z2780,Z2780⟩⟩,⟨⟨(R u75 Z601 75),Z4132,Z6999,(R u75 Z601 75)⟩,⟨Z1453,(R (R Z5039 u60 60) u124 124),Z1453,Z1453⟩,⟨(R Z2263 u60 60),Z5576,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3042,Z6378,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z6596,(R u65 Z30 65)⟩,⟨Z958,Z4384,Z7533,Z958⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5194,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u16 Z2448 16),(R (R Z5744 u60 60) u124 124),(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z244,Z3672,Z6761,Z244⟩,⟨Z1111,(R Z4623 u103 103),Z7688,Z1111⟩,⟨Z1871,(R (R Z5360 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z5935,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z500,Z3866,Z6887,Z500⟩,⟨Z1349,Z4953,Z1349,Z1349⟩,⟨Z2175,Z5479,Z2175,Z2175⟩,⟨(R Z2839 u103 103),Z6120,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z682 16),Z4184,Z7029,(R u16 Z682 16)⟩,⟨(R u29 Z1481 29),Z5066,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2291 u124 124),Z5620,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6426,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,Z6660,(R u65 Z64 65)⟩,⟨Z989,Z4451,(R Z7576 u88 88),Z989⟩,⟨Z1762,Z5253,Z1762,Z1762⟩,⟨(R u113 Z2506 113),Z5782,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3719,Z6812,(R Z297 u72 72)⟩,⟨Z1154,Z4676,Z7736,Z1154⟩,⟨Z1960,Z5398,Z1960,Z1960⟩,⟨(R Z2652 u60 60),Z5992,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u75 Z545 75),Z3889,Z6946,(R u75 Z545 75)⟩,⟨(R Z1386 u11 11),Z4980,(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨Z2206,(R (R Z5518 u60 60) u124 124),Z2206,Z2206⟩,⟨(R u113 Z2927 113),Z6180,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4223 u103 103),Z7135,(R u16 Z781 16)⟩,⟨(R u29 Z1504 29),Z5091,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z5652,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3216,(R Z6470 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z6700,(R u65 Z115 65)⟩,⟨Z1005,(R Z4523 u103 103),Z7625,Z1005⟩,⟨Z1820,(R (R Z5295 u60 60) u124 124),Z1820,Z1820⟩,⟨Z2522,(R Z5818 u103 103),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z354 8),Z3762,Z6833,(R u8 Z354 8)⟩,⟨(R u8 Z1207 8),(R (R Z4728 u60 60) u124 124),Z7778,(R u8 Z1207 8)⟩,⟨(R Z2001 u40 40),Z5426,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2734,Z6030,Z2734,Z2734⟩⟩,⟨⟨Z565,Z4095,(R Z6972 u88 88),Z565⟩,⟨Z1425,(R (R Z5009 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2232,Z5545,Z2232,Z2232⟩,⟨(R Z2993 u124 124),Z6220,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4272,Z7243,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1536 93),Z5126,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3274,Z6516,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z6566,(R u1 Z18 1)⟩,⟨Z923,(R Z4340 u103 103),(R Z7508 u88 88),Z923⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R Z5167 u103 103),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R u45 Z2395 45),(R Z5725 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z187,Z3635,Z6737,Z187⟩,⟨(R Z1041 u88 88),(R (R Z4579 u60 60) u124 124),(R Z7667 u88 88),(R Z1041 u88 88)⟩,⟨Z1854,Z5338,Z1854,Z1854⟩,⟨Z2574,(R (R Z5860 u60 60) u124 124),Z2574,Z2574⟩⟩,⟨⟨Z478,Z3823,Z6865,Z478⟩,⟨Z1327,Z4931,Z7846,Z1327⟩,⟨Z2152,(R (R Z5461 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2804,Z6084,Z2804,Z2804⟩⟩,⟨⟨Z611,Z4151,Z7004,Z611⟩,⟨(R Z1462 u124 124),(R (R Z5044 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2269,(R (R Z5585 u60 60) u124 124),Z2269,Z2269⟩,⟨(R Z3047 u124 124),Z6386,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z6632,Z35⟩,⟨Z967,Z4399,Z7547,Z967⟩,⟨Z1733,(R (R Z5205 u60 60) u124 124),Z1733,Z1733⟩,⟨Z2467,(R (R Z5751 u60 60) u124 124),Z2467,Z2467⟩⟩,⟨⟨(R u8 Z263 8),Z3679,Z6797,(R u8 Z263 8)⟩,⟨Z1119,(R (R (R Z4639 u60 60) u103 103) u124 124),Z7698,Z1119⟩,⟨(R u109 Z1906 109),Z5368,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z5958,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z504,Z3875,Z6894,Z504⟩,⟨Z1356,Z4961,Z1356,Z1356⟩,⟨Z2179,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2179,Z2179⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6130,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4194,(R Z7083 u88 88),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),Z5073,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),(R Z5627 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3175,Z6434,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z6672,(R u65 Z68 65)⟩,⟨Z993,Z4463,Z7587,Z993⟩,⟨Z1772,(R Z5260 u103 103),Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z5789 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3726,(R Z6818 u88 88),(R u8 Z308 8)⟩,⟨Z1170,Z4691,Z7748,Z1170⟩,⟨(R u104 Z1965 104),(R (R Z5405 u60 60) u124 124),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 Z2661 120),Z6004,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u75 Z550 75),Z4055,Z6952,(R u75 Z550 75)⟩,⟨(R u75 Z1396 75),Z4986,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2213 u11 11),(R (R Z5529 u60 60) u124 124),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z2942,(R Z6188 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4231,Z7152,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1508 29),Z5096,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z5661,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3234,(R Z6478 u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3578,Z6708,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1009,Z4531,(R Z7636 u88 88),Z1009⟩,⟨Z1827,Z5306,Z1827,Z1827⟩,⟨(R u49 Z2526 49),(R Z5827 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3767,Z6838,(R u8 Z359 8)⟩,⟨(R u8 Z1218 8),Z4906,Z7782,(R u8 Z1218 8)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5434,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R Z2755 u56 56),Z6050,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z579,(R (R Z4110 u60 60) u124 124),(R Z6977 u88 88),Z579⟩,⟨(R Z1436 u60 60),(R (R Z5018 u60 60) u124 124),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2236,Z5552,Z2236,Z2236⟩,⟨Z2997,Z6232,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4293,Z7278,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z5138,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z5700,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3292 120),Z6532,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z6578,(R u65 Z22 65)⟩,⟨Z927,(R (R Z4358 u60 60) u124 124),Z7515,Z927⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R Z5175 u60 60) u124 124),(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,⟨(R u109 Z2409 109),(R Z5731 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z191,Z3642,Z6742,Z191⟩,⟨(R u93 Z1082 93),Z4595,(R Z7671 u88 88),(R u93 Z1082 93)⟩,⟨Z1858,Z5342,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z5868,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z488,Z3843,Z6869,Z488⟩,⟨Z1333,Z4937,Z1333,Z1333⟩,⟨Z2157,(R Z5465 u103 103),Z2157,Z2157⟩,⟨(R Z2810 u56 56),Z6092,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4163,Z7016,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),(R (R Z5055 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2275,Z5599,Z2275,Z2275⟩,⟨Z3051,Z6400,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z6641,(R u1 Z39 1)⟩,⟨Z971,(R (R Z4412 u60 60) u124 124),Z7552,Z971⟩,⟨Z1749,(R (R Z5219 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u104 Z2475 104),(R Z5762 u103 103),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z283,Z3686,Z6803,Z283⟩,⟨Z1140,Z4655,Z7712,Z1140⟩,⟨Z1943,Z5375,Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z5974,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z509,Z3879,Z6899,Z509⟩,⟨Z1360,Z4967,Z1360,Z1360⟩,⟨Z2184,(R (R Z5496 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6146,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z722,Z4200,(R Z7109 u88 88),Z722⟩,⟨(R u93 Z1495 93),Z5077,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3182,Z6448,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z87,Z3542,Z6680,Z87⟩,⟨Z997,Z4475,Z7599,Z997⟩,⟨Z1791,Z5266,Z1791,Z1791⟩,⟨(R u113 Z2514 113),Z5800,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z340,Z3735,(R Z6823 u88 88),Z340⟩,⟨Z1193,Z4703,Z7752,Z1193⟩,⟨Z1989,(R (R Z5415 u60 60) u124 124),Z1989,Z1989⟩,⟨(R u49 Z2682 49),Z6012,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u75 Z556 75),Z4064,Z6960,(R u75 Z556 75)⟩,⟨Z1413,Z4991,Z1413,Z1413⟩,⟨(R u75 Z2219 75),Z5535,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z2967 u60 60),Z6196,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4243 u60 60) u124 124),Z7170,(R u16 Z789 16)⟩,⟨(R u93 Z1528 93),Z5104,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z5671,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,(R Z6490 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3589,Z6718,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1023,Z4536,(R Z7642 u88 88),Z1023⟩,⟨Z1834,Z5313,Z1834,Z1834⟩,⟨(R u49 Z2531 49),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3794,Z6843,(R u16 (R u8 Z367 8) 16)⟩,⟨(R u29 Z1261 29),(R Z4913 u103 103),Z7794,(R u29 Z1261 29)⟩,⟨Z2083,(R (R Z5440 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u120 Z2764 120),Z6058,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u16 Z583 16),Z4116,(R Z6981 u88 88),(R u16 Z583 16)⟩,⟨Z1440,(R (R Z5026 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2246,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2246,Z2246⟩,⟨Z3012,(R Z6356 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4305,Z7490,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5143,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),Z5707,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u120 Z3299 120),Z6542,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z6586,(R u65 Z26 65)⟩,⟨Z933,Z4370,Z7522,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5190 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z5737,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R Z6752 u88 88),(R u65 Z226 65)⟩,⟨Z1099,(R (R Z4611 u60 60) u124 124),(R Z7683 u88 88),Z1099⟩,⟨(R u104 Z1862 104),Z5350,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2588 49),Z5886,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z496,Z3854,Z6876,Z496⟩,⟨Z1344,Z4947,Z1344,Z1344⟩,⟨Z2164,Z5474,Z2164,Z2164⟩,⟨(R u120 Z2820 120),Z6100,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4178 u60 60) u124 124),Z7021,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z5060,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2283,Z5611,Z2283,Z2283⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6410,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z6652,(R u1 Z44 1)⟩,⟨Z984,(R Z4439 u103 103),(R Z7567 u88 88),Z984⟩,⟨Z1756,Z5236,Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z293,Z3710,Z6807,Z293⟩,⟨(R Z1145 u88 88),(R (R Z4664 u60 60) u124 124),Z7725,(R Z1145 u88 88)⟩,⟨(R Z1948 u40 40),Z5380,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2644,(R Z5982 u88 88),Z2644,Z2644⟩⟩,⟨⟨(R u75 Z541 75),Z3883,Z6911,(R u75 Z541 75)⟩,⟨Z1382,Z4974,Z1382,Z1382⟩,⟨Z2188,(R (R Z5506 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u49 Z2895 49),Z6156,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z4211,(R Z7116 u88 88),(R (R Z774 u80 80) u95 95)⟩,⟨(R (R u93 Z1499 93) u95 95),Z5086,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u109 Z2317 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,(R Z6458 u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,Z6684,(R u1 Z92 1)⟩,⟨Z1001,Z4515,Z7616,Z1001⟩,⟨(R Z1814 u103 103),(R (R Z5282 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z5810,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3758,(R Z6828 u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R Z4723 u60 60) u124 124),Z7758,(R (R Z1199 u88 88) u95 95)⟩,⟨Z1996,Z5420,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6020,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u75 Z561 75),Z4083,Z6965,(R u75 Z561 75)⟩,⟨Z1418,Z5002,Z1418,Z1418⟩,⟨(R u75 Z2225 75),Z5540,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2982,Z6212,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z793 16),Z4254,(R Z7227 u88 88),(R u16 Z793 16)⟩,⟨(R u93 Z1532 93),Z5116,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z5678,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3263 u95 95),Z6508,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3613,Z6722,(R u8 Z159 8)⟩,⟨Z1030,Z4547,(R Z7647 u88 88),Z1030⟩,⟨Z1846,Z5318,Z1846,Z1846⟩,⟨(R u113 Z2551 113),Z5842,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,Z6849,(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z4919,Z7821,(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5449,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2774 120),Z6066,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u75 Z594 75),Z4126,Z6992,(R u75 Z594 75)⟩,⟨Z1445,(R Z5031 u103 103),Z1445,Z1445⟩,⟨Z2253,(R (R Z5569 u60 60) u124 124),Z2253,Z2253⟩,⟨(R Z3020 u60 60),Z6364,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z904,Z4318,Z7498,Z904⟩,⟨Z1606,(R (R Z5154 u60 60) u124 124),Z1606,Z1606⟩,⟨Z2381,(R (R Z5714 u60 60) u124 124),Z2381,Z2381⟩,⟨Z3306,Z6550,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,Z6560,(R u1 Z6 1)⟩,⟨Z920,Z4335,(R Z7505 u88 88),Z920⟩,⟨(R u16 Z1626 16),Z5160,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2386 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z176,Z3620,Z6729,Z176⟩,⟨(R Z1038 u88 88),Z4567,(R Z7657 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1851 104),Z5329,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2556 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z471,Z3818,Z6855,Z471⟩,⟨Z1321,Z4928,Z7829,Z1321⟩,⟨Z2145,Z5457,Z2145,Z2145⟩,⟨Z2785,Z6080,Z2785,Z2785⟩⟩,⟨⟨Z605,Z4136,Z7000,Z605⟩,⟨Z1456,Z5040,Z1456,Z1456⟩,⟨(R Z2266 u60 60),(R (R Z5578 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3043,Z6380,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z6598,(R u65 Z31 65)⟩,⟨Z959,Z4388,Z7534,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5197,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u16 Z2454 16),Z5745,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z247,Z3674,Z6793,Z247⟩,⟨Z1114,(R Z4627 u103 103),Z7690,Z1114⟩,⟨(R u45 Z1873 45),Z5363,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z5942,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z501,Z3868,(R Z6889 u88 88),Z501⟩,⟨Z1353,Z4955,Z1353,Z1353⟩,⟨Z2176,Z5480,Z2176,Z2176⟩,⟨(R u120 Z2868 120),(R Z6122 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z696,Z4187,Z7030,Z696⟩,⟨(R u29 Z1483 29),Z5068,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2292 u124 124),(R (R Z5622 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6428,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z6662,(R u65 Z65 65)⟩,⟨Z990,(R (R Z4458 u60 60) u124 124),(R Z7577 u88 88),Z990⟩,⟨Z1763,(R (R Z5255 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2507 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z298,Z3721,Z6813,Z298⟩,⟨Z1155,(R (R Z4683 u60 60) u124 124),Z7737,Z1155⟩,⟨(R u104 Z1961 104),(R (R Z5400 u60 60) u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2653 u56 56) u60 60),Z5994,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u75 Z546 75),Z3890,(R Z6947 u88 88),(R u75 Z546 75)⟩,⟨(R u75 Z1389 75),Z4982,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2210,Z5521,Z2210,Z2210⟩,⟨(R u113 Z2928 113),Z6182,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4224 u103 103),Z7138,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1505 29),Z5092,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z5654,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3228,(R Z6472 u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3574,Z6701,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1006,(R Z4524 u103 103),Z7630,Z1006⟩,⟨Z1821,(R (R Z5300 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2523 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3763,Z6834,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u8 Z1209 8),Z4731,Z7779,(R u8 Z1209 8)⟩,⟨(R Z2002 u40 40),(R (R Z5428 u60 60) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2742,Z6034,Z2742,Z2742⟩⟩,⟨⟨(R u16 Z576 16),Z4096,(R Z6973 u88 88),(R u16 Z576 16)⟩,⟨Z1427,Z5010,Z1427,Z1427⟩,⟨(R u75 Z2233 75),Z5546,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z2994 u124 124),Z6224,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z800 16),Z4273,Z7259,(R u16 Z800 16)⟩,⟨Z1552,Z5127,Z1552,Z1552⟩,⟨(R u45 Z2339 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3280,Z6520,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,Z6568,(R u65 Z19 65)⟩,⟨Z924,Z4343,(R Z7509 u88 88),Z924⟩,⟨(R (R Z1654 u88 88) u95 95),(R (R (R Z5169 u60 60) u103 103) u124 124),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u45 Z2396 45),(R Z5727 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3637,Z6738,(R Z188 u72 72)⟩,⟨(R u29 Z1044 29),(R (R Z4580 u60 60) u124 124),(R Z7668 u88 88),(R u29 Z1044 29)⟩,⟨(R u104 Z1855 104),Z5339,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2575,(R (R Z5861 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z483,Z3825,Z6866,Z483⟩,⟨Z1329,(R (R Z4934 u60 60) u124 124),Z7849,Z1329⟩,⟨Z2153,Z5462,Z2153,Z2153⟩,⟨Z2805,Z6086,Z2805,Z2805⟩⟩,⟨⟨(R Z617 u80 80),Z4155,Z7006,(R Z617 u80 80)⟩,⟨(R Z1463 u124 124),(R (R Z5048 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2270,Z5586,Z2270,Z2270⟩,⟨(R Z3048 u124 124),Z6388,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,Z6634,(R u1 Z36 1)⟩,⟨Z968,Z4402,Z7548,Z968⟩,⟨Z1735,Z5208,Z1735,Z1735⟩,⟨(R u104 Z2469 104),Z5752,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z267,Z3680,Z6799,Z267⟩,⟨Z1121,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7699,Z1121⟩,⟨(R Z1920 u103 103),(R (R Z5370 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z5960,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z506,Z3876,Z6895,Z506⟩,⟨Z1357,(R (R Z4963 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2180,Z5489,Z2180,Z2180⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6136,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4195,(R Z7095 u88 88),(R Z719 u80 80)⟩,⟨(R u93 Z1488 93),Z5074,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3176,Z6436,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z6674,(R u65 Z69 65)⟩,⟨Z994,Z4467,Z7588,Z994⟩,⟨Z1786,Z5261,Z1786,Z1786⟩,⟨(R u113 Z2511 113),Z5796,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3729,(R Z6819 u88 88),(R u8 Z309 8)⟩,⟨Z1172,(R (R Z4698 u60 60) u124 124),Z7749,Z1172⟩,⟨(R u104 Z1966 104),(R (R Z5409 u60 60) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 Z2667 120),Z6006,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u75 Z551 75),Z4056,Z6953,(R u75 Z551 75)⟩,⟨(R u75 Z1402 75),(R (R Z4988 u60 60) u124 124),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R Z2214 u11 11),Z5532,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2946,Z6192,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4235,Z7153,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1509 29),Z5097,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z5662,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3235,(R Z6480 u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3581,Z6712,(R u65 Z126 65)⟩,⟨Z1017,Z4532,(R Z7637 u88 88),Z1017⟩,⟨Z1828,(R (R Z5310 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2528 49),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3773,Z6839,(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1223 u56 56),Z4910,Z7786,(R Z1223 u56 56)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5436,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R Z2756 u56 56),Z6052,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z580,(R (R Z4111 u60 60) u124 124),(R Z6978 u88 88),Z580⟩,⟨(R Z1437 u60 60),Z5020,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2242,Z5557,Z2242,Z2242⟩,⟨(R Z2998 u124 124),Z6350,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4301 u60 60) u124 124),Z7285,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5139,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z5701,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3293,Z6533,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z6580,(R u65 Z23 65)⟩,⟨Z928,(R (R Z4359 u60 60) u124 124),Z7516,Z928⟩,⟨Z1659,Z5176,Z1659,Z1659⟩,⟨(R u109 Z2411 109),Z5733,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3644,Z6743,(R Z192 u72 72)⟩,⟨(R u93 Z1083 93),Z4599,(R Z7672 u88 88),(R u93 Z1083 93)⟩,⟨Z1859,Z5343,Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z489,Z3847,Z6871,Z489⟩,⟨Z1335,Z4938,Z1335,Z1335⟩,⟨Z2158,Z5468,Z2158,Z2158⟩,⟨(R u120 Z2815 120),Z6094,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4164,Z7017,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),Z5056,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2277,(R Z5600 u103 103),Z2277,Z2277⟩,⟨Z3105,(R Z6402 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z6644,(R u1 Z41 1)⟩,⟨Z979,Z4414,Z7556,Z979⟩,⟨Z1751,Z5224,Z1751,Z1751⟩,⟨(R u104 Z2478 104),(R Z5763 u103 103),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z290,Z3688,Z6804,Z290⟩,⟨(R Z1142 u88 88),Z4656,Z7713,(R Z1142 u88 88)⟩,⟨(R Z1945 u40 40),Z5376,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2617 113),Z5976,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z510,Z3880,Z6900,Z510⟩,⟨Z1369,Z4968,Z1369,Z1369⟩,⟨Z2185,(R (R Z5500 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6148,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z724,Z4203,(R Z7111 u88 88),Z724⟩,⟨(R u93 Z1496 93),Z5078,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z5636,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,(R Z6452 u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z6681,Z88⟩,⟨Z998,Z4476,Z7612,Z998⟩,⟨Z1799,Z5267,Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z5801,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z343,Z3737,(R Z6824 u88 88),Z343⟩,⟨(R (R Z1195 u88 88) u95 95),Z4704,Z7753,(R (R Z1195 u88 88) u95 95)⟩,⟨Z1990,(R (R Z5416 u60 60) u124 124),Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6014,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u75 Z557 75),Z4066,Z6961,(R u75 Z557 75)⟩,⟨Z1414,Z4997,Z1414,Z1414⟩,⟨(R u75 Z2222 75),Z5536,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R Z2970 u60 60),Z6200,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4244 u60 60) u124 124),Z7172,(R u16 Z790 16)⟩,⟨(R u93 Z1529 93),Z5108,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z5673,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3259 u95 95),(R Z6492 u88 88),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R Z6719 u88 88),(R u65 Z130 65)⟩,⟨Z1024,(R (R Z4542 u60 60) u124 124),(R Z7643 u88 88),Z1024⟩,⟨Z1838,Z5314,Z1838,Z1838⟩,⟨(R u49 Z2532 49),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3795,Z6845,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u29 Z1267 29),Z4914,Z7796,(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),Z5442,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2768,Z6060,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z584 16),Z4119,Z6983,(R u16 Z584 16)⟩,⟨Z1441,Z5027,Z1441,Z1441⟩,⟨Z2247,(R Z5564 u103 103),Z2247,Z2247⟩,⟨Z3015,Z6358,Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4309,Z7494,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z5708,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3300,Z6544,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,Z6588,(R u65 Z27 65)⟩,⟨Z934,Z4374,Z7524,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5191 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3653,Z6753,(R u65 Z227 65)⟩,⟨Z1102,(R (R Z4612 u60 60) u124 124),(R Z7685 u88 88),Z1102⟩,⟨(R u104 Z1863 104),Z5352,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2589 49),Z5902,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z497,Z3855,Z6877,Z497⟩,⟨Z1345,(R (R Z4949 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2166,Z5475,Z2166,Z2166⟩,⟨(R u120 Z2822 120),Z6102,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4179 u60 60) u124 124),Z7022,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),Z5062,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,(R (R Z5614 u60 60) u124 124),Z2286,Z2286⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6412,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z6654,(R u1 Z45 1)⟩,⟨Z985,Z4442,(R Z7571 u88 88),Z985⟩,⟨Z1759,Z5241,Z1759,Z1759⟩,⟨(R u49 Z2496 49),Z5777,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3712,Z6808,(R Z294 u72 72)⟩,⟨Z1146,Z4667,Z7732,Z1146⟩,⟨(R Z1950 u40 40),Z5381,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5984 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u75 Z542 75),Z3884,Z6912,(R u75 Z542 75)⟩,⟨(R Z1383 u11 11),(R (R Z4976 u60 60) u124 124),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2189,(R (R Z5507 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u49 Z2901 49),Z6164,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u16 Z778 16),Z4212,(R Z7117 u88 88),(R u16 Z778 16)⟩,⟨Z1500,Z5087,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5646,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,(R Z6460 u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,Z6688,(R u1 Z100 1)⟩,⟨Z1002,Z4516,Z7617,Z1002⟩,⟨Z1815,(R Z5286 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2519 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3759,Z6829,(R (R Z350 u72 72) u103 103)⟩,⟨Z1202,(R (R Z4724 u60 60) u124 124),Z7761,Z1202⟩,⟨(R Z1998 u40 40),Z5422,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2720 113),Z6024,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u75 Z562 75),Z4087,Z6966,(R u75 Z562 75)⟩,⟨Z1419,Z5003,Z1419,Z1419⟩,⟨Z2229,Z5541,Z2229,Z2229⟩,⟨Z2989,Z6214,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4256,(R Z7235 u88 88),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1533 93),(R Z5119 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z5680 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3264,Z6510,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3614,Z6724,(R u8 Z160 8)⟩,⟨Z1031,Z4549,(R Z7651 u88 88),Z1031⟩,⟨Z1847,Z5322,Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3810,Z6850,(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z4920,Z7822,(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R Z5451 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2775 120),Z6068,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u75 Z595 75),Z4128,Z6994,(R u75 Z595 75)⟩,⟨Z1447,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1447,Z1447⟩,⟨Z2255,Z5570,Z2255,Z2255⟩,⟨(R Z3023 u60 60),Z6366,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z905,Z4319,Z7500,Z905⟩,⟨(R u16 Z1620 16),Z5156,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2382,Z5716,Z2382,Z2382⟩,⟨(R u120 Z3310 120),Z6552,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,Z6561,(R u1 Z9 1)⟩,⟨Z921,Z4336,(R Z7506 u88 88),Z921⟩,⟨Z1628,(R (R Z5162 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u45 Z2393 45),Z5723,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z181,Z3632,Z6730,Z181⟩,⟨Z1039,(R (R Z4577 u60 60) u124 124),(R Z7658 u88 88),Z1039⟩,⟨Z1852,Z5330,Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z5852,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z472,Z3820,Z6863,Z472⟩,⟨Z1322,(R Z4929 u103 103),Z7830,Z1322⟩,⟨Z2150,Z5458,Z2150,Z2150⟩,⟨Z2787,Z6081,Z2787,Z2787⟩⟩,⟨⟨Z606,Z4147,Z7002,Z606⟩,⟨Z1460,Z5041,Z1460,Z1460⟩,⟨(R Z2267 u60 60),Z5580,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3044,Z6382,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,Z6600,(R u65 Z32 65)⟩,⟨Z960,(R Z4392 u103 103),Z7538,Z960⟩,⟨Z1712,Z5202,Z1712,Z1712⟩,⟨(R Z2456 u40 40),Z5746,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u8 Z261 8),Z3675,(R Z6794 u88 88),(R u8 Z261 8)⟩,⟨Z1116,(R Z4631 u103 103),Z7691,Z1116⟩,⟨(R u45 Z1885 45),Z5364,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2604 113),Z5954,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z502,Z3873,Z6891,Z502⟩,⟨Z1354,Z4956,Z1354,Z1354⟩,⟨Z2177,(R Z5481 u103 103),Z2177,Z2177⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6124 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z714,Z4190,Z7034,Z714⟩,⟨(R u93 Z1485 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2293 u124 124),Z5624,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3158,Z6430,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z6664,(R u65 Z66 65)⟩,⟨Z991,(R (R Z4459 u60 60) u124 124),Z7581,Z991⟩,⟨Z1765,Z5258,Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3722,Z6815,(R Z299 u72 72)⟩,⟨Z1158,(R (R Z4684 u60 60) u124 124),Z7738,Z1158⟩,⟨(R u104 Z1962 104),Z5401,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2654 u56 56) u60 60),Z5996,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u75 Z547 75),Z4051,Z6948,(R u75 Z547 75)⟩,⟨(R u75 Z1394 75),(R Z4983 u103 103),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2211 u11 11),Z5522,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R u113 Z2933 113),Z6184,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z783 16),Z4227,Z7142,(R u16 Z783 16)⟩,⟨(R u29 Z1506 29),Z5093,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z5656,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3229,(R Z6474 u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z6704,(R u65 Z117 65)⟩,⟨Z1007,Z4527,(R Z7633 u88 88),Z1007⟩,⟨Z1822,Z5302,Z1822,Z1822⟩,⟨(R u49 Z2524 49),(R Z5821 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3764,Z6835,(R u8 Z356 8)⟩,⟨(R u8 Z1213 8),Z4732,Z7780,(R u8 Z1213 8)⟩,⟨Z2003,Z5432,Z2003,Z2003⟩,⟨Z2743,Z6046,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z577 16),Z4099,(R Z6975 u88 88),(R u16 Z577 16)⟩,⟨Z1430,Z5011,Z1430,Z1430⟩,⟨(R u75 Z2234 75),(R (R Z5548 u60 60) u124 124),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z2995 u124 124),Z6228,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4274,Z7260,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5131,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z5697,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3289 u56 56) u60 60),Z6524,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,Z6574,(R u65 Z20 65)⟩,⟨Z925,Z4347,(R Z7510 u88 88),Z925⟩,⟨(R (R Z1655 u80 80) u95 95),Z5172,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u45 Z2397 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3639,Z6739,(R Z189 u72 72)⟩,⟨(R u93 Z1070 93),Z4587,(R Z7669 u88 88),(R u93 Z1070 93)⟩,⟨(R u104 Z1856 104),Z5340,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2576 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z485,Z3830,Z6867,Z485⟩,⟨Z1330,Z4935,Z7852,Z1330⟩,⟨Z2154,Z5463,Z2154,Z2154⟩,⟨Z2807,Z6088,Z2807,Z2807⟩⟩,⟨⟨Z618,Z4156,Z7007,Z618⟩,⟨(R Z1464 u124 124),Z5050,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2272,Z5588,Z2272,Z2272⟩,⟨(R Z3049 u124 124),Z6392,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3471,Z6636,(R u1 Z37 1)⟩,⟨Z969,(R (R Z4410 u60 60) u124 124),Z7550,Z969⟩,⟨Z1736,Z5211,Z1736,Z1736⟩,⟨(R u104 Z2472 104),Z5755,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z281,Z3682,Z6800,Z281⟩,⟨Z1127,(R Z4643 u103 103),Z7703,Z1127⟩,⟨Z1924,Z5371,Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z5962,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z507,Z3877,Z6896,Z507⟩,⟨Z1358,Z4964,Z1358,Z1358⟩,⟨Z2182,(R (R Z5491 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u120 Z2877 120),Z6142,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4196,Z7100,(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),Z5075,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R Z5631 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3180,Z6440,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,Z6676,(R u65 Z70 65)⟩,⟨Z995,Z4470,Z7590,Z995⟩,⟨Z1788,Z5263,Z1788,Z1788⟩,⟨(R u113 Z2512 113),Z5797,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3730,(R Z6820 u88 88),(R u8 Z310 8)⟩,⟨Z1186,(R (R Z4699 u60 60) u124 124),Z7750,Z1186⟩,⟨Z1969,Z5410,Z1969,Z1969⟩,⟨(R u120 Z2673 120),Z6008,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u75 Z554 75),Z4062,Z6956,(R u75 Z554 75)⟩,⟨(R u75 Z1406 75),Z4989,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2215 u11 11),Z5533,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z2952,Z6193,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z787 16),Z4236,Z7156,(R u16 Z787 16)⟩,⟨(R u29 Z1510 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),(R Z5664 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,(R Z6484 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3582,Z6713,(R u65 Z127 65)⟩,⟨Z1018,Z4534,(R Z7638 u88 88),Z1018⟩,⟨Z1832,(R (R Z5311 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2529 49),(R Z5830 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3774,Z6841,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1254,Z4911,Z7789,Z1254⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5437,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R Z2757 u56 56),(R Z6054 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z581,(R (R Z4112 u60 60) u124 124),(R Z6979 u88 88),Z581⟩,⟨(R Z1438 u60 60),(R Z5021 u103 103),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2243,(R Z5559 u103 103),Z2243,Z2243⟩,⟨Z2999,Z6352,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4302 u60 60) u124 124),Z7286,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5140 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3294,Z6534,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,Z6582,(R u65 Z24 65)⟩,⟨Z930,(R (R Z4360 u60 60) u124 124),Z7517,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5180 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3647,Z6745,(R Z193 u72 72)⟩,⟨Z1091,Z4603,(R Z7677 u88 88),Z1091⟩,⟨Z1860,Z5345,Z1860,Z1860⟩,⟨(R u49 Z2586 49),Z5874,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z491,Z3848,Z6874,Z491⟩,⟨Z1336,Z4942,Z1336,Z1336⟩,⟨Z2159,(R (R Z5470 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u120 Z2817 120),Z6096,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4167,Z7019,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1471 29),Z5057,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2279,(R (R Z5605 u60 60) u124 124),Z2279,Z2279⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6404 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,Z6648,(R u1 Z42 1)⟩,⟨Z980,Z4416,Z7559,Z980⟩,⟨Z1753,(R (R Z5232 u60 60) u124 124),Z1753,Z1753⟩,⟨(R Z2484 u80 80),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z291,Z3707,Z6805,Z291⟩,⟨(R Z1143 u88 88),(R (R Z4662 u60 60) u124 124),Z7714,(R Z1143 u88 88)⟩,⟨(R Z1946 u40 40),Z5377,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2626,Z5978,Z2626,Z2626⟩⟩,⟨⟨Z511,Z3881,(R Z6905 u88 88),Z511⟩,⟨Z1378,Z4970,Z1378,Z1378⟩,⟨Z2186,Z5501,Z2186,Z2186⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6150,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z750 u11 11),Z4207,(R Z7112 u88 88),(R Z750 u11 11)⟩,⟨(R u93 Z1497 93),Z5083,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,(R Z6454 u88 88),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,Z6682,(R u1 Z89 1)⟩,⟨Z999,(R (R Z4503 u60 60) u124 124),Z7613,Z999⟩,⟨(R Z1812 u103 103),(R (R Z5274 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3738,(R Z6825 u88 88),(R Z347 u72 72)⟩,⟨(R (R Z1196 u88 88) u95 95),Z4707,Z7754,(R (R Z1196 u88 88) u95 95)⟩,⟨Z1994,Z5417,Z1994,Z1994⟩,⟨(R u113 Z2713 113),Z6016,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u75 Z559 75),Z4079,Z6962,(R u75 Z559 75)⟩,⟨Z1415,(R (R Z4999 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2223,Z5537,Z2223,Z2223⟩,⟨Z2978,Z6208,Z2978,Z2978⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4247,(R Z7203 u88 88),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1530 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z5675,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3260 u95 95),Z6496,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z6720,Z141⟩,⟨Z1025,(R (R Z4543 u60 60) u124 124),(R Z7645 u88 88),Z1025⟩,⟨(R Z1840 u40 40),Z5316,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2549 113),(R Z5837 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3797,Z6846,(R (R u8 Z376 8) u40 40)⟩,⟨(R u93 Z1281 93),Z4916,Z7818,(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5443,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2771 120),Z6062,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z585,Z4120,Z6986,Z585⟩,⟨Z1442,Z5028,Z1442,Z1442⟩,⟨Z2249,(R Z5565 u103 103),Z2249,Z2249⟩,⟨Z3017,Z6360,Z3017,Z3017⟩⟩,⟨⟨Z883,Z4314,Z7495,Z883⟩,⟨(R u29 Z1568 29),Z5146,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z5710,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3304 120),Z6546,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,Z6589,(R u65 Z28 65)⟩,⟨Z936,Z4378,Z7526,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5192,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z5741,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3656,Z6757,(R u65 Z232 65)⟩,⟨Z1107,Z4615,(R Z7686 u88 88),Z1107⟩,⟨Z1864,Z5353,Z1864,Z1864⟩,⟨(R u49 Z2590 49),(R Z5907 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z498,Z3856,Z6881,Z498⟩,⟨Z1347,Z4951,Z1347,Z1347⟩,⟨Z2170,Z5476,Z2170,Z2170⟩,⟨Z2828,Z6114,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4180 u60 60) u124 124),Z7024,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),Z5064,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2289 u124 124),Z5616,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6416,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z6656,(R u65 Z62 65)⟩,⟨Z986,Z4444,(R Z7572 u88 88),Z986⟩,⟨Z1760,(R (R Z5244 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2499 49),Z5778,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3716,Z6809,(R Z295 u72 72)⟩,⟨(R Z1147 u88 88),Z4668,Z7734,(R Z1147 u88 88)⟩,⟨(R u104 Z1951 104),Z5383,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2650 u56 56) u60 60),Z5988,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u75 Z543 75),Z3885,Z6914,(R u75 Z543 75)⟩,⟨(R Z1384 u11 11),Z4977,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨Z2197,Z5508,Z2197,Z2197⟩,⟨Z2916,Z6167,Z2916,Z2916⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4215,Z7130,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1501 29),Z5088,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R Z6466 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,Z6692,(R u1 Z101 1)⟩,⟨Z1003,Z4519,Z7618,Z1003⟩,⟨(R Z1817 u103 103),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2520 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3760,Z6830,(R (R Z351 u72 72) u103 103)⟩,⟨Z1203,(R (R Z4726 u60 60) u124 124),Z7776,Z1203⟩,⟨(R Z1999 u40 40),(R Z5423 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2726 113),Z6026,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u75 Z563 75),Z4088,Z6970,(R u75 Z563 75)⟩,⟨Z1421,(R Z5004 u103 103),Z1421,Z1421⟩,⟨(R u75 Z2230 75),(R Z5543 u103 103),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2990,Z6216,Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4258,(R Z7237 u88 88),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1534 93),Z5122,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),(R Z5682 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3267,Z6512,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z161,Z3615,Z6725,Z161⟩,⟨Z1035,Z4551,(R Z7653 u88 88),Z1035⟩,⟨Z1848,(R (R Z5324 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2553 113),Z5845,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3811,Z6851,(R u75 (R u65 Z446 65) 75)⟩,⟨(R u93 Z1293 93),Z4922,Z7823,(R u93 Z1293 93)⟩,⟨Z2133,Z5454,Z2133,Z2133⟩,⟨(R u120 Z2776 120),Z6074,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u75 Z599 75),Z4130,Z6995,(R u75 Z599 75)⟩,⟨Z1450,(R Z5034 u103 103),Z1450,Z1450⟩,⟨Z2257,Z5571,Z2257,Z2257⟩,⟨Z3037,Z6368,Z3037,Z3037⟩⟩,⟨⟨Z906,Z4327,(R Z7501 u88 88),Z906⟩,⟨(R u16 Z1623 16),(R Z5157 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2383 45),(R Z5717 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3313 u124 124),Z6554,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3333,Z6564,(R u1 Z11 1)⟩,⟨Z922,(R Z4338 u103 103),(R Z7507 u88 88),Z922⟩,⟨Z1645,(R Z5165 u103 103),Z1645,Z1645⟩,⟨(R u45 Z2394 45),Z5724,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z182,Z3633,(R Z6736 u88 88),Z182⟩,⟨(R Z1040 u88 88),(R (R Z4578 u60 60) u124 124),(R Z7659 u88 88),(R Z1040 u88 88)⟩,⟨Z1853,(R (R Z5337 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z3821,Z6864,Z475⟩,⟨Z1323,Z4930,Z7835,Z1323⟩,⟨Z2151,Z5459,Z2151,Z2151⟩,⟨Z2803,Z6082,Z2803,Z2803⟩⟩,⟨⟨Z607,Z4148,Z7003,Z607⟩,⟨(R Z1461 u124 124),Z5042,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2268 u60 60),(R (R Z5584 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3046 u124 124),Z6384,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,Z6630,(R u65 Z34 65)⟩,⟨Z962,Z4396,Z7546,Z962⟩,⟨Z1723,Z5203,Z1723,Z1723⟩,⟨(R u104 Z2466 104),(R (R Z5750 u60 60) u124 124),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u8 Z262 8),Z3677,Z6795,(R u8 Z262 8)⟩,⟨Z1118,(R Z4632 u103 103),Z7696,Z1118⟩,⟨(R u109 Z1905 109),Z5366,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z5956,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z503,Z3874,Z6892,Z503⟩,⟨Z1355,Z4957,Z1355,Z1355⟩,⟨Z2178,(R Z5483 u103 103),Z2178,Z2178⟩,⟨(R u120 Z2871 120),Z6128,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z715,Z4192,Z7036,Z715⟩,⟨(R u93 Z1486 93),Z5072,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2294 u124 124),(R Z5625 u103 103),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3169,Z6432,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z6668,(R u65 Z67 65)⟩,⟨Z992,(R (R Z4460 u60 60) u124 124),Z7582,Z992⟩,⟨Z1770,Z5259,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z5788,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3725,Z6817,Z300⟩,⟨Z1167,Z4687,Z7740,Z1167⟩,⟨(R u104 Z1963 104),Z5402,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2660 120),Z6002,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u75 Z548 75),Z4052,Z6950,(R u75 Z548 75)⟩,⟨Z1395,Z4984,Z1395,Z1395⟩,⟨(R Z2212 u11 11),Z5527,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u113 Z2934 113),(R Z6186 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z784 16),Z4228,Z7143,(R u16 Z784 16)⟩,⟨(R u29 Z1507 29),Z5095,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3232,(R Z6476 u88 88),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,Z6706,(R u65 Z118 65)⟩,⟨Z1008,Z4528,(R Z7634 u88 88),Z1008⟩,⟨Z1826,(R (R Z5304 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2525 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3765,Z6837,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1215 8),Z4904,Z7781,(R u8 Z1215 8)⟩,⟨(R u104 Z2067 104),Z5433,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2754,Z6048,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z578 16),Z4104,(R Z6976 u88 88),(R u16 Z578 16)⟩,⟨(R Z1435 u60 60),Z5014,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u75 Z2235 75),(R Z5551 u103 103),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z2996 u124 124),Z6230,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4276,Z7275,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3290 u56 56) u60 60),Z6528,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z6576,(R u65 Z21 65)⟩,⟨Z926,Z4352,(R Z7511 u88 88),Z926⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),Z5173,(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u45 Z2398 45),(R Z5730 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3641,Z6741,(R Z190 u72 72)⟩,⟨(R u93 Z1076 93),(R Z4591 u103 103),(R Z7670 u88 88),(R u93 Z1076 93)⟩,⟨(R u104 Z1857 104),Z5341,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2577 49),(R (R Z5867 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z486,Z3839,Z6868,Z486⟩,⟨Z1332,Z4936,Z1332,Z1332⟩,⟨Z2156,Z5464,Z2156,Z2156⟩,⟨(R Z2809 u56 56),Z6089,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4160 u103 103),Z7008,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1465 u124 124),(R (R Z5054 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2273,(R (R Z5595 u60 60) u124 124),Z2273,Z2273⟩,⟨(R Z3050 u124 124),Z6396,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z6640,(R u1 Z38 1)⟩,⟨Z970,(R (R Z4411 u60 60) u124 124),Z7551,Z970⟩,⟨Z1737,Z5217,Z1737,Z1737⟩,⟨Z2473,(R (R Z5758 u60 60) u124 124),Z2473,Z2473⟩⟩,⟨⟨Z282,Z3684,Z6801,Z282⟩,⟨Z1131,(R Z4647 u103 103),Z7704,Z1131⟩,⟨Z1931,Z5372,Z1931,Z1931⟩,⟨(R u113 Z2615 113),Z5964,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z508,Z3878,Z6898,Z508⟩,⟨Z1359,Z4965,Z1359,Z1359⟩,⟨Z2183,Z5493,Z2183,Z2183⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6144,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4198,(R Z7107 u88 88),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),Z5076,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z5633,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3181,Z6444,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z6678,(R u65 Z71 65)⟩,⟨Z996,Z4474,Z7598,Z996⟩,⟨Z1789,(R (R Z5265 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2513 113),(R (R Z5799 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z320,Z3733,(R Z6822 u88 88),Z320⟩,⟨Z1190,(R (R Z4700 u60 60) u124 124),Z7751,Z1190⟩,⟨Z1975,Z5411,Z1975,Z1975⟩,⟨(R Z2678 u124 124),Z6010,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u75 Z555 75),Z4063,(R Z6959 u88 88),(R u75 Z555 75)⟩,⟨(R Z1408 u95 95),Z4990,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2217,(R Z5534 u103 103),Z2217,Z2217⟩,⟨Z2965,Z6194,Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4242 u60 60) u124 124),Z7165,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1527 93),Z5101,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R (R Z5669 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3242,(R Z6488 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3585,Z6717,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1019,Z4535,(R Z7640 u88 88),Z1019⟩,⟨Z1833,Z5312,Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z5831 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3793,Z6842,(R u8 Z365 8)⟩,⟨(R u29 Z1255 29),Z4912,Z7790,(R u29 Z1255 29)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z5438,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u120 Z2762 120),(R Z6056 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4115,(R Z6980 u88 88),(R u16 Z582 16)⟩,⟨(R Z1439 u60 60),Z5022,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2244,(R Z5561 u103 103),Z2244,Z2244⟩,⟨Z3011,(R Z6354 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4304 u60 60) u124 124),(R Z7489 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5141,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3298 120),Z6536,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,Z6584,(R u65 Z25 65)⟩,⟨Z932,Z4367,Z7521,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5184 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),Z5736,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z6746,(R u65 Z221 65)⟩,⟨Z1095,Z4604,(R Z7680 u88 88),Z1095⟩,⟨(R u104 Z1861 104),(R (R Z5349 u60 60) u124 124),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2587 49),Z5883,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z492,Z3850,Z6875,Z492⟩,⟨Z1343,Z4945,Z1343,Z1343⟩,⟨Z2161,(R Z5473 u103 103),Z2161,Z2161⟩,⟨(R u120 Z2818 120),Z6097,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4172,Z7020,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),Z5058,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2281,Z5607,Z2281,Z2281⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6408,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z6650,(R u1 Z43 1)⟩,⟨Z983,Z4427,Z7564,Z983⟩,⟨Z1755,Z5234,Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R (R Z5771 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3708,(R Z6806 u88 88),Z292⟩,⟨(R Z1144 u88 88),(R (R Z4663 u60 60) u124 124),Z7716,(R Z1144 u88 88)⟩,⟨(R Z1947 u40 40),(R (R Z5379 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2628,Z5980,Z2628,Z2628⟩⟩,⟨⟨(R u75 Z539 75),Z3882,Z6908,(R u75 Z539 75)⟩,⟨(R Z1381 u11 11),(R Z4971 u103 103),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2187,Z5502,Z2187,Z2187⟩,⟨Z2893,Z6154,Z2893,Z2893⟩⟩,⟨⟨(R u75 Z768 75),Z4208,(R Z7115 u88 88),(R u75 Z768 75)⟩,⟨(R u93 Z1498 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z5642,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,(R Z6456 u88 88),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,Z6683,(R u1 Z91 1)⟩,⟨Z1000,(R (R Z4504 u60 60) u124 124),Z7614,Z1000⟩,⟨(R Z1813 u103 103),Z5279,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3756,(R Z6826 u88 88),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1198 u88 88) u95 95),(R (R Z4722 u60 60) u124 124),Z7757,(R (R Z1198 u88 88) u95 95)⟩,⟨Z1995,Z5418,Z1995,Z1995⟩,⟨(R u113 Z2714 113),Z6017,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u75 Z560 75),Z4080,Z6964,(R u75 Z560 75)⟩,⟨Z1416,Z5000,Z1416,Z1416⟩,⟨(R u75 Z2224 75),(R (R Z5539 u60 60) u124 124),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2979,Z6210,Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4251,Z7214,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1531 93),Z5115,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),(R (R Z5677 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3261 u95 95),Z6500,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3596,Z6721,(R u8 Z158 8)⟩,⟨Z1029,(R (R Z4544 u60 60) u124 124),(R Z7646 u88 88),Z1029⟩,⟨(R u104 Z1845 104),Z5317,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2550 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3799,Z6847,(R u75 (R u65 Z434 65) 75)⟩,⟨(R u93 Z1286 93),(R (R Z4918 u60 60) u124 124),Z7819,(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5447,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2773 120),Z6064,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u75 Z593 75),Z4124,Z6987,(R u75 Z593 75)⟩,⟨Z1444,(R Z5030 u103 103),Z1444,Z1444⟩,⟨Z2251,Z5567,Z2251,Z2251⟩,⟨Z3018,Z6362,Z3018,Z3018⟩⟩,⟨⟨Z894,Z4316,Z7496,Z894⟩,⟨(R u29 Z1569 29),Z5147,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2365 109),Z5711,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u120 Z3305 120),Z6548,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3456,Z6592,(R u65 Z29 65)⟩,⟨Z941,Z4382,Z7532,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5193,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2442 16),Z5742,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,Z6759,(R u65 Z233 65)⟩,⟨Z1108,Z4616,(R Z7687 u88 88),Z1108⟩,⟨Z1868,Z5358,Z1868,Z1868⟩,⟨(R u49 Z2591 49),Z5926,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z499,Z3861,Z6883,Z499⟩,⟨Z1348,Z4952,Z1348,Z1348⟩,⟨Z2171,(R (R Z5478 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2831,Z6118,Z2831,Z2831⟩⟩,⟨⟨Z671,Z4183,Z7026,Z671⟩,⟨(R u29 Z1480 29),(R Z5065 u103 103),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2290,Z5618,Z2290,Z2290⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6424,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z6658,(R u65 Z63 65)⟩,⟨Z988,Z4447,(R Z7575 u88 88),Z988⟩,⟨Z1761,Z5247,Z1761,Z1761⟩,⟨(R u49 Z2505 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3718,Z6811,(R Z296 u72 72)⟩,⟨Z1148,Z4671,Z7735,Z1148⟩,⟨(R u104 Z1954 104),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2651 u56 56),Z5990,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u75 Z544 75),Z3886,Z6916,(R u75 Z544 75)⟩,⟨(R Z1385 u11 11),Z4978,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2203,Z5516,Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z6168,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z780 16),Z4219,Z7132,(R u16 Z780 16)⟩,⟨(R u29 Z1502 29),Z5089,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z6468 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3568,Z6696,(R u1 Z104 1)⟩,⟨Z1004,Z4520,Z7622,Z1004⟩,⟨Z1818,(R Z5291 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z5816,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3761,Z6832,(R Z352 u103 103)⟩,⟨(R u8 Z1204 8),(R (R Z4727 u60 60) u124 124),Z7777,(R u8 Z1204 8)⟩,⟨(R Z2000 u40 40),Z5424,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2731,Z6028,Z2731,Z2731⟩⟩,⟨⟨(R u75 Z564 75),(R Z4091 u103 103),(R Z6971 u88 88),(R u75 Z564 75)⟩,⟨Z1424,Z5007,Z1424,Z1424⟩,⟨(R u75 Z2231 75),Z5544,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2991,Z6218,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z796 16),Z4260,Z7241,(R u16 Z796 16)⟩,⟨(R u93 Z1535 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3268,Z6514,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z165,Z3616,Z6726,Z165⟩,⟨(R Z1036 u88 88),Z4552,(R Z7654 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1849 104),Z5326,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2554 113),Z5846,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3813,Z6853,(R u75 (R u65 Z447 65) 75)⟩,⟨Z1304,Z4924,Z7825,Z1304⟩,⟨Z2136,Z5455,Z2136,Z2136⟩,⟨Z2777,Z6076,Z2777,Z2777⟩⟩,⟨⟨(R u75 Z600 75),Z4131,Z6996,(R u75 Z600 75)⟩,⟨Z1451,Z5037,Z1451,Z1451⟩,⟨Z2260,(R (R Z5574 u60 60) u124 124),Z2260,Z2260⟩,⟨Z3038,Z6376,Z3038,Z3038⟩⟩,⟨⟨Z907,Z4328,(R Z7502 u88 88),Z907⟩,⟨Z1624,Z5158,Z1624,Z1624⟩,⟨(R u45 Z2384 45),Z5718,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3318,Z6556,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37453 ok37453)
