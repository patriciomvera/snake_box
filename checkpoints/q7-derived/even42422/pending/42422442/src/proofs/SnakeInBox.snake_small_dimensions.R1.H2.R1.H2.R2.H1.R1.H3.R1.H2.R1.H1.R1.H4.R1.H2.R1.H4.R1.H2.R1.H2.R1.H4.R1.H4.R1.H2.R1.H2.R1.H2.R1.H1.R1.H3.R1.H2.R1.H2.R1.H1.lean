import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s36887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743041) (lf 9076689873965052117004) (lf 57349)) (node (lf 8486322024707362447522) (lf 1008900880973979692) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111478853765) (lf 139648580960286) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 9298113888429124780108) (lf 942181) (lf 942181))) (node (node (lf 11342520455) (lf 3391789) (lf 90170020102166) (lf 11342520455)) (node (lf 855780147877691534) (lf 1008918473160097859) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124496039062568972) (lf 1135039058768003184) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1908841) (lf 1130494775867523092) (lf 1908841) (lf 1908841))) (node (node (lf 10182981046450943836164) (lf 3440993) (lf 1044936275599491120) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 783718704608559132) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 9371810776238875213870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13503584177088541540398) (lf 1130531062167699512) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1946329101) (lf 918841536836894748) (lf 130855172161606) (lf 1946329101)) (node (lf 8389107741) (lf 9371900838335818137628) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 9298023804341949300790) (lf 1810587) (lf 1810587)) (node (lf 69826975260759) (lf 90169080578056) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1335435) (lf 1157564759124345056) (lf 675618012652552206) (lf 1335435)) (node (lf 8560118005452542083208) (lf 864790088998453300) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503794375) (lf 11678318638) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 131955623329876) (lf 1925315) (lf 1925315))) (node (node (lf 5167620109) (lf 3277113) (lf 7969822184643240591382) (lf 5167620109)) (node (lf 1466419) (lf 14228676692) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 9297969755648862617644) (lf 16040681671) (lf 16040681671)) (node (lf 1080992019110232232) (lf 1130512368188047382) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 117108525670533) (lf 3260783) (lf 1098987168514752560) (lf 117108525670533)) (node (lf 171528109367350) (lf 8855211860285916020764) (lf 171528109367350) (lf 171528109367350)) (node (lf 135804250415303) (lf 8855446057362144362542) (lf 135804250415303) (lf 135804250415303)) (node (lf 1974385) (lf 1130533261996294212) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140077751713934) (lf 878296495940796446) (lf 135255500439656) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 1008898686111711262) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 9371954895824997842998) (lf 6241820749) (lf 6241820749)) (node (lf 1144050111280234678) (lf 7969876220142187741192) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 101164599672846) (lf 11074084997)) (node (lf 59926403915789) (lf 1144014369366499382) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 1008906383364194358) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 138554572243056) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3162439) (lf 1107975676205858852) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 1135030259721961539) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 9371864818334892130348) (lf 14295916691) (lf 14295916691)) (node (lf 68726792233005) (lf 1044925283906158628) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546503) (lf 3342711) (lf 1153055653616320560) (lf 10671546503)) (node (lf 1007677) (lf 8264952078723155656732) (lf 1007677) (lf 1007677)) (node (lf 53332287348809) (lf 7822284277342989189172) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753663541484) (lf 16846094424) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1368227) (lf 1008893184392585246) (lf 9445840985396633059444) (lf 1368227)) (node (lf 17114325151) (lf 8264952079822667284510) (lf 17114325151) (lf 17114325151)) (node (lf 9298167940976408625308) (lf 9298113881832055013440) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672121417788) (lf 9445840926023005159432) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 675621311187435540) (lf 2617434119)) (node (lf 26941189316623) (lf 1135012667535679552) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 1008918477992099916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927751) (lf 16845471756) (lf 7449927751) (lf 7449927751))) (node (node (lf 106505) (lf 3359063) (lf 11140464678) (lf 106505)) (node (lf 9002857885867424645268) (lf 17046683715) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 7379508373079091216430) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104127590573) (lf 138001863180336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14563844233) (lf 3506559) (lf 7969885260326791331908) (lf 14563844233)) (node (lf 1466523) (lf 9371810766343270563868) (lf 1466523) (lf 1466523)) (node (lf 14564368585) (lf 9298077846437966217268) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101522781667380) (lf 1130534363923857512) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 8412526040113556504708) (lf 112161460944931) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 9298077834343338311710) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 8265060189303468556360) (lf 1826975) (lf 1826975)) (node (lf 69826975227967) (lf 9395634188) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 286739) (lf 70926889394241) (lf 130851279847436) (lf 286739)) (node (lf 101716168335525) (lf 11543273516) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377182341) (lf 864785697729937452) (lf 125908377182341) (lf 125908377182341)) (node (lf 942115) (lf 123158993305676) (lf 942115) (lf 942115))) (node (node (lf 13490266249) (lf 3359023) (lf 7305658333195195957270) (lf 13490266249)) (node (lf 1071961176664227982) (lf 13690830915) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 7084333445201925619756) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621353597059760200) (lf 1130511268542185492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12147925139) (lf 3162467) (lf 891820483057057840) (lf 12147925139)) (node (lf 135801968418967) (lf 900812294920405020) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 9298059828740921819182) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192058031) (lf 1130538758749208632) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 846763051944411276) (lf 1008913529384468508) (lf 8560262136579375169606) (lf 846763051944411276)) (node (lf 16980123837) (lf 8855446047466539712540) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 8265042165009354391606) (lf 1826971) (lf 1826971)) (node (lf 13798732086116386390070) (lf 882780298319101960) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 7158066364012550996100) (lf 1157564758318907584) (lf 90169483231246) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 1080962874132160564) (lf 3154468875) (lf 3154468875)) (node (lf 14430036103) (lf 864790095776448564) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 9372081013107238862932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093899) (lf 3506491) (lf 9002902903167637831702) (lf 112710479093899)) (node (lf 16308936883) (lf 1080981565829988419) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 7527136367765052981292) (lf 16040648847) (lf 16040648847)) (node (lf 16040960235) (lf 1130537656955863062) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 3375473) (lf 15838576688) (lf 1237015)) (node (lf 12416639157) (lf 7084333436405832597532) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 131953073193006) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856913457) (lf 1107993268392067099) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 532511) (lf 878300893987373086) (lf 135255768875116) (lf 532511)) (node (lf 4228243487) (lf 8264916051025648255006) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 8265042170506912530496) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 8560181037701221892104) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 9076680867865308987406) (lf 13221601413)) (node (lf 95119232770189) (lf 954868679756505152) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 918839888374759488) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 2056219) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3342663) (lf 108862657576996) (lf 11745222795)) (node (lf 134702322573461) (lf 1144037463741677664) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 9298113870836938735660) (lf 1744981) (lf 1744981)) (node (lf 139104396091627) (lf 1130504672680280102) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642887) (lf 3375485) (lf 7969885253729721565240) (lf 14429642887)) (node (lf 417819) (lf 7527091322972686172188) (lf 417819) (lf 417819)) (node (lf 1549291054346977364) (lf 105565196386356) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 7986913395) (lf 16846258284) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348927599370608674) (lf 1080971123556745246) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8657575993) (lf 7527136360068471586846) (lf 8657575993) (lf 8657575993)) (node (lf 6510338079) (lf 9298122889031309770816) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719037) (lf 9076437672385918910476) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 972858889278455828) (lf 10134560903)) (node (lf 61026049777679) (lf 918844280247222339) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 1008922876038611028) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1107962482066153484) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225005487863463944) (lf 3211609) (lf 107763280150566) (lf 1225005487863463944)) (node (lf 65424767508519) (lf 756691609286066204) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007239381) (lf 7084369475098456277038) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007368016167084) (lf 138003205521456) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118757323341960) (lf 92369916755996) (lf 129755526299716) (lf 118757323341960)) (node (lf 2056347) (lf 109961632350236) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 8855446060660679245876) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 1130537662727225452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10847144907794593103878) (lf 131952670539811) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630403) (lf 9298113863140357341214) (lf 1630403) (lf 1630403)) (node (lf 8657838169) (lf 8855446071655795523656) (lf 8657838169) (lf 8657838169)) (node (lf 115457101795695841518534718) (lf 101164465455116) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 9002983962463372509196) (lf 1204357)) (node (lf 128104447402121) (lf 1144021519279570988) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 1008900885806055468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 138552156323916) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3178801) (lf 891795194289455126) (lf 9597722763)) (node (lf 62125695688749) (lf 1144026463994478659) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793800333) (lf 95669054717996) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404841) (lf 1130522263658627092) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117110136283283) (lf 3211625) (lf 1062957271447273520) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 11275567132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 8265096203806836424750) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114718443) (lf 13154607172) (lf 17114718443) (lf 17114718443))) (node (node (lf 8117414155484147122316) (lf 10469531676) (lf 129756868477016) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 131951865233436) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 7822338321638029361206) (lf 2056395) (lf 2056395)) (node (lf 140204310421719) (lf 1044909887320358920) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 882783596853985294) (lf 4630585349)) (node (lf 11745452171) (lf 1135006070465912884) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 963869287578779700) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 138552827412566) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3408193) (lf 134150485868566) (lf 112711552835717)) (node (lf 1482805) (lf 1135024762163740739) (lf 1482805) (lf 1482805)) (node (lf 130855441318030) (lf 9298023798844391161900) (lf 130855441318030) (lf 130855441318030)) (node (lf 9224444023324234301610) (lf 137999715532836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447049751) (lf 3195253) (lf 17180917808) (lf 47832447049751)) (node (lf 106115288703145) (lf 8264925057125391384604) (lf 106115288703145) (lf 106115288703145)) (node (lf 8191327264458147414166) (lf 139649654702126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13577380161132323242032) (lf 972886381565771846) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 794653) (lf 900806791725080606) (lf 135256305746036) (lf 794653)) (node (lf 12953575599) (lf 7895990176750040891422) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 7822338327135587500096) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 129751499767816) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7231862348606289805445) (lf 3211543) (lf 127552879132686) (lf 7231862348606289805445)) (node (lf 130304812884109) (lf 1008911880586788928) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502125705) (lf 12886278208) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 1130512367248523272) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 3440973) (lf 127554355527716) (lf 11745353871)) (node (lf 134702591025301) (lf 1135039055815114819) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 8855446056262632734764) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127639725) (lf 16845684774) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7896026205551422750854) (lf 3473789) (lf 129754720993336) (lf 7896026205551422750854)) (node (lf 1548459) (lf 9297978754052024352796) (lf 1548459) (lf 1548459)) (node (lf 123709622509781) (lf 8265042163909842763828) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880275) (lf 16846340214) (lf 16577880275) (lf 16577880275))) (node (node (lf 95119098552453) (lf 1134993975838007326) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728441) (lf 9298023791147809767454) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321431) (lf 9298167925027583557696) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131228) (lf 82472767504396) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 108861583835156) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 963880284506996808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1925323) (lf 1008923975550238806) (lf 1925323) (lf 1925323)) (node (lf 15638257831) (lf 1130511268139532302) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3359067) (lf 129753513033766) (lf 12013707411)) (node (lf 65424633159703) (lf 7822131141761518780444) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 8855256906177794457646) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007367613317292) (lf 135247849455643) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118759605043336) (lf 783715955829489692) (lf 140750642741316) (lf 118759605043336)) (node (lf 4362575917) (lf 8265060165114212745244) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 131953475846196) (lf 778267) (lf 778267)) (node (lf 134705544077493) (lf 630578717843881992) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96218610196615) (lf 783720904101576748) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 9371909846634584522782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 9372026963314640552008) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099733975230) (lf 107761535320076) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204359) (lf 141304224686305) (lf 9076897039547911536652) (lf 1204359)) (node (lf 128105521160329) (lf 11678277678) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736542807803314182) (lf 900815594260594734) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 8855446078252865290324) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3359031) (lf 1107967979624464406) (lf 13624270987)) (node (lf 4362477613) (lf 1008922871206674499) (lf 4362477613) (lf 4362477613)) (node (lf 1062962225558880396) (lf 7896017206044386557996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789159081) (lf 1130493676490096662) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12147925125) (lf 3195245) (lf 13288128560) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 7527046286976412385308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 9371900848231422787630) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773452463) (lf 972885279906660420) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 855771350710796430) (lf 1135014318951071772) (lf 140751984918616) (lf 855771350710796430)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 117659958689846) (lf 6510321749) (lf 6510321749)) (node (lf 140204310323383) (lf 1152996279987863560) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 1071934784022118414) (lf 4630683653)) (node (lf 59926403964965) (lf 918834384642531382) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745223) (lf 1135006073419169844) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 9372026976508780085344) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 3195205) (lf 91270471270436) (lf 918828891447050372)) (node (lf 64325255864341) (lf 15033720928) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 7822338316140471222316) (lf 1728595) (lf 1728595)) (node (lf 68727060930661) (lf 1130512369127571492) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10256777044239291965446) (lf 3228023) (lf 1099008059235991600) (lf 10256777044239291965446)) (node (lf 864792845495992488) (lf 7084360458003596869660) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798001593970114710) (lf 7822239241346715402292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363565) (lf 1130534361642156102) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 319523) (lf 954870333990141982) (lf 9076897081329353392216) (lf 319523)) (node (lf 12819292319) (lf 9297942726354516951070) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 9298077853035035983936) (lf 14832803997) (lf 14832803997)) (node (lf 70926889558125) (lf 140746616209416) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 9076770939857856561166) (lf 4764803079)) (node (lf 1062952877763674252) (lf 12885426211) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 1008916278968844360) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 1130537656016338952) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288457229) (lf 3391829) (lf 135250937036836) (lf 3288457229)) (node (lf 9002857885867424759972) (lf 16912769148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 9372026947921477763116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104396091597) (lf 1130533259983028262) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12416376969) (lf 3383707) (lf 140749837434936) (lf 12416376969)) (node (lf 1564843) (lf 8265006121918684200988) (lf 1564843) (lf 1564843)) (node (lf 15101272279) (lf 7896125296833490157620) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 1130533263338471512) (lf 2007157) (lf 2007157))) (node (node (lf 125906229502117) (lf 1144021518340046878) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 7896125284738862252062) (lf 140750441922748) (lf 140750441922748)) (node (lf 1827031) (lf 9372026958916594040896) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 8707601870102859120652) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13356032135) (lf 3260711) (lf 135249863294996) (lf 13356032135)) (node (lf 131403384971407) (lf 954875276826345539) (lf 131403384971407) (lf 131403384971407)) (node (lf 59929625468997) (lf 15033761888) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781959) (lf 1130531059349127182) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 3490139) (lf 9076897053841562697766) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 86871887822876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 8265006131814288850990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826572574767) (lf 1130512370469748792) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302683) (lf 878307490923020316) (lf 9076843027138708570180) (lf 1302683)) (node (lf 4094074909) (lf 7896161312436369653788) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 7527136373262611120182) (lf 1827037) (lf 1827037)) (node (lf 1103514964915290292) (lf 81372987424776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 127004935774343) (lf 900827139401121836) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681079912863791333380) (lf 131951999451166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668568) (lf 7896161338824648720460) (lf 140752589668568) (lf 140752589668568)) (node (lf 70927023841393) (lf 9076680866765797359628) (lf 70927023841393) (lf 70927023841393)))))) (node (node (node (node (node (lf 286725) (lf 70927023611969) (lf 118756651761676) (lf 286725)) (node (lf 8486285992611741450374) (lf 1080958479508570156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 9372080983420424912926) (lf 125907571875973) (lf 125907571875973)) (node (lf 942183) (lf 9371900864724097204300) (lf 942183) (lf 942183))) (node (node (lf 13490004103) (lf 3440941) (lf 7969732112650693017622) (lf 13490004103)) (node (lf 1071961176664260774) (lf 1008918479804039244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249124504285601153036) (lf 1144046258022760560) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13282160193960349040712) (lf 137998641790996) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182981059645083369476) (lf 3473761) (lf 1098979471933243440) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 810740302372831260) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 7822320302841473335342) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735787) (lf 1130533261190987832) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85837127663780156267462668) (lf 954848888547205148) (lf 134153707094086) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 8855401011470265925660) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 9371810780636921724982) (lf 1827027) (lf 1827027)) (node (lf 69826975162455) (lf 7305658325498614562824) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1597579) (lf 1157564759124345024) (lf 6789077437138304417806) (lf 1597579)) (node (lf 1044936279962468488) (lf 918833285130903604) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127008023060679) (lf 1135002774884286510) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 9298239993616737894484) (lf 1925283) (lf 1925283))) (node (node (lf 5167751181) (lf 3309881) (lf 9076626829067826954262) (lf 5167751181)) (node (lf 3691421747) (lf 1135023662652096579) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 7084369473998944649260) (lf 13624729743) (lf 13624729743)) (node (lf 1080992018976014504) (lf 16845553686) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 117110136348821) (lf 3285391) (lf 1107994367903711280) (lf 117110136348821)) (node (lf 171528109367348) (lf 94568469331996) (lf 171528109367348) (lf 171528109367348)) (node (lf 119311441649815) (lf 123156980039726) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946281) (lf 1130534361507938372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 253981) (lf 783715955963707422) (lf 140753058660456) (lf 253981)) (node (lf 4228309039) (lf 1080956280149770270) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 131953610063926) (lf 8389369941) (lf 8389369941)) (node (lf 1112522164304265398) (lf 8560172030501967134728) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 9076626824669780443150) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 900825483422752832) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 12215189558) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 139654083887216) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154370575) (lf 3211591) (lf 1153011673150652452) (lf 3154370575)) (node (lf 101716973740181) (lf 1135030264486920288) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 8265096202707324796972) (lf 16309215443) (lf 16309215443)) (node (lf 110016824881924623630630988) (lf 1130537657895387172) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12282224791) (lf 3449251) (lf 1153056753127964720) (lf 12282224791)) (node (lf 516147) (lf 98966515908636) (lf 516147) (lf 516147)) (node (lf 53332287332425) (lf 7896071253637961613364) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753663541480) (lf 15570526312) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1400995) (lf 1008913529518686238) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 98966650126366) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 9371900858127027437632) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 6124958620587021942796) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3408159) (lf 90169885884436) (lf 4764917767)) (node (lf 61026184060967) (lf 1135014321366990912) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 13691584588) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 972862741059141644) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288440841) (lf 3408215) (lf 1062940778772693030) (lf 3288440841)) (node (lf 1499191) (lf 17047249022) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 7896017207143898185774) (lf 134704470319301) (lf 134704470319301)) (node (lf 130307497500845) (lf 393243) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14564139157) (lf 3539327) (lf 8560181070686570725444) (lf 14564139157)) (node (lf 2056371) (lf 7822320292945868685340) (lf 2056371) (lf 2056371)) (node (lf 15101272265) (lf 8265096207105371308084) (lf 15101272265) (lf 15101272265)) (node (lf 13724904574675183108148) (lf 1130537662458789992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1368103) (lf 112163273637964) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 8265096195010743402526) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 112163608428616) (lf 17114587295) (lf 17114587295)) (node (lf 115457138711704186634747966) (lf 1062926485121531916) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926084087873) (lf 134149814779916) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 1135001672419401772) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 900814494748966956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 9298167931624653324364) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812293645844612) (lf 3408175) (lf 9076545764274534137878) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 13691805772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 7822203208151649861676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621357445551800392) (lf 1130512368053829652) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14295408787) (lf 3195235) (lf 13153894448) (lf 14295408787)) (node (lf 135802505322663) (lf 918826693429919772) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 9371846805035894243374) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114734831) (lf 891820488761327684) (lf 17114734831) (lf 17114734831))) (node (node (lf 990878240020267148) (lf 1080949679992627228) (lf 9002983994349209714758) (lf 990878240020267148)) (node (lf 12685058221) (lf 123155772080156) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 109963377180726) (lf 1728715) (lf 1728715)) (node (lf 13798732086116386258998) (lf 891787497708060680) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1089541) (lf 1157563658807279808) (lf 6789149494732342476814) (lf 1089541)) (node (lf 11745468587) (lf 12080930868) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 900818892795478068) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 123159664394326) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 3522875) (lf 118757322850326) (lf 112711552835723)) (node (lf 12282388627) (lf 14362632278) (lf 12282388627) (lf 12282388627)) (node (lf 16040845455) (lf 8265006130714777223212) (lf 16040845455) (lf 16040845455)) (node (lf 15906726091) (lf 1130538756467507222) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836371475) (lf 3408241) (lf 15972810800) (lf 47830836371475)) (node (lf 106115288719529) (lf 7527055294175667142684) (lf 106115288719529) (lf 106115288719529)) (node (lf 122609976533143) (lf 9298239972726016966702) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129722695729) (lf 1153029265336860699) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 794655) (lf 819741998096760862) (lf 140753327095916) (lf 794655)) (node (lf 8523341871) (lf 8855211861385427648542) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 109964048269376) (lf 8389369885) (lf 8389369885)) (node (lf 1024123) (lf 9445624753240890982408) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 108861181181966) (lf 11074183301)) (node (lf 130303739125925) (lf 954870336271843392) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 954868685393788992) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1130493675550572552) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3375433) (lf 7969885242734605287460) (lf 96217938911367)) (node (lf 103916265447573) (lf 16107462768) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 9371900847131911159852) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057873101) (lf 882796796832153638) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14429905047) (lf 3391869) (lf 9076689898154307928120) (lf 14429905047)) (node (lf 94905178124558540946620442) (lf 7822239228152575868956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1549287205854937160) (lf 9298023803242437673012) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577896691) (lf 16846274670) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348923200854310916) (lf 10940039198) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8657575985) (lf 7822284265248361283614) (lf 8657575985) (lf 8657575985)) (node (lf 8523604055) (lf 9371909865326282195008) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 81373255860236) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 1098959680723877908) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 918844288233209928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679563) (lf 1080980470076670036) (lf 1679563) (lf 1679563)) (node (lf 16040927463) (lf 1130485979371716622) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3277145) (lf 7969876236634862157862) (lf 1204243)) (node (lf 65424767508503) (lf 6346391615862070296604) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510599237781) (lf 7379517380278345973806) (lf 121510599237781) (lf 121510599237781)) (node (lf 8855504637150434525356) (lf 127553751547952) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118759605059732) (lf 774708756574732316) (lf 130855037943876) (lf 118759605059732)) (node (lf 9224227824150015983770) (lf 9298059818845317169180) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761883) (lf 123157382692916) (lf 761883) (lf 761883)) (node (lf 139104664461525) (lf 1130537662861443182) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10847144912192639614982) (lf 1376419) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 8855401012569777553438) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695256) (lf 123158724870216) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304358953199) (lf 8707691942095406694412) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335429) (lf 141304358904033) (lf 9076770938758344933388) (lf 1335429)) (node (lf 101716168319113) (lf 878301994572759086) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172895966150788) (lf 1080958479844114476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 139651667968076) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3391797) (lf 10066722838) (lf 11476770955)) (node (lf 4362477615) (lf 1144026468625399884) (lf 4362477615) (lf 4362477615)) (node (lf 130305886822541) (lf 7084360466799689891884) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388489) (lf 1130533258775068692) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10537312389) (lf 3260777) (lf 1098986069003108400) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 1134999475544096796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 8855392014166615818286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 13154345028) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302559) (lf 13087506460) (lf 130856380121176) (lf 1302559)) (node (lf 16980091053) (lf 9298239962830412316700) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 8265060179407863906358) (lf 1663131) (lf 1663131)) (node (lf 140204310421687) (lf 1062924286098276360) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 9529851918) (lf 2483134469)) (node (lf 15772016811) (lf 1144013269854871604) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 1008905283852566580) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 139652339056726) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 3522881) (lf 135249997512726) (lf 112711552966797)) (node (lf 31339638579237) (lf 1144031961552699459) (lf 31339638579237) (lf 31339638579237)) (node (lf 130856783528078) (lf 9371810775139363586092) (lf 130856783528078) (lf 130856783528078)) (node (lf 1941613) (lf 1130504672546062372) (lf 1941613) (lf 1941613))) (node (node (lf 10256632915856606773254) (lf 3277173) (lf 1098997064119550000) (lf 10256632915856606773254)) (node (lf 12953526453) (lf 8855220867485170778140) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571222) (lf 9372080992216517935150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13577380161132323209264) (lf 1130522267014070342) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 6510092317) (lf 918821190502998046) (lf 140753863966836) (lf 6510092317)) (node (lf 12953575583) (lf 8264925058224903012382) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 8265060184905422045248) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 130851011411976) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3277079) (lf 129751902421006) (lf 1105927)) (node (lf 846771849111306380) (lf 1008911876090257472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 1144019869743693888) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 10402988040) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206178758790) (lf 3457357) (lf 129753378816036) (lf 783713206178758790)) (node (lf 103915996881045) (lf 1135039060579942512) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 123156845821996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104396091621) (lf 1130522264866586662) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659209) (lf 3506557) (lf 130854232637496) (lf 10134659209)) (node (lf 1548443) (lf 9371765730346996776988) (lf 1548443) (lf 1548443)) (node (lf 119311441764553) (lf 8855337974269622157364) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880243) (lf 17181925504) (lf 16577880243) (lf 16577880243))) (node (node (lf 125905692598437) (lf 1135014319085289502) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 9371810767442782191646) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 9371954901322555981888) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 7969669056758351577100) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 127553281785876) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 13422362691) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663115) (lf 1080981569588297814) (lf 1663115) (lf 1663115)) (node (lf 16577847527) (lf 16845488142) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 3391835) (lf 134151559610406) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7895918118056491204636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 100067235512366) (lf 134705007206597) (lf 134705007206597)) (node (lf 1957999) (lf 140746078683163) (lf 1957999) (lf 1957999))) (node (node (lf 237595) (lf 878297595318222876) (lf 8560262135479863541828) (lf 237595)) (node (lf 4362575901) (lf 8855355975473992138780) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 9298239976024551850036) (lf 680011) (lf 680011)) (node (lf 1135041812513980628) (lf 76974940848136) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 127005338443943) (lf 878300894926897196) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336097181701) (lf 8855446048566051340318) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709958095064) (lf 138551887888456) (lf 123709958095064) (lf 123709958095064)) (node (lf 9445881521099197104318) (lf 7969876222341210996748) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335431) (lf 141304224686273) (lf 9445831921022773657612) (lf 1335431)) (node (lf 828755251310133384) (lf 11677491246) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217821732469624815622) (lf 963865989043896366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 123159530176596) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 1153003976569258006) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1080980466318344259) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472097464460) (lf 8264952087519248678956) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080992019110461640) (lf 1130494776001740822) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14295408773) (lf 3162479) (lf 972886377069330480) (lf 14295408773)) (node (lf 1515577) (lf 7822194192156302082076) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 8265105211006091182126) (lf 119311441748119) (lf 119311441748119)) (node (lf 16040911023) (lf 1130522266879852612) (lf 16040911023) (lf 16040911023))) (node (node (lf 999886538786652302) (lf 1144000075715338268) (lf 129757942218856) (lf 999886538786652302)) (node (lf 4362592311) (lf 819747501761806366) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 8855446061760190873654) (lf 6510321741) (lf 6510321741)) (node (lf 140204310192311) (lf 101164197019656) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 1098956382188994574) (lf 4630814725)) (node (lf 26941055082509) (lf 12215148598) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964745) (lf 1144013272673927220) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 138553498501216) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707914) (lf 3260741) (lf 11006246948) (lf 918828892453707914)) (node (lf 64324987297813) (lf 15033172035) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 7896125292435443646508) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930637) (lf 11007123492) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671546515) (lf 3252619) (lf 1153051255569743920) (lf 10671546515)) (node (lf 516157) (lf 7379508363183486566428) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 8264961099116549947444) (lf 1777753) (lf 1777753)) (node (lf 141303419363561) (lf 1130537660177088582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 352291) (lf 963857187447791646) (lf 9076897090125446414440) (lf 352291)) (node (lf 17114325175) (lf 9371729702649489375262) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 9371864829330008408128) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366077) (lf 8560262102494514708488) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 9003074035555431710734) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 12886237248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 13423149128) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 1130504670935449612) (lf 7047274567) (lf 7047274567))) (node (node (lf 122889) (lf 3424597) (lf 140748495257636) (lf 122889)) (node (lf 9002857885867424759956) (lf 16912449603) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 138550008840236) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104396091565) (lf 1130537658029604902) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14563860617) (lf 3408255) (lf 9076770962947600744504) (lf 14563860617)) (node (lf 1564827) (lf 8855301932278463594524) (lf 1564827) (lf 1564827)) (node (lf 14564384969) (lf 8265060178308352278580) (lf 14564384969) (lf 14564384969)) (node (lf 68727329415253) (lf 1130537661385048152) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8412526040113757855906) (lf 94569274638371) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 8265060166213724373022) (lf 140750441922744) (lf 140750441922744)) (node (lf 17114587351) (lf 138551351017536) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 9002749775282748817420) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3309863) (lf 140747421515796) (lf 1122313)) (node (lf 105015105872015) (lf 954875284275494988) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 1135030262674980960) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1130537656418992142) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 882806686598234160) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9297870667660967264284) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 8855301942174068244526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13503584177088541573222) (lf 12349300792) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1269907) (lf 900805692213452828) (lf 118760544075846) (lf 1269907)) (node (lf 8389107765) (lf 8855392004271011168284) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 8265006136212335362102) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 6124994647185017716744) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059360903) (lf 918841537910636588) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 9298239963929923944478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140752589652184) (lf 8265096220299510841420) (lf 140752589652184) (lf 140752589652184)) (node (lf 70927023841377) (lf 108861046964236) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 155655) (lf 70926889525345) (lf 127552744914956) (lf 155655)) (node (lf 8486322021408760414342) (lf 1080971124496269356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 783720904437121068) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 117661435084876) (lf 942187) (lf 942187))) (node (node (lf 11342520453) (lf 3457325) (lf 9076536757075279380502) (lf 11342520453)) (node (lf 1071952929991475342) (lf 1080976073842098252) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939107644646129676) (lf 16912810108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621357445551800420) (lf 1130504671472320532) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10182981059645553156100) (lf 3490145) (lf 1107986671322202160) (lf 10182981059645553156100)) (node (lf 135802102669463) (lf 819747501627588636) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 8265042160611307880494) (lf 1761367) (lf 1761367)) (node (lf 16175194347) (lf 1130534360702631992) (lf 16175194347) (lf 16175194347))) (node (node (lf 103914386137229) (lf 963856087936163868) (lf 135253218738246) (lf 103914386137229)) (node (lf 12953559213) (lf 117658213859356) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 7822320307239519846454) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 91268592222216) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335443) (lf 1157564759124213952) (lf 82472901722126) (lf 1335443)) (node (lf 1044936279962452104) (lf 963869282075697204) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 118210990497927) (lf 1144009974139043886) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 138552693194836) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 3359035) (lf 107762206408726) (lf 42334217805837)) (node (lf 12282405043) (lf 1144030862041055299) (lf 12282405043) (lf 12282405043)) (node (lf 16040681615) (lf 8264961094718503436332) (lf 16040681615) (lf 16040681615)) (node (lf 7449976939) (lf 1130531059885998102) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283269) (lf 3309935) (lf 14496235568) (lf 117110136283269)) (node (lf 106115288719541) (lf 9297933718055750565916) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 9298167915131978907694) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946225) (lf 1098986069003108379) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 4362330141) (lf 878297595452440606) (lf 130857722298476) (lf 4362330141)) (node (lf 4228309023) (lf 11275583518) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 138550679928886) (lf 6241820701) (lf 6241820701)) (node (lf 1144050110474928310) (lf 108860778528776) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 107761669537806) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 900827140743299136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745161) (lf 1135007172930797622) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 9372081028500401651824) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3260743) (lf 101166076067876) (lf 96217938911371)) (node (lf 99517816152213) (lf 1144037461594194016) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 8855392013067104190508) (lf 14430134419) (lf 14430134419)) (node (lf 110016824881924623630630956) (lf 1130538757407031332) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14429708439) (lf 3187075) (lf 107764488110136) (lf 14429708439)) (node (lf 516139) (lf 7084369465202851627036) (lf 516139) (lf 516139)) (node (lf 12691792317210438565960) (lf 8265006135112823734324) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140753663525096) (lf 16846225512) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1466531) (lf 1080953531370700830) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 8264961087021922041886) (lf 4362543153) (lf 4362543153)) (node (lf 6510338135) (lf 8855401031261475225664) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719085) (lf 6789041407241773760524) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 891794094777827348) (lf 4765048839)) (node (lf 25841409253391) (lf 1144019866924638272) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296258696) (lf 1135019267558703180) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986798663) (lf 1130522263121756172) (lf 7986798663) (lf 7986798663))) (node (node (lf 401421) (lf 3424599) (lf 1098969576328527910) (lf 401421)) (node (lf 31339772796967) (lf 1144052852273938499) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 8264952088618760306734) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127393965) (lf 1269808) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14564139145) (lf 711654507528044572) (lf 118760409858116) (lf 14564139145)) (node (lf 1400987) (lf 7896107269240841109532) (lf 1400987) (lf 1400987)) (node (lf 1008925627905638600) (lf 116560312827956) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13724936101521842143284) (lf 1130538761970434152) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10846928735012479320070) (lf 116561320149076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 8855392005370522796062) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 116561655005256) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 1098955282677366796) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1106053) (lf 141304359002353) (lf 135249326424076) (lf 1106053)) (node (lf 101716168335497) (lf 1135014320024813612) (lf 101716168335497) (lf 101716168335497)) (node (lf 7822338331541218279556) (lf 918828893258481708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 131955086458956) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3457327) (lf 828744798566744086) (lf 1138699)) (node (lf 35737416622125) (lf 1135019264605519939) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 8264925065921484406828) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621357445551784008) (lf 9932333076) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 99516339626131) (lf 3342691) (lf 972885277557686320) (lf 99516339626131)) (node (lf 135801968320663) (lf 1008898685977493532) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 7822338317239982850094) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203907735727) (lf 1130512371275055172) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 990895282651873428) (lf 1080971123422527516) (lf 9076897071433748742214) (lf 990895282651873428)) (node (lf 12685058205) (lf 9298167905236374257692) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 9298059833138968330294) (lf 2056403) (lf 2056403)) (node (lf 13798700558169410289718) (lf 9127198728) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 9076545759876487626766) (lf 1409359877)) (node (lf 11611234443) (lf 12080144436) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044231) (lf 918833291304992820) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315726437) (lf 131955757547606) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3350935) (lf 127553416003606) (lf 95118293049477)) (node (lf 16308953267) (lf 14362001475) (lf 16308953267) (lf 16308953267)) (node (lf 130856783528134) (lf 8855301941074556616748) (lf 130856783528134) (lf 130856783528134)) (node (lf 15906726059) (lf 1130494776941264932) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327047) (lf 3457393) (lf 16375513136) (lf 30238650327047)) (node (lf 12953526455) (lf 7822203199355556839452) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 9372026949020989390894) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926084186161) (lf 13288824902) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6510092319) (lf 864777994370547742) (lf 134156391448686) (lf 6510092319)) (node (lf 8523341855) (lf 94568603549726) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 9298059838636526469184) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 118756383326216) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221666949) (lf 3326229) (lf 9076689875064563744782) (lf 13221666949)) (node (lf 130303739125901) (lf 963875879145463872) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 1008911880922333248) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1130504670667014152) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3375437) (lf 9076689887159191650340) (lf 10671480967)) (node (lf 101716973625493) (lf 16107044931) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 8265105209906579554348) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057873069) (lf 1130511269750145062) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171532435) (lf 3416479) (lf 118759604551736) (lf 118208171532435)) (node (lf 1564861) (lf 8264961085922410414108) (lf 1564861) (lf 1564861)) (node (lf 1549291054346977352) (lf 9371810779537410097204) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443662547) (lf 16375513115) (lf 16443662547) (lf 16443662547))) (node (node (lf 10773348927598900822020) (lf 10603749406) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 96718788228421268288241712) (lf 8265006123018195828766) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6376054815) (lf 8855446067257749012544) (lf 6376054815) (lf 6376054815)) (node (lf 141304224653501) (lf 9002677717688710758412) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 1153002877057630228) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 954873085252239432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 14228455508) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1130504671069667342) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3293529) (lf 108862791794726) (lf 1543675923)) (node (lf 65424633258023) (lf 7084261378811794538524) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 7822239238048180518958) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298240007368015970476) (lf 138004279394352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 972878684649324680) (lf 774704902311346204) (lf 134153572876356) (lf 972878684649324680)) (node (lf 1548349) (lf 7822338307344378200092) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 9298167918430513791028) (lf 778323) (lf 778323)) (node (lf 139104664461493) (lf 1130538762373087342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120685952352403462) (lf 1597608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 117658348077086) (lf 1728707) (lf 1728707)) (node (lf 141302345490649) (lf 9298167929425630068808) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358887647) (lf 9002839847275296391180) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1597573) (lf 141304358904001) (lf 9003056020057410568204) (lf 1597573)) (node (lf 128105521160357) (lf 878307492130979886) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 1135001675372658732) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 9372081008709192351820) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3424565) (lf 972859988790083606) (lf 13624254603)) (node (lf 62126769446959) (lf 963886881576763476) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097464516) (lf 7527082324569524437036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132506789388457) (lf 1130537656821645332) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12147990677) (lf 3309929) (lf 1107993268392067120) (lf 12147990677)) (node (lf 9076626847213796245654) (lf 1144006674798854172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 116559910174766) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16040943791) (lf 16845930564) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080563215) (lf 1134996726765027356) (lf 134154915053656) (lf 2080563215)) (node (lf 16980091037) (lf 138548935098396) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956932425629850) (lf 112162400469046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805995245751) (lf 1098953083654111240) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 972855590743572494) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 900819991971561526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 1080962877890625588) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 131956428636256) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 3547567) (lf 9002983967960930648086) (lf 774704907278172292)) (node (lf 31339638464533) (lf 1080987066810892384) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783495310) (lf 8265042159511796252716) (lf 130856783495310) (lf 130856783495310)) (node (lf 68726792478797) (lf 1130511269615927332) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10256777031044682629126) (lf 3162487) (lf 1108004263508508720) (lf 10256777031044682629126)) (node (lf 12416622761) (lf 95667980976156) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 7084369478396991160372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13577380161132188991536) (lf 1044943975603830854) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 794689) (lf 918841536971112478) (lf 140753998184566) (lf 794689)) (node (lf 17114341567) (lf 8855220868584682405918) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 8855355995265201438784) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 134149546344456) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3293463) (lf 134149948997646) (lf 1543577607)) (node (lf 1062952877763674276) (lf 1008913531800387648) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 918844286421270600) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 16845438984) (lf 1892455) (lf 1892455))) (node (node (lf 1006739465) (lf 3490125) (lf 130852890460196) (lf 1006739465)) (node (lf 134702322458773) (lf 1144046255204073539) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 9298167914032467279916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057823949) (lf 1044926383417786406) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12416376981) (lf 3539325) (lf 134152767569976) (lf 12416376981)) (node (lf 2056381) (lf 7527136358968959959068) (lf 2056381) (lf 2056381)) (node (lf 14564384981) (lf 109963242962996) (lf 14564384981) (lf 14564384981)) (node (lf 16309182643) (lf 1044953871208480856) (lf 16309182643) (lf 16309182643))) (node (node (lf 99517145063557) (lf 1144003926154002462) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 109961766567966) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114603743) (lf 131954281152576) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345000124) (lf 9076473701182937939980) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 129752305074196) (lf 11208417415)) (node (lf 96218744414351) (lf 13423370312) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 14362673238) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 1130522263255973902) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 3440987) (lf 135251071254566) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 8264852999531353325596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510330671253) (lf 7527136368864564609070) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856929839) (lf 140754333728816) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253979) (lf 810733699330375708) (lf 8707836088069808390212) (lf 253979)) (node (lf 8389140541) (lf 112160655638556) (lf 8389140541) (lf 8389140541)) (node (lf 679963) (lf 138550545711156) (lf 679963) (lf 679963)) (node (lf 1135041812513980596) (lf 78074452492296) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100616656707719) (lf 864785690951942188) (lf 100616656707719) (lf 100616656707719)) (node (lf 55531042054213) (lf 123155906297886) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942040) (lf 139651399532616) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9408965512754617893054) (lf 8560172032700990390284) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597575) (lf 141304224555201) (lf 9445840928222028414988) (lf 1597575)) (node (lf 1044936279962468516) (lf 13087653934) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027736550504384708614) (lf 1008901985317683246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 9298167936022699835476) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3178809) (lf 7305739397988488773654) (lf 1155085)) (node (lf 7583834161) (lf 14228414548) (lf 7583834161) (lf 7583834161)) (node (lf 8707854107422429315212) (lf 8855247897879028072492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110461608) (lf 1130504671606538262) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14295670933) (lf 3211631) (lf 1044943972181000240) (lf 14295670933)) (node (lf 35737953558581) (lf 7895981168451274506268) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 117659421818926) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114718383) (lf 1044942876092203076) (lf 17114718383) (lf 17114718383))) (node (node (lf 999903581552459926) (lf 1144021518205829148) (lf 130857453863016) (lf 999903581552459926)) (node (lf 4362592303) (lf 864783498035593246) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 123157516910646) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280365782) (lf 7305793433487435923464) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 1107963581577953294) (lf 9463472261)) (node (lf 59926672416805) (lf 12214362166) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 864791195288076342) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 139653010145376) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 3293509) (lf 972867685371478052) (lf 7527046286980775231620)) (node (lf 93091568025198314593337380) (lf 15033983072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 8265060173910305767468) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930605) (lf 16845668388) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282159251) (lf 3277175) (lf 1153052355081388080) (lf 12282159251)) (node (lf 499755) (lf 7527082315773431414812) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 100067638165556) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419347177) (lf 1130538759688732742) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 417827) (lf 963877533244899358) (lf 9445831973799331790956) (lf 417827)) (node (lf 12819226783) (lf 7084360459103108497438) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 8265096213702441074752) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672658419772) (lf 9445705818034183798792) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 9076897040647423164430) (lf 2617368583)) (node (lf 1062952877763625100) (lf 12885450816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258756) (lf 1135017068535447624) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047274535) (lf 1130511268005314572) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288457225) (lf 3473749) (lf 9076770951952484466724) (lf 3288457225)) (node (lf 9002839869819446395028) (lf 16913031292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 139649520484396) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057627309) (lf 1130538757541249062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14564139159) (lf 3441023) (lf 9445831945212029468728) (lf 14564139159)) (node (lf 2056383) (lf 105563585773596) (lf 2056383) (lf 2056383)) (node (lf 123709622493385) (lf 8855355988668131672116) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329415221) (lf 1130538760896692312) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8412490009117514285188) (lf 94569275613228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 8855355976573503766558) (lf 140750441906360) (lf 140750441906360)) (node (lf 14967038111) (lf 139650862661696) (lf 14967038111) (lf 14967038111)) (node (lf 70927023792239) (lf 91268860657676) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4899020805) (lf 3326247) (lf 9076843000750429503508) (lf 4899020805)) (node (lf 131404458746023) (lf 963882476215304259) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601153092) (lf 1144037461929738336) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15503777959) (lf 1130538755930636302) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3375457) (lf 891813885987192880) (lf 1220629)) (node (lf 135802102669491) (lf 9371657643955939688476) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 105564793733166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13503521126143666995246) (lf 16845832248) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269899) (lf 900827138327379996) (lf 127556637229126) (lf 1269899)) (node (lf 4094009373) (lf 116558702215196) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 8855301946572114755638) (lf 1810635) (lf 1810635)) (node (lf 1135041811574325428) (lf 7305586267904576503816) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 127005875364007) (lf 954857684640227372) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 9372026940224896368670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 8855392030659290234956) (lf 843877) (lf 843877)) (node (lf 70927023841345) (lf 7969885229540465754124) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 548871) (lf 70926889525313) (lf 129751768203276) (lf 548871)) (node (lf 8486322024707295297670) (lf 11544059948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 810742502201393196) (lf 117111747289221) (lf 117111747289221)) (node (lf 942147) (lf 8855446073854818779212) (lf 942147) (lf 942147))) (node (node (lf 13490004101) (lf 3506477) (lf 747680004737122326) (lf 13490004101)) (node (lf 1071961176664260750) (lf 13691543628) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249124504285601103884) (lf 17047027838) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13282160193960349040712) (lf 882786895388696596) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10537312403) (lf 3514795) (lf 1153022668266995760) (lf 10537312403)) (node (lf 135801968418983) (lf 864783497901375516) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 109962840309806) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194343) (lf 1130537659237564472) (lf 16175194343) (lf 16175194343))) (node (node (lf 121506572181645) (lf 1008895937198424092) (lf 140750776959046) (lf 121506572181645)) (node (lf 12953559197) (lf 9298122869240100470812) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 7896107283534492270646) (lf 2056415) (lf 2056415)) (node (lf 13798732086116386390102) (lf 828737101985349640) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597587) (lf 9482770506746634698944) (lf 9076473702282449567758) (lf 1597587)) (node (lf 3154485291) (lf 1008905279020490804) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 819754099502661684) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 139652204838996) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3391803) (lf 108861718052886) (lf 95118293049483)) (node (lf 12148170899) (lf 1008923970718318659) (lf 12148170899) (lf 12148170899)) (node (lf 14966907023) (lf 100067101294636) (lf 14966907023) (lf 14966907023)) (node (lf 7449960523) (lf 1130534358420930582) (lf 7449960523) (lf 7449960523))) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 15570108464) (lf 7822230220957683957892)) (node (lf 101717107974313) (lf 6715398554930970476572) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164807) (lf 9371954891426951331886) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926084202601) (lf 1130537660042870852) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6509813789) (lf 810734798842003486) (lf 134156257230956) (lf 6509813789)) (node (lf 8523341879) (lf 7527046288075924013086) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 139650191573046) (lf 8389369933) (lf 8389369933)) (node (lf 9372058511608756486326) (lf 7969885227341442498568) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 8707745986390446866446) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 918839882200670272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101460469257547055112) (lf 900825489865244736) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443613413) (lf 139654889193596) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3293511) (lf 107763145932836) (lf 10671480971)) (node (lf 134702322573477) (lf 1144037459110920259) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 116559775957036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110016382146554406048989228) (lf 137999849750566) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282159239) (lf 3219847) (lf 108863999754296) (lf 12282159239)) (node (lf 417835) (lf 7379517370382741323804) (lf 417835) (lf 417835)) (node (lf 12691792317210438565960) (lf 8855301945472603127860) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1990771) (lf 15838961772) (lf 1990771) (lf 1990771))) (node (node (lf 1351717) (lf 1080950779504255006) (lf 1351717) (lf 1351717)) (node (lf 70922862534705) (lf 100066161770526) (lf 70922862534705) (lf 70922862534705)) (node (lf 8523620447) (lf 117660629778496) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719069) (lf 78074720927756) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9932505108) (lf 9597689991)) (node (lf 61026049810471) (lf 1144021520621748288) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296242312) (lf 963886879764824148) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986798631) (lf 1130537656284774412) (lf 7986798631) (lf 7986798631))) (node (node (lf 401417) (lf 3178841) (lf 1107976775717486630) (lf 401417)) (node (lf 31339772698647) (lf 1144052856904466556) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 98967723868206) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298240007368016167116) (lf 2056240) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101165137297544) (lf 878288799225069596) (lf 127556503011396) (lf 101165137297544)) (node (lf 2056363) (lf 8855337961075482624028) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 117659824472116) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 1099008059235991579) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10847144912193109418018) (lf 117659019165763) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1614019) (lf 116558836432926) (lf 1614019) (lf 1614019)) (node (lf 6510338137) (lf 117661166649416) (lf 6510338137) (lf 6510338137)) (node (lf 115457138711704186097745982) (lf 1107962482066325516) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138821) (lf 141304359002337) (lf 8560262104693537964044) (lf 1138821)) (node (lf 128105521160359) (lf 1144008871808360492) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 954857690277511212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 9372026965513663807564) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3506479) (lf 882787994900496406) (lf 1006739467)) (node (lf 3288719405) (lf 1135019269370642508) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 8855220876281263800364) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 16845537300) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108525670547) (lf 3178857) (lf 1044942872669356080) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 1080956280015552540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 8265060175009817395246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194287) (lf 13153894427) (lf 16175194287) (lf 16175194287))) (node (node (lf 990895282651873420) (lf 10940022812) (lf 127557845188696) (lf 990895282651873420)) (node (lf 16980091061) (lf 9371954881531346681884) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 9371846809433940754486) (lf 1728667) (lf 1728667)) (node (lf 13798732086115580952630) (lf 972852292208689160) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 828740400520232974) (lf 2483101701)) (node (lf 15772000427) (lf 13087703092) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 954862088324022324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 9372026971011221946454) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3375425) (lf 129752439291926) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 14362894422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122059348295822) (lf 105564659515436) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040943787) (lf 90170355744804) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836371463) (lf 3482023) (lf 16509747248) (lf 47830836371463)) (node (lf 12416639145) (lf 7895990175650529263644) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 138550143057966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577380161132323242088) (lf 16845946950) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 532509) (lf 878307491057238046) (lf 135255903092846) (lf 532509)) (node (lf 12953575607) (lf 9297933719155262193694) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 9371846814931498893376) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 127552476479496) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 118756785979406) (lf 13221798021)) (node (lf 130303739076749) (lf 963877535526600768) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 1080969474960392256) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 1130511267736879112) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 3391821) (lf 118758262374436) (lf 11745222791)) (node (lf 134702591025317) (lf 16107724912) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 117659287601196) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127639757) (lf 1130512369261789222) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782210711) (lf 3441021) (lf 127555697705016) (lf 118209782210711)) (node (lf 1548467) (lf 100066027552796) (lf 1548467) (lf 1548467)) (node (lf 1549291054346960968) (lf 7896107282434980642868) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16443662515) (lf 16846323828) (lf 16443662515) (lf 16443662515))) (node (node (lf 99517413531813) (lf 13087522846) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 105563719991326) (lf 141300197744825) (lf 141300197744825)) (node (lf 8523603999) (lf 123158187999296) (lf 8523603999) (lf 8523603999)) (node (lf 139104664527069) (lf 7305586270103599759372) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 101165002326036) (lf 10134610055)) (node (lf 91277957880799342247591950) (lf 963880277192015939) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758980235) (lf 1135023665605214292) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 882790748645785614) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3342681) (lf 118758396592166) (lf 10134659219)) (node (lf 65424633258007) (lf 7526983236581629083676) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307415701) (lf 8264961095818015064110) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298226494919463764140) (lf 138005084799024) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118759605059720) (lf 878296495806578716) (lf 135253084520516) (lf 118759605059720)) (node (lf 4362575925) (lf 7896125283639350624284) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 9371954894725486215220) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 5239505895649074839560) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100617059377319) (lf 138551552704636) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 9298122870339612098590) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 131954818023496) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099734106334) (lf 7305793435686459179020) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138823) (lf 141304358772929) (lf 9003074034455920082956) (lf 1138823)) (node (lf 128104447385737) (lf 1008901984982138926) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736550504451858498) (lf 864786797241565230) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925351) (lf 117661971955796) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3522869) (lf 1098960780235505686) (lf 11476787339)) (node (lf 7583703087) (lf 1008922875703066708) (lf 7583703087) (lf 7583703087)) (node (lf 990904631520952460) (lf 7822230229749414133804) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 128108474212521) (lf 1130538756333289492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295474325) (lf 3342697) (lf 1153029265336860720) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 6715389547731715719196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 9298113871936450363438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114718439) (lf 972885282054144068) (lf 17114718439) (lf 17114718439))) (node (node (lf 86441664369572064459407374) (lf 1134992876326379548) (lf 135254426697816) (lf 86441664369572064459407374)) (node (lf 9298023808193998979228) (lf 139648446742556) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810525) (lf 116560447045686) (lf 1810525) (lf 1810525)) (node (lf 140204310323415) (lf 1107960283043069960) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 1062927584633159694) (lf 2483200005)) (node (lf 1417261) (lf 900819985864613942) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 12080971828) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 9298240000213807661152) (lf 7315693605) (lf 7315693605))) (node (node (lf 918820095354028164) (lf 3178821) (lf 9076897045045469675542) (lf 918820095354028164)) (node (lf 64325255864357) (lf 1080987068958376032) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 109962706092076) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792478765) (lf 891802896575283236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10256777044238822162438) (lf 3211639) (lf 1099005860212703280) (lf 10256777044238822162438)) (node (lf 12953526441) (lf 9297942725255005323292) (lf 12953526441) (lf 12953526441)) (node (lf 9076798002144061472918) (lf 7379517383576880857140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192107241) (lf 1130531063107223622) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 303139) (lf 954849988058832926) (lf 9076843038133824847960) (lf 303139)) (node (lf 12819292335) (lf 95668115193886) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 112163071557696) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 135249057988616) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3326231) (lf 135249460641806) (lf 2617319431)) (node (lf 1062944631225090188) (lf 1080969471201927232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 954873083440300104) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 1130531058946473992) (lf 7449944167) (lf 7449944167))) (node (node (lf 122893) (lf 3375445) (lf 134151425392676) (lf 122893)) (node (lf 6936804533563976614036) (lf 1144046259834699888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 131952938975276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057823917) (lf 1130531060959739942) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14563860629) (lf 3359103) (lf 135252279214136) (lf 14563860629)) (node (lf 1564851) (lf 7822284264148849655836) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 9371846808334429126708) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 1130531064315183192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517413499013) (lf 1144001175226966046) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 7822338308443889827870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 9298239982621621616704) (lf 15101321375) (lf 15101321375)) (node (lf 9445872513899808129212) (lf 90169349013516) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 134150351650836) (lf 13355901063)) (node (lf 131403384971431) (lf 1144024264971190339) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 1080987067146436704) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 1044920335231418382) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 3473755) (lf 140748629475366) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 8855148809891132719132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 7822284274044454305838) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826572574823) (lf 1130511270958104632) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1286299) (lf 864776894858919964) (lf 9076770969544670511172) (lf 1286299)) (node (lf 4094074925) (lf 9298077833243826683932) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 139650057355316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513849524) (lf 9002650693891923230728) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 127005875314855) (lf 878307491996762156) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943860034904130) (lf 9298167906335885885470) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589668572) (lf 9372081006510169096264) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105473) (lf 9002893890470824935436) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204363) (lf 141303419248833) (lf 6124994650483552600078) (lf 1204363)) (node (lf 1044928033423917192) (lf 1144021519413788718) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430052551) (lf 1080959579355742254) (lf 14430052551) (lf 14430052551)) (node (lf 1990891) (lf 9371954912317672259668) (lf 1990891) (lf 1990891))) (node (node (lf 3020136461) (lf 3211577) (lf 101165136543766) (lf 3020136461)) (node (lf 11216124835161333678124) (lf 14227767363) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1062970472097415308) (lf 98967589650476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1049465172316979368) (lf 1130511268676403222) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339626117) (lf 3244399) (lf 1062958370958917680) (lf 99516339626117)) (node (lf 171527639580724) (lf 8264916049926136627228) (lf 171527639580724) (lf 171527639580724)) (node (lf 135804653084887) (lf 9371909855430677545006) (lf 135804653084887) (lf 135804653084887)) (node (lf 9372026984762366017710) (lf 1130531062973005892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 999903581552459918) (lf 774706001822973982) (lf 134155988795496) (lf 999903581552459918)) (node (lf 4362592287) (lf 963862689837924382) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 9298167919530025418806) (lf 6510321693) (lf 6510321693)) (node (lf 1144050111280365750) (lf 107761266884616) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 1152999578522746894) (lf 10000343173)) (node (lf 59926672416781) (lf 13087719478) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745221) (lf 900819992307105846) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 9372081019704308629600) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707908) (lf 3342661) (lf 1098968476816900132) (lf 918828892453707908)) (node (lf 93091568025198314593337364) (lf 1135030262339436640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 112161729380396) (lf 16309199059) (lf 16309199059)) (node (lf 62129722466349) (lf 1130522264732368932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14429642899) (lf 3309943) (lf 1108019656671526960) (lf 14429642899)) (node (lf 499739) (lf 7822230220953321111580) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 7527136372163099492404) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507124990184) (lf 14496784472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1351843) (lf 1008895937332641822) (lf 9076897093423981297774) (lf 1351843)) (node (lf 17114325167) (lf 7822230222052832739358) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 116561118134336) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 9076897037348888281096) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764852231) (lf 3522845) (lf 9445840929321540042766) (lf 4764852231)) (node (lf 1433647) (lf 13087801408) (lf 1433647) (lf 1433647)) (node (lf 972888033719779464) (lf 954875282463555660) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986864231) (lf 10403020812) (lf 7986864231) (lf 7986864231))) (node (node (lf 401423) (lf 3539285) (lf 828753594659766310) (lf 401423)) (node (lf 9002857884217955877012) (lf 17046986878) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 9372080991117006307372) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127590605) (lf 107762541953072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12416360585) (lf 3473791) (lf 108864805060676) (lf 12416360585)) (node (lf 1466539) (lf 9298023790048298139676) (lf 1466539) (lf 1466539)) (node (lf 15101272277) (lf 112162266251316) (lf 15101272277) (lf 15101272277)) (node (lf 68727329169461) (lf 1130533264412213352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8412526037914533249156) (lf 109962437656611) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 112160789856286) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 9372081002112122585152) (lf 2089183) (lf 2089183)) (node (lf 69826975227999) (lf 828739301008605196) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1188989884648439812) (lf 3375405) (lf 7305649325995941199894) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 1008918477656555596) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052438445024641036) (lf 16107503728) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9076870068535266164902) (lf 1130493676355878932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 3408225) (lf 12348489776) (lf 46732801187861)) (node (lf 135802505339063) (lf 774711505353801756) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 9298023799943902789678) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13503584177088541573166) (lf 1130522266074546232) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1286173) (lf 918820090991370268) (lf 129755660517446) (lf 1286173)) (node (lf 8389107757) (lf 9298113862040845713436) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 105565330604086) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 82472499068936) (lf 2023543) (lf 2023543))) (node (node (lf 6715398561535624495238) (lf 963864884029186092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747322053) (lf 138549069316126) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 116561923440716) (lf 876645) (lf 876645)) (node (lf 70927023743073) (lf 8560181039900245147660) (lf 70927023743073) (lf 70927023743073)))))))
set_option maxRecDepth 524288 in
private def p36887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c138534f81f600a29a6c4e50b294d2e354871ea693024405a53478e961dd29a2c74b0c9a1dd20cfc353069a175c0cf5343818e00a217fc2ff05fa0daa103c3b9077a081a9a0c3b7061d4cfe306860f0e3d4cf62c384aea3e709c43d691f2a65b028c5b84881a65a220299dc689105b20b448741cb836e00cc12081caa61b4c347e380e520654ce609182daa66f024406953358bb21652999c09101714cc604880288f4b1ec43d788248f431e8430c87a4a65f44a48958723224d4cb64a6895aa43305e490c8594a6570704994c67b040d4c9e2d792c2a4c30ec493053238af24c8a992c5d30be64c8e2be84aca6430f9c2d685af082517ee2f0819c8bf317ec2bc85f8a63f16cc961531d92c622ae1a588b511550bce179931b92ba226e4a1889aa63319cc3f5879ea62f0f9c32684130b7213dc8e55259877a4962978d2f1121d063e0bb818ea62b0ec438f53138bae17ca988c1b5261f06c45ae530d81be035c7f0530b812202da984c17d02ee02da498c94712614c1e0e1822d00514c1617481eaa6070ec41e9482d905a230497e5301803618a297fc66925fb0f8420c52fb90de24ce4918932a5f3070433b8628906b21ec41a88c708394bde8fd883e8a3703dc28d84c6a5eb174c25752f380ce4ada978c82d11821062977c68725db07a4975d1fb121d22464a28890a5d3039480552e784560a02972cf07056a3a52971c067095d4b8626992df929e236e4a188da97cb2dec0d18be4a3cf1eac8f352dd8e3a034c25752db87ce115c96cc04308214b5e31487b30ea21652584cb090362316296acb8903462fca969c66b0d394b461ce83cc87f30f7c1fc52cf928a2302966c1b703951ef63d587bca59703840738fe0a593019c03684aea58f1eac1bd87bca58b19ac34d52c18f664b02961c5d30be54b063a68594a57f0ad4319803703994af6318843f0d114aee18f92b990ea251444e52b78456025c069476f8ede1f5205fc5e307821fca05dc0bb001e02fa900c3b924014ad62da83ff092d1dae3d885db0f361fc23b3c76b0ece18a2957c37f0d821f023ebc179033915a63d883b50baa205c3f88673071216c43eb86a907b9121e2ea92ae890312042b48486a56716642a185eaa563169c35d91e6a55f1ec440b92ad876a1fca71cce391ba637343fc8dd09c734ab471c87fd1c6d4ab640088071c7d4aae2dd87d6a55311c43da85df0e221fcc1ac86b087bb1ebc3ea87d70e96191c31443db87ba0d341ed52a7809a1032952d1e111f94a8e1df87f4a543190c205529f8e52195c345529d8c66072a94dc3130a660a9425e8126a5331484217529789c613cc2ca52958ce20812949c6570e4e1a2a418c89d114220b4418893512261e343008688a5230ab41b5528f8b6a126a946c86d113d4a2e1c7839303c147468e88b7501462c8a3fac7b10fe94a2649188a0a50f12f42ca52858992152a941c649091e104a940c5b50b2949fe4a388489237251448d527d90da244245ec651009e103a439c8fb117921b64a3886c906f20dc439527b82fa026a93cc0a101462c8293bc92311d549d615c8d64a4e716bc938c46b092d49be0e88028a4db0e245b5526b8f62081c33b867b0fe949a633d8204a4cf070410351d38b66474a090c3910319043e090810f00514996085811b0051498e30f8774a4c308ac143418d8b72063292fc5b509f5497638e84b2a4b70cdc91552598bc205e4068819ea48705dc92152578f62177c38e87f2a4ab070433e8206a4a70e1c1ec525187120f62927c5b9022e140a920c1772481493645d884b9246212a925c5b10b662dda44bc74b0ee520f641e8896a4931ebc3eb5247928e22e2922c67d040923864ac88e091cb253444048399072239291bc177246d490e2de9241870e063a91fc8bd11f621c291ec385244547562de91d4a46f16fc91b523b800e000431883f90d1248e645c8947122148de1ca818ea46b1aa4374492d925a1cc2919c8951286253a918c22b050548be336869a92af19043ba86190d351a8e306879e8d431a8430686a2925b255c4ac8928907720ec496520f86fa483a916d1e1129148ae1c283d2a4530cdc1e951db8666476a145c35f0515489e057818ea44b070c0e2836aa44708ac12c522186a20a0a90fc7af07261b943ec52078736481a42dc94d10b5487690583cca437073c1c58252a43303dc0ce52179162224e4a68892a42b0fac1f68594a4270a8c15f51e58976144a39ad1e50e69484635e8246a41f16ac35e87c0a41b08ac1c5836aa417252c4585209871a3f7e08a91ca9f0f3f7c0708f86a40f0a8c1795205865e05ba901c11d02e148060bc8143033947fe3268410a3fb21ac8fdc94510e947e64b183cd116720f44594909905a242430551f3a3e61f9a8fbc08123eb051c0b751f392be2236497888ca3e309c4494888992b222228f7c0ef005147b60bc819ea3d712f427e51e983aa08828f3c7310f824796495894b929a252a430c95910c1478e4b08869920e21a28f0c95912ad477e1a78310a3bb0cc48edc38307a547661c58254a3af182c4878945121147560bb80b323a70e440c751d1813e028465f51cf8c3e183c1ca85bf239606343ec81150ef106360bb81170319473630f861702f206740a281430f45472e0bb818ca39302240b851c788da12528e2c6b106ca16528e1c4710959) (ReplayFast.packedGroup 6 0x80c10283b718ea14d418390bb0382018c8628ebd1d76039406f83c51fae40a4048827504fe0dac86a81850cc24d249158a5f16ba00a40d1940e8a070b8c17385028e0350b4840815b02a6433c83187010116010c01e90c7099a418c7eb81811d762da4a108de48e0350b4840815b219e054c86283e1042242e485d80650cd24ec407280df21b23f5c814866d0122230c17193bd0c821d2c34d87a30f3e1c8428281450fb6106c06988c70e1e097c47d90d5124a1c029ded063218a4ef486b48c380ca230c9e3542da18a50b4045803d1fae039485d542d80c6084485c81b90cd20b9c46181eaa857070492253f1a60a1d243c693f110f9506e0ac90c4a74f21f486a88ad0cc6098c9d353bd85ba506a94ac02b00864b648634503a172070494a44ff89fe15ec28148ed899a00e42a588e911da251c47d88b9127e0fec300878ca76301949d848c3a77a21f22a3c0ed099a04dc2a58857115a23ba080d0cf27463e048649081285619a428483e100c6106c460894511ce230c4a3884902be4ebc83180ed0072133408081a70a8d50ae86490cf2102142403190d127463e0410c83e121720704338820502be0b8c181906321b203b41705429806a03b426681810201509e0ac9080a84b0f9c2085423832a4ebaa10c5b90315507e336869ca83b162c2c2852e988f431485d83c5187e505c623541b85723552448c89110e950661a88280a82f0ebc187834f07a55056338821127cf11649f354138072133407683fb026e22dc4a2884ea8230b9c0f553ff8926104a165c3e700924ffa161c2cb05860daa9d8d3bb27624c12a07c0eb2711503623584b2a60b06e498253cd85d20b9c9e690d8a8171d4c3cf54098ea60daaa03c6a10c86117a2fdc5fb266d50160768136a6e719bc1f4844f26e5500e30d861d00514ec69d888c6a803036c81453ff8926103a9fec491091616529dad3b511814fee26890d6a5330fa4336844f25314fe62f4854ca7ef16c496153f58e9e0daa185c30706160daa9f9c18116d14fc64568940a7df251c485860aa7db070410253eb928a24d29f4c66f08964f9e321869ea7cb09849f1d0d5095240a29f0c1b900ae4c163339304a7bf0c0c10253dd87be00c41fd53db91f6228c9e253d9878a0c829e1c3e727854f5e9cf86e6a7ab1d2c3e28772a79f4f3c13190d4a7a7098c85d46ff8e421f6c38590d50d4a098c37f53d18a5616529e7c4a92052098485d53cd8a5a42023c7c1b90cde07ac33190d50e761fac34d841f0f391e2e0c281268c071e3c301878aa79706b409c46fb8e4a1bea9e4c1b90cce0bc40f553c3809a4f0a9e3c1b90cd207aa9e2c321078a42ea016c02b006200b483190c709de0f9c32193c388aa10429e0c7470c154efe13081e8a77b22b446492fea7770f84332850708354ee61e085e30fad4e369c6887ca76f0b9c15c92bb26f14ed64a2883f00fd04ce0dc82e702664db40f553b38f421e8c3398486a76323ec43d53af82ca057c86790630a1203b49c453ad8b0a125298cc6730fd64c649d5c61f0e3d4ea63168688a74f249c37e53a58d124b3c48753a381ce42ea9d0c26303d14e7e30f8772a5b30f7c31c84cb07f54a6e15c81028a6f0fa422692d88a6b14d42c18536863f089462d409ba1b201e433e81c107d23aec2268043085e176418f816102a6057c2999081218a162c26284bd05d600a420680c90462026c0549029033612cc0ca827d25362f1a18fc0790cfa11341f4842f0086435c0e09063063e04fc01480c9273b40a406f90ba863f1764282804321b242049cc90c5063e434432184112737155425e8532a733010c106808a863f19643a482b905d61e3449a8945113a0c7a361c1ef07d201b4044867d085e0c6c36190cf02b60584290938b2102418c86c90d705ba0bac15c8d368d870fa403680890cfa10bc28290bb0d86152c475892312264a7c86a84a9272f037c81453958e96193431446c3a176022404283e90992103420884750c56193432490d721a61cac34689111226251c49183c512322284191875f01be1b0c81486a5095243529c9c68107be18c421f92bd1222251c45c822502a6418c01c9391899a0fea170d38705c204da3eec4e90fb61f7486d85ef0f8e1bc441282b107860ccc19190c4a717193427692daa3ff0f9c8ff48438cb21d243c685050a1a142c86490cf07d201e433e842f086211249c58451218e24547c088fb00aa00c4421807ea71f0bc49bc538d915a245c342538b886211243448631218d4e261f0841b026a0b8617088c4a70f1994286841aa70b4d4c02c891500fe4e0e47d8842862f19e4036842e862b0c541ab8316a70300f4999537f80b6065409a537d8c821a7a95fc1b7257d4dee3b982a90de14de60dc9370a6ef0ed48ed53758c4a18649b9c523085d4dc632e806103d54dbe0dc80ed05ce07ac09b936d90f20b86491885285bb0b841a782dca6d7176420f852ea6d316b42e885f2a48b01e49225367828a17742995365822e16e427e53638ba617da9b0c5df0e161fba92bc3bf24ad4d7e1ba836f06e232823c4c6590c5e1d24341890f128a24d43c4535d88d612ba3bec75f16f91dde2d6855d0be51bc63be86110eed1bb6378860f0dd94d6e40c85f6a6b31eac2d380a3255e1b04123935792a222164978884a6ab12d4256809901a54d4e32d8688a6a3)) (q (ReplayFast.packedGroup 6 0x431451a90b9005a4344337810108620fa493a806d085e4f3428281b90c821a6c39090bb274e436433393e500ba40a425490d504c6079c43e88ad124e250437e86050f194f9601690d10cde040421883e924ea01b421790c5146a42e49e693a721b24c149e2c875128a22749e253a7a4ea43440808431005a19bc32090bb218a28d485c83e900da10bc9e681b90a5a1d2c84080610f1e436c1e383211142248c43c81eb03ca198c9f2478f946a42e401690d10cde040421883e924ea01b4217852d2102018485d869b0e4243149e6878f0e764aec9d34307946a42e4868802d24ea01b49b9908100c24a6486c8667218a19bc080843107d210bc9e68505060e4fc486b53fb927a248c43c9304860f4344016927500da4dcc840929921b219bc080843107d210bc28290c526fa0c1c9fd5423809a104420784f5096949d67c0802d284628d485c90c51f024344016866f07d20404218842f0a0a4f3493a90d72862436494c90cf0882431c10d93e8a863015c33393f0a4eb00b4080843121a219bc51a864104361a7a51ac02d020210c4868866f00f24bdca0a8211218e1a7c3208a3524ea50be01f808a946b43440808431005a19bc34f864121ae0fa421790c502c2418c16e82b909a215546b240098cbe00220f6c293064100b6016805321920f8486893a31f0201a40358067210242e481481b90cd228d4335866d21aa4364134850d05e207b251ad3a31f0228d48688101219208649f390c7086650060b290ce946b4e8c7c090c5217600b403590b900d2420451a90c8a7f7058483152bb8e761cf49fd4919857209d241ac947123107b641a81ec896b11ac2ca44b18962161425a427585d24aec982402da1920f8408090d1005a2ef4867843b086609d47c090c7217208649f380650cd219b40ac815f21b24204831850701da0bc409b88531246231420e4bbd82ca4bda016d0c9177a431401690b921a242ec03294010cda4364174893726095006080843121a2433c21990c70c861a6c39090c5005a42e485d83c501ca3f5c16590d32786435439d90db0bf20f6c2f48dcea78719a403281b904c64f0a51ac06514692ef65de90c8a7871a940f486fd10fa22b449348a58c8622925ded3a31f02056c5de529b8c86431c3158c4700720ff264bc813177f17542fb4bbd805a42e486290bb00ca420451ac2e70a8e24de43a8945113a4f62016c275005a433a426c15b210109d608090d1087610cc7c09415218d00b608090d12176213413a90bb21a219c40e090c5020210c475e9081126e43640168f8104221a7c3508203040a4df431f83b721ae434c189834f06be0a1c39d90db0fa60f541e387b91bb524de13a90d10ce20704080843128023e04108869f0d42080c102937d076e435c3089081205242ec8628ebb02c2066483182dd032a0f1462382b9177a2efc1ed88150aaa1e72426c84d0c86431c21b815b1f01229627793c2909b434408084310ce21a7c108929a8ccb2564452834a80131a943c689371282251c456890b10ae182c0048136805b143433281010862434421b802d218e0f9c321884d082201240718fd69083214c4918840909b0bac2768a3521ae21343a488ad12821e3213ad0bb21a219c40e090c5020210c494d8211282a1a7c101937d218e18fc13a90d721a650bc01f803d20c60b747eb8257188e0ae423d823f192a325c2da849ea85f0404218808aa537039c7c04a35899213bc276906321ae03b494d4101820228d40368f81284701cca004a35820243448648a3525ee01ac85c806700d2014c81490810cd2508aa16c3b5102a0f62a14c0ed099a00e408153fba1aa1a9486953bf83724efa9dec5d30be14cc63a5879ca5ef4e8c7c04c478c8619049fd90c6946b28d403580690106020485c90c521020b9c623529587860ac4191524d8c7e1aa439b86ea946b28d403794011f0128d67c090c9146a4202170c50d05d60b8251ac16f218a014c0168a35217201fc97b8546946b01c4a00454785ce4f1a080d0d127463e04080866f08a6151c10c937d0116435c0ac816502be010c01e9081219e418c8638fd7252a1c0692694288a8f43143809373219e19bc1f48453085e14b486c85050296054c09f90630a8e022ca1580432172431c9e6866707be23b22a3c66f07d2114c2178211010a42e485d93cd01ca037c51a85468e0319bc2298701011600fc34f864127791c06862866f07d2114c21785050422021485c90bb279a420485c806103720fa407280df1fae40a404884a921aa098c33181e910f2248c4298137027203ac0c98029266e07149a08a34860f084485c80610cce4dba080d0d127463e04183821902b20594380808b08b20402380d3a31f024344183815902ca010c080c101218d140e0728fd6860f4324380845b08b20224043830702a6433c86390630a0642e43348065099a50b428393310cda4362a16c3e10836503e460894511ce152a998d0cf0a0a141c86c92750e961e8c09e9331217549d686790c720c6133486290d705ba13fc93a533181ca037c4f689eb0a8f3f5c99890288a070f840e08671040a0b8c18690d90cca141c4764307a18a432438080892102140c22d90cf0a12018c22c90c7010e0f842a39063060e42e4334841b118223144a2892311ce214c09c892583561532183d0812192433c28481c10ce2) (q (ReplayFast.packedGroup 6 0x433c21c815f02a6431484085090836231c47d887b124a4d3c85c4925a5ee0b8420c90cf2192054c8408509001210e432d83e10836231c47d891502be43140e090bb078a4af49c490c721b20f9c00484390cb64d4c37f93a926e618ac86b90d30ce613dc9ea929288334bdc0b082e18012432420c843905c2196c1f092f702b2420428493af083623044a288e712493e060dc929f04c64bb224dc46b0935106697b8419219d214e0dc82630e524bba426d2eb0d0d20b635491c288330594170d0c9109a0b8485c8009218a433c21c906310a63e04004865b20c6433c21c93c1218e4ec486c864d0e9620b434593a90e42434c942841912462284475854f0bca17a486d87c50eea4a5441552858012433c21c865b2752434c97b90632782431c02183e71d76132495c92831fae062c0c08b10905b002441690ce90a7002486290cf0872418c8e488531f03435c37f82b9099e244c49188a111d60c8c0da854e90a74bdc004865b20c6433c21c93c1218e010c1f3864d08223e0416590d310a64ea27c0d0631d763f5ca1093f290a70024416c4390cb620b2170d0c9109a002486290cf0872418c32d83e125ee07040358f81210203b428482e10836436446088c50cf6251449188e710a6152ca0284c9099e133417190d7218e081432683e7008602242084f81a192213497b806b0382002486784390cb63e0493490d90a0e4eec46388c111f6251448a893f11ce1a2437f868b275215349fc86010c56435c39090d30bca436c3c3878d0f8a1f6c1718827040a07fc1d8861724561ba27c0d2f70012196c83190cf087243149e090c700860f9c0e083e11d7a472485d83c50a064a1486c867b25760c347c0890f1226251449188c11142106c19185050572435c32693952796103c165846d04661ac2942c0090872141c9dd88c7118223ec4a2891511ce4a1495c53cb87ce1d2c9ca87130f4d4f0601c92bd24724e42426d0c520c6002486492f7109a10c421a90c72716435c15c8009218a432432d92f700124e2c86b862f21760f1419188a11246244c342872b21a619241658502a69b4c14978d2eb0d11213697b92f1109949a60e0830d24d14bc6862906321924bdc9a690b900d64bc49e042e187c20b829e0d063218a002485d934d217207041e2938921b219ec10282e30832248c4508320a713196c175850d10620c829a6c00925ee4d3c9db887d21ae22b49c58917218e18c49a944198012196c1f088c508314bc6831800921921a0485d821d0a064bc49cb53298b1614e2978c0ed02523aec9a6932904fe4354004865b07c24bc494f53298382002432d9329266e43640c9850d27114d360e081f703de4d329d3c5d90a654e8e2f093a188d612b2183c1c1060d23664a688d8a7230f7c3189390a527436c94990d4927b0f8449e539da582165407b84c6a69b4cdc10385fa89eb13d49a65373809a002434493a90c5618bc86990d70e9613dc9ca84130d9e1dca1fdc3df07f54dbe317868883d706e40f5534f83721974a0852b980924ae295dc07503820c3499452b987ce002432d9353275218ac9ff90d2a537191c9ea52758cb64bf27c0c009257a3e04863430183820c02868c0c900513e06004929f0d1243543178715272a435a69cd0d5188f4a7c51ac913124622849ec493d8a12106a49dc1b927410c061809244924319749df4879812a1652424c6310cae1ca434346ff8c5e4d4a183c67b27bd0bf63dc8e4082031c74951402d8e561a1a004c30727463e04a1390bb020210c418393a31f0200b403690d10432057c831893d10f201849f4866f26fa13fc34f8c470c7e434c86383df0c56435c1f4842f0a0a1a8449d82fd21b21d2417880091a2a1c3c86a42fd820210c418393a31f0200b403690d10432057c831893d219e03b443c80610cde1a7c31f90d30c224fa486383e9085e141435082fd026e0b8c3cf870b0dfe1d0448e8815128e0ce442482b128510bf601690d10cde040421883e927463e04036842f0a4e0c1c10c815f20c603b443c806102524fa486380390d3e18fc86983df0c2a184435081b91d7621444298947124622e441789212536002c37f847b011a1e7c7eb82fd007a4d3a49ecbbd060d24ee43c93cf005924e603b9372923f129c2ca490b87d201dc296842e90f342e418390d1005a19bc0808431041e4df486b80790382081418190d90e920b8c101825f07d210bc28286a10d3e1c84387863f21aa434c32f86a50dfa247c49d89390f191e3e95c83208c0b435c862906305ba13fc15c8d38860f0c1c86c90c5146a42e401690d10cde040421883e924ea01b421793cd0a0a199c30290d70e921e3449e892310f206e40f581e72176017413193e2860f431418390cf0c0a435c01681010862434433783e924ea01b42178a3521724f34282852d21021e3c32190c70996242c33190d509524e72485c061037207ac43e887510f222b44a2892311de2274429854927960c823c7d0c5146a42e401690d10cde040421883e924ea01b421793cd0d3642ec3c7866321aa12a43878705205209846798a190f2a18a23c7d27521a20404218802d0cde42ec34d90c507d201b4217852d210228d485c80610a4e181486b85d9279a14140dc8ebd1d7607ac9b7887710ea418c4a389452846242c44e90c706420f7c31c83c721b64aec9e0878e8c0b) (ReplayFast.packedGroup 6 0x4354306831721b2002485c865d025a10fc8638043081e11ac0f690290966017413485d30bbe056486282e9260a21f443a88ad128a245c493889d06420f0c2ff87210e4e20a486d41eda5ee001403483e9085e1834021840f08d614dc2da861d1d763af425384f30b2a13d486b80f720c600a40488fd702b2431416e9421057206045a1412d80b64bdc002806907d210bc33a90d500121974096902900ba3e0485d412d80b64bdc002806907d210bc33a90d5062e4364004865d0372129c0968159218a0ba4344890f128a21d49e981e6825b3aec97b80091d7a18bc31890d709e6431a02dd2f7000a054c02d408d841a0c0202dd2f708a2433c02d90b90cfa0234004844d218e10c483184cd25de22e44a388e90a96141409690cf218e418c266800525ee002432c865721b2435418392bb061a1c74302819d8e961e9a096d3c10011023602d90b9033a4bda02dd2f7089a431c22890cf0862001e004865d000a4bdc0a993c120c5001697b825100d6420475d80091d7a0234031805b219240a41f4867d217607b421785050bb2128c25490d50cae1ca40028007219e249495c851921b21654342890f1226251449189351142210c30187dd21ad001e00390c52102023403190c925ee094402d90290cfa42ec0f6806b07d210bc2ec84a921aa001400487290cae3aec97b8ebd025a431c27990d70c5e28d4342412d801210fc62340058012001c8629081011a018c86482510cfa4bdc03583e903da10bc17590d90a42433c293805b205242ec25490d50e52195c2ec800500023aec75e812d092210fc83190c709e609dc86b8685099e0ae4488927f020504b6840808d00c6432412892f700d607b402d902905c64954068812d17a907b60f68009000e4314840808d00c64324218805b205242ec2548d3883db4204046806321924bdc128819d85c60224a15413988e6165209bc25706a20972047c57d0965023617082510cfa4bdc03583e9000e07b4218842f0bb2141486281c121023aec0048ebd0272433c95c851902c2156486c90630cb20bac076813710a2215c42a8947115a23ec4178941114609f43c686030c121d2486b938b218e00e4005808d033a00a401e8fd7011e40a425184a90b2a1f7486a419d81f60d5c155819d1b3a2f1c0d6832082730b84128867d25ee01ac00381ed08620fa42178505218a420430385032052065409c93db10a913ce02183e90c9a14dc20784f309c612d2281c60725ee001c0f68009087e431c86282e104a219f403583e9086210bc2ec8ebb1d7a128c25490d50cae1c0483184f50a6e18ac32490d30e461a1451a90ba8923002433e92f700d610c421f90c71d763af425183e9085e176427a80432176103429385950922140a303d2f7000e07b4004843f218e010c17082510cfa01ac1f48431085e176486290810d023aec75e82e305d6495486c85272176181c3809063272e10c433e83e9085e1764a118649038209fc25180d101921cfc2ca84f50052103408385af25aa150c5f24701800e14ec07e816a84ef4bdc02183e91d763af43158277096a103a303d2f700860fa475d80091d7a1cac39490d321aa192425085372502103a13bd2f7001218ac317853709e6435a003d2f72802094497b820d0382420413b806321924914171806b000e0c1c86c850b02be418c380808b0012196497b8431089a23b4863427784a24bdc10681c105c24914171806b060e4364840850b0012057c8318607218e11349cc4251a10242e413b88a92052002403082e125ee094422690c70c6210c432e81b92176098497881e89153018417092f704a211348638009086218c432e90bb0952214c86a48318e461a0a361c577069622a447c4251977a433c97b806105c2002432e81b904a2057c83180ed217620c4361484f80c206e4a02936d26e120c603081b904c24dfc9b681e88e034bdc021803d1062431c3808fd690634bdc004802b0086431c21f93908d8740a425490d50e52098c0f4887d115a245c49385ff8dfa17fc342460787be18c421f941284fb181c3c6425187d2094497b4277a10242e486282e700124f149bc41eda5d6433c84082e107d24bdc00490c503da42e40dc865d05ce4dc443e88ad11de245c95e8689218e18ac22685370992152c128c5050a160c5c86c41eda18a4dcc170867d25ee01b41f4842f0a0a002485d908118b6094486c865905d620c40f6425180124bac86792f72176316c04282e10cfa01b41f4842f0a0a42043408ebd1d76213c92a86c3218e094486a8729253e37bc48987430e7e248c475929a84a3002475e8ebb04fa09fc13b870f0e3a40a46f7879f01b21cac14d87531fae434c65b825106d5213e62d82e303de341c149828f1b560c8465b889d070a2514185884f260e03ac09b5373a18a42ec170867d03824bdc0368089248a080c1718c4721aa09fc9cb4c47988e0022977c03927214bb600f80b4a537152c26484cb2536435a975cbbd00124bdc17092b921b219644929081218a4d3485c90bb25ee114403683e90cfa10bc28292b921b20bac00486591062316c0f6cd8b03de07b468352b988a20fa42908316a52b1aa437352938af24a162be84ae8597192416548a9920e22a2492d2f7001218bc31890d72716431a183c06b041a0c1a20cc8ad10f90b8617080092192196c1f092f70832)))) (q (q (ReplayFast.packedGroup 6 0x80a867d0cf07f14bbe019823b25994bae01c82b503994af603082e703d54aee46d8576a563193c0ef52a7807610d495381cca55f15e429952ad8716488a955c13f01f5435e43690d6a54f21b44889352a54312f499a529d8b0617ca945c03b0c7a4a2c15a929b917e20dc0e6528d80ca19a449d528b899a0fea942c52927a14a0e15a92bf24ff4a3419149278cd6249a49bc061269e0b9c49b526b8ca2077a934c38507a649561ac8258a4974c743f152458ca20772915c06d08a6022a913c5e10fad487e425886ea423010c22c808aa41f04541c685bd2395127e01d86330d0e2444923886d07f24b3423a82372701126624c857d093d481e36e873ea3a749c423585790959250613f867724cd235613f88d4927f24fc2848940927b018c49e51cf865a0f4a126c24d0d5a41fa8e2c2a505ad437633d8202a1b7160c2c584b2a1b303ec01450d792221a0a86ac4f70825434e30b86e6a0ff024c11a468b8d1641fa867d2390d0543261da83d8a18f0ecc1ec48c78766231a862c5ad258542ee2de8944a17318fc34e50858b5e17c2841c3bb06d542062d882e0a0c74a4c9de50298b5a13ea7ebd2cf0c0d3e063a887a29d7b178c8f64ebb8c621a2275bc5af0929044608880fa9a7318e41fd4c4789de50925dec34d063128d602189598c8609724a6c5850bed251e336869e928b0e1c8e54943876606624a0c50d21b924fe8418507210924d6259846b125f025405b49278e761a6a492c5bd0315248e2da892189f6162c24b468d8b0a17ca345c5090a1643322fec68d0bfa1a2a48cc5d70335245e27b91fe921b01b4460490b8bc60682483c46f24f5241675b8eb90b2923ee2f0819a91eb23d431880391222491c1fd48f980ba248247bc65d03d123d6318868691e719d415744198832181a478c62f0d1923be324825c91db160c2c584ae91d7207c1ed48e98bae47b2464c5b30315017e02f86070cd2098420cc8c9083207a2473c73b0d41023e96185d3011d235633b820291a7174c9ae48cf8bc20f048f648c78bc247b2462c67d055d230633782ae917b4b0c2e99284917348549ce41338cba04ca45ac43d270922b63d592b090a71974429402d8c5a00b2454c65d1f01229e32e934c84eb015c13a48a386fe4d62450c1c124d522763da91c491331ed48e7489586fe484243ec057123121d61f093868a8f01942a3485f836e4a723b7c7ab255d15a63d7876e890f15a424348578b7a489a3e1c7ab0f8507260db81c8839b06dc0e6418382e6060a1fbc3df07ed0ff61ef83fc90ab0c74903419782ea065a0f2c1b903c9106e1f0841a83d306e40f441e78372079a3f1c7ad0fc51fa63d687e88fcb1eb43f248518f56483a3dfc7ab0f7d10761f0841c8f831eac3e047e78f5a1f9a423c8b510bd1f4e48387d2908b241c4824843920e2352419c8ad1089002e47d800a905f24bc46947f3925e211a3f8c94311291f464a687d0869725341a547ef929a233a3eac9590fa91f764ac88988c172434305457791ea15da3ecc8f70aed1f5647885768fa723e42bb47d191e615da1a5c8a70695002e419800a8f0f187c374476b82ee50823abc5b326251c9e2a893688e0301dc9ba46b180ca4f1a18bc3e9062d081e0e08206839718dc0e5451b87da146a304c7b126c1181e03292fe8c0b1ebc955460387ce4a9a2ffc3b1245515363d892ac8a5706fc945450387ce4a0a279c3e72541138e0bb91d2898f16bc92540fb82f603ea253c7b30ead08d60e1823489231ec43f7442f8f621fc220bc7b10fe5080e0e0820284030704100418982ee06220c5c177031506460bb819083c306fc0f041df837e077a0edc1bf03b507760df81dc83ff07040ff440d87ce1032209c3e7082510463da86b0881f1ebc3ea440b8f5e1f4a170c7af0fa10abe1f4842e84fb0714157427b87da131a0cdc179033506860bc81a0833305e40cc42778f5e1f6212ec3e7081d095e1f3840a8203177c08042518cf2242a102c3bb0ed502fe3d880be833b01e492a412d87ce22f204dc5bb243d016e1af83590621002632d83e1274a105a003c13b0051001600390c905c2019485c800525ee00240ad90cf0872070402f90290cb60f84034805b011249a486c8507082e231c46088fb128a245449f88e726a61bfc34593a927f2152c2a686010c56435c39090d321b613242f2878d0f0e1f1417187db040a07fc413861904f6476c3bd405ba5ee002400390c9000a0564862815320c6056c867865b08724f04863804307ce3aec75e90bb078a026c49188a106460ae486b864d081e104423585b509c616542ec805a8137001c86482e100ca42e400292f70012056c867843900be40a432d83e1118a244c20b929f0a0e435486c827f2575016e97b800502b243141e2800721920b8403290b90012056c867843902a6418c02f90290cb60f842ef84ab21aa4a7c4878913128a248c46088a1082e0c84191850705c60ae486c90d70cf60672003c05b000e0024002867d1216436432c92f700d20fa42178523219e14ac0468ebb1d7a052ca1592552726431c279809a800f016c00292f7025a506c00390b883db10fc9e04007a79a001429190cf0a563aec97b80091d7a054c0a581ed09e6431c21f800683db418c18d90d705ba0ae469e412da5ee0014096815b219d04b602d92f7000a01a41f4842f0cea) (ReplayFast.packedGroup 6 0x4f5440f8dee9bef1d7c15f4d0b866e342c6c6c7f707b5342e6f58d8d066e51546f88d0b07320f4a6f8cdf11b1f0ed41e94d0b90fe0cdca55942d239e37dc68594511b1d51566f58d8d1bde0eb443f83372956473c6f98d071b16514611382a328cd5136083926d898a03ea6c6c38728ad0bbe5ea82ef28a921fe1d8922885df2f5417794c328a10bbe6fa82ef10fe36161c391ce90ff51445ea44c7871220747be42ef97aa0eb4a098cb705de068c14d8b47070e06342d990892396361404e80fd022a34dc1bb84c71b1a207444786b324da0ec467582270df2030ca538271111221fa936c81d07ae2d960b185f8898f0ddc35e87f90b461d7c3e0894f12a21fc44428895294e0d1c67582bf07620c6c1e942ef97aa0bbc37c81a31a0e2da41d8838728990bbea098bd505de131c3fb87f903462d946f98389277a341c5b483b12396058c1eb4b658b6651e2447c3892491131e65b829b0b9e0eb40d1892d0d661af435f84c7111e0e1c936488fa9922dac68491cb0ba617cc1d8816307ae20746f9488b871220741ec47e98ba21564299857b0be50bbe5ea85cf075a1eb4a098cb702ea0a4411394e129c652ec138888b111e22340d1886912be2d940cb87e9070e16cc8e582ef022a0d2c1bb8d4ea9c7030c5ea54e1844e0a442ac80c30ba2173c1d68271111e2234434895f032e53543f481290fee1dfca6fc5f50af614caa5dc5cf075a1e14a5d54dd87060ccc1eb54dba85612c2a6cc251118a0c42a4bd497129d535e37c94d5875a173c3f354d38baa17d2a68c3b510220f5aa67cb3b034e3542a30c3b528c15136a2683d2a99b11cc93d53db822a0622423c3b123b50df61be93db0ebe211c4aa94a4a99720742079249273b191c9ce86eaa993207492453ab8c324eaaa63c5a70f8153163a8827aa98716cc5df54c18ea64ea2a5fc5b1103a4d8aa5ec38307ad52ee09887e923c6065a5dfc817177d52e62d99362a96f16bc64b53d38b5a4f4aa5ac387296703f40c454b183de0a0aa57c521055d52b61c383d6a957206c1ed54a98c9e192c13b54a7844e0a4412354a58d82169c3e154a3872a4922a50c5a70edd527e2358494a93b0e540c6549b86e2526c45883cd068a0d0c12382bf0fe2220aa4dc8e51126526a919c75f2465526e1238347057d526640c9362a92f236c26b549583f64d02366c6d70d9a18a2a49c3a10fc9473e1d791cea9230dec3af87bea827504c5ea5435925a1cc42b794351255523e19583d2a91b1be4456548b839e0a9c16b546d8b620e4c2ea880f0776492421784170da251b2a1cc393287152262d785f2a90f1fdc2fc5485839e0b5aa41c6710d35520637c87e6a8ff17e42f985d5104551f63249424a8f748743df54798b622daaa3bc3cd24161f029e8d3d108f94c6e98d87e4a6c316cc9b05475902617e2a39c5d5101e17d2a38c6bb08f94d8627191cb008a029c9b0523386f648cc3df54398b6250e2a37c64d04b9504ea0981a91b5551b633983dca8d747843f35469898203eaa1cc8192871519e0ba87ab0b3a0dec33289490f7e1d7ca2b818d1bc950fe129864b03bd504ea2a943f070a504aa1fd43f1be9519619b808102dd518e1da838528c320441ec545f822a0b6aa1fd43f28a951763e28254a8b7073c16c5459870a4fe2a2bcdeb034e2da2a2ac1ab1bd550fea1f9450a8a71564961545183462da2a27c55f258550fea1f85ff289b0cdc62d544b80e200a2a1fd43f103e20743fb91d50b9e0eb46f78de31be6341c35d829728931be4496544781020892a22c429029214d2a21c27b030d510630893c6a87f16cc1c291cb287b0f6c0b193bca87716cca1954398db64922a1bc953108a17aa496c92d0fcd50d63f78482a867207c9b154318bae48029ffc7ad0f0a0a8c9ff5429a5821de2a13c3372855508e3c28e2ca46748cc15f542186be0952a0dc3d306b20952a09c3b5102e0f62091c123239550463608b92a80b1f4c4b0540191b6134a9ffd31d0fd14fe61d883d8a7e7137c2ca53f18b6625129f2c7850fc94f8e2c184f8a7bf0a8c33253d38ba24f4a9edc3770b4202949ecc0ff03054f5619b83daa7a715442fa485d905e21729e8c84312a5076e32781daa79f094c11786e6a79b13f427c93cb809a23ba9e3c61f0dcd4f160f78280a11316cc9204f838b66063a7bec3af065a0f5a7bdd0891efa01940318f7a9efb42247c180611ef9422602a805700b24222977c63d25dd4f0602081dc921b114c48653af8076487c91f92d8830f01140938177030e16528f7c06f23dd1b0e25d86c2a75303c413e494180e2250269cc4d11a71235603888d4a74b1974344539d8c3e1de29ccc66510fe091a9cbc04703b9041626882b902094db6328936ca6b3012c9ac53958bba47b23a7c74f04f94e4e1e383228f1701143c542d58096193c16a81dea723238c287538980921032623c449188d4e1e31992eea70b19440278412a6ff0ebc8ed5375846a0daa357c6af04694dce39085fc8603187c30787788413082418053718a461124462536d809e509228ec51d0a321652081c10303994da62778602922f013448b491f8946247a49dc66312754d860838028a6b3085432282cd859a077a90fc2b7243d4d3e320869aa69b18f41fc521f8c760732236c46d0821040e90f8102a5ff03bc3eb52f78cde113c34f52f18cfa)) (q (ReplayFast.packedGroup 6 0x178c05f8f1d240219cc3d154af8766540aa25c5d70abe17d2a10c12d0596094a9f2c18f2a2e02e29ebc3ad0fc94f160f79340a6c3172c9f252f184ae16f4a8041a1877a03440d04e65895a1654731c6790a4e0aba3f1c39126c115c67328e630b290bb68f087e70fc615c41768664a58b0d641a68254a47f0e340c651e59036494286ac5d7103e17da79ac53d23c93cb61db93c49e3b178c1e0842e9e2f050c1dc830e9e171c2c05f4eeba3da0bba772c35f069e073c12a4edf85060a1c048944a92170e2ca1082d88fb31f6425948b58dca18123ecd33700e612b23a7c7a51ea5123e1e0890a8687011c12781e085ef12242478594806300c431888b485eb0bdc1a182f486830d0419f87d881e303c43a748f780ae23da76ac04d21a920c63168830946b24342ec84530c8614dc51a85b5097a12d2765c5b508d64a82760cc2105263142757c17b02fa55a2737c64727ad1b8e03b82510dc5213633c94ae8dc7148ca924593909a07a22c0c06f02a1017e772805f1ca5115e19b821a80bf397caa88f472ae2017c2189309092605f40bb80b5046e11d478883f90009017e72f955100be3d1cab882cb08ae500c036806b00ce00142c08f170cd654d22c0c17d02ee02d411b930908ea3d1cab88eaf07f239ba22bcf472aa205f4165957100be05ec2c4858108ae553c04586e307d25524014821d066e17cc2c946e3a6123d1c0be8177016a08dc23a957100be3c5c76f8ec11e3a0fe631e83f888af55449848f4702fa05dc05a86e308ad164eaad955880bf3d1c02f83e90b26554403684512a92551ca018e5f25e255d434d8e778116059410e45939dca394a22bd5750d35017e22b805f1e8e05e472f82cb05de3cb421a8f1088af4b147a1405fa58a164c2c484312a62115caa88ecb1dd63cd402f8ed5095e164c2c4956d0959017e785817d02f2019402f8e772ad6034a785c06b00ce3b5402f8e769d973b2c7a3817702fa55bc72f4ecb9cbe10c476f4e6f9e163b2c02f8e6e9dbf05dc0be80b708ea02d411b8f110c620fe4002441980ca10621fcc03b07f13abe7578edf007648faa98d2c51e8e397c23086490092124c2b08412a53734e415d929aa58b3b94962845b1ca54b167a392c52a6155de01d863d259955d60bb817d016a55ce36e80b6aa7701cca9d557182ee05f4ab7c24f016955b60be817904fe01c40695301803a4c0291fcf4702ee05f405b80b508ea08dc1278eaf0c7a0fe61fc923f259955ae12f84198cd21062975c63d25d555a60df804700513b960738ee4aacf1aa43f587390e3d558e0239562aa7f18fca9f5565829605aaab1c64b049e0772ab0d561034a06b44c4556192f2069c52a555d82ee05e4aae555f935e259c0d989c2aabb55744d781af12cd55760d181a912f1556e0bb817915d955660bb81792aaf261c0d189beaaab2ae4aa9c98f034e272a97bc63f25ed554601e8e5eaa8f05ec0be9546aa9f164c2c492c8820718ec15d8102aa9b0d941a9817702fa02dc05d804704a9552e21b92fcaa9305ec0be81c100f200a28fed1fd259954f612a859302ee16040be80bb016a012424a52f182f605f4a9e4f558b560e043e04f3180f24bc278bcf171eaa10d421f8f309e2f3c2c78e84391e2d3d567aa8f34aa8f184c30a80289eab10cc7aa5545810a00a2aa1c0a1181955061f484acaa7f1cf434e553d837e0104014553b86ca0d6c0be817901a612a41414e5f9cbe039477252c58c7e1cdc962553984a61bb2a9bc35306b60f4aa9ac5930b1212da931d2630dd154ce31f86eb0c2e1a6a8fed1fd03d154c62c985890959214e0328852aa5f1964344552d80b201faa95c507152925a64ee809f12d1500e0bd817d280554a630b86eeaa4f1ff46bb552582f60d6c1b0817902a2057418855238e461a12a90c0571275547e2908312a1af435c42f540f90da244434245698b6e0e3c2b453bb8a0e503c9dd4aed836a2bb2a8ec1ef065e088aa8dc6cb0daa18a2a8cc1c303820a02a8bd237008a5142a8ac4bd0aa613eaa89c231050d54461f383eb0929543e36986c90c5154363b4876d0c51053e1dc85dd029e1f5aa85c5c50b8e372aa84c6190c1a1de2a83c3b902860662a82c5dd028a066aa81c5dd028a1f5aa80c64d122e50940578190a9ff162c2c28532a9fb1554a714aed836206ac57654fb87660f0441454f9a2ce3ebc21b917ca9ef07d418a54f58c1a185c377873ea9e7147425754f1872a103aa51c5bf294551462df9450a9df045416e54eb86e20a34a7554578b7e515aa76c32f03ea086a144c71d050b0a241ac82848ed7045c3b553db871a4f6a3b7c59b286e1dbaa75c227048d539e36c849485df0bbca738daaa9d3204ca3cc70d28f1539e0d48bd4a9cb1bc48a054e3822e13ea02dc1ef00b60a0aa70c559263d533e3fb9362a99305240b754998c8a0782a3cc3bf082d519e2d99208a8af0454a2854558b62175440785f6a8a30e548e554138b6252626f8c55f28fd37a61da881729b9378640f85f896cf16c4a6442efa8262f541778b669a1717442fa42018cf60802682c09d03112d9e62d8cb7066e342ca288b67295634141c38383299d341619b83db0fee21fc6aa9457022a472c2de81ab1bda34146f08d53844e0a3c4514b67a8a20cdc6f48d53034e0e0c6f88b6727aa1f6c08a91cb0b7e2082685cd0b28a3) (q (ReplayFast.packedGroup 6 0x1f642be969d88e656a2b4dc5bb0db2126a996d32d163e028465e42d185a253c2357c0970d5d40ceb4d8e3a81ab3e3481980d51fc159462df81772946594435480bea65b027c9964e65ab12178c3d88e64ad3738f43fe8dcead331d2c3518772ad2f13142ca560b8bc24854b05569581461afcb49c5a128695a460bb92150b7a2a0a9cbd68f272e0b5ab47c2d70c9e0b6ab46c5df0e1656eab06c5e12c195a2e1c6811f05ba011c0c456878df25a1c99f913cad1311cc05c56658fde236423f857309a51c1623584b30e0a5992b43c6bd0df244ec91a913cad030dfc12393570f8556bead7968119f15a1604e9242a8bf517c1ab94dcad070874112806b24cd59fe2dd967ead030a4c1478caaacff1b6413b567d8b520284a1a567b8fee3c2a176c3ab11120bb2afec1192bf959861da96608487089c12156798ce2499a666d6191d963332b3bc49b092a59d60249348ace70ed440a94dcacbb59746e75671a66e00349a4427187561be4138566f876647b2b36c5b5092936861d183ab1b4159ae2f09200acd30ecc8ed5667ab220daab32c4b30e0e18a4a8d864d0929598e2c6857f09f5598640a95d8acbf029ca238028acbb582471e565b8bc64852172c66b05c90b461689450a86b0a5c1d586f92869596699b800d26155616ac28c4cacaf050447d565580ce01ac14056538e364fb41405495828e5252163c35f058e0952b28c7af1e3a02fc2f186732bfd5666acc8c4cac9f0e2c0eb9620ac9b0ecc1eb564b97121be459856498b0a029c93d502ba68623ea80fd02b05d6407ab23c21d0e7a0f6ab22c6cd2b8218a2b21c71d020219ecad55641886a3e92b1fc4a90a6955ceab98252ac7b1f5c03791ecac770e2c08f80ad031158e64a49637a3c24d82b1ac5830fad17ee0bc85fb033158ce9a18198ac6315e42be84b6ac4f0e2cb13562f8d2218a2172c66d0fe909961728264ac5b107cb15c5d9095958a61af8252ab731764adc562783b2190416c562580ce022c00780d2a49709ec2ca42c5858a0daa132c3a305d2099492556038bc21f5cb0191ecac4719cc9d5879e85eb226c17a5621807a094ab0fc3b507ad587603792b69217076448550dd80d64372b0dc06b27d94cae112821d00d64caab0cc5cb2901585e1de920caad31b5cab456158bb20eec3cd8886840323b429841ff840206740ff80750a69562eac58e3aac274bec3b156118bc60f04450560f8f361fd2443c70b0fe9210e4218886ac1b0d5c153960ba68647b2b04c8011c69581e0a2816aac0b1afc705560382764d0aadcd5b90a61580620f845eabff48541ee55fd83aa0b7238cc3bf0e320a0c33d9588abb31c2caec55fb8bbe5032afcc11905ad181636c8604abef177c38587d8abeb019c0378168abe705743eb44258292109429a55f187e21202af7c70d2b2557a62f0870f2bd157b62bd858b093957ae08e82a72bb557a6068940cab7f0714adf55e78e1a02fa1a1c1450685579623d9144abc70d5c16b55e18dba4c2a421c3f110861202176c2ed04d9001e0a08006abbf019c04542458d7a089c12255dd808e02e2aedc13b28d14d0e0669342abb3177c20b536582e205ac034808aa1a3155425e93649ccb503423580cd1cc909ae06790d0819709ac1a382f8818b032c06255d783ae046416e55d5a66e003499955d38d9a1a4c31455d18bc64802ae7c77305b50436086811f0051564e0bb85df08d616f4ada84aca67316d4ac946938d261cfa75ec38d2671228645080711d795736149829d1a41572e22884aeab930d7c1a882d8818b031401455c78b461f0aae2cab5156e18a2ae1c6bd197957062388410ab7f0a9c01455bd8b6a0ffcabe84f8ab7711ac3ec55838f32560aadcc58b095956ae14195ab050d56de33c87a2ab6b1ec495185950cf21d4429387a2ab67012423355a9a39656a40c755b1873e0e6c5e255af85260a6464655ad808e4d22ad5c07127d956a602280b8ab4f063c8e5804526655696154836aab47348c0618bf4ab43184430687a2ab3f0dac912822f0c5155061f59540ab3b01d4450559b8092104aaccc2931839565e3a88628ab2b177c248559387fe1252ac8c0970469563e14e829919a156361ff856109fd562e4038e34ab13178c1e087f4ab0f168c35e87c0ab0b0a7463b55838f2618a2abac6c12ae911b6117846c860b0c143eb54e38ac2538aac0c88529d555fe1ff949e8e6b1aec39a94c6aafb162c24a54c78d76531aabdc2c504b555e635e913aaaeb028c12355718e0a1c1c314556f871a472aab6c1cf044955ae2ec84b2aad30e2c0ec956784560952a80d4af2a014a6e31d929aaab310eca96410580720412953c63d254d04ce0308132a5e3193497854818756520279ac5c51e6920c632b8830aa5f18bca97554b80b2552aa76c08129d953f625e94fca8bf0e34a2f545b8716516a9dfc05d277d4f5e2e793d6a6c30e9c9b055518ba65032842c5d32109553e2d7849aa69b00ec9a655498ce6559aa48c5a3292153461c494d09a7300e469c54a586fe5292091c5b9024551ce2d89472988f0134623537180ee4dc243ac06310e954d61d988e890af05dc42b5531870e06321a1c5e103410b26325834281e30b240784ed58c9a3b52922c04f24892d9e1c48b66a9e316fca7848c580f22312a92c7af02ee0e5413b86df0d9e16542618628aa03) (ReplayFast.packedGroup 6 0x200404e86b30bc2480490a8a83227a1be46468ce52e42526a541c5e10d521bac38f861d0cea4d0c9ae4883a46e0274a28810701fa1d64a2b9517072a05dc3d78ab5156e2fcc66888831a422a0c1de972301e206641b58231000d220e6b4836f29d6220c3f885e12402366c77a9212957f1bdc0d78b8a850b033c14248a386f2228a541d451020e5c8ca8348a38b4a4f6244fcb8b0f1f068c5fa46b99c761e3c92c972f1c721ae471a831b0dee06bc1d08375053a0f34458894b298e2e2cb9383751c720c6c1d083cd1162252ca6388af02f21784900889f114655e465e48a38bc248040bc920f199a307244fc31b07420dd41e688b1129622bc19a8ccd1a451ae6b9786b91ba206a45fb92590d725cbc6e881a917ee06bc5c688a3053a38e469286f9113e374463d81a917ee178490081af171a47541c8829d157e2b0c8ac935f169a35b244fcd250df2374471c96af227a1784b8992012276367cb02831d241e35b235cc6b90f1f5a1c37bd72f1b9d1ae692c86f711461ae40d7878f053a0dd458691d529191e3e45186b9053a0dd40d7966b1a4e1bdcb978e390f1e33bc44f8391150622b4a6386f9129225548f088b326c20f3468d97212a0604540e795e2950704841c88a7f1506343c6fd8e071ab62d3608a963b039e583416b489f96e2592c456478f8d7206bc37b91d517151ae6451972f1c7233e4b7586f90d7236cc2d386bb115a50d4b3e837b013a2d649ed8d448d735cbc626972f0dee47545ac88a319f25bac71c86b90b560e0437c91e68d73228cb9786f7046e38e435c878f039e0ac48ac8323113e21b40e480048f1f5cbcb358e392da11bde5a696872e5e38e44518b4d23f232ac35e878f15ea483c37b96d1adba456237bc6f72d0f06a45fa525d8b7a044cb92520b827a5b423c7c6ed23551bdeac78bcd075a32ac2e78c4d22b207bc35e82e3125a1bdc12f90f70f1e079a57ad20b035e06a457a520b96b2068c5e651f9ae5e563c71c971103522ea4b438bb2969b49645a64e19a3f24d825a6d72f2b1e228c71c9711035e0dd4b5785e124022d3470c913b0dda5c4c907913d0df25c8270cc6bd24ba5b4c9078c9a969b2c7c5a6972d1661228eb978dcd035e06a45c48bf32e62366c4519259024238641c88e37156e2ad46e68e392b9a34847038d69022a58ecb0682d7039e31da703c375063a524490592d091474964668958f1c6e373471c8d212d5e089c77a88a3241e381ab98d72f1b9a06a4b358bf2a18f0e14863548d8ff23074a468c6099df1fe4677948d1b255cbe1ed833718f14ffe11393fea97b0cc4a5e572d8df21eb435e822705da24a439852278766489ab95c10728a15ca692c8bf4857f0dbc15f5727a3aa3822b02d25d2c0a3352b92c0af03155c8ea8b80c4ae43339418e8ceeadb70dd4456535f86de0c746cf88ad1b253bd6b6d8d68999b0f0c71c86f9227a478477a935f2e2644ecb90925d0d7a333464d57218f5a367c66a822705d9333635e9491199a330ab8fc3750f815c7631d92ccacaf4d0cb2b8028a5af19e496b571b866e52aab8cc22706ee0d2ab8bc387218d1f0e1bd87c2ae2b089c6695713a46a1aa4b725711995637446e68e391ba65a1c67c55c3a4ba382c66a86bf1c6d497692e86bb2b85497692e8cd0ae1f17840bb92250b7a215c23592192c1522d61c988b4ae1b0e4c1b5570bab9a5bac67c570983a604dab83c15b0fad5c160e9821cac5f1a54b1757038042006c069446d8fd611b4ac1525fa4be4d1427e53df87464f7ab80c755098a09f2b60c6db2d82102ab6ecdcf2dba3672b7fc2ad06210af615182bcadfb540c3d055b5ab6a3672b7dc01f002202dab7cc82128b1523e1d7948eadef1be4a5d56f5883e1192b79c37b298d5bc60e8808504495bbe3ae93eeaddb06fc0e0821cadd7573414b8dccadd300f405b56e78d7650d2b72c60d0e3d48a61d99228adc70aac18956e1870a0f62b6fc6d905c15b7618e8d6a82db00f40b656db863a366ab6cc74b0f3d583e1dd960eadaf19bc31456778b761b642359676a5db2034785478b808a4bb43c54da18e9654243cf4d279b4233bc1d38d26a78b4f1479656d5acc2373a9e2c35f27895b4e652831d19555b4615593c4ad9f130425f827c8d5f09e435753ff87461be42e593fe85e70e9c3c282f326c1498e323926284e7094c3258272ad9b19140ef42738082077a137c273068a09bab65c645026d5b1e11596c6ad9318343ba56c7ac861c7491856c5827609f2935c04f24d55b0e3208774ad83096412a92b1808e4ac2168c38f05a20f5ab5fcd9d1c7a56d63c28e2a8ecb1c74ada476187624792300c7650c021d82b5ec371048d5aee00b800d01715ae60118015016957e60ea95f8ad6f1a3c2108460ad6b0ef41ec55938e3a564a92ec6c11c0d241e2f180d108d649723dec2310152241a11cc2390f7908062ec8200aaf31bb4abc8e06ab1f563c655829b1b99536ea6d8284ad67187c30b87a2ad031af4b4056b187fe497ab57ce39104e441ab56c6470dd15aae33d87a2a99b08c4a6656a983860704141551384d6544ab53c37f05361af444a93570f791c6e2ed87f48e2b1c5438d8628ad4b5a849a456a38c2e1ba2a89c2852a2607ec01455b5ab6a12daad2c7b32b495a86022804705b9594eb298286ab17562c6e752878b6a4a1ab4fc5df2d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x371a36ad133221a41a494d90bc860b1a4cac4867907821e4c1828f168d271b543494f17854a1dccb52935f2a36070478b535f8e7e126434c93e89bf720540918dfb15d94cb6157861904f54c06a9d891e9bf70f043d8817926020e2c91285df1bf60344450870b2a822054b018883262f06d46285301a602177c1e08dfb01a21c2c06680c7101a5504a8193168a4f149c48f531787822284ac496b32b421bbc39f82e50d3e1e8c31382a90ea2220c0148007021203ea980c70b2b120f040bc8dfb0bbe550409187b10bca4c041c59225262e107c3cb87912386574a98bc3c10f6205e41c592250e16562440685c10bbe5504b5995a1262e4cb4af99603112e575a996c3c10f6205e41c592250bbe1c2caa0960303ae021c232845f0e7a012409b531789464b5a980c70b0bbe4c0420f962d0b1605142ad8530a603048c05d85df078237ec3859589101a5504b5995a10dde1cfc34787a30c4e580c965c087171937ee40a81232ba22bb2091c38d024637ea909cd5317bd30266028c08a41b16742cd8db89bf71c2c2ef8dfb096615f490451f98fea5694adb50c981ba3eb2604cc17051e30227efc3570fe93e1e30c860d0ee537ee8648f87101a37ec0bb87b123f137ee1c68dfb1fbe15f4afb93daa3f30efcb63920d2ad2073c9bd833529dd44f65f6853d17cd432690790c9077e37ec89e513b855e12b2864c70b0bbe1fd41c687b102ee48947c3913b2bde033c06490c90c4a47e2864c5df0e163e1c1c687b102ee48943fa913b2bde033c06490c924254aa60da81ab1739484e1c695a90afa5504256810d0cf209440c487a3017200f42908168a1930e34ad4857d219255048fcc2a90e96043416f95dd031144ee6fd913aa27b57549ed513b871a1c2cb4f93da936b26d44d094a113a54326b1695b7095940fe2ce859b0b323802817c53d1b7d3e1e1c681230776203438585df1f0e1fd2810c57b01f53e1e152838d022a0ca477a4f718b1612da77ac2db0e965a3cae74c0585320a4c6024ef38b8a143a6fdd5d1119e031c1c687b107825c3c2ef87d724b21c2cac48177244a37ecb1d8e39828a580c312861b0f4537ee1e087d72b120e343d88177244a56a40a293db239a568405c8235002a569431486792645366e00c800d024d349e2e68131032d348631286130ef12206a5388812901346e2db85df25520b849248767069a1c5c20b4d0f884e14e2677d481245a531a666d22d0f812fce1519718950706a45e0474d828e07ec18a452b989a06a45d042fb86d60bec14042b382ee2fca07ac0f50a560acc92b970b070e432207ac52b1506515c07a8ccd19de14ac54194f12946191c0bb82b30bbe16fc92b96dd1a1e124438887171a363484ad194f12946191c1ca903d28a206340aa81630ef2408481a874d0a1614cc7154d2181ea568c8174d1b894a4b043894d0f8c8e0e543a5818d0ef133be15985df0a5605dc3d883bb085e105c3cc871115060e542df92252bfd2a0e5418ccd8a560e1c86482b297e716fcaff4b59876a52f255bc64f0ee92ad62dc94fc93870e1cb0f498786560cc413e4713ae062ad431445818c96078213ccb4d0b0103d629582b30f623c7405f85e307821bcc339971714aa233c3eb80f52b0a261cac592012a0604ec3d1875304f20e34b6e8339220d09e60bb922506d6270c35740f585660f042f187d7119e14ac52a9717017e3c740bb87b1156e5c2cac7871304f20e448ea922506d60c2407a963b1dca4d0c30986e6956f0acc2958a552e2e2a0eac5913094ab0f040bb87b1072a4894b2849c3a686262605681130311261eb488ac3156e2954b6d8ac3156e201c52a43098612270a295cb5915062d644c3898915ea0acc1e085e30fae04ec90080bf119e2504a818f1d0ce614ac3d193430c2207440428a97043e57cc34d84a908be01245c6d2cb1ee603947c64a5181c23ed24c3c987035e29424c4c989035e29525acc2b316b214aa5c4c1590fad2d661da96e0969b007c00c80d2957f4854acb8594956b4c0401180d28def12a422e452bae5e2a0c159972f15ea233c05f85e3240225041e087d70276540c78e86730d5e05e4ac786f70f621e8c30886250c4e1d4c1b5838f2dba14ac0ac9343156a011c9658f8c956b5cbc57a82b3119e3c7405f83c10bc61f5c09d86732402540c3d186250c4e4d0c37b958f128218443d881790d5e1d4c1b5838f2dba14ac0ac95f30ea2087c34d84a50952165422f85bb00924cb49658f708a572a5c2958085008e3e1a54bc21d0436022434d49c381ea1ae237bd72f15ea5cbc53f82b32e5e3c7405f85e324020f04a8189c30dee19ccac786bd2b1647343d1913b0c221ba2541cc4d035e2c3253fcb8d035e37424e1ccab035e2c7a441c33503aa021410d46f79b9a06bc5c446b98ea609f2159ce3d0d721ebc37b81a9157e0e542df94f12946545ca289237031a1acc083809d056622d4053931711060a74400911714fe26fc4e18be317b600a41f885a105de50d40418bb31f3209ac06d903e94ff05dc92c85e1242a595c50b8a7f2d262a5a441d237014e51440839517156a2adcb2b8bf285671ae455f923728a2041c07e94a30d6653c4323875928ae545c2df81770dee06a4b9787af2b1e220cb948801013a0b2435983a10f5a3bcc8618a8317522ecc5e08371044e526c15993989507) (ReplayFast.packedGroup 6 0x3b4420c8f2e9187230c77e53738cb6197476748c38f6a1ec4461867326e61c7a461d7231ea20ba49d2863111863c32b91cecf2e463b32b9bc7b50f6606fc1f386510c5219543398ed12e6e3bf47a893b11e5d5cde9b78f4127163d3ab9ad29f1e95395e79b8f1f086e395ab49c3892d255cce0328592a59b08f4966573180ba09842c9572d80d60104105808aae4f19348f55725a9ba049ab91c631086a4d4ab90c38703115c4626586390ec5164e32e8592ae1716bc9b156eb8fae0bba954c5d707661f5a940c46b250114ae954852aa5630b3c9584891add6461a14fc06504c624ec448829eadd7466420a96eaae0f577c25856ffa28e10cc8a256eba2e210cc8c3569f8076132c15b969f243d4bee97d81ccadb70adc8b656d3800a4554b68c2bb20dd12762da849c9bfb162c2be84f8998b33143608dfcad8f06c457b56afa322469c2659168ad4b366ca1756a1800a46cc15b9158840701ac1014c158d7e3052b4fd2fb0c015a4e40e840ea3d716b42a891eaad230ed4410568f870a473a68dc46b0bc605e43d78d1b017e3c7436f86cf0e2e2afab3ec38910361812b28c31d0799592e348873eac8b1c5c2ef84aca63b1eb4113931d29015826a48875f292d432686484b09f433e84221843d2211517e199945ea9c716e4a71555990065822693c02f2ab10e961d28d26a4170cbc90555fd866a57f2b0fc3872c99576e08595daa89716b4a2554cd81925332b0ac02f000954962df9524a99716c4a654edfad523b7aa79c5d929e5536603b94d8ab7f184c34f410d871a0434adf82de921719044854a9587562692538c5232bb929b654a8a710a7a29b254ac5410a862a52420c1091081581627682daabff3edc06d9056abef523434f40d981aa037406c8f72abdf161c2c884b2abd71cec25855e58bb214c27b8c5831ee1577603b82aea537005c00680b49b9319f43144bef9b8214f46e44be997de14f45f4511d80920972887d6bb031d4326ab582ae9f77124c94d4fa788e655aa7d0d10f086e4472117c629045e59127c8d0c9209d3e2e8b08fa11f4e3eea7c4cf911f1210d47c555d38c1a0abaae7c38f04ed56de1ab834d05b1568e00f801101714c5e0df9316ab2f16fc13b55838a0e0022a7ed6a12615529e2c3859109594e7e1c19302a63741cc0c09004a31313040a842c7888645920ebc38b03ae575c16382d6a2e70fb4312861b0f3e14e28b0d16122e610dc8c4531783860952980d1611f423e9e21a8fa6a2c310f422191609b63166c2cc8db0a557192c3774841898a4aaa09ac8410269492e11e823b200d480e09682570c06193416e51c38b7e48dc04893e4a05f191c9cf86ee9fbf190432282d89f03047c2064e398c86509253dc3a705f121363c28dc685f34c6c17c48158b3e166c2cc8b6c858f0e2c16347938b36166453d47719ee63ec423d8f9e8d9706ac349c1b115f113a61ac87d6889f0ba4621411f871a047c0248188864f16ec24a4249854e0d8c154924a824716f424a41118246044481741258bbe0f0471c87d682234c5c1248123101a1c2c2ef9203022211ac2568073024a0c9c227884d0201113e38585df08d612b403985b50f621f64227927109ba4c02193c5df0e16550423584ad0d324ad434992070e7e5a3435986cb077e0404b54805f2b2d049638585df08d612b403985b50f6205e4ac48e6509d23e0494c92b5240e0c9cb524111a9fa480c98b824902461c2c2ef9541024a019c0b08771066a15540ad80852616397c3c984ad26aa162c1df96a9022209aa3c9c0670bbe0c5ca538fde8ee30f04b8341258e1620540918249262e480ca7e8aed0bbe55040bc958901a2031c19a85552bd652349a188832bfa0494b0888c50cf61dc48e18792a91b06fca464125866a049427695fca9fb09242b092038e1620540918249262e0cd408e920302d602145768e398bbe0f04ac49503240253f471c4125824a075402854ef84ba004c3144fdf8bbe1ec425182af09d219e47ef82daa73311acb3693e90959044615381108f271ec415283bb0fea1e4cac194ef2731567e30a86230ddd4aae15392aaaa531834a94559b80860972acbc6ef0b6a4b5a9f9c00f001a034a274c4e927e54c5e40a9316ab1f2e140d78dc6ab0b34741498dc6aaf3177cac483c104a21f5aa7ec6270c3a1e8aa77c38b2b3d52f62ce859f0b322dfaa53c34d0fe9526eaf29150889f113c0ce548d8382086a9ecd17b231e10f47d65399802602f27c0c91f0cf2149c7c0535f8c92095a94dc6492b3547e61ab834d05bd44ce1b98375172944361dd87932dfd43660af815921b142f603690838082022a124c249024640be40a88cf15d937ee02095de968b1ec415290829143568444b475183622d1236ac1530fad11b608c81092685092640a812304922bb2227c70b0bbe58541dd82af0f321fd2124c70b0bbe37ec23584ad07825624124852d0fad0c16772833528b5092638585df1bf611ac25695890cf20f040bc80732a821ec41578693060a0e2c36e922526be11b405887a323f24d0c154874b0492042416f43058e1637ec2ef846b095a01ccac48679055e03441e081792a82048c40688150f620c1445087a30ea21d2c227873d05ee4c5c36a92b92be6088a36ac08908cd113e218873f26be1a6422793e926920114604802b008e1b540da8f17a05e)) (q (ReplayFast.packedGroup 6 0xb416a8f4f00ba00d472a8ea70dfd277e7478f571caa277c73080e31dcd0f56322802d0f6a1ebc1ea86e693bf00b416a8f4f0c72125402e87b506ce1ecc1ae87af037e558c7a48ee713be19149ac8c5b18ae27bc31486710cd63b441418f4b04c6308a62bc7b50f661ee47a98a4513db1a3c4f649df882a0f843d78f4508c2196c3958c5713be317462a86870eb61ad48eb4f579d1e00b416a8f4f02c23d042658c6c806b00b416a8f4f0c7201743da87af2ac6192c3738e61059a1c8401a83d51e8a196c3438911248e4b640b08f4087ab3bf4773835506ba1cf47a983d51ead27b64f686289ebb161c1ae81532dd53d5e1e38c509e7b0fec00092749e6f1ecc3d8867b06061e7a791c58706ba5baa166c04b05993c6e967954a889f098c60c405d8862113c78d812d00ba3c7e72a84371e29017602e8f2e9e373c6c218802d0b0e1254922929f26da19ac35086dd2731125601685910afe125cab184949e373d14227805d1e01344e6898e51086a393a782c7af0f622082780ce55087a3cba227c44f00ce161c02e8591095d113e218802d210501762188f051e023c6c222805d037e3c54328929f1b9219d47688f4b253e195422786850d8f1ca4773444f80ae243c8fd844e89db1a9439186c6889f105447c405d9e360fa421887b50b220da42c3857f037e18ac6e492d71da23c54016835d06c649ac9b6805d059e13b41888eff089e3d7278dcf01088610c4782ce55005a42f2780cf451ddb06fc3228e809b0f1ecc3d886791b0d3b76a15951f118900b60168edb81ce3b9a76bcdc91e5d3b4e2c6815708ce0944157936705dd37263da87b307d23722767d7351dcd3a9e91c8ea69d9b1ecc3d8867b061a1e9a764c7b30f6219ec3ce4ebb8f661ec475d402d805a395275dc6791d5714843ce4ea78c62110c9ee4ea588863c5247ccee711f224ec750cf4b1e5e3a6e2548e72956f1ecc3d782cf156d3a063da87b307d25b5a73ec3e925ad39ee3d987af0ee539e632887b30f5e39aa73ad38d27c139c633782229cdb58149b64e6b89da1dca6c3c5210f4d344e21e84431e1918b6316952295eb0ba41788e9c948b0d541ae87af0f6224de1e9882291e33bfc21c8ef8805b00b4791821304163a8c7738ed1126e3bf2461c651188d198e0d481a316b9018e5768af4805b056c0168f2300c6181e7a0843f1e29018e1058063253e19d40168431042609441b3835d05060d8c1888f511dce3b4477e8f4b05d2152e1318cf280c73c8c031802c88373cbc21a8f1480c7056c03141e583ca10d421c8f1a83cb3ccc21f8f0c80c73cbc21c8f4080bb18bc7a7402d8426082c10b835d06c64dbc8fd802d1e023b5c77680631d4a079479b805d257211447b2831111e229c20f2c02d042e4dbc1058fd71dad0176016821726de47ec1098f0104163b5c77680631d4a1ecc3d8841b1cf2098402e93bf03ca4c1432a82e31cfa3d9220dc2170416084c0168eed11860fa49b791fb1e023b5c3da83670b220da42c3835d0afe06fc25482831ec2198c13181e708360ba496b8f6488373d8478f8f571dda15fc2c6864b0c9e3d7c7b184f909961c9439f8d1280c701842a382e712763cdc0f28ebb1ec100b69b792cf23f6084c773841b005a197447c80631d46018495e893b1cda3c1477f893d09523be2031c8f90cba018c74e8e6b0a963aac17486b103ce3a8413184a91d4d152e95c86071d41018e32e92bd271e3c2495c86071df100b6105841b26de4b3c74d802d26e63b3c03192fc805b106c1058e9b04263b241b1835d061e4dbc773802d122649dc9f585870b1a152c33c8edd148a3b4c299850b05d602246c34a458b0e0d7422896ea8a97291403683e90f6a1ecc0df929f0c523b343278edb0a963b7417587490f1a141428582af08a23b4a2a5c7b30f621e9c95c85050a9529163d987b10caa19643cf8edc8a973b4c265854a8837082c1098ee7005a2444923841b0caa1974738937288374dbc77391fb0f661ec45228e7511f207ac1718e7b083619e473ec52d0f4d106e96791fb127607ac17187b30f62106c3d386730c0e3ce220dc50508363cba73dd36f23f624ec1098e7b1cda3c142548fd71df139ee9b791fb12764b3c9828e7d1eda12a43038f3c9ceb082c7684e7184160fa43da87b3037e4a7c3148ecd0c9e3b6c69c81531d01291610b820b04264dbc773802d1222491c8fd87b50b221ecc1b485870afe1ec40df80012e4629141f48679257214b412892d7253e1e9c32782e31ce23b4c76692d91db539c647c81e704c65cec73a8e7125b239eab9dc6f71e95291610582131dce01040df973b06aa0d741e983c506ba02241778a452c055cee77c80651d915cde76880651e5d5c8e10582132e465cdc76857398be61e92b9bcefd05d23d42b91c36306ba082c10983110112362a9b7cee70416084c487802d1e454a7e3da87b3037e0f9c32886289e47085c7a24ebb84c212a473c48f19dae0ba41b3835d0cea0a0c7b08263011233aa461c3e91dae3c043da83670b221ecc1b4858706ba15fc1b181bf0ca2113496b86291eca0c4433a82e905063d841318cea805b1ed43d981bf11860fa401686510c5219d4b9a402d87d21ed43d981bf005a18a432a86751d764a7c791402d8c96193c016865d1db23b6c39588f0805b00b49b78f6891875cd4b9b88c304be) (q (ReplayFast.packedGroup 6 0x1aec545475b87d20fb4297952b23511d3e39d86c68dff16bca8846c78ba65502362c5d30b2911e615b84788d8710c4343c61b0c261a6a317c62f07d20f9c34346b588865902343cf9f08663e92317c4410c5d1a0e2d593d11ea919de2f785ed2429194638584ac8c731ec42ea92148c5f0fa41f3843b22bd185e9d187128a9f00f4ad944eda26a143484a44958c1a185c37544798c7600ec97d971080ff015403f44518c661a1a03fc02f00fd11261c393f887ef175c2fa43d59f2240d406d8f8e86d33e847c4430386fe1af42ce87c0859f50c4b7e42cd97da14fc5f3427589f651bc27e42098b5a17ca0eed5612abd076635496e50dcd017601d83fa805b16c4b494003837e16342c387b30f6a00b402e800307ce4914328926b253e0ac40ec8f41059a3bf416784c9270a3b9c1048f4504ea19f497c867b1e5e3d2c9038f510a5e1ca40ee427587ce1ed42c883690b0e15fc76883030a6e4b5c72a82751ea10c0e7688f2f2e6e4ec44548f510ce63d2a167c1d91e82000c94f805d059e3d14776866d0ce20c0a167c1d91e82000c94f805d059e3d2c33a86770ce60c0e797973727763d42167c1d91e820b3477e802d000649ac158805d0de63b9c7678913251249dc191854f07860f1c2f2874e859b07647a0802d000649ac328857f0b1a0b3c1668f4f09fa3a3c2678c6c85ab24f474e41d983b20b547a241d983b200b4001926b06aa0d8c22a88a51cd90b561818f4f0c5e0b52181ce7900050b560ec8003253e1954016926b0ca201741aa83630eb20b6c46184ef1e5e4b6c72a805926750766001929f0caa00b4935865107ce01743da87b3059e076497c82d51e9e3d2c31783030d8e1a0a181c02d000649ac1678f4f05aa4a7c0ec867b1ea218bc3a4865105622444498876309924b6c76d8e5485ab000c94f81d90ce23d120ecc003253e0b540ec8f4485ab0b5401680031ea249ac1678f4f0e923b44158805d0c5e4e94488890f12621d8c264936d08923f5c79742d5805a000c93582cf00064a7c339866d0cf201747738f2f1e9e3b447a28f4b0c5e214a104c00303b24a7a0f3c5870afe5ce20eec50718e5076677683d4837b16442c392e28373056cb754035a572056c0b28312800700d402e802d0f6a0d9c2c887b306d2161c1ae857f0f5e1ec40df84951e5e3c541f48eed1e8a07740018f490c961b9c3668dc925ae3b9c32a86751da20a0c7a88f4b04c621246128c19121e108c8fd8c1b0f0a079a001c1dd046e3c5401a8f2f1dda3d1431883df07d2017401687b50b220da42c3857f037e1acc16a8f4f00063d2c35287230cae20c4488890f106a1b1439f89e912121d243ae8f51186a076496b4003806a3cbc7768f450dfe07740df87b30f6a00d479783e90cea18a40ec8eed1e8a06f416a805d005a17f4488890f1dce000c32e8ed111aa037c73940039e9e3c549238d391d1e3d1431883df0afe1ebc2c681b90c723d0427c92d90996000c1fb8c6f185e1ad4b7741b99dfa3d147a78f150c620f7c3d78f510e920824a158ed10372229c174890924761ad4622420986ba0d8c188831300f2054c76941bd806a3cbc7768f4505aa3d3c0ee82371e2a18c4724805d005a1ea43ad8ed1285601e410482e306063a8c7a887490cb206f47a588d51dce39cc3958683121e4fac3c685050a1623cc7a0845101ba39520dec6590e9218c41ef86a50e4620c43c48911121e1f843ef8835248e4fbc9f584ed0d8a06ec00181bd0f1a11dc23c87bb0d860fea3adc0351e5e3bb47a282d51e9e1acc0ee82371e2a18c41ef805d0afe16340dc865d10663d2c35287231062244441a93ef0d8a1d243ad8f511d761cfc27c8e2090673bb47a2863100ba3b9c39597311d351bfe3958ee685ab00d47978eed1e8a0fa478a805d005a1ed42c887b306d2161c2bf81bf0c9e0b546e492d70c523a3c32a86751e961c8c55b8f511da218c41ae83631dfa0c441748e75187e07b472a84511e81077624a81dd1cc220cc37f8f4890671ed43d792aa8dff3c5423d8cbf047e3b9a35bc6bb0d7a32fa0eec0351e5e3bb47a2802d008e07743278f4f0c1a558c7a48f150c620f7c24a805d0f5e1bfc64287b30f621adc7558f508d6f54bc3a48659121e1adc60689db0d6a242235bc6b70d82278448446ff9e9e3c542bf87af0b1a3d0427c84cb18be303c3608c6e8c731ecc3d88eaa88b7164499e4035806a3c521eac66b294d00e639d94a6806b18e432283d50c6a00d401c80fd092a017401681bf0dfe39ec264966307f622dc45f92cf106654b472a845b02b6251c75188751ea11bfe07e87b50f6615fc3d7858d0a023d3c62d84d118c631bc4f286bb0c521a3c635463987aa00d407e849500ba00b42bf87af0b1a18e432785011e8a196c7a784d118de317c35d88f48c733d1432d83d5006a01743d987af1dce1cac31c43d5806a125402e802d0f6a1ecc3d781bf1e92192c373872107aa3d1432d863991ea132426887731e9d0f563da87b313da316a01ac02d1d1e0b542c6857f13be13e4025849500ba0d8c0df8f4f006a3d1432293592d9a0f5475e8f490c7211ec7308ee702c2395406e94fd1ce518e63da87b30f5e1ec462a8c6513c615743dc86291ea61a3c41040359d1e277c24a8ee7099200d47a4865b005a0b547a7863900ba1cac3438911121e491c9678f3c806b) (ReplayFast.packedGroup 6 0x239619b8c188f5309fc011862105f61ec40bb83b5070e1ea41b5871d04691ea613f8387076a009c31291cf23b609f217dc27f0f520ed417d88310bbe303caf98c18917f21ac45f48a58356274a3d4c27f181e09fc17d893118aa18e62f189e28b13261c1b542fb84fe20c417d8589102e177c1da842f070a18942ac8f7d276516262ef87b12aba19dc4f18c0e85f7264c0d88abc858716c431c427f959e0b0c30d86210e3e097c30983e907d60bec2e985af0dfe12bc359827f00be48543d786e9046e000c1f483e71da25cdc78a8f2f000a19a401d863d23f90bee161861b0c421c7c61f86f3157a2b8c3ff85c7184606ac1f383eb0b7a125c04e81230d66311417d89a112560a6c472892d068a0cec12342fb87d60f9c0918c450d66268414d87308587186c310871f10620fa41f582c30b12174c257827f0f52158c53a8acf1392007400a8ac91cee05940018677242a0bec1ed85b3114a26323d4c6130c36158c34d475d800609522c4c2c30f52188430986e7104246ac255c75d15b90bee1f483e722e2461c21a91a28587186c310871f125215e42e98abd095616243d78c3f004e18940118c25072a5144ad4822b18be20a41d885ff05f60dac161827c98bf51644d749298f5e24a44e492150b62309455e4c5d9a26395a62bc00306ce0d5412a4c558fda24a44154c4587d60f9c2de80b3092d30fe1f483eb0bc2034425749d9835627624d7c1b5135d20c64de8830986b188430983eb07ce5ae424b8499185f16ec3744c258c42186c38f9259184706c40d58966937b0fa41f389bc98330e1c1e949bd88be186c30983e907ce1174044869c93730ed44089250935f06ac4d749a9937a26e44d4853d09765822607c5df07d200741f5802325ba12b2564c3e907ce2b24a7c843515af10f47cf4ac987d20f9c8af86b522f92b0e417890293c73c7490089e2940b05e45024ab78db2528a549c59d0b362a3a328c3e907d6177c32849818b3e166c4c04a8b9036528c36d967d0b7e0e5401193e4950b184c3128775247e1dca535c3e90bba05140a79172940b1ec4b2d49fb9e1603d24fcc5bf072a528c30289f888170e4c36d840a8e9f16ec3a749f98db64f924f7c6130c4a1dd43bc85b713db206c447c6db111d27a61ca819093cb16e4280432587060c924f1c61b0c4a1e8c3cf89e18782540a240d4c70d762544417848093bf20a407a49db86660f6a4e7c37528f526d61bd921d2921251e28690b492531ebc0bb85bf2429230e772945a864b0a9419282da814b25f453580a513f1224616f816305b120ce95285ea8e9f0fac1f394e68e5f1cbc419874f0bf11d6e0d789928e5f20cc30d86130d36174c41986810c42184c1f4801d002a0fac1f380232586117c25786c70bf216c42d985af0de61fdc37380b70eb6034c38e88910e5e251a448c613002a04dc95681df842e077a397c87511861cbc44848c3925224ac8f0894b118653544da475b802a4b0c2d780230b6602dc31086130b621b9c2fc85d304121b1c1f483e708be20cc30d862524b21c7c34e8773102e1fac10b8137131a21d43ad43f787ee0bba4e4c0152612397a4c6c999035e298a4a3c9990346274a49dc8170bf124c60bb85b30c71244e7a3921491872a4ca508a108eb70fa41f3917f23225abc3ad48a58ff22b8a3aec75d159d22464e481a3131921d643a8a850d82281243ac6bb0d7a27ea419c32107d20f9c22e8a7489db13b488d4831864229d23f0c1ab139d1b0e1d993948d0f0e14a0d462f86b20f4a191c3b125cd0c8634383e9064220c4219843f22f90c86343862f07d200541f380230d8610cc3f0821704320014b7f91190c7a00ec190957725d64bbc90f81cd046e41c47fd9183056202d408b8d20864318bc34388330d8610cc3f08217000a0fa41f382192dfe0844876886f25120c8419182e7056a429c0a990708d870fa41f3915f0d8618bc3f0821910662292361c4310c36184c34f83e70d861cf48b4873b22d61c84317910b1066085c108800521d208f414f48338d0e21d441883e707d210c431788332dfe0f1488548338c36184c41948758d0e10cc1f48875078a446243ac687087e10cc31784310c36184c1f4917d228e20ce10c869e8c6f18dc966483187d20f9c8af843922cd1a1e31783e907ce20cc43a883104220864892914d0d0e43ac461893111220f1c48949318e4220c439d873d23264f0c8ba491394be20cc31783e710ea20c447ac21907b5230e43a83e70d8620c2343c3e710ea20c4218861b0c261a6c43a8687232218bc41983e7106208448778065042e001401d863d0432453489283e9002a189401187210e7a1cdc4489193078e24ec14f8877046e08ec4369003243e073405c919505621b64b61468790ea18bc41983e71062084487780650432453410b8005224a10c430d8625117e21ac8fd893b0d624c148c982e3232e1a1c385879e917f08f4abb48a98af2472a453c50d1fa522961ed8a5e90eb0fa48bd4853ab6e4772419c3e922f610c430d86130d3e20ca41ac385285920ce1f38831a2ca10d48c747e18862186cadf47dfa2c210ec222844122c51eee2ed85948ec710cc21c8fa28c5f18bc3b147a98c42186c30986250f52571456187f915911ea63d487ff0ff62b4a3d4cad7100a2b9a3c4c43f1f511d8e7d683e907ce459421b917a8ebb)))) (q (q (ReplayFast.packedGroup 6 0x1f861288f228f53087462147938c1a1e723aec0f324320d348e5472f88d6174c38e92a32b26554425687990f36033c1574551897a154427c448b832213ec27e80490c9a122c12e471b8e163992389c01504b20954048926e8cef0ed438d465186be0d4416b46258f5e1ec44114621802a3abc72f461ba2a2469c7d8907510fa43c2309d191200611ec8b244ab822a521205ec50d22bd005605e801489230fc48b64015957a06d400a43ed91b6234200ac01514bd0fae2e3883329010fa62d994ce85f3175424840a58afe161c2fb40278bc6153200ec2970756512200ac0bd157a263400a801c80470a8c17c401d804e008c00e829f017a2af48ea9531014a0e145678ae3143a0fb42e383ab052e1be449686b3095616fca2b8676802b009c011801d053e188430d861307d20fac31280150e26177c25b43218b8e520200ec023070a009c30d801d076208ac43f88a52b550076011861b003a5a3c933429f876248c2052c023017a2af430d801d0c4a1944397875d0f261e7c93387a9076652bc8ed80a513de0a7c190812113191ea605e87e115791e4eb4780228ebb008c1c280270c3600741d892310eba473c9f6475d80461d6e1c2887e853f008c39082370786009c1f4918d237e43e414f913e8e5f008c01386db10361d022a6c8110a991bfe3fd94a08cef348413b412587564c7200ac027002a04921f6cacf0ffe2b8a181d43706050f9e0b281590a690c8656e8a2f0ebe2a8213fc38310622242011c0230cee009c310861b0c260fa431283e704fe30d42de8387239626f40b084610d3a21fc190427f804e0f9c33b83e904fe5ae48e9427f804602f455e86772cfa0f9c1f685bd070e538c90491cb0ca209fc07e802707d20fac56e859d2c5a4e8c0d589a88643185c2584023864219dc01383e9002a0f9c01180b523a50c8633b8a7507d60e1c2de8321004e186c1f4801d0046472c9d190c901a6058c98146c7848208ec894467787d2009c1f584ad0bc24c8c00a8023017202f455e9241184518e60018ebf1d6a132c76145c1886a433a24ec003000a08f477343c986ce1d7205ec0270d8d029651f8ae30f0a2aba013c027014a2af4397856314e9009e1e480bd014a2af42d981770e5e009c1f483e70e7619dc1aa8c5d02c2472a1e4c0a5157a52e405ec0a5157a02f42d780270dfe1ce49b140bd804e029455e849d103e007401180bd28b25b841d980d3079102f624e8015004602f401380a5157a207c39783db095f05945c6449d8eb6297a1e4c3e907d64bd20eec1dd07920f1489841dda2b20f2c87f40a5836a02942e080a5004e19443d481dd0fda045ca288a8483bb0294013865103ba29ac4d741dd83ba1e4c05281b51496029431c85c7093a293c29e85ea814b009c3878027095e21d461181dd0046005405b84af0fee0ecc2f096e10fae17a44948913014924a63fb815d07b5029619080a5200512be31c85c703ba1bcc25789811846178490089290fce258442285eb0a760c8448981b112f9244e1d9802707d20f9c22e845f0e762e241ed44af8de6077431c80270b8e2a2c1c39531152612bc1d994af2cd624ac01383e907ce14ec536845d0e760f62257c1dd004e2a2c54995310de618e42e383e9003a0fac011891301a6258425788450bb217ac0d5913c925717ac47e91e10fce24a61d583a71425244ea6a8a950fcd229619685fe90eb19443d48a8b04fd20c61ab91da893b009c37988fd23c212723f6c3e707da045c4f247a994be200c571474f870a48a2161c6310076433a0eec3eb07ce0774091898c83bb0b0c013874f03ba18e6013865115c50b0e16181b1004e1b74359874f0ca21bcc31c85bd13b222943d4895b129616743e0837b06fe48244f947a98b8e009c37994d50fce0eac38789a48c7326744cc896f12ce16741bf82fb999a5352161c1b1004e1ce436e86b30e9e1944161971705f618e4573880914cd18e640187fb14c50bee013874f0d661b740d882c30e725c5c31c82fb036a298a17dc59d05f61f0231cc3e707d6009c3a786b30dba06c416185bd092e027439c97170ca225244a891e1110a18e45088a6729d657a450f4639804e1bcc2e3849d8fce0e841d5870f14290bee1ba837f13ed0b0e01386510de626744cc896f0b8e1fec2ce837f0e1e1f044b98949075651aa13fcae303bb1fec56e402784fe20c417d8027093a077431c87a90c36184c1f483e70baa0b0c2b1869b05de17dc2d7887522fe45a421a919a858716c41618353249118e613f863903bb127401382fb04fe20c43f681dd0bde2af462a81b50b8306c44bc41dd8f62281490a81771e8e544443a880f03b91276013827f05f6188430986e9093a28142e087a9935e2af22e0d45504fd12763108613185e1baa013c5c1093a1ea417d827f0c42184c013891316ce24c4375491384fe1ea42e089291579009eb5c8929157a303c1da8015004e5c9431086130dd228142d78875200e41d40c089928b830bec13f88110f621ea424e87ed102e30d431086130dd2170443a8912893b1ea413f892b0fee205c40882fb0c42184c3748abd0de65ae424e8875159e26840d8896e934326044d0837f0536479a4d0c1b1133121d643a8ad3141a1afc547498d8362264a498c3e72d7249ca495c7a904fe20c4494855f157912761f583e7093924a631295011845) (q (ReplayFast.packedGroup 6 0x243c7428153259e0b5202ed3af089e01740188f2e80bb18cc3d78e511cb24a9c9a982b11222491c27c805c889f113c9458f5d1d15113e94593af0c661ecc2bf87af0b1a4a9c9a982b11222491c02e84c91eba3a543f6877b0c8e113a1fdc0030b22161c2bf858d1d6a241432d863100064d4c01881ed121e392c73f92cf127a054c74c4307860e000c0024307805e3bf40f281e70d0200bc001831f03ce00e40e08dc90c5607940178f5306aa0d743d787b1060e181c01d83fb039a21b448885450bf90fee0f381e5005e00e40e08dc90d020c1c30388c51ea6000c15883fb0ca63bbc31285fd1bde244439c886d1ed657bc9778657093e399a312c35506ba1ebc3d885458e4224da1fdc03b0a0a18ac3d787b10de213241fd88bb248e49dc48885450bfa17943908820889f3a4c7418e970cb2113a303c00306ce0d547938ee10c8e189411e8255196d0c1e001835506c61d6415b82d91aa907960f38607005e079c01c8f4108723cbc0f2875900060d8c1aa82d9038237243248307000a1a140468c9e83cb07040f28eff11e23c1c21f8dc90c9a3bda0f2c1c11e8210e421f81e50c5a3d3c76b86258c9a191c79041e58872070431280150f6a1ecc0f28f3b1e72193497c462d9e8210e400186571122079479d8eb9122e3a2c316927d257d22460e086259b923d3c32686068073079c312803903ce1a0401780030c4a088462d485f86aa15fc01e91cb26911896017800303ce1a0410e86251122054c1ae835507a61c8442f88b71dfa0f147588ec71d0618cc32e940f257d22de001836306aa0b5c1ae857f0f5e163461e8c2906221fb415d485f86aa000c1b1802f05ae0d741e988b710be30a245bc35500060d8c16b8efd063a30da448c35d06aa0f4c0018681043a161c1b1830f0fae224477e8ed105ce3a8a448c5870afe30f45cd81ad0be6310242fc2bb10931ecc2bf87af0b1a1dd4378864d09f51fb6378934509f518963128f528ddf3bfc15b8f5a8cbf3cec15b8ef88c7318e432f8c950d76327232fc6c10d7a357231ccd6119421afc6b946258b0e15fc3d787b11121079e7a2802f1ea6000c3da87b30f5e079c31296c3148a1cf431c865f000a1a1677e82b71e9d197e001836706aa09541838c068c730054a46962e8c4b005400187b50f660d541b18fdf0c4a3a0431486710c72086c35046398d2224a2312c61d2bed079e7a28f53005e0d741aa83d303ce3d4c017835d06aa0f4c31285910e76161c25687af1ea61ec441286358ab2243215dc00305763acc76182b91cfd0aee97282b705763a122a5c6710422586a24ec73d0dd111460018ec5056a3a5a20dc2b71aa90fe601483c981223baa18cc52f1bcd06f67528e5480af1ecc3d7864d1cd500e672a84451e8100be0178ee6806b106c7a2402f805e16442c392c91ea600d401781650072161c2bf83372e7100e6021808a805f00d401c8f530006015c0de8319000a3d1478083c91222243c43692cf10be000401792751ca10f267a48f2f0e56196c2284319811a1ed43d786490dd21ce4a5341bd80060c1c16580050476398202bc039006a06f402b8307893a3d2202bc1bd082a000c7a280051e923954319802f0e56217c435886d23f6244402b865f0cb21a1202bc05711f106f61658e5501c63982046c00306ce0d5412982cb079100d601c8f450a963d4c00187b50f5e001478a863d006a3d2c32b8729011a06f442482c3122211d4377864706323d3a0dec6351e29023600180051e2a00ec11b885f10da244431a8848806b3c5400180050f6a1ebc3d88739006a395422181bd046e1bb4b8996ad08ea097c7a7934d116e491c8fd891111ee02320dec4430e72000c002803b0f6a1ebc3d883f910be11d4435886d03b21b9c8fd891104be191c47b8f4f011b54bc32f4035811a1ed41ae87af0c7200d430a9519246a1b9c254823708ea106c1fc408d80060d9c2c883550afe1ebc24b9538806b06f41b3858706ba0d8c2c686390fda116c140867d118a0834183808d27da00d429947ed802a00f41b1858d012243620dec06d037906e62c3835d037118e63da858706ba1ebc3d8871f03b219d49ae806717124cda2a5cf151e9218e42a586590cba197e7a88f371da118e601c8f448a97152c31ac6070886059472a454b8006113c00244f989921bc2227c72b0c6a00ec11e90d686331fb46f94039802a3d4c3da87b300720704338820f0c521a84a9f937d0c861cec7738f15002a1ecc3da81c10c5218ac79b8f491e9e3d443a48f4b000600140db83df0d4a197c48488be80733d4c3da836706ba1ec401c83190cde12a439d82810e3d0c6633783190a9654fc9be8ee706ce0d74141866f0b224fa420a844f00da43240608ea11da2098c610444f86ce0d74141800306aa095478a8f4b089e3d042208e54889f302c27c823d089e3b6227cc58d0afe13e40018ead0c72098c681454b8632000c1b383550b0e0d742bf87af0f62244c14182551dce3d2c00180051da23d2411e82630e4a323c4f8893086330d9c1ae8ebb05063b9c1b1835d12720c6476889670a963d424b3c9391d45152e7a582f10a9524c634a8e8080733d4c494803904323cbc3da85910b0e1ec425689270cd6190c38f8f1f12574964177492980721a82489c73d112317cc41048758cda1e723f6c03b248e21b402e875f0399) (ReplayFast.packedGroup 6 0x2a7201ac1c1037e115a019c05f006a44a491283870026008405a8fe1171a00cc88582c30c46185400d8417242100ce0df80050066004c01080b5261a567c31186150dd2098c161922b082f127447a42c392d20cdcb764263837e001431e81c121c211d439086230c3a185431391190cd2098c30b87370b82449a131c1c121c201940df80050c7a1c840e1825f05061cdc89384350b2500d602f9225070e105c0098021016a188c30a80e511ee1ba4acf872108ea4c345c682630e721cdc1ed900511e2097c01a8431066e577a01ac1c11fba19740df80050c66187430a82c32e663fc401a8ffa91e35c0c2f08b8884c707040728fdd03860a0c8048263142e06c44b844178026008405a88f1082e23de072900691e3188c30a86e92b3e207cb8544178026008405a84171fc523a6009802102ee02d472f48bf87660e2491248bb870a004c0e181bf004255cc98b434592a2255444288b32d7a0d141e648b782520bca448c6230c2a47541c886e7262d222e4ca86bd12d51a2e49f868b2195217e0bb87af072a4892397c72f0ac64c9a41fc34d061d105e4c7809f140d1046364883f082e15e42c2924906a2104241fc34d06b249242be841081c702140e8821a81b31c343fa40d581aa03647ba80e31f8d1fb6a15829e8fc71d8c7ce40b7802e003405b47e18bb2107c9ae47a98766222a2b9c47f0ae613523bdc3bd11d11d9e83490610a12419238ac5e30782233c183846b24311c1614692d08ddf0ec48ee45458a8a10ba344c3870b663e0c34491ca829b13140a685328d9b1e5c3c8805c8d134aa42c895348d0b0eccb87467b883e579232fc5d5102e0ed4217465b87e211f232cc5d711d200543eb46578baa16c42178545082d194e2d994d28c631c5c388805c8c5b19b43a9805c8c53487c3a4886b27d61e32312c2eb05ce439a303d09905d2421a2fec087010600a22c8c091008a00522c3d1ed069a063a2b8c5b10bae0e548e58f832a2e23a43eb80910029151633992490d52032227cc6a90cea017224fc4bb0b8a1442243c7a3168a1e72236c0491f76104c3268276802b00548f7445b802a346a228c01529dd043600a810c845f0054117444f802a11b220dc0152cad001e00a800687f7005481543f9802a544a1eec0150e290f2600a870486cf0054ab84363802a58ca18fc0152cbd0c6600a960286230054b06426b802a09aa183c0152685031600a80c485ab005476f42bb802a1f8a143c0150d9907de00a952483db005493241e7802a543a0f2c0152a35077e00a950c821f005408741cb802a51b20dec015260d06e600a8766826b005424340c9802a0f7202ec0150c5100a600a802880ab0154076813500fd015e41080f4806b010c036844d055e14dc765825c805f01040ef40239e3620fa004c02f03ce0024011805d0d02000c1aa835d0f620d8c01a80c904a229c429183110c1a056c11081bd188e0b5c02b82bb184e30ec61887851ea1032601a835d06c60c3c6c38f511da22bd41ae8363061e1a0400187a8811b2d0c0d18bc2806b000c1b183551e021a0401a938b05b2087461b81610575017601181e70d0200bc001821d18b5008e011805d004606e400440239ea600bc0f3800901921a040118035011a0d541ae83d30f4a116c021816110be157c206947d2a9d03267a9802f03ce00240118f0080bb079c340802f00060c7a018c5a32c11008e01180308073010c2064031802a19f4462807906c60d745388edd0a420c4c0ce86810382000c1b3858d044a0a1c064816101f65512011c363118a14841ae867d14e20c4c0ce870f1489002600a803103ca00e40e0802f00060d542c3835d06c616340048dc9118a01e432682d9004614cc6aa82bb009a03bc01482ef018e3baa011c00903ca1f82004c03900ba008c2c685910006161c2bf890503960794004877f0631002600a803900ba008c2c685910006161c2bf89050396079c0f281c10f6a1ecc762867b0c5218ac00441cb8006141428385091d8a3b3474c4023802a00bc0f38039006207940e080030f6a1ecc1aa85870f620d8c2c686330046193448b862905ae195433d86890a5e244443681cb1856355c6a781cd03ee00dc69b87851d2d072e00a81e70c6600bc01c81e50f661ed40e080310046193431489170cf601740e595831df20ad474541cb88a23c22011c01503ce18cc017803900ba00c40f281c103c6000c3da87b306aa161c3d883630b1a0b640e586490c52195433d86890a5e243c6f38c5b1bea355496785cb03ee197c49e8d8b0a0e0e9c01141cb80060d8c1aa802f05b207940e58f0308363da20e5c015005e079c319803900ba00c40f281c10b0e0d740f6865f0576196c9a9804d1222243c48a886d259e4e0c0e5893d05aa396c74e807501de0fe216ac2b71a4e3aa40a98e5883db000c1b18355005e0b640f28d5480bb00c40f281e7005e000c2c885870afe163475f8eff0c6601747999353122221b495f8e91122e3d6c377921f039200cc2b882cb1dd208f47ac405d80063afc017803103ca00e40e0835506c6372432682d90dde3552018cf41002a079401c81c103ce00bc2c3835d060e0fec31980311dee3c3432d93531222243c48a886d259e4e0c95f893d1a4e3a2474f8e4f007e01d407780291dc24e1c1e48e5c8063017477c865b0c6600c49a981ed1c9a))) (q (ReplayFast.packedGroup 6 0x56009801488b7004c22d496b80263a02086c013021908be009822e92d3004c55f444f8026113a159c0130565259e0098e7c8837004c20d40078026001a1fdc01307f50f7600983dc8793004c1e4436780260d9a1b1c01306c50c7e009831e8633004c18c490580262412135c01304d50c1e0098306818b004c062428780260a1a0fbc01303ed07b600981ec83cf004c0f341e5802607920efc01303bd043e009810e8397004c0e542bb80260aea0dcc013037104d600981348193004c064405d80260172014c0130051018603093c891774fd420746e9a672162cb58461d8312062c1a686158af21f5a22bc5d5038316cc2f940ed8b765b7a01bc5b3192d008601b80ec8027004c0da8020802727ac22b801314b506fe1d591f2804300844f58457157216cc30a834d239606fc0b18756837f07040df821b02c21d5a30ac5d7038206fc3eb93132be6056c10d402193d6115c00986e91395004e0098021066e004c1c29317038206fcb23445788ae27ac52d833713d6115c52d8013037e22ec30e861503822a5a36ad5b70daa0b7249fc55f041124f60888f0a926f0e3c3bc4271844e09c2498d1712346110c7dc49298e1657ea27ac59d286e5242204c1d32acd0a1627a84092a8d07c60f88284922b16ec13b49138446010410e48a991521f5a488c7c51cdd243e30f86ea921711cc27a41038c1a0972076c0ed0205242625f928089e3514401984f128e522461ca959690bf0cb43d0478b98a22c440d28ba4830703f40c146c78d8e3f820c2c1850f150fe61db83f88e3705e438d40218042224224fc53d093d1d8e0bc96168c5b10ec3b1424585220912190c7ff064110464068410838b0714316414d8bba05322b8c85f0ae103661df80d88aa316b42a842698c824d1a017c645005d09961348264863f02b418f42b38f5e0aca176c7ad05d924160bc960a81970e8c06548f98712532a47bc37727fd0fe6b5483f886c30efcb2141d78232075a117c367045d09261b0824891eb0dfcaba424586fe0912478d23f1f0123a631f890a917f0cd4afc4311838a0c42455c5db111f0e241da85448a9b12f42a9867a8a8b20442a2854c9117203430246ff898213ea32bc80f0cad1ba60d48a5a8cbb1ebcb86463d877e0daa313c3b52629188e2b192c28b27158c2fc40218042296c2c981b51571181e18e82a3057d00862c980210c0e188caaa881b2cfa0e242df888f2b51188e2c986070c7a217c31183b1076a0e642df83890c2a189c0d589d5134627142e386f90ffe0a5c0c69457125a1acc3bc82768c470ec4b8186230c3a0ed438f86150c4e285c4df95c5158a030c14b86f9207118f630385932aae181caa946178b8e00722c9c0210b62185c1ca85932872206430293e48c67155c96145938c2e16c430e8615038206fca2886330b26058c98946338c6606a44e546338c66207452d46338c2e16c452d943d27e118962ac96068c2f263c0d781a314b6272c303c1790f5e22fa2e0d63f2b11164e54b89ea893b157c9934457835e263a228c5ad0863157c989441790263c2a198c5d529d10b0e1c5825a84c7155c2fc4261841216b49f1423f8ba214ca01ac1290a2100ce40794f0804b16fc4f44013804a0ccc009401b803600cc303908c80670bc431290de803744143129098802727ac0df8013069a00940e282d705b21854313801b023a1dca00dd48d004a00cc00983b1076a0ecc311861d0c2a006c01094ab0e3e1a6c22980d3096100964f58013075e28ec00983b1143200941478a06804b00d43db802500260ebc1da861d0c2a189c3cf8775227e070487282e9066e440a0e1c7f9290100d600980350766272a01ac013006a0ec400d80210766034c01280c315b2070c14b828f14065c6c4ee41c38c2a189c81d81a30ef254c44c7403580260ec450c40258eb2009401680130766272c0d58ab8804b004c50381c32b3e2b640e183b5075e0ec41d989cb02ea28ec1bf87ab04c6189c30e879f0eb20e640e0801b004a28ac56f8a190546089cb8c82c310c600d455c823f02a22aac0988785074a422c1309098847f16d41ae835b097a15442e882f683870ed41d783b10766070c5658ad906fe272c51d817514562b7c50c82a30ff2173c09241c387660ed41d783b1047e098c1cc835d06b6070c56c89cb082e2ae451d833115bd105e40f90852a9e527c2e984dd27f90cc61da803506fe098c1d881751456286411382c38f560e641ae835b054622ac4b193611d962aaa0e1c23f0386098c3ac86230c3a1854313845105862ae42a88ad90c4e18743cf8a870d8246a456f8a3b0f0a2aaa161c2632a62554a11fc2630b5a16e4aaa41c384c655fc13186270c3a1e7c56c87ab06fe2a1c2d386c1235228ac56f89cb147628640ba82a30f0a089c3328aab1292154c3e086ff0fee342c55c401380260d541e9833713d500d63fd8ade80670cc4b7640138026070c0e28389082d004e01a82c308620e1c1c1815f140e00cc30a862702ca1dd4009826308ae13fa009c6150c4e1dd400981bf004202d411f445788620b0c1e88035070e00cc19b861d27ce059435987450bf22b2c55c81b1111510c60e181c5082f23a41b542c3940e0f4c019838715b21af456588eb131e06c455c423f8586090411f90be85873f6c11e8fe484c72b641318a2a806b00d44f542638ebe) (q (ReplayFast.packedGroup 6 0x29744d48a9f14762b8251fd70b152128ee2d68bbe942f0f941f08a16945f205c57049a9945226a4515d531153d26a64d48990937b07042e585cf130a1a244dd49a9945628a43ed8a9f135216b42af93bd02e61eb41f283e30fee207440f8adb0b560e043e98953264e26f2515ca2903824aa4a188129153e2ab451e944b0b96274c3fb883912ba4d8250ec7ad0b96272a341c5a107db11fc1f684d48b530f7c1f180a10b5211fa0e0c5590ba2070434149a9935227324bbc3df07c6169c9e894a08d0700cc52e89770ba24c9c50f89910346378450e8683295e2742341c7f9295e1a0a4bbc03312ee24ec4cd81a3295e275a4bbc97714ca068c4f089ac945300cc52e4a1f8b6220742fa4a1d834652bc4e349cb87ca0f844e54a158a764c9a172c2e50d3527c646784a92af127563fb970a834b07b4014840709f500ce0198a89034a175c4f885af13aa4d6c56d49d5834a175c2d785f713aa27c44098ae10abe14ec50a8a9e943301248ff4a15835e1ff42d185c31322483c51649d5806627524f8c1a5006627c40d78a8913222b84509d25d140f0f0418c49f1959a0a740d292590bae480401981af151228f450d89910b5e47549079453141228b45568ee311ed27569938a88834b06a44e6403380662b340d289f128e9260e12e8550834b06942d689f12585170e1ef83e529221d7c97041a5834a064c4f881af13a906960d28a9f1306170a4e2c53f1559260e2d9877714e614fca298aac8b8727144e641a595c21eb401985c31536271c2e78983034a262a4c1c3df0b420f941f181750faa235c26a80fd09a616ccab7945114521d7c56845c393e2170c4db81a5263e260a2e1c5a115c21eb44f883df07ca0f8c4e681750b9e1f5446b894909aa03f44e285b30b862b6c3fe94912ade28b22e1c5b302ea1ddc1ef83e507c620641ca94f10eb24bc42698f1911ae1f542e185f093e327c45708a131322281c50a8f0b034a273250bc6e92721285601988131599284e01b8a0694231b343044a0780662b324f8c5590f5a14ec23a83df07ca0f8c55685cb0abe2a7c2d089f1286227340ba81a50faa264446b946709a6135451680fd0ebe280ea288ada93e32a7c55685cb0fb61eb43bb83df07ca0f841f187a1147a1e1428788e311b21f4426a81731e5203f44c89389119126862068257001a574a278d2bb09a900ce27880330b4216c4961855f153d00ce4f881750066173c27887ad07be0f941f187d5119a11fc04e9237138913c64f889c500661f6c39083c3104652e2019c9a115b6280c503803309e22b82019c03315c128363ac889080670e543bb83df0066203c9789170940f2b8450185d50fee528c35994f10eb2281c2d983df07ca0f8c2d0847d11a2236c269853b0be9281e2788a9e940b0f7c1f283e30b4214fc23e83ed09a5280e4e289f1835e26444f889cd0ae20ef42d885d708ea1ddc50d82952a2e514491b83950f5e05e41ef83e1031a041c4f9846d07f6005c23981450b2a4cb488449f7a46e029ca8b945113e7041c20d49f193422b6a4f7c7ad07ca0f8c2e5940526c11a0e1ef83e313661a0c4b249eb8aae18cc2fc89e98b62208a4f2c41f1179278e2d9839109c616448e549a186ea169c40389a08eef158c3bb49a187be0f8c35d93d1298d1dde4d089d5035e1dda4eec29325a1080620f95e52b72080426184c50e761bdc1b38403060d27564e687571321272e37488e30a211216a5086c112a220bc24249c98eb21f0435995bc8eef1ddc52e88170b251dde4ea8a5d15b6278c0b9838113ca175c3bb85630bf2522498987f7103e15ec2be89c91396172c56689dd14fa053c9b5962d24b2588a3bbc9e50bae1ddc54f49e5934227324f1c9a1139a1a244c849dd87be0f8c34149d98bae16cc2fb49d5a97e29724d0c9a10b62188a4e9c3e507c21e1428b49bf883e5074b1649a98b9e2b824d2c0a9015e01b401449a18ac626a44d085f9103e29724d0cadb1352158c99389a50ac6174c96187770bf215ec2be85970b66274c2e785cd134226fc4e5c9cb152126fe40b89bf1499272e1c083df13962b524e9c7ab02ea0f7c1f283e30faa23344e981a328e2262a4e9ca7912fe0e044e449cb814212024e4c7ab07ca0f8c2d187d5129226f24e2c1a5132126feb1687eb26d526f656694c7151126a60d289a8935f1e6c29a49a98ac64b0c2d98990934b158ca4349a38d763d524d0c977102e266a341c6bb0d05267640b85f48aef50042bb49998eb200b2443c5df110d26560e986950449264e81989931012200c7234993a066376c3fd8ddc931f08ac1a782ab04aa488c0238028821f16e4087850092431b6c40694a28dd30f8c1f287d080b70edc02d43ff87fe15842da811729c61ba449084c1097e079405485fd0d1e119a4c6c07311811d762d882768d8f492c363407f9ad6386c3af8e3a804719a4011807e802b178423585bd060e1d741ae83550fae00548e5475d82ee1d742ca4685870e1a124c0c3952385004e1da83890b76004a4bec50b0a0e42724bcc391031d25ce151923285170d5c14549718ba64e824b7d09d2146141c8504545ac260732009c0130a89223e009888e9157004c4554591802616422fec0130bf913e600984f88c63004c31846cd80261b3238ac0130e29196600986588caf004c32b468980261a22389c0130e25) (ReplayFast.packedGroup 6 0x1fdc07f945f134d0bae2e2809d07be0f941f083e314f211fc46688e10faa14440ba8129098d06b60c787770f560f7c1f283e301fa045c08a81ad08da027418985c505d629e423f88cd0fde1f5447f81750bd60fdc4db42eb862617141c387770f560f7c1f283e109aa13c446b88d9067e0d2447088ff1de6127c2f583df0eee0f9426a88df107a1fdc7be81811472288c1758df6862700cc54c8181150106b608a8117006606b454c8a2714a616a43fb87fd158e0c4c4e081750b9a15da0d6c117022a03f43bb85c5035a25d44bdc1b5149125d62e283df07ca0f8426a88d711b2238447f8ef30efe17ac3e1c7f710121fec4d68f1d14c911b608a811701fa063c3d5803308da2a0453c8a230b8a16a427887f702ea5c5c4d9446d870e045408b80fd0eee00cc1ef83e508da2a6451384d50b521d7c46d87f7129e52943e18a010d66286a236c46d12db06ac4e6446d822621720c7c03307be0f941f08a8d158217142cd896d01fa045c55184d50302235c04e80a311c2282c2888391025206d40d5818f14c211b44e8496d80662b044ba972112d925d60198ac10b3617141ef83e507c20f8c04e847f119a23842888129036a06ac53080ff13a11dde019859d0b4e2a020ccc00703311a0e019868315321684540448587be0f8c4d6899f1366202424246838b32166c53c457780662a642bb8a26835b05d40d686828b4b169403d81ab0eee54c403d8975036a26b24bad53100660f840c6925d0ed60d3c1a680a92bb6001c01493b9033201cc4128993230d1dde03d877712ea26dc92e81b510ba29224bac07b0eee25d4907925d036a25ec2e285770ebe1bc47a6497b944221744d3497593a2232c4b6c1b514c1232e92e885d87660c623bbc1ab00f51a0e52485771441170e1de80c5033116a62d185c28aef1eac1ef83e507c6168c3af85768b4b00cc2d287f7156e03d43fb8ab70b8a16a452e880b159916a63fb94a307be54c4a28923701fa124c7878f130d0516961ef83e50b4a54c4a2880fd00f617142d48a9e8d072a7c278c3df07ca0f8c2cc84f08b53166426a88d911fe17aa2d2c0330a6e2aea287d451246e545c2874537836a297228ac0072771143e05489f2864b0c9494044c781fe26da223c4470bd511b61d98614888f2b0c23f43f78fee5c5a192c4c1060d004e2f18012862700cc4fd41c1872a16fc2368025009a3b542098649112104d603695d30a6d03fe1d98615128901ee0198aba806b4ee491b94510b22233a019ca29038200d403d80331566530c4c2403381fe01ec01a89bd145200cc09a899b0b6642244a2809d01fa28fc0c0c3df07ca0f8c34141359452530c514813500f626f4019877712f6265cb85966112fe262c35d8a050ebe37a44ba40ff80f600d44de80330eee14ec07f853f14ee194c4bd40ff80f600d44de81c11566194c4c2407b806607043bb807b14de271403d81c1145200d45598135156200cc2d289bd07be0f941f1970b2cc229f455486bb08fa279c4688b5911b6289407f84d480f728a401a807b03020c942e683f7026229041d78129006616940b989bd065a3df4263834f15ca291418943f7806616940b98a2907be0f941f085111396238c3d588d915ca266426943258b9a00cc2d2817314520f7c1f283e1026a197c3bf850f142e238c3d588d909aa37a407f8a30830300cc3bb853f14e501ee4de8777030226c403d853b0bf106060198035137a28a429f807b13ae04d44e8970b2cc226cc4e386bb140a1d7c6f489a680f700d44de8a2900660ecc03d970b29ba2a4451980a10b522174451407b945200cc1f092a90252175c2d2877707be0f9432f89f10efe145447188d909aa26f401984c90eee0f7c1f085f722be16bc0c093891ff500d6514803307be0f943d68a3b0b9600d40b985a51352235c03d83f70a7e287450b84d509a604a43c280fd01fe1d6495489ab064a269a1fbc5cb0f5a1ba44718a290eee26c4954812913a650c451b407b8eee064c1778035147600cc2d281731352235c4658a2907be0f941f0853f088e287426a807b025203f407f8167066628b201ac9bd2e1627bc51d85cb137a28a4019877707ee282401a8a6912fe14fc2d98689149500d64f78a3b0b9628a4019877707be0f94517817512da233446888e111b600d42d98689128a26c407e89658a7e135201aca2900661ddc1f283e112f6259429f8035255125b64de8a2907be0f8c23e847f0d820274844896d218e2592517c9ef147626f451483df07c626a4466847d08fe1acc360809d211225b41c28a1ba4aa5b82504ca2907be0f8c546899721121a2404e89d108fe05d44d488cc87ef28ec4de80330eee16c4504853b0a7e0fda504ca29005a1d645b386b30b9600cc1ef83e507c20f8c26988d711ba23844d4882f0a2205d423e8129255226ca4f7c9bd00661684b858a88937b070455689bd132228bc2e587ad1452207c40e87f7006605cc2d289ef13521ba451e894912b62b6c56681c310a2286c4528a08945f28bc51449bd9452205c0bf85b30d12251407e8ae1147628a44de8033149e168c3d5877707be0f941f18a73139a14fc0ba84f0949f28a440e8ada949728a401983df07ca0f844a2838701fa3df426a88d711c226a428781750f0a26aa522c7ab0efe285a51dc1c1155926a61f283e30f5a172c3ea40338066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c4c2c0af2485195e32b86c39a3a1b0c702497f922e2fb24bdd22d29211c562de87b10e2925de053857b0836001c07d46859ace1d7c70b4361a98a165214fc71d06c20a7a263d6610d0900562f0925d0b7a005447d84c70b0d1c462da867302f2178c3d8846b0e2225a4202949e92eb06ac5f6496d92da028c0508b1c92db32ec04f8b6e922f0ecc468831891eb1fdc40280f491bf04540b548d1822602b4b9040b5816a1f0a466c7b32521223e14e8e2c907b201c71647e18ffa201c717403380664fba305c0330c15002e019800a8f87553ca3e927289071aec2414247844e0a3c123433d902e5c2a19dc6f90d760a5c4568731067a0cec8f847bd851e089c47a477b86fe561a3bbce2d0ff238ca3b7cbf117d62f645d887f90b4e5b9a38cd3890c062322381c22b077a05e43d885e301b21c3438c836b24621d4c18587a28dd30e7468f46c9818a1ef2243d5a5090d1b0e6a98cce8d0b1fec719468393921efa32bc8051c59185668e828f199d009e1e087af02f20e2401388112a021abca048f1c8c0f41fc1b545c9877a1dec3eb813b01891646a288591246d1706b1d93db0122001a2d4c287131d1696b1d920927b604542bd80a7000e18541ab80fb08350cae1d7832b183115de2df89ec8a6f0e4c32b44f18b5e4352267c3b30f5e1784342898123d9131e054800688431b6c2f087af02f2026c2dd969b08d60c9c960864d252e02c41b3822f284a10849d1449f902e495a247c81f08911216ac484a9091d11f61dd879b05d501ee3268256806700cc0d8807a837316dc0dc82e088231c0c20843258f360362088c405080e18c4192940c806700cc0888aba85d7177c175442f810a482c1f2c08100510d2690b8606835b17042474181897a1f8423596b10b224ad2088c991030206b42d2811115b606ac4e683490a6d0f8e1ca849f25e210bc01243df829248dc057c0a9015e00a21b6c6410c7e22421a0c4292bc90cfe0c6834d2a0506b6088949d15b504460da859d07c60f943d581810bce12140d689490faa05d408884f10b7254c40c6833f148e26b41aa925d0e2906b608885e90b3a06b4a98818d022e0db43df875921a206d45238a4d2b1a1504521433f836a29920d6c111036a13c2088c5e90bce16743d583df07ca0f8c0d6847d0d76172408887d5119a11fc04e8576822304442f385e90b92167423e86b3035a11d40ba8341098e2b840ba83410bd216a402480a7067e14544db433f8b3a17a419f87bf2922133c51681151d19131e4fe8a0f133e14f44f089fe86830484a9881b513e904462f385e90b92167423e86bb0f5614ec1ef83e507c61a0c04e847f119a20bc3ea83410f7e1d649278ae107be3cac26381151d0e133c0888a9a898f131c54f46838bce17a42e4859d08fa1aec0d685778ed64f6c2bb84c70ed627f454d883512f517262ce847d0d6606b423a87ab07be0f941f1894912a21f54417817508fe02743b593db0aee16a434185c9136d1a0e1ef87b7145a1d7c3788f248b531dac9c285a88aef2a945198577141d16a69ed876b02ea16742d485c9133e269c2bbc391296615da2e4c3c12a0616922d4c76b13fa26dc1c8825b277206241168113000d15de1ef83e50ebe524496f84d889e3169457089e109e217244e644f194ba278454f859d0f560f7c1f283e3139a2a240ba85bd241e1f544a28a2d11ae15da242c181090a13c22d2caad0a7a2a7a278caad09e214f43fd8a2b036a29245238121035a27d2278caad0a7a06d40d585a90b4a26b4a9884f08b53490c49281171491169655685410a7a06d405480af0a76001c54f9531031a045c521834d2c6a5ac22bbc0fd0ebe136223ec3df07ca0f8c23e882f12a20d043e044f1937614f44db44858ff6171c2ce87ab02ee0f941f184f12a620634090876b21a20d341b68355013a1d64a8187bf12921f540ba8ecb090913c60c0853b153e150c4b694af028a540c1cc84f10aee107c0da8a428aef1fec2e385350efe1f944ad894b292206d45104511812205a4afa803d005113c6a828145022a4f6c4208169012217f453944c7a92228b2236c7e50fce1dfc37989be888f089c0df41ad8d8225da00ac0c7002906060c08991035a01ec2368aad0ff6171c0d589cd295e540c1a6818d036a16741ef83e3149216a451093db241e02742238a46862716e425e8312893f013448b947d112111b64c88a0308da29740c08aad035a1eb403d85c701fa264408b94af153e27340ba84f088db06d403d442f9f7622420d6c18103590fde40694a30d921b4c50843e1813a52d21a4c5dd0d860ecc91b94510b221f5a189c55309f9063e2df818e835b2ab4570807b035606b452e94af13990bae21787f50e1620aa0d6c033036a06a455389e11381063e2ef888e8303264403d85a5031e0604a2885c507be0f941f080fd0226045c083868314f2135446b88e10a2204a41fd81ab136506062d2818f28a203f408b9237013a060454f418f831e06b4175807b0b8a1ddc1ef83e3036a291c1898175069217ac3b788ff13ea1fbc1c88d0508fd0d264d687f70ff620145328f0b14ad0c4e2e287ab0dd2285c47f877f0bd606ac3e142eb80f606b4b909531031e1ddc3d582eb0eee2a242e29721013a1eac1ef83e507c20f8c23f88cd11a21fbc47087d511b623fc24f817509a617ac09487590ebe) (ReplayFast.packedGroup 6 0xb0609f8028838f0e4407e8107058200a40e380a704a50f864cb89ad07c219dc1c887f71efa2344a9885e90356118c4bc85bf28a248dca31840f020e029c6d083db0052058c0af81550a6a01cc1ea497997fe20145fc483190622ff44028c0290631fec3ff8bfa8cef15dc41a81ab0bcf30043fd8bfe896f04fc083816a87c326b41f08463ac7648fc1c8920928ae0454199884127b615ec2bc80a7005205240b3806d0a7220c477a43e1835626b48ea89972a6223441f09237038215dca3180a717be54c40d58be703562fe4a288107005206ac2318bb68907156c4d94463a8a2041c14b859b035630042e386f90642257c4b0883b108a10a439985eb25661a0429d82ef0bfa118a1f0c1ab132e2ffc0d591d5132e2f7c4d695310356265c5f381ab132e2edc0d58997178626a44d6883523aa54c481f81ab132e0deca488951105e2fe414b88ad0e6a1bcc34084b70ade15b42f3848307c200c225bc997135a06ac8ea9531207e26a441a8bf92922254c4228951105e0dec2ed84f5256614ec177841f0cee0274053848109060fbc2348463096e2d342fe46778cee1e442ed960f076a1ec41c881772e4225e49d4857b2c620dacb0e95e4935306ac4cb8bff0356265c4db89a9176d26de0d58c00935326b4a9881ab132e2f9c0d589971786265c1d589a8936700a42fe94c893634d540a495b8935b06ac0da8997179d26ae0d581b5179d26a62e3949109ea252429d854323c211b417749a7876630624cbc9971312267ea8183572a0a0514063841b13e649b2255c3910955266ea818357028a576c1fd4997a95e4c424b6c50f03e2207443d89911c55223e328945d05b921ee0f8850f0b7e21ec447896d2e364d8c5cf81ab18e125b628781f110f6223c4b6898fa8a225d61ed85d302c6287a4b6c97501e921d61568874921f56a4049836b01e24ea444888a98c22243a447c1f10a1e207443d89751c5521ee0f885bf0a1e1ebc1d989452a2e1ba62f092ff1209143e374850f2b1d1e1e40c89f88a1f07c44c787870ae200d491b83950bae05e42d887af2826143c4c095a92b465aec04a8595293a188c13d932d27563dc23c3d58f13ee07c23a9d675293d136626c88908ae30ef42b846d180320aba005c00b10f50f2623592c107911856056802886471b84368805c83e338c4191861503e21d4c3c3832303e2333c14d8e2c907b0cdc4754777876e52c20f8c1f1070a266c30a832303e21ddc3c3c81f27aa31d23bbc8a90e9e1e1c3bb81a317060a5c59747779152519ca9882bb0d0a1bc404084c781ce3ed20f8c1f11b8e1ddc0d7883c83e3131c30a81f10646223c6e346159c560c8c4c7896d0c2a265c1c3899b90fe31d24b6c96d1c55265e92c899692db25b44c74997835606c4579499183622e124b6c9750e9e31d2454cc1b052e31ca14fc22b053d1e1e5d8829717d51d4e6e38299199d0c2e18587532d551dde92c84c6818b0ef4115839113121b0c2e180c5000e59248f646c38276041c45444c7ab0a0c8a17ac2f512b907c615d898900321c3c06781f107f2536a15fd217057d0c8e1918e30897318443c3433d80d20542191c33d09720c8a19ed2590679123eaf983da867b131c361848f0b5e50cc19184b9098e123c2d786c302f2175c1d992a92c7a0cf409d87770ede002423593270b2a157c13d932d275625c2176c6f9044e0bb44a4476f8ac65222247c323091e12e426386c3103e0c8c0bf83b3218e512ca6e80bb12da1a14378900a891f0c8c24784b983462fb2247ce2d098e1b0ca9a80c1064605fc24787771c66381419d8d1c891f0ecc2eb88170cbe37a4a80944b0e961a142fc95f32c9a0e1405d896d20150c8e26386c30ede0c8c5c28177298654c4a33838727e2123c3bb887f01fa16bc2e9846b264e188c29d80090b2a12e4633803118610c8e5c284c70d861dbc92c94c32a62519c24787770d0a4fc40838113070e21fc247908928ce16cca9881770762174c1358623271200243508323017208c404a836b0b2a1d5413d4323aa621bc42ff8323226e444c0b1815f118a0bbc21f93008edf131c361876f132e0cf45c293f1020e4224a3395310b5e174ca1d846b0c461ddc3ec80092756510a3b7c4c70d8626444cb8b85098e1b0c1f49089013a50ec3b78e331c5a173c70286bb003a34724cbc68917092646a618b848d87371c3619259132120f60d48af283e307c415d46e99322371a361cdc7035e371c36184c7107a2e14374899183522fb2374c6e92862519ca5c80150eae1fdc2af86851322273c4cc8997063a36624ccc5b313120e4415d91cb002e27ca4c8c5a30b4e37e241ec4c7006e2e122a7c54f26151f863ec87c289b31d6426c46c3ab1e20f436187e11b8a1fe46e546c3907a131c41189912e161b0a4c8c83d098e16cc4c491d507220aec4bc8dc72396005c04e81a913e61dba41ec991107a371a4c8c9911b8e06a45f68a130d85265e6718d591aa632624c8c9891b8e06a45038bec898f38ac0d58bed131e0f0c92c84c6931f263c71546e987421ba24c7c1b51b8d262e1e0831913130e444c4489589fe04463d885e312120442263cdc7098e38aa428c85126ae22524bfc7f70df206fa263c1b1098e2e1232bc08708cd131e0d58bed035625fc32b84c7002a1b0a32bc3b30cae208492946578766178c9dc963d0276)) (q (ReplayFast.packedGroup 6 0x4f6421c8fa495431764160853894bb08bc1b3964a84b3206c1ed8a5d04b120fe16094fe901b206c4ed4673869e20fa155c2ab021651a20dcc80d08223c7405f8673037129f62ad8aa0804f009c4674025872a16fca5480248da705e446783c11e3a02fcac88a7c84db1b4c3bc426584ca09b2551c3a11c312276414889c95430cd48e4411980fe5392084c109023200a254fc5bf2412527444ed4a3273a53c2238c47111392a7614b81be9537107c991863295334d848f183a4952b1b04a50958112a12a4e25295888b4f4eac13d42fb8df20bea06bc5a70d760cec06b94349397277c4e580f4952326342594a8f903e431a3a0c7410e864bdc99144fd8b5a13f2440c351046256a22b3c0a30d7e159c440401d803a159e2b394348aaf155cb004a8d87261b8432082769517459c8c784411f5d1d9e1c986e1081113362768767099a423c28591148fc73e2c3ef87e29513119c337845e8b0f169c2c34a878bca264a535ca6b172d15d62ba8512950b2e543fd8b96852b0a545904a81998a388a53ec673090d29e65fc8321176d1ba63d785bf2a2e1ba4a28484d909a35fa53bd361178d0c961028325105529d635f8dd694cb1794b7c4a6394c62992539cbab0d822fea0fdc1ef0441000e00181fa94df35d4a508c9e94db1fdc92b8a038bca280caac880b1c8529ae3ff8b9088db0e9c236440b8f5e176451992c10b2a0e3c1b384271ee1096640d838908161b6c12c8255256208543a24a698d7e5042533c6c11c89299672188051c8d298e3ff87fb1c8129861d587ad17e5297e05180a1164529761ac91e4915716fc4554a5bacc2300252bc6bb0d7e2eba529d33f124d2926b4e956a94870304b3745538ff233ba0c0c55303010cee3fc833a93e7044c4f9448b8b16122a2c3c807149113e6521858685a74eac27c42c585a60b12088c1790221237e19988de8d6b0e2c35a44ab8716522a1efc335095509c61488270827f04fc1ef49098f66242230bc7ff0c2d2816502958a91eb16cc311444d8e4223d209ac44d0269293e1158f2c84cb1eb4132434586e20d12245c57d09150c7e127831e88b716dc22d42b3872a0aca526c3930db609da525c39d073e2eda4e3c39d07420e7c5dd440f8bb2271a1c7c38f03be103a524c6bb2e3d291e6c094a119451cc635f87308e0b0dc4382473185221cc2522ccd90d76337a2c3c58719f60a6c6444587852e0a3c656442da3da0d64216858694870a741498299191d00960f0804b008e0092519c5d9146650a227cd33f09f11fb61d8822b068257943f6965283f708ac0fd4a418cde14ba328c041007e1944b2744138086104a51fc385291d28f6096942104a928ee1b6869a94732fe43ff8c00944f289c29a4a0988461a7239bc2c114111aa6354866b0e6e1c7a20ec6690839275e15b96d0855b0cdc11141fb83f60ab4310836a8b5308ac1c289d6855b0ab40fe85a8946f07b40b84a338f5e16dc95041ff9e6207fc4d7c14b135d1eee3d887ba946318fcb654423884619b429a4a2f8af24eb2516c5db2c1d28ae232845f0c864b4a514c29718fd1a8e30886a2944f130c3cf44fb808600fc27d488f839e223a510c19d144128962ec84b111da4c6429c4a2381124db2510ce7113db088c4f6821a943b088c10d8645124d074e0e9821e93af48f44eb825494374494893843f2215285e213866b2c55284e1158385287e48f22c7c60d21a516362c7858c8fdb12a43f64729a65e284c8cd87292349284e392872b233928469e781368d571aacab5406fa66e01bc33b4a0f84b2192c129458d8b1a5c041b54a0b8d2a5c12504c55b0cf5281e222843f1f3d2816502880b10123902502cdd5100a376a501cddd0ffe375222ec45d00861192500c5db28f105ee0bd826a93ff15ecabe49fd8bb218243858521274127ee14e8293183d27de337853493eb0e6c1ce8cf293df0a4c59943258bb60c92231c46317fd27b6322869a93cf36dc0508b5c93af011c98549b18ab626c24e9c04311dd1286250851c90fb46cc8ac90f7236a41ec43e8fb882f705ecb4b49d1808601340b449cd88ca117c32184128c7b1ec4115863c83230e440148615022606424e5c035105527261c891ca938f23b429c49b3829204fc4d949b1883e26c2231c46317cd271614e82931769270614e82931a5126fe0e791d8937b35246ed875f1b7d26eeae482529367185491b49a993522ad24d6c57b255d0c4ea8a9345062526a6a3790d08d6b0d7cabd42c580060b1233fd4f90d6a2b5c8af44a7860e131448f95e4885b15f493d41f9885a07e433f41d18986129a056c0ad03a204da4cbc0a705811fc6261936a858305241604615814e18523cbce111be60fc4712479186b258f40de465d8b32166c5eb44258ab610921f0c029053f0524a3241c7835606c44cb8af9038e0f843fb94591359071e0e3839107c226b4a2c887f114a0a7c45288470bfe0ec44c4822b02ee514491b865d020e05540b194c1014e00a433bc4290a690a7e2f2829f1041118e3af8bc2838f265c1c883e108c608ac0d589ad108e22942bb8bff136e06ac1c8818d17ce171c0d58bc3178e1d7ca48837b09ea25244a7853b0a8647843f881c705dd118e11585db077e1c3406c960f0f221e5cad58287081208ba0e3c98907220e9c15187e50efe10940e391cb031215ec2bc80a70a66) (q (ReplayFast.packedGroup 6 0x4ec36480068b870ef42e187d7020e1b0c2c18aa88fc7004c3a881b50fc652bca8283431b7632cc68089811aa6377a3f1c01310f6171429e925900aa1f8c27a8e468fc7004c3a8887b0a7a5144a8b8981020e0fec0ab815307a91d4600a80128c2f06bc5be459f8a1e009c0f840138362496430b87e30b3e004c5b68b2d10ae354c0138b7e8c2f06c42cf89e113862b1401388e28b3f004c05d859f0fc606c440a8b6d1702215c05194af15862de45bd9259165a354c5bf966b1036237c3d0901c8b3f06c42cf86171589167e00988150ea259ac1d985c50bc21f5c094859e8ea314f456085e124021d42465c31d1545185ea578b848b3f14f42f588fd11c23cd42bac8df172d004e0d380130ad6167c2cc94bd167e2c6c42b94af004e59f45bc8b8114de496446588f72cd62d2a009c1b10aea27840098b7910ae17140138b7f0c2e2c6c181966116f5004e2ba89e11386278400988e383e217140d38b4309ea2e52009c013158915d64718b8110ae52bc5bc8617163652bc5bc83b30b8e069c59f85e124b259ac3eb8b2d169604a49b0878512b6257453088390ae92b0ea578b790c2e52bc5bc880d24b22cb2471cac5295e270c564966b295e59f40f883b3172e496402a85e10fae04a446f8f3511c620e44a5895d29222b0c5a84ac9958a52bc5c2966b0b8a2b14a578ac924b201545658acd292225248f0832126c22c9a566cb93101a2cda565c4f517312b2656294af076605e40d387af0b760e2492c85e110ba11ac90c8595001e09ec3aa861f26e92b1e0da8b5e958b06d45ae4ac3970e4d845cc4857836206d45ab47518b8a215c3a841a785622afc0d34751836a1d420d3c1a713552b060d881b516c10bd617a936091bf1e145a741a785622afc0d347e383622c6a0d3c6cb022a5c84904857d0af2483c91f83330562179442381a72baa14146c287e311be059cae58564957f496402a4a4586665342513ca451981276e92c8bce9387185c5c2498b999e14f46634805809251ba02cc059276a552a091c123145e4ca23f1d3db241e568cb5d81508fbf056c9dc4789972220145ca417b8bb211ac0bd462d9f161f8c3ef862d0f1124b6855850d22f520ce2df88b9112120c65138530901b171441996188f4f184430687a6896b1ec42ef84b487572fe44058bce834f262c1d581a7101a07c20d3c3ab131601545f681a710622e142f289db2d220ccc60c483197da069ca2b8b848757262c49e8055157e0eac0d58055038e2eb449e80552ce61ffc2f38d5317fd1ffea2b8692875706ac19981c710620eaca688979036224b21d5d6c707561ffc0d88afc875706c41d548319062515c0e38bff1aa62eb2418c7f70666515c4e18830925b2bac6a98afa87572bac57e8af7075624b255fc1ab00aa2f7c9078692957b06c457d4809979e20245ff4243813a090a17dc6bd06fe0bea55dcf87269d111e37c844694df167c2cc8b7a931701544d5493d80aa06ac5db49178b3a0c0a465c59f0b322cb242bc83326c101560da805519ce59a467e47fba6c233b230dc6192d9112e64028d74889b29bc6af405580aa11340da84b90fee431c6a444b9889a015425c898b157512e602a8abb089a06d402a81c7122e35346a1950b097206c459c46058f0a34f225cd1d5024236c40908d410a7a17acb3588fd2c6e34d2226c0550972181455d87f7036a1794b8b8d470ffe11346a680351a95181602a8abb09721fdc02a87fb2cc20e1cb0f86af0c0a51444c08155128512e602a8abb127a2af42f183c10f6201540da8179006a48049dc961102762afca9883870b4a1bc41b5827d0d7212e442e88cb022618e4b9091a9007a215c19b861a957f352c6498d53002a34fa55ec7fb127a2af402a8aba8eab1d5413e4abd8bca5c5c2678820927b015449e8abb83622d0a51bc60d24cd24f63fd83b3070e24f4a28881b13f248dcb26801702aa17ea49ec7fb00aa00544d3833710ad03fe0ac815f01fd215e6038c391aa630b238ac38710ae1c52447cd770ffe35c23fdc055036a3522357cd770ff635d22d2c8cf0bc60f04ac886af239a562202ac0550782476c49e81b50b4915a62b4811d07160cd444745a58b4a4c3a49ec0550782476c02a81b5127a06c42f289e116ba178c1e09457071a480451b493d927a0152523c28f052e335a496c291125901560da81b12cd2015230bc53d16f901562f280551326515c5ae405596ba37742d285c7022a55bc2bc920128ae483c90685e5104a0e340c680550a1e3c5c30b85ea80ab4f6c9078115071a06340c98505028a540ca82899f06ae4e0408f88bf008e30248618f9920da426c88b805518960fc4624461791fa23fc8f0894b26c2291c6bc42d187660b422a6c6bd0c2d0a5614a93a083033b2c00481810a9924b62e386f90d7e24b2202c8031aed0a56383846b12120d9c0f284052cd90a36146829484870dc4146824286430c846d19361170529ee01e9348946f0bac41596b30da522c60d88b9486230c44a2d48938de64d422e7c5cf02621e1453d42bd8aaa28da11cc2a306ee22c411c8893057906962da81a484731eac45788b10cca252c11c4ab9897209ea559c13d2dc52ac61bd875f0b462ac425d853f292d2ac63af95c6955f281c7d64aad80e212c2555c34f17792aa61a780fa954f00440068150940f281c5454aa59f5e) (ReplayFast.packedGroup 6 0x14ec89e846f066e022443f816f176e04fc2b38bde88b70e2447e91e12902116a1f6c1ab17850fae009869285a7004c17781ab034e0b4c2a1839700260fac5ff8bc309ea171c52d43eb834e0b4c1cb84df0026150c2cc8bff17f22f0ca4889170d7a25442b7856d105e00c432d80fd21762f7a169c1ab072e137ca2880fd246e0274169801307d659f45ef43eb872e137c2a183870b32136c1cb801307da0faa270c4291541136e2f288ab0aca136a26fc0130d95136e4089198896b06ac55e447d83565b1a237c01317490fae6008bf907d62eda22dcbb707db21fc5d243a3980229dc5f6439b9b7e0fc46d54397836a004c1b4c1ab179d0d260d58bd086831b0453a433f88fa2092193c14b24090bfe0098bfe85a7166c1f88543055623fc2f5856f0ada0fb2155c7ef11b215ca13ec34903f70e6cb2841e58d7a38520dcc5db03721ec40bb855521a22ad49438407268a11bc41f41db865e07ea0dcc395111506ce3af949125be136a0b6c3ad0752340209ed19b22ce11ec802411b827a0aaa088d0db05a623b205fc149068101460be827c8027069c00980bf02da54c442e80bb03b6044408d8401010e01440dc8466822302fc0d9816d002654c442e811b295e167c0d380bb03b6009cae889f103ca56840888b8c83cb02ec8e88ffb201a141c80141db82da06cc00980bf2a6202ec3ef8b8c82db06cc1e085e30f62004c0bc81a702da4bb444381db067e16e490088cf2c7a1dac18c91cd2b42031c0249347021e162c4b489672c89076e0d983c102da221c97681a7072e233c06883c12a060f043d881792772574409d83a282db1794009925909f205b4a4e8368837305c410a81b882db02fc05d925909f205b20dcc40109fe076c0284181843e0ce20b6d1d11fc104469a3959b09fd02fe0d983c10bc61ec40098179034e16d405f80272ba2241c08884b51212598442e85a52d9e046ca80836b07a205b427f817124c600f4af6416d817e06cc0bc85e300262424483950107821ec40d395d10b6a12d4b6785a506d60f44b08846b022200543ef856113e212b42da8631143a527c31f85e50cfe2c2205fc013002a05e40c080130b6a06cc1e085e30f6205e40d385e5120e044425a890900aa13040dc8397064e0bac0f2882b017e1c5c38892710f4609340a182ff02d907963d889290746527c3cc81e486d320ac898432782f216d425a89070782178c2b095f309be138438d882b09f2441c83682b9228106e60d98013034e06e49dc83272b12116c0bc85b5096a130448383c10bc61ec40a18141281a0e8c06387c903da2252193c1790bc624240888326837306cc4838013037213e40bc85b5096a178c484811107821f7c46785612be6033419395891cc64ee41e085e30bca050cace95a1245e088c1b48b08864f11ac31886df064d0e8eb5986b92ccd0d8e0a196c483731b640dc427d8b6a165423781a48367004c0d9827d2a6252bc4c8427d802606cc2878555097a05141a081a72a0a031c0f6814f02d205ac4cd8085067106ce13e81b3002654c4a4e966b0a0a1e842f28825036a21348da432185460c74179428d8fae0a8c18e88b684fb06cc0099531036a37720d9c1b104fa06cc5628b9706420d8c4ad894b051a22c2190c50510360e247be88df0f4246d213ec1b1164606c413e9311002606cc0d38b4306ee0c842ce851116d2158434183a3129114462e285410bd623f41d1d1e106c74d84b358b4e864359f45ca427d83622e5a0b6c3630236101c0b689228367004c2f2827d03665274a9886ed104e0c841d181b519590e8e37683211c1a46ac0da86c11bad0c868d581b5064232a435d8cb0864346ac35f91ab036a1af46dc41b38362496402a85e1240209f405d8505172e1eb40d98b7316422ccc6d1927906ee0e8c19082270f0a0a8c4ad834b0f4239a20d9cb9704fa496402a85e1240206cc59183770ace2cd20d9c0550b8a2c645958b4905361be411381b3037e290c5aa427d802a06c413e85c5158a0ecc2f092592cd647b45a98b171b462c9c06084478536111a13ec1b105c6004c2da8179034e178492c8909158a0ecc42e800f0022101c13e85110f5e0e241b582350d5a471a288cb9717222c8c5ca854d1669133e85991970a124612184d151047a43fa146cb7529422c8a0d9c36f119606cc146418786de232a009c013030e00d44f08015061240fc43d85c524b238946ff84cf12a6211468a85eb1aa6262a267d4a1198d0c260098187002a4ee409488cf018257441e089e1006a1ec40bc81a724b201542d2887b0b8a14f42678511070e59841b583092b121bcc27a853d0b8a166470885eb11fa240c444883b19b60a3c9a887310746368a288c53d0b8a16642f282eb0efe3cd441c89010bd5133e29e85c500aa13d46974187899e1d440c385111c4a37fc6a98cc68a23133c92c8751030e004c288861d0d9252bc43d46c99916343468b94a1129259ac8f087fa8c3b06d467b45119c52332c7018d531a31133e00987e30b8e496402a8187099e21eca579505028a267c00881130c3a144429d84f5036a376a361c0110226144430e44cf80aa59ac29e85c70b3217ac27a88fd23c24d846d2418780261d444c09505246e0e542df95a9012a514408395170f5e05e40d385e50bc2133c1fd88b91066061c44e94f10e72436a2e1d25d0b86)))) (q (q (ReplayFast.packedGroup 6 0x52746de81911b8506c602a84f9056213240d886ed1b7232c41a089bd0de244e20d8c013099213e40e0898103622f4c6808dd31b7623d40618daf07e240c20d8c0270323203c54f40558026048402a8191036238a4a618e1c8363004c09094510b7e518c70f881d2879064600981211b7a3704a2a8dc280ab01540c8945128c606ac40e89748357004c71e419182da530c723416d802638ea02ac0551bb6004c0b68bcd28aa2f4a0b6d45101fa48dc04e85cd004e23d4177853f28aa360c680816d1b7604c406185a107e2065c155886280ab004c0908391056201546e88db91f0623d46d6938901db26f4378849080ab048491b94510b7e027405380fd020e064401381470b7e1ebc25d850502ee23d42e981cb05de36ec1f8853f0b42135446e882f18a611fc19781f508d20d8418a40279b9e004e0da81b1085a009c009805505a21b2a02ac30b085a03b40d58027002604845f381ab004e16743db8013038e07c42e2853d0bd623f48f080551b0a0e8a076c0ed03fa2e5407680270026096421641fd83fa0c2c18141fd804e004c2bb840481db03b40fe834916be12d401380130e9e2c4a1a4c027002604848ea81c7207e21ec1a48369061606ac0138bfb17722fa44064349804e004c0e3887b23aa048481f8dd706922fbc1ec880d19fd07f621681fd0d96009c00982d18e9e2c420fec42d01da514491b81ab004e004ca988107038e18540fe83b1018a08ac2ff913d2caa058c06783d483fb0b44a98951710ba009c00981c70356171c0fe913d0bd623f48f08a78885b2d74202c1ab06162f3a1ecc027018a004a076c0ed061601544db43ab88d64cd21cfc785178d07f62cd865d2a622f22001c22b076e233491881fd00060a1c12a4369804e004c02a8a6481db2e5c02ac05501da26aa02ac055157d0a2e13581010e3a0a2a185c027049a004a168c02723aa004a02ac2d100aa03b401a89aa85670cbc5598615028e53da02ac2b306f6015415880ed05a206d41c8818d004e071c28785c50b3a3c5c4de94370f7d0b460769310856701540da80ed069206c41268ac681db26e40768055049a03b402a874f03622c42076c0550d9654c41da8027038e07c42e28303035644f45f384f523b62f0a02ac013004f0acc0d5802701da0eac536805485670acc168945706150ace15980270a890c2e159830a85a30b44159c1b5004e0acc1b4430b804e03b42028d4885a3009c543428b86160a2a013c1ab08920f64013839f0fee28e4168842c88930f64522802687b30e7c0d58979004e0e0c07687f707b1009e3fb8027070a06ac0768bc307b35ad402a402787b206ac1cf80ed1786009c44743d9873e03b425c439f873e06ac22480ed07b201543ff444983560e7c0768bc30ec201521cfd66101da0e7c0d583d900aa179a1ecc3830fee4fe21cfd66101da1aba159c0ed0fee579c02a40ed8bca0acc07683d9073d0fb608381790bc20fec4f9899f012a22e21ecc3ed0fee0e2407682b307b20ecc0d58a38885b06c453543ed81da0acc531424d87da041c4f9824d002e18521f6c98906320d5c1c8818912ee472a126c5e10226041c4f98307085903b612680ed02ee0acc15887f70bca264c0da81ab0b7e53c4a5189f9293a48dc3238779012a4b042f08bce849b03b41c387f7031a06ac224817705620fb42df94f1294648dcb8d86470ef209341cb83b317490fb607687f703560accb8b85e681db0acc2a2856105621fdc07683ed03622c8a1f6d6e127aa0d641f640ed81da15841c487f71efa06c40d58237017617a41598b750146159c34983b3295e59342f08b850f4257cc46f90128acf0e2457e964d066e2c52076c7f70ac203b4b3e8aed116a556c1e44561856606c45424545836215122a6d505133e051436143c98b761784b3b83c88a8b2d744018b96895715d45c24411a0ae4094286904a85670acc3fb85e5082228142a28a55036212aa2a2c2b3082206ac1d544ab9722202c5ae441185661fdc2089717137206c43c4441193720acc0d58978856759843fb8f0b0956104415887f70bbe182457694f105665274a8444ab8fee06ac25545438f5a1eac72345418582513401444b9897235c226dc4db1bb91446003819a89573c2c4044109803e0cd408484aa834b131439b405180a206920d9c5a303650bd63c282f485f71fe417d40d78ff2035a26fc5a312e5136e282884c86173b24185447d88fa4b520fdc36f03f50e7e501965c82db0e7c0b644a7870e4c0a237c93d19c903e607c8754804710dc01143138b720c4a236c179094d116e2ec89b087db0e4cb60430b86be0c2a1f5c63b0a890e5e3d988ba802706ac00942ff8d8e0012169c53b140d004e1cb80132a620faa0d3c5fd23ea00a20c7c55502e1004e0d58013175a004c0c781ab17cd063e00981a705a6063c17f845b09be0fb41819491129247840d58397070e004c6c28bc708da50b4600446d8b8e156c236445b831e004c0d381f10b8a14f418184f507d90c0e0d58bfe85ff06ac0098bf900260e5c26f82ff0b320b4c1c3818f0606156c5d2833710fe12dc5db845b24250c0e0f8913d0b8a0c0a17fc18f05fd116e92e92430152120a0c7c3970026063cb8d81ab1749063e009818f03562fe21bbca0d09ad063e0d581a700260e5c16984df07da0ddc0c783890b3230042e3845b0bd6) (ReplayFast.packedGroup 6 0x14e02a800b01d2048415887b70de226f4282812f00a600dc3d084db0195014e0978055001603a467e80c3006e37740298d7e825f015407491d502420ac43db86f1137a0aec6db8c51065e47dca768563270a0e6c8b6412585621edc0e540e98016009c0099531056201543db86f100fe0e1c2828d8501d250b43d0807d019503a628296610f4201f489f40cb81be0394073905d203207d47df407d80265afa029c3a902ea0dec3d5813105461e141d294bb10c6219c432834b111a226c13380ca8017002c074805300aa34a4a988d1529864fc407e8d310ff212ec018853f11ea341a029ccfd001703a4005805317f201f4844809d298654c402a82971802172c0978be680fb2fe48ea805506f601f42e5855317bd01f6a618c0080a72f3c005c0e9038654c402a800b1c424fc407e84bb04de275450a80308017015400593f1020e422404e94c32a62173414b8125015e014c0978e270ff201f2097c75f0b4608a40978cdc8453089cb404125a7e203f4a619531018617340ba837b0452096437c85530ff22a7465c83470249002ea9891d500163884137d3f101fa422404e8387018612ec3af85a31c1a23d46f7853f07e200c4b3287f710c63df41d28da280170aec0299089014e47549f88107022603f404e94c32a62030c2e6837b0452096437c85530ff252ec0058d910ac60cb40d34259a98654c471342298b9a04bc70986bb156223d417741c3818603a402a87b70386157c090876b09f24c9c37695d5045240dc65686c11b6908a627c87b70dda575481b81fd8d7a1aec65441c381d201543db82b1137a1bc40e184f9225907d60339336838736fc6ea81c18b660e448e580fd23aa36dc35d8ab1037f23d46d5412f83861fe44bd40e980aa004c3db8dcf00ae0ed44728c7880ab01540749413025d06ee0099686836b06a45ff412f825e01565ff81a900a904be02a812f03522eda0d8c0131a4504be2df805501d204bc9b1829303525144083949d072a3e0c1b782b10fee061c5f38bf9178e12ecb0c895b12c6236445989dd06362e940d88025175a53b4b4a80af17bd06c6a4e8be728a203f41ca8f83013a475415d8bdf028e020400e85a102de1acc29d8376825f015407481a928aa3002074c0132d0e015602a80e9025e06c4a1d816c83635c6c0d8943b002630720d8d43b00265144083838710363df428292372cfa15dcb5d81512e362e8440d967d0aee16fc1c395a72e363df406180130fb61414ada87a1204e04c4620412f81d2015409781b1036a34bc09781b12e160154074812f036206d45ff81b101d21fdc02a812f036a47542e580c31c82111c66d41b58b7a251408392432a621f6c28281770f5e07020d8c0e9025e015400981911a46004c8ea87f717ea004c2e580c31c6a111c669412f81d204bc0cb8d2f01d204bc0cb8bff00aa03a40978197070e030c0d88f7d1c825bdc6d241b180aa03a4097819721120274a9887f7036206d47118cc91c021afc00e41b58fee3844720969519b506c63fb9089013a0aec029807d1c81065e40e898e825f004c0748055025e38dc5fb8d250df2030ca5d8d9f065631ea097c0132a62348c0098bf500263824009817501ea1fdca2880fd246e02742e587ad01da12ec2d08e3529ae00744ad86b311b206d43e840ed8026386a074c0550b961414074925d23aa03b4013812b19625c2c3fb849d19fe089c1478bd1018606fc379846b11ea174c3f0412b90322ada076d1d524ba16f43ed817701da23d4993970b0abe1fdc3e1882300125cac0e040ed802613e45e68cf9195602e46e680c3044e25fa074c013056203a40958dd10b66513c0098dd11b72370447a8dad0e3203b2095d413004d03a602a81b11bb6527491b80e929460ac4a7887db2a124d2c6ea8cfd0df20a5c89540e9813a172c3fb8bcf075a375467e80c329ae25844348197025e375467e807d91ea002e06186f92976030c1d685cb29ae1be414b895f12c22a7417787f3111a20ec43481bb045203a41378733032e01f49bc812b001506c600985cb0f5a2f346e88db319f202e46e68175075a5274a2881b10fee0a5c6de80fd12b62584a2484bb0b4223643e986b3036b11dc26c41b1802602e46e687f729ad015602a81b50362391c92185bd128a041ca98850502ee1ebcb3e81c1035506c61c39461036106d60098055056206d46e88ddf296e475427c849d039726f40e3c6f1225906d600980550b7a14140bb87af072a06d46e9949d1f06514405481070f0e004c6e981c188d6174c2ca85a70fb106d600994551b9d06c600994c31c750646009972e8173004c07a4055802601540c881b1017259840da40b9870e05dc3d7923728a2545c40d971b017253c47be809301e20dac1da943b002631f20d8c0130362004c0e094131ba5070601b80268323004c0c888350aee06d6a1d8e3e8323004c0c881b19ba200dc6ef4191802650e44908dd280ab0ac402a81912a6206d40d881c11c5106c60099531036223e470f41b5802654c415881b50dda070471f8c0319be34cc70a8e4521121afc06188f52baa4e2417783f1208d070600986ed2a62530cae18e0b17ee349466a86f100fe030c05190172baa416a0dad531056206c447c81aa8363204454f419180aa13e40d8819117a2370467f86ed1b7232c43b580c30682575481b41918026)) (q (ReplayFast.packedGroup 6 0x4c6ce412f8ad608e208fc013004e002c0d4972882370a6436080a3068a528202cc01319a5014e41580b8806b0a740c3402b80262fd2005c00b00a6519c673805328ce002c0158689298600d45e18d7700b250ec6b84059aa6235942d180c306760bec6af91d5193d00d60299467001600d46ba40558bf20584aff403580a6065c015c05328ce002c08f9431005600d43db80592a4e35dc2e58605292626644ad894b002a113201ac50500a6047ca18800b00561e84a338059073a0a4c6bb8d751a7a172c302811b1ae2200437c948112be258c44688b31332327c113837104e21c147788264805750c42d994670f6200d49dc88cf0782105cb08824d027613e4482801511ea00ac08986ed0c7227c446490e3223e4e0402486691f260154888411f80a6519c005805901ff06a45e1405980a6002ca338d4880af58e43df40538026348c005805700b20ecc02940598026002c02b966b00b203fc3db8993023e483c1268cd31aa6382208fc0130f6e264c69d8d6f2dba351414983751545016607f800b00ae0f0408f91db2cc254c412697170fee016208fc01300ae0f042f188cf277203fc3db850502ee04bc1c6920f27b648fc2e0938126661694175811f090e47347c3866d0cf21b4cb4595fd105657ccb5b862d18b104be009800b1ad503fe009800b025d015e00580ff01d200c402b801306660f6c3fb8bf50026030c6ce8a991c7904be01894571c7503fe6c280e9802602ceb43802680b3004c3db8c9b00fe35a41138d532d4e5a146ad4057801606ec01383b500a7476c018c0131ad5008e0098a828017008c018805300161d5c2af8d148047014c1f4800b00a61324011875f01660ac43db86f100ae00c4a18805880af1a24a1893b9119e584420b813b09f2005447a830713e21c64015811311924e0402b4059a9222524698963719e500c6005802300a6016407f803101d216cc09740e98fee512c074412fa8624b0c2af82931c4e061c6cb4037998a1af435d8cb88063008c07f80b30016014ca1883e9097616cc961853b00620a4ca488951110a0e7470389b5006e329a07fc00b00a603fc2d98689086236fa07fc00b00a650c434485050046016426d87a101fd04961a695a681ff0ac43db84c90de21d7c8d840e98ffa389a02cc68928621edc15888cf0782584420b824d09f2005447a831913e200ac08988c9013a4e04023804900b203a46df8dff1c42331c4038a9481d3157c0b884ff0672255c10f40598f6e0ac4264875f0de2015e7ca90e52242444c3348055886e0162029c0131a46008c3db800b0a0a01541e1805313262094149966b0f4201f48a1405380aa014c011800b2cf6004c9dc812907860ac4ae896dd07820dec3db89dd115e1f74175877f10aa367202ac013004601543db800b0562141401395310de201fcb3587a100fa269c89f80ff01ce3efa02ac0132daa014e00980230f6e015c009802306f61edc3d5800b0562574407a80e90fee1c54a9886f100fe014c12695c30dda4b1c7b389492e2a4f7a029c01301ea1fdc6c98d53049a3292011c0231a5e002c02986892862008c01a811b19fa0dbc69889c119e634a418e88011545014e0098d230047002c02a8023024a0a4ca1880531b4a0fa40c3405380aa014c7238125801600540059451020e046c91b949d072a1ebc2d985d70a0a05dc4cc89812b52246404a8595106622a413d402380aa002c34480231bb6046e40c89d88047002c02a94310d12014c26d85050f42175c1588ddb28a2527491b95170236041c05491d50ede02bc0038511004a13e41f1909900e201cc03390c1222a439c89180231f2d046e00594310a0a1e8434484db28a2266427c8981123240f40a980db1f2d014e005805502360a4c9dc88cf13c6030409480352862014c6d2839d03f622bc44487dd10aa1dfcac4889319b5046e01a86891bb502ce126800a80ab004c00580b300aa38ec00587af0b7e5144a4e92372a2e04943fb811a824b004c00583c301d20dbc1588505025e049403e96dd13ba22bc8f081ab0b96524a092d45101fa48dca4e83950f5e0dbc15881770772050ca8385fb00e2260436c967f11321d64a84907f26620dac18a82a106360492097c01328a203f4a4e85bf078603a4149836f0562141452687592a1209f49988d9d002648dc1dc82b318f1049615f89dc81d3004c4e540b3801603a4059411b87da53c2074c0131c76093400a9451072a16fcad380270766206c4a1815507ad02ce009800b01ea53ec02a80b2819748dc1ca85bf02ee243a059c6e900ad015600980351c75014e3fb89d8806f03f415a82430315002e0058055006e032c0298c01176e1ff40598be70abe048407440b380a600dc60085cb00aa002c3fe80cb0b66271c25d875f0b4652444a4894f23c2236c3f386f311ea174c9618bd50a76134c26b83f101fa2f7cadd88c8806f032c01b805301960154059855f0242194c3fb8bb701d32eb46a9932717bd02ce029800b138a032c02a850517f2292c5db8be7100e12ec4da80b311ea2f52059cbe729222544442894f11b6168c3af82cd0062134c07e82b507e223241228bdf01662eb2065c01317ea014e0d4800b80a603a4a1d800a80a72f3c07485b3289e014a035c76b031a045c08d80af028e05a40358aaa80a7014c67e80cb051e32ba065c12500a9) (q (ReplayFast.packedGroup 6 0x4c6f54191833a2ab4933401d80b62344001887b0722007411583b110fe36142c68a13014e0b043f6805b003a0e4443f800310f615640cb401d800621eca70801c83170e440de861504a5007600e819682eb007c0d2411f81be415200ec013023e007402d800310f654c4472832b066e0a7c1da8da1096e185491b807f25d244b208fc197000621ec00e85210a3e016c46894af11ca0cdc9ea8357023e150405392692a924d5208fc013003a016ca9888e5076a0cac6d093d5066e000c43d855b0032020408f971b00fe131c896413181ce037c7bb411f904248dc44886e1245e0c7a00ec05b11a2000c43d9531072204c400e86f102ea047c083818b032218540de9241135a0554a1f9268832305d4001944510f5062e001887b023e041c472833727aa0d5c41081d1053e185492092690af615e414384270a5d05d60c5805b02620074a9886f1000621ec0ba81970bb22344472833706ae15040e880a72e42490493481570af6343c143418b80b60074001887b11a247540c58013002e156c29d953109c215ec4a280fd02c60f6c3fb8c7b18c230cc6348c5907e206ca0c5c00310f6016c098801d2a621bc40ba88e5066e02044ca835703a208bc1b3869103f105d64108190803b000c43d89b328a248dc08386150cee004c001887b00b648dca2881070c2a15dc098816302c226cc0ba818b23aa029c04e85bf11a205dc2ec972f085213843fb858b095a4cfc51988910d6631dc6308c7d003a30720c5c577000621ec91b9451020e185405389b311a24f542128a210bb2289427080710b1628742564175800621ec1d7831505663cc4038840e8263016c095c3b511ca065a090c97b27ad047e4c48391239606244cb89ac8233004cae640ff802624c462c40cf9a06338467584df1a11016e02d80c58b66000ca29887a80d736fc6ed84df1afd016e009824d0165002e00981188007000c005884700164964009800328ce02ca001c00b00b60e1c43f8003186d016e00580031a92496407f40358bae1722001c0030fee52e408f4033806600d440387fd1c8500d66ea87f91bb900ce7208e471002376a001c11f0016000c1c3953110fe530c0198035190a321c1bd8c43038631b201acd85000500ce9f883b1103a2d94a564003823e002c01a8331000600cc0d4805b00d6496428283a3178e256c0c3894b053252445d6812117cd01ae6d38c01063a03142e18cdd0236384a02dc33100b601ac5ff8da50bae0ef4146406b8ae250e45e3818b1759016e72385711801015614c812e8067000c08f803500160cc46ee8d7f26c2256c4a584db0a0a1e842d980331bb65244a278dbe806716cc1ca943928a204ac40c95a700a9000e005811f006a0cc4a1883b7019e00cc09881a91802172c001949117ce04840358bad29422f7a001c33118020e841b7894912aa478445987e729261bcc3bf8003175a0a641e6831b00b62e92098d431036901ae2af81170b6601aa019c00b023e00d41db80cf0b66513ca188bcf02ea0cc46ee83ad0b96150c52c8ddb137a36fc25d85a3292225244a7895123c21f5446d882f0fce1f9437986a70f021e0c0018caf026236dc390825f11ea4c9c37e892b0a76247426983f5006504c636080a32be206fa001c1770722138c053800280d75224035858324bd033e2d98177072a5274a1c812b103222041cb94f104da528a01ac00b019e070401a9259039500d60e080350f6e208c067811f1baa35fc6ee936112b6252cb79970b1b6d00d60e080cf023e04c40ed8da51c8200d472341db801615c40e5c1a918022f1c01a8bf882630704067811f0016097c26d8ddb1afe37742b8949d0546172c9b08bcf1b7e173c4ae8131097620e428b85130a7e10620e0c11f0b6651546f8811f28aa033c00581c1039606a40ed8d9717ce0c7406285c3198e046c6ff41dba92225544599259178e2fe414e81fa8397047c067945503821eac2ea85b3001605dc6df84bb0b4652444a489db10c235fc0ba85cd074a1f5406084690ec907060058ddb035249645ff40cf823e50c40e581db019e1edc41186f1038206a45fc8be7053a1d7c8a041c1823e072c0ed80cf0f6e1bc441189bd1baa36fc0e08caf0d7a46f4b8586ec83b716cc11440cf8396047ca18800b03ea2ffc91b80cf004a076c5d240cfa8620aec0678ba483eb06a40e5811f0b6607d4114d49d0abe208c9de41f58396002c08f8ddb1bba1ebc1ca9451246e03f408381f5004a076c62841f5a8622f3c6df84bb0b9a05d41db85b30a0a05dc11591d5119a36dc13d85a103ea235c47a839b12ca36aa0fac7ad0faa11a436241db80161414905832f03ea02bc04094950e9a21d40ed41f58016482c1ca87af076e16cc2828177110256a4466809504f61b12067c0cf149d072e08f81f50472047ca1881cb03522fe20e5c11f045208e4a2a86f1039650c412181a917ce1d7c35e800b0e5e1bb48d3424383522eb211cc11f03ea047ca188bcf0b9a05d411487ab0baa1ec42d9800b0a0a05dc6df84bb0b4652444a487d508d21654628920b03de0cbc886827a8453047ca2a9431036a047ca2a8dda83eb157c22b41cb801614140bb83910576262431e80190515070e3af85a300ad047e005811f070e06ee43f819681973c1441080cb28a1065e0098c7883170a640c3412f86f60f3409789ce8287) (ReplayFast.packedGroup 6 0x59a057c4a30a3902a64a49637164d0256001887b2a0a0494a81406b80d6352202acf9501b640ea011c00310f65384005c01d000621ec011800b00aa025405789930192004c059814f2dba02a40ed40c982ee045c8688555156a21241348459146a0f9c13e40b38166086429540b380261bc403f852b03b65b748a0814b036a039421793c50122406a057c01301660254011800b00aa0074001887b040a02bc50096dd015206d413e86f100fe440a059c0b9012b004c011800b00aa000c43d882b104a1cec51696dd012a02a413e86f100fe4552054c21906710256001887b0046002c02a882513c2096202ac01d000621eca28923706da52740b0815300aa53c413282390386070202ac36d00aa1cf40e5889080ab0db40e081fa80170074001887b00aa002c04a80a903fe004c03f86f1017228040fa409580160154011801d000621ec3d2882b104a1cec04a90d10aaa074204ac013145a5b74378807f22aa0ce434a820f046607d2005c023000621ec2ad80950016045c0b881690172052c34c833880170254001887b00aa007405989e10686264c0da800a8167025401180b90d3214aa057c02301721a640cb4095800621ec02a80231056209434c89e10a550156011801d000621ec0bb85bf246e0db4a4e8055012a53c4a84830104ce28ea04ac05500460db491b801d000621ec493809511221cf44148a3b245e27842ed8495254656ea04ad49d00460db4a8b8055284a000c43d87c50ef2130c3a580af012a04fc5178532812b000c43d802306da0154493801d246e0e542df89812b520254ab540af80460154a4e950906da1de43a5869f0f8a545ca129451020e00740129237000621ec0b1815704360914057807902450156a4e802306da0e542df800310f6156c02a94f12a120c040644055800621ec2ad802306da0154414873d0d1e2264448805d09861d2c9b54055800621ec2ad9451293a008c1b69237003a176c02a88910166055421180d9112212340fb40d991220e542df8981249a2922059c00310f6156ca2881072a2e48dc0b78483027e164404a924d2ad501562ad83010ef21b343f84023800621ec121818f01b201540ac816502be008c2dc90d1097a06343b58ab509f60d3c326934504ba49b44d285348047004c12186f100fe008c1378013000621ec4f080b28047063c02a815f02b20c6c121801d000621ec3fb882b104a278419f8339010a02041068023036a1c341df828306be08c42a04023802601fc378906b226e425c8728027109e56c401181a9045204bc5fb405581b2000c43d80550153045c868876b0aaa2ad4054880480ab004c02a82430de201fc13780130236090c06c86f100fe08bc6f5411b803a063c02a800310f6278405c816313fa176ca3c86090e165764290834d23960624aea963080ab0364121800310f620ac412805521a21dac55a81b910090156009800310f6090c41289e10fee03640c7831b003a1bc403f826d00aa046c11740a9a4ba05a449280a90581046e00e8243031e0c6c001887b104a2784415816302ba046c2de925d124a472c1a7834d06a249b4b46870d05a9046e00987f7004e06a45d48bf702362f6a136c825064a07d60da912c81b3090c001887b0ab6036408b84bd06264daa06cc24301b207d40ffc993002601fc37891b283eb000c43d80d913c2176c05c947904e103660c78243003a000c43d81770f4a20ac41285db03ea0364868876b156a0ffc2009689252d07d62ad815902be022419c83250f3607fc4d68aab23950366121818f0636000c43d88250ab607d4415826d0bb60a2c06c852d08c90a2e001887b104a278441582718e16116a136c013000621ec4f087f70ab605a407e826d004606a45fb8be309be2f12136c0131a8a36f46e884df1af507d6001887b13c2063c197852a831f004c121800310f6063c0fa827104da09f62dc8117097a1dac2aa84fb135212dc0b58149015d09c60fa8089032d07d60c78243000621ec0fa8555002609b603f86f104da09be4c991b284db004c03f86f1040a09b20fac013000621ec0b781450165063e121800310f620ac41289e1031e096413785b9097a15540fa418f800621ec1378117031d09be009800310f6090c378807f067e09b6b6e91548487000c43d801d048653c4a518647293a0c0491b85bf02ee02e4133cab713f2260404a840a84cb5274a7894a30c8e1de426185bf02ee0fdc3dd846b153d090ea4e824307c65144083801d246e0e54001887b01d227840a79505028a20a44c086d92cfe02bc6d080730245091691b83950b7e1ebc0bb89812b520254a7940c981921fc43bc4243800621ec2ad9451048648dca2881072a2e000c43d8483012254141228259811214aa122d2372a2e51440838483012a156c2df87af02ee05bc94284648487057cb7a423986da528ca7883950b7e000c43d817705962ad4a848301019253fc51942338bb60efc06c828304661b32117d1951f6a11148cf42298026326c66a89b5198501560098da9196a35446f68d892b6201520fdca3b245e27da0fccaaf05a60b1c54541db8026076a0fac4fb037226a20edc6f100fe45720e8c5db02ee1bc41348117156a4a5c3fa834d0915072e3bc84c30e964e9a0e1c68f08a6116429a8ab52db21e543bc41c1811228220dfc013189906d600995ae8367))))) (q (q (q (ReplayFast.packedGroup 6 0xd341ab95051082113c16f830703aa011c9ed81be8017540c1a683572a0a2784017855b0aaa1564a57800b132620943788f8710820c1c45f937d037e483c9ed88f1007a03fa005c02f0ab252bc0359457001501ae017855b0aaa05e41cb807b02f2540c1ae83592a0a52bc017855900d6109c28c84a9123e1f3cae081df074101ae0bc839700d6540c1ac834d2a0a52bc0178559000e156c1a181450bba14e42c584c3098a12b4183870706ce079c320864f04aa06d405d8b8d02ca021409881f680d7053c4f0802f0aaa1564a578da12d32515c04c402f828a0e74a1889e1018e01aca09802f2d320d02035c39d13c252bc2ee8312805f033c0d280cd073a031c0358343028a50c4a82950306b20d342a689e1029a17741a081cb084e1e7c3a3802e819f0694066950306ae54140a2816924da0e8a017c5f90fee504c993943101fa113c017816f0636080406781af05262d1c5b58b3b1c0e2d8a100c1f9042a1cf412a81d781762e32017c1b902be075c017820106f20f1450d4201835e2da20ebc253000a47448018ff1201611e47f441a5873a27840a294af13d6080413140cd873a031c2a6950513c250c40a294af0bba4b0c1a08313039616c43518897019a113c19c81d6819b540c1a6835728620514a5781690c4a42f416f8338818f177449f406b828a5414a818357295e01ac0b4926d060e0214628406b873a541406680c70a9a4c9c0a694af03da06942ab806b060e01141d2406b873a50c4a579505089e05140d2816f0636031c06681ed01fa540c1ae801108da17e42d887f700d506961ce9505018e03340f6854d264e0534a5781b9007e0c1c0d283a59b6e279c1cd8ff0873b52bc1ce83a08747021418343a1801602621cec39d028a54142278168873b541442094af060e00f49ed8098829b27840a289d1028a54140638307098a0694af28427029e0534a05814d2bb61a8ca12439788420f221bcd145229a10fc8a7417386f205cc113809f0cca2164451439581461b0442187bc86f71a7454486a086ef1ec4019800886e32a949ec8445087645f21b7c57b25390da6393863328490d964be914a86c316c454641c3838604b21afc51d26590d2e5159322869351f420691ff12290d1e2be894c868b15f43464341935a514a19fc5d513390cae2e88559143d0c960ed8dd5103a390218fc04912b10c7642684db1b950c4e2fc89e90be5099e59081a3175500de01b8cc8830716ac9b0805712b61d6442d818305b909266b882430ef609220ffc1ff0346099a185c02b058e046a181d25902490c062d787532a9d0bee94d88f311a50bae30696a285a316bca4f420d97f22ffc35d8bde81a348f41068b67102e03440f2ca2705a21afc0f242d194ce383a068c6f3041a42243fb83b101a20b4416994d50346256c4a591db0c720b54b7986bf16490b5658c86bd16ed0b4e52b8ba70d7a2f82168c239034609a65398bdc84732c845348b72841b0a7c10680d1130211f2106c29f041a08e406882688473068c4c08204841b0a7c35f80d10472068c4c0820c859b397c310836506a6017c359953c81e303c41808606858f52bc15d422d852e0a3c11642bb800621ea146c3c12bb202e2003c31b004e0aec14681970352026400393db0056000c08a920f10f654140a2938102cd0aee01382bb00160b060d7811a85770c6c15d82bf854a000c08a838d247e515c43d91c51dea052cab2831502ce156cb9642bbacd6018a0dfc1bf035e07ea159c34f2c510aae1ba947685531164021942480030ba43a486290f1a00049fd426f90de49dc137407f8d120662009c01300fd0a9e00989de853f004cae1428d80265b72145c0132b310a1e0098c8c850b004c5d9427d80263492138c0131c1109be009854884db004c688426980262f6a133c013178109960098db284b7004c64d42598026356a124c0131ac509160098d448487004c6b6423980262ea2119c013197908be0098caa845b004c668422980263042106c013163d08160098b7083ff004c5a041fb80262c320fbc01318b107d60098cf883b7004c71a41d7ad4a05ba0e8c6a3245d072e41887072b7107162b1816e838715749c241c18dae5c220dcc0912dd106662d992090045063e00b8473050901763d987b500b906360c68aff01462c2a0c6c09f2a8504fe105828281eb0d3492a40e3802633e40d78b30819301b4157409980262e2c0d78dce800f004c09780b30192018c003813f13be038c04c95070f4256d407a89bf0db620944c9914301be417a07ac359045a066204cc09901c70e2c19a96f103ae22fc34882a9050d026606c83590631001e09780b300c603241c58335119e4ee42f195d10276001c381961101c61e4406c4007802604bc0598063277204ecae885e3119e1ec40bc80c90716073c19a80f5105615a40c6876d0f8e1f143b488b92ace09ec04c84a52c2211c40039589010a47a40e288be831b15a42f188cf0716073c19a809b2bfa0b64ae4930b0a2a096c04c87cb049106260098a7e827f004c5c781af1ba504c688090fb086a43f2097c74f0166049202ac13100a90496009889e8247004c3c7411b80262e2a064c013071603241ab88bf06b202cc031950513c2277c06cc9bf2bc2486a064c0b324b6540c03140b3803a000c19a83df022a21ec15393db1312029c30a82c10102) (ReplayFast.packedGroup 6 0xcc7d58fc10a0e3ef20fdc341053a26f20f1cc430f0a321a094c31d035e12aa02ed01307be3fe2001c42105320a4c0d783cb078a000c0fd842f16462c042eb9431077a0d0c1988b050fae143c58a812905ea0bcc19081e305422c0c91887632ad21c2402e400380060664287828b068614aa210c421053a11340cc81da884310840cc802688430e6492c8420889b0a740d78b0e88431084226829d035e2bda226c421173911267c681b3221505d604881750051111e4628314888b14843fa4443878606bc0cc8b2288175c4c24d436592de0d948a4850d22b50d96284836484fb102c13e444183462dd221fc81f26c63784387883d0e8110f615b80c0887719d4aee440b8816251c8dc4437886e31fa1bec37d02be065c9f88159255210e65d281a3162109ce1ac827301e910de1be819702ca378221ac8130b2510be2178ae888673fec80185091fa110660d1841885a706bc16941a985a606a4577443196ae06a4578442f83522c1a216c50b1f9d10a6331840e884b26f40d484628847460c8b683df232909d62d6827487f70f8c8b6437d86fa0fec3c544218352068c5834419835e2f2a207caf9035e2f3a205c5090a0e42da1fdc199032d0df60af816502b2065c1be83fa8733313c14b8c1686fb31440af816502b2065c2eb87d7077a2464005850f007a0104043804328620e641ac834d06ae019c9dc8253180a102c16f87a1081e0df42f9440f8eb20c6c96185970b5a17e47c387f7055e273c2668c6e8817065ca188338880b1bb40a68fe287f7175c3eb8357258640841fd4401883e26ba0d9c44103650ffe22181b287ef10fc0d943f387e606ca1fac53f03650fc621e81b287db10ec0d943e9887206ca1f3c43703650f8e21a81b287bf10cc0d943dd888a06ca1ecc38b13750f5e39d8a5284e3115413843cd8786008a084c01902110e3e1be838e8553190c15443c986fa573a17cc04d04ba50942729281001213bc3fb9085072a017438393a112d61d0a174c81305f10b9e9b6830084cb0f24132902705ce410a132c2e904c90f2680f902c871b35c44618cac86170f1c3968dd485c3492449b82e085a72f240d18b54851b13b42848507213109f68c6918b215214d4285850f005a07c2138c55f09e509b6511926a84d34244276850b224508ce115838507620daa102c9ef16b5069635b81a483130b4c13441159f863f241748b4f03462f1a071c05904e208cc102833301c6062417d93db022a09b49cf827c84db00bc39086ed0d7e097c06195d520a504561998d8d0d820ccc17d800303e24f6c04e838d022a48fc6a994a112a2476c9cf882f06ae09b4af8939714fa06ca119c20501c605fe0bf830a840b038c074818985f6000c00581f081c70f2411983c900c6038c17d83c9031208146a987f705f6018c1468992879359a409243bf814602ec376829f200d0da69908368875b0c042548742875319bc05782ae874b28a461040f781e603dc0b4437b86f607e60fc846703650e8e48f80af2659044608883dd21b50e4e10b86a086fb16c417d4229853608a2087c4c1021d0dc6232837103650c06230867f0365038e92c80e285f7515c04c966928ae0492177c3f1036502c6180849b05f6554204dc46b0f5e026c37283930936527c0589297069106ce0d983a31b5506ce0d983a51bde0bbca1d8b6885df0e946f781b306fa32dc54782ee86fb0e946f781b306fa378c27882ee86fb0ea46f981b3074a37bc40f81a317aa0ecc86a85ad1bca0df4a6e8d5487530e946f7941303650e960d983a51be61ea417743a5874a37d40d987f905de175c16392a916d204a490094af1b16379c2e5878526c2256c4ae894b1072268c6f194890a76157c28984bb1bc90e960d985d505de0f041d18dab102e123c2fc43a383660f0c0d7819916d10e8614e80a11c190e762e894de872f0974b93840c872b1fdc05c4379825e01621bbc6f9035504be097819686bb4b2c42e433ba4b211ba188cfb701ce44ba0e5d5d7062103060608463002635d419d86850006072a19dd4530b66072e0d18b42818349640098d7519ce0d74a5786850182357c2eb876f09e235c423585af255204eca578ce7286205e4b8587f7102e00246bb87a10b2a1be4302827b275646ba060c35d002635d4a9a80c11aca0cec6aa8395193e1d3c0e5433b8ac6378449d8d71067635da1b3c81f0b250d761ae802316850d760d789bc868335c4720875f1c4100be017819685e3002c2874233845e06bc591402f846600bc19a83370046018a017c23302da076ca55802e85db06c4147805884cb0bc4811402f805e018a119c16d0466002c28780030131081613281af040908ce1c492288147297c0518232857f0ca415f42a79c86508c6d14243a35246bc392912e842b0894a41821a8403072c64241f78efa2e520f3c6110f25077e19688ea82432e8c6418c6b024232020dfc1bf04b5075602c86bd03b5072e636875f186d06fe12186bd1ae106d62d7846b0d89069635f8e10829b05340d28c1518c9069635e86bb181905367068c130d823202051c0a3013e0812098c66f29e903fe3d7837681fb260c2a8804d23d5033e2d692a08003199c00040cda6464d8a063cb91035e3752035ca512015011e35e87f905da1f02017d4570045002ea57802f0ab20e84a57802f0ab22784153800b2a06)) (q (ReplayFast.packedGroup 6 0x3fba068cff1200a0fdc8014051866e023411180891226014411483db107a0394031805d023e0ec4377887f183216041a882830502085499380d1200d047e114883d00ba047c9f88266823f08a441e805d04ce014419b808d0446054c040891304520f6c40b883d01be0e1c2d99467020e2614ad381e10d46042e132827f1b45023602883370452018c105816f02e201d4025808d070e519c00e887f146e0782046c33700c608a4028820b02de01d402e817101de0544025808d039e03ce3938126811b0cdc031822900a2082c0b7807500ba05c40778151009600a4a9b883d04ce0ec4118872703050146114833707b6207440b883d01ca018c02e8225043a0214044828f07621d6c37781f3183201443d086a32db21c9ca12822d023e0854808901507ee3fda028c229051e0cdc1d88c190dde1d6c1128089010a511c10e83db103a20f407283c300c60174028808d021603cc116823f14f6047a11fcfcd202a3fb49418fda845b118c1a081a305362c8a079c153024e03cc11f81f1118a08b2085c33707b6022440e872703e223140858153045b09f434582b706c9042e116816a80a31bbc19b83db103a1bc4393833707b6207437786f10b5a20f43ad92630762306404481f1118a042c3ba864d00a205ac37f815080a31fdc004815309ce0142085c33707b620740f886ef0de220f43ad9263076230643fb80890012021425f82a102a613dc028c10b00a202ec2194051945e0142150c4bf264e09d2147c229066e0f6c40e9683051e0aec1508f870c36476c1c1811d2bc50a8619b8225011208a441e80df00ba099c92d838506b256dc129808d042a047c00282b720810a3e19b821d033a4cac11480630ba20dbc297426784fe099c1478d2884ff0a6c14b8c90845b47ac8c484fc8007000c0ed829b06f108a602e812500060e1c0dd82e080c7017403185630ab60aec0924063858a018c097827f070e0a840ed822d10fe08a2150c2c500c609fc0738721005e1edc15082e1825e0bb2150c3872a620ec498191db02ca004c3788fb484ff017409241f585360162031c5590576039406f82c50ab20174031815b02ca23ac1ed881712da07d4350890d0422505c0e88411042a3f447fd850d201907d62ac816507b625b440e881702b605842af81f5007a085421c808101b1085601e806714f6577c3ad933683eb4c347f490051f963f4403381f51ff60f8c2868ff1201a079c96d41f5918a0abc7ee8f87276e402a031c0df01ce0b1402e8063103e07d45c68f750e8a0b2c1d641f58abe3dd421f82a080c7017421c80df01ce0b142ac855f066e0f6c40b881d171a3dd40fa8fb105c2018c55d8fb5068209fc18295ac80c70cdc03182ac83eb0cdc165821503ea0ab210ac63f0d36085412782ea85c31c943958fb31f5e28741eb81ef12810b1602e8003033210a2150d3f31c722e34b2c96710b5e1b74a4f4293a2de46141f38fb68517088c031c225118a0b9a001c05d00c6000a117c29b053a08ba031c06301660a1e011826da41e038a001c0030332198c02e8199081d07d646283008007000c01341bd837a095206cc5d3015623cc49a40ab8ba64d7449792f480ff4ae4223405da4b20a1c03f85d7286202ac0fa805d0ac6157c2ac87df02b61e8448c92a90fae04a41a6835901ca0a2c806808503724d242d786dd01b20954136949e85173024aef8dfb2c41017605582871bc2002c14385d7291207d4a18807f0516020404480e500ba0c5c47989f1011e04a40dc900c80bb0a1c055841701ca037c0fa828b0112002c14385d7291250c403f829308a20aa43d08129054201740dc904907be4162149c0e501be07d4145808900160a1c2eb9489286201fc14987a102520a8416283e907be45e2162d1b707c645da150d00103724132149c1f50516022404282870bae5224862840c8517496476041f5852607d414394310bae01fc2ac95f307660f04145429381560a1ca18807f0526204c40f800b05150a4e2fc828685171e8407381291f6d07d614380ab11d650c403f841700161e84094831083070b1409340ab850e07d492c84f905e6002c28780ab277204ec1e085372862584446785d7060e0214441893f03f61bc42634109938233f414b8dd4815702ac0fa925910461edc4e08cfd052e0c92055c505050e175c05582a10b6217da055d259050e07d427c82f30a0a512ca1885d702f2073c19a8109015655b4b789683288e022436a87910052186407f8f87243609ec2d88878815749640fa82f3066a13e40e782872862141407387a111d202ac30c861f152e1a6c1c7819d0a96158c14540aba4b207d427c82f3066a23a408481cf050e1414a2585d702f209ec05587af0b620b842fa85950646158c3388215110611cc1f240aba4b207d4179833509f2073c143807f289650c40198773030657f41ec82dd2b6e02ac32c418385260bd4072818285eb2d6c14b8b2883070bcc27c81cf05ea0a5c6be8dd70306376217acce919fe34040c1c38103050a4e17984f9039e0a7414982051a5633c4696837307421ff40c142f393f60e62150c1f5050e50c403f80330f42208ca2581fb0de204a48e041f5a4b207d414cca471a520a6c64841f5a4b21d3c1d241198232076c14b81f4850f4964143812f03620a4c0134287a4b20bb2116c1db045a0a6c143428b9046) (q (ReplayFast.packedGroup 6 0xadc15a916d084641dc056890d02a608444d694170d450a869fb806e822b402cb4f8ff080df18fc3208695104220a41b68389122a000e09780030176028c7f0403780461a5401b800321fd00de06e80230c8a190c31f86410d2a1a5c00282d122aa45148a682e707be132c108914721fe0c2448687250aa2454c1eb84a9022a01bc3ae80368483068c0c4423188f6090465f420990461a1c31c40dd80461914321863f0c821a5434b82d501ba35c41e4882307060b6415286a303b600141689155228a455c70682ef07e60a8206ec69503b61a5c3fb800900461914321863f0c8208242f7800505a23bec8aa91451c1a275c177816103c2048449c80dd208208c42af8be684131a5401186410562076c2e992c3041245542d8834085cf45148a681b31f350b5634a80230c8a18fc32082d50d2e1a54320863f0c86191401182e703b64c9c70682b10ba600149618209056e0ad42d9916d084641dc6cd82ef1182002c5f242e7800a0b146b882b705c3018c89642d59ae20b161e495b723ba208a086c10d1f65062e0c58f84852343fc88590e122320f7c03285470d624494982909305c644bc29295a0839308640e496db22890a3e170910a851308648a29169221645b4396823d078e0adc1c64219807655dc184921f225a08f48d3420f800a089c13f921f03c345148a383e71f3501d641580750025075634a81d502d9067e01d83fc81bb54d4467819f0eba208a053c0650839008e0118063014d008e32282190c86089c00280a7041e18fc32086950d2e18ac06e80ad03c23ec47d68637099621c443983fd0046000a0f0c0dd039a06cc87791910c6e21ac8fd9521232612a41ea40dd839a45a47cf90e90c6e21ac8fd952122d612a406e9044839b07348b28f9f07da457a0e6c1cd03660f9c8bd41cd9f4a0f7c7d641ad85aa45a20c5d0e907ce43b2086c28f22d5029e10c86450c86190434b8005221644b4224912505c224e4849802102c6419a010c4d1004101be08a840880471a5c1f984750432191431f862b000a029c086833700de21dc4369577039a08dc17f82b1004602ea086c4750c8618fc32087af06da1d742d8836106a602ec3b881b30c26048406a406f814e174c34b82ef0c86190434a8337033201bc2d6810d0316043c4678312831716b449c88fb021f1064218410d8b5a083c10c84a9131a15640f0810d066a07ea086d0f31f6a54848d6406f8d2e029c19b820f04321a54086953b00dd04360538337033211d408682190d2e035405b8290821b1a5c05383370ba611d410782190c86190434a81e10be2208c14484f9146202dc46083350aa207ec056cfb503664652037c0ff0ba6190c254898d123e149c0908529073a078441192a3035a13e40378a30814f1914002869705de11d410c86430c7e190434a82d508f60b1417080a7047a02ec1b680370aa20aea053c69704320b8431f82d50c82190c13f82ef08ea1a541b080a70b6616b4949833506820bb414b86bb0b52345a053c6970432083c3228005046e55dc43591fb05c20b9c31f847505aa11ec16286950c1e183405380b70722102438f94c30331029e34b8219041e191400282372aee21ac8fd82e105ce0d8431f82d508f60b14320864304fe1a54307860d05e60e44056818b014e1024086871f2986043c0fd42f38d2e08641078645000a08dcabb886b23f60b8417383610c7e315c23a82d508f60b14aa686410c8609fc34a860f0c1a1844b7d833505da261c1198bbf0e3d0bb60fd82ed1f4a0f7c2af8fac85db06cc1f3855f22f50b9e1738fa51f0a4a347d942e787ce0a3ca9090ec85c33e341f3911885ab45fc1f38fb0858b3dcc1f38ffa857f203c84042a18e920faa14dd2b923510a462ac88c0851f0f9c8c0428387ce429a140c5af0816553c3e182eb001a0abc4b8427fa3063ed41f3916c84fb0edc46294d92681099e2ac832684cb0ffc7d8423f8f8a4f3211cc2ef17bd08c60ca909e845b05c430181f8844f0014b0a803b1f3d070e2eb830106e2480c0e195f2842b078c63a420ba9363fa20f9c23916461afc16a41c38386095c9b4864d23f107862249124829f053c9bf9431057e10a20a7c2bf0236068c0a7802a83a30bec0b641078362060c44894a30762204417d95311b0a0aec60c94511b42032c0b18155020e19dc4c2418385f60072023c291008d02d600f80110169048603983a8823b027c113829110a104561a6941882271e8403e8fe68217133c496850b0a0e429a079c2b520ed039eaf59062818b3fec1f49004816704846b84091807a577a046c08d00a2017421c408d818a08a2028c22900c6014405993f121120aec083811301220f8203ad1db07060d5cadb82d7023a2aea028c05104520cdc1ed80e501be039c031805d011a042c108816f02e201d407780452cf205441d886ef183203ca085c05104520cdc1ed8817107a037c059838727e2519c089801d10fe526410d808902a6074408540b3816608a441e81a317220a6c14b8b230eb62cd2059c229107a01745fc829b052e2eb43ad8bb6811b205c19b883d21123dbc7e280890a96074408a40518452014419b806300ba02341118089070a02cc92d835901ca060c99380df147a413c82883f72089060e1c28215264e28f4068411f823e403c7ff83df1fe9047e08f8ff307c63ff208fc3e907ee) (ReplayFast.packedGroup 6 0x2e2080d19f22da0fdc8ca400382021c9c080855900064c9c0848a3f04ce021419795650102002ca7080bb029e049c00f920b01a64c32001c0030201045e177811585a606a2084c14f02021564993814b021205bcab296a5285e16cc0cc8065070e443a084c101065a000a082c0752249040600a8d8500160492074c32d0029037615c80c0815b0cbc1be40a78d420004917409f9e7e3d0c1ee8e52813b010c1a440998fae10a204ac2e500021a8203cc09d013e490c08d4075a2160fdc8934065a8ce0072030c19504722f9a00ac099002a03a2017c721005d016e4738001124d00ee2b1855f240500de4f286f7153500d61468268802b0054163803500b616cc04a4035849a0b1c1434023810a00d2003c24103e5000e0cc802080030004011863f0c821a5400380372102000c8ac915122aa1cb417e40038d2a190431f86450046000400380370c860b441ed8005000646ac8d38289056e21bc944939280070c2c002823d2d4242040ee8002806f000434a80b8800f000431f86952252001c1ca9130800f008c87f863f0c860b4400086412102191400280230d2e18ac898910b225a01d43dc82b710de1e5c49984c90c01000e6ed838d0d7607f44618d3e800319140008003000a17bc01b88170fb61a5c3fb80090046190c31f86410d2a018401d841500ca083c435891b051e01e4003810c80f31a9433086fa80cb1a5c320863f0c86008c3fb80090002000c2f78645000a0184315807510d647ec2ac806480eb08640e4823d22150196108803b082a000400185ef006e205c320863f057e177c01186450c861a5434b829100ca1facad084ad05c6162c35881610a0243cc16e81fa80cb00ec20a863f0c8600041688037102e1a5408084f9146200f40cc81b9015500ee34b86410c7e190c01187f70012000400185ef0c8a001403082d1006e205c15f869500763bec8aa9147127204844f8909f208206540c485590abe066448680a680771a5c320863f0c86008c3fb80090002000c2f78645000a01841688037102e0afc34a806500ea457c8c1803b243e21bc425855f0332198c0568157277210940c494fd00f102b68c182dd20e226f40d7810480eb177c090898d09520d6c22240658d2e190431f864300461fdc0048001000617bc322800500c20b4401b8817057e1a54467806520aa412c2ac855f033223042128663016e5724161818880cb00040018037119e1a5c320863f0c86008c3fb80090bde1914002806105a2205c15f869500ca01d406d89390c7e19047da8f7f032a06242ac855f0332029e0b388c1084a02dc03cc6b52c4d01d606d8fa480cb18d406f911880c33d1c8a891a700c245fc090905301b615644868fb080c345a401d921f10d647ec20a81ad0422037487840078e3a0422001c0370002190431f80230c8a190c34a8697057e000c0038261000a45348ca82b711860302003c003102e098402d800712da00860058428800f0fd430b8dbe80070b4440b82bf04c2000c7068007033202ec52f900720163fc42658a80800f38348c8916505de2a02001c199000a02ec00182ff197d000e3098a5f0416401c35d8114800300dc01186430c7e190434a81db0002000c0038811004237f427f966d022e0efa010c3b51022477400981f52259001e003822f21fd000e01b80230d2a000c4088767000e046487f40038d2a04bc0294001806e008c31f86950002001c8a890ff03b61c9408c871d22a5000632280050d2a076c01b80230c8618fc320800100060844010915522da44b487982190e4a21ac8d691fb0fd646c4982806100ca42c449c91828043000401b88110c8a001434a80230c821a5c03a802105ba275c09781be8043008c32286430c7e1a54275949f0d0e0a7a001c0370c8a001401186430c821a5434b80031df645548a281e11272427c010906f04360ed440885df0fee002446280750a4213ac25087f48007191432182270c820b843228005243e21c44398645000a0adc000803710221a540ed85df0d2e1fdc00480230c8618fc3158075099205b435d81d5033e23a4788825913fe4a02000c0371022191400285df0046190c31f86410d2a1a5c306862b22a245a48d3803b243e21ac43892cf10e601d4264819f08ea00044f681ad118a01e449c92992735000610890f10002141415d80028003029c000829b22fd00de31f8037015a0f0c01191510c8645a432280050c82469c15b803b24fe487a06ec54702b642ba056c03700461914321863f0c821a54414882307920db41b0800522a2469c16882b701760bfc89483c5192500de01186450c8618fc32086950d2e037401b8005037a0b440d2882307920db41b080bb03ca082415b80ac841345141188fe883cb45b4118900a834b069431f86430d2e1a543208037037a0b443228023005a0e1c1c281e523a20a820f2c6950c7e00dc34b81bd0c860b440d28385070e02ea0d2c63f0c8a008c01b86970d2a06f4320875d1046506c32182d103ca001406e860f0c1a0b141e982090762189c15286f9034a3242152d1ad056e454a150c823000a402c7f482b710a608220dec6410c7e2084414836d0712046c13b85b70aca002c09140ad993e1afc6af406f870a06f201bc6950c8218fc3218645004600dc03782a110460b4496180ad058a0822056c645000a008c32186410d2e)))) (q (q (ReplayFast.packedGroup 6 0x37c82240978112025c0b98475007204f412f8021014206340c7d04501be442a0c6c08907ee413c06f9124827b05cc12f8021011211d401c80970142463c82880df00e9028623a84a90372057c09e4097811211d401c8081010a008412f81730306025c050413f87be45f2050c089010211d4010825f02e65ba40688a5f0016023c23a96e901a64adc09b80f5027d025e23a801f08e612cc04b826b0372184c068813d07ee297c050916b22d21c8c389873f22160e14102415f83be0fa41fb915e829705340c68fe281fb190c12440bf83aa077425e8173030602fc33d81ed0012063c07e41458062009c2c58a168063060c01380a7148100860b98107038a02e405280310546067c0108275053500c60e2819f004209d40b981f9006203a6005829e806305cc12281830042054c29882590cf2057c0e280a5017206fc11c86ed0bfe03a435193c70f3d00860b98145004207cc0e280a5033e052c08380b905460a840df82390dda17fc0ec82a50062589404742a5828a00840b98107038a02e405282a30542067cab2814b0112014408242a38e7a163c85c8089004d0a860a2802103e60a7e12f84288043097c1be8337004105160b981c5014a067c14f935f028a5bd20c0c11b0301051614f819f038a1924052935f02e605c40b48145020e091412f818308961cf4297941f066e10a214fc173020e071405280b903f20a6e39e863f0b1e580434d4275809a140a07bcaa702a2103407b827483bf45948bd83e3231d003e0ef800e852f0b44007406580ca003a011c023001d0a46840800e8387070c007403b8076003a146d4b9001d0a2621a800e850f20f400742858886003a140c367001d09d613a800e816b02d40074277a052003a06cc0d9001d02ae055800e81cf039c0074271867e003a136c271001d02c6058800e84d33adc007426785d2003a131d325001d09861cb800e84bf538400740fd81fa003a12dd2f5001d033e067800e836b06d400740cd819a003a12cc7e9001d0936195800e84930da40074247868e003a122c36f001d09061a2800e847b24fc00742399276003a11ac593001d06660cc800e84632a6c007422f8aae003a114c623001d08663b7800e8423127c007420f8f86003a105cde1001d082650f800e83ff25c400741fd91a6003a0fdd489001d07d6a09800e83e7189400741e58cbe003a0f0d70b001d07762a8800e83b70b3c00741d5a3d6003a0e8d3f1001d00b6016800e8393554400741c7a10a003a0e2d453001d06fe475800e837b515400741bb992e003a0d8d3d3001d06aea3f800e835323e4007408f811e003a0d2c8bd001d067e393800e832f4c840074195a626003a0c4d273001d060e2e8800e82ff17b4007417b8abe003a0b9c559001d05b62e9800e829f16b400741438ac6003a097c819001d04ae409800e824b17540074123901e003a08ec5d7001d046e40f800e822720740074111902e003a083c5f9001d03c62fb800e81db17cc00740e38be2003a065c5ef001d030e2d9800e817316c400740a58b5e003a051d327001d01f68b78fb707fe468203cc3f11f6d01c672387851b490166007846b0b5e174c14080b125365c4c175913a80a7553c007404b801e00243fb80a4806f4b0c0074031806e003a017d363001d00ae85290a707c642b2013c6a100021a6a00ec3af23be473a00ac58f2171004e460800d12b1003e00a800f04525984009966b295e01f43d0912e8027049400a801d004e08a4a988013038d009e0178014801f009c007812b0095003e08d800f2cd6048a007c027017200c4408812f001e02ec051811b0452068c01594af022500c6013812f077e003e029800f0062046c013812f00b201c407681ab02861eb415183a702e60c0c0d840538236009c09780b9072a076c4088053024901c6b358124801f02e41ca811b004e04bc01882b103b6068c00788110056014e0b6805300b1003e2da812f1e0a2084015838902f20ecc92c885d0bc21f5c484800f080e0d8c1b582350d9e471a029d259023a06c2013c071004d00c601887b700a601e4097826d0236068c06183950062076c08e805881870cccb34939f050901e60188071072a076c122812f04b601e408d81ff023a0cea03cc0310f6e01c4122812f037e096c1ca83872a6209244a8888500f206ec2374079825e096c1bf8d53048e01e412c403183a200c2038c0b9078620ac17d83cd0581012e05c8829003a2082017d20f025e038a012c21b0446012ca4c401d8b7e00743db9363005e02e200ec0cb003a030c2df87af070e545cad3817b0575007640e82c7003a0bec065802501861ebc1c3817728a248dca988d85266e03c40338071079e086c0cb401d903a0bec2df838704ee007416380c3102216fc1c392372b4e4cdc235849300e6019c18086a92c560aea065c81d0305030e40e881b03b6032c083829704be224417d88112a6205fc44c950901861c7c1bb90388197207417d8811103616fc0bb82bb025e04446c280ca82231ebc36f83ab09860442065c387092a56a40658fa707624d2a0a5c649082504669c281370c924a52084c257060103a608480e9023204844118003029607143f4808921ba505a090c32d10450466001855b080103a6001855b029604843cd89af01d20c5408c8f3082432084084411981120c9a084c00304c6) (q (ReplayFast.packedGroup 6 0x50409d8595265a455c03c8c3723760ae483e406b82ba05ec0af936d02ae0b740b3815b040201aa0b3c15f02b605ec9b6804905964e2450c94250c22183428d8a71009605cc0b393fd024a05fc3d3829102ba055c16e80df8402085406f416782f205dc21c415f82b60c04291843b04a2057cac4807d2cd608520afc3010a460aec21c4133832e00da067c133019e06b40af84f31c720124029415f82be3ec41f6817b2321057e067917e8267033c7d8919b07e245fa067c133019e09948cd413f8186029405b41339f62033c0d9919102e6263406d9052819f3d1c099813f019e02940b6846b00a60a5c0248121038e466c71c92a100b62a42090c121052d033e09980cf027f3d7c790864312d5033e8b481331e8e04fc0af80cf09e6466a0afc013233504fe25181332336256402480d482673ec48b483dd23223d1c07d8f49026614640da41339e8e03ec7a4810d09ba06d2090c17b02e6043602981b500925094308860d0da209ea07dc17b02e6268203cc079230903ae1f88f7881bf463403c91ba814318340b682f88133053c0529388810319bc01340619ff60f7c7f840318cd6009a011c17f0d42025492d882280070084001803102fe008c089858f004e29c40ad83010c9220b437340238042000c018817302f6056c9af8061060218fc91780270526008c2c7406182f64d7c0ad817314e224e4128858f00fa008e0de8104804304bc095873d0236000c01880cb004205ec0ab815b02ba4d7c1808a71118a0944a94822300fa27240488214800700c40bf800302361cf4095812f0e720184010817b057602640b2816101be028404080eb0852008c07d41058576024409440eb8042059415d88c525720c540318129225d039609491b0814305840b282bb02f6028446292b9217a0c5416e82150402018c89f40a181d607546fd80a081bf191c9bd86f1205e3e1c328838b01920b5c0e797068133000c010806101320aec5c680b7008a4c2c06c409980421cf415d812b0236059c04c8329015f1e84094807c8133008439e8301118a0aec08d809103020b245c64091acd610a2030c0610061000e018800300c305ec9af4003800600c40bf882d00c254cc37686eb0602192c002809113024e040b080af224e4c6c802823b1645024603086ed0f9a044c018800302fe032c12d819b08e60762030c031000602440bf819b0962016c0bd8099031e0f8c85380612095026682880df224d0246001803102fe0264350830100ce50bc6fd809102f6059448882dd01ca0804075d19f07f6460a072c7cd04a6057c3eb92f28133000c018817f105a0264325824f039e1b9c91b87c5171a0e4c109816102f602bc83991672636467c8a784d105722cfa04cc237006205fc06580e502c22724075834d070a0262075c23701ca00c40658161139206e40bf80eb0062032c0b089c903724bcc12940fb82c212b49aa858b08e61f5c1ab80fb010a106a075c4e904a503960188005036e000c0bf882d060218fc917805b004e19c43738293095a043432a8f7b031606f43e2858b04fe14e43a480e50c7621ac41b860b23f607a40f586f505c60a9a072c2272e3a0012057c0af07c644640728ffa815f3fc4072910a802f46148d083e322dd000e018817f01961fdc00480030b1e19e433e842b0cde109c0de8113002e05e40c988fb0fae247c25183b902f64d7c1af80eb033204a48d090b321ea01f4099816522ad005e001858f02260142001c03102fe000c3768113002d000e018817f0006005e0b98199055e005c00680730361000e001803102e602bc08994410222009c4b688c5055e1e7400688ef00fa078c0908314815f044ca208385004e00c406586b30fee002451f805f000602bc46282af043e088c00c824b079e1622057c6b300be02bc250813f24c206440e9400393a6000c06440318062046c089858f004e06aa018c17d020a07b431f922f004e19bc2c78245039a02e4018819512da042c214815328a107b608281ab82fa06aa0efc9f1085106ae0fc8093004201b4157858f017200da082c17d0e7a0664082805d085105f609686490596274c0ef817d0356044c1e88a110dd906ae4e9817d26be053c0d58245047d05f639e817c83bf4f2c4e9817083bb2e5c0d78ddc83b356a421441d5833610a20d8c511085106360c683d107160ce20c6c2b314220b7c089833882fb07e409c935e82bf0d34139413f8dce4a54355413d8e7a041a049c09303bd038e0528499092e1cf42c280e28273053c01b41179c720aa4026817081e70ad406040bf800603cc044808502e6028c130840d1daa054c0d887f7017d043e0be813880eb05cc0514051833210a201cc117021d000e079800302e6002c0c180ed017209040108269033e097c074828722d2083401c8440800703cc09e81730112002c120802104d2067c12f80030072014408a8173048a0a1c0184051848209a48c7811500a201d209ec1730112002c0c180ed017209040108269033e097c1fb8039232204541438441041903ce12f800b0871028616e8200812f275c079409382be04fc8b34039811211d401c802104be025c10b80a105de04f496281372a065ba40498255070a043a09ec08904be008423a8039012e085c05082ef000a05cc28280bb0c260bfc1379576814311d40508ff1026e297a050d10b0372) (ReplayFast.packedGroup 6 0x41c0898015006e030c0a789cd06f60124027813703ad01860028025280d00f600980050472029c0f3885f08be05c40268132804b004c002803d089608e4030885f0f42079c0b8816f061a0decb47937f0049018601e806102de01dc0b6823d02e203bc0838067239e4dfc1c281851719019e009815124b2005a030c337065a079400982150621015612180b2807b19bc0028026802700f4002801302e60512009c005007a015419b80bf002608c202ac0bf02e603f201ec0bf0079014e19b837c807b018403a803d066609340c18067047a07140298b8d0de202dc04c804902ea0152033c03d06660cdc126819f0401016e231805b018101860b981f880b7068c0fb403d82e601d402d817302de052401e8183029e12f408782bc80b708b40b980bf2de900f62bf81c4804336543c28e12803f12ac0d18bed073e300200bc1430576005c13c811d076607ec1e9838501760d7200bc01f0286231c00b817101de054403b81a4803f050c15d801f00ee0084463815101465bec98640218576050c089811b04f204741d981fb07a6153c1c286ed05322e34044814a803f050c22e81a510ba09e200bc14300d20cf400f80d308a60692009c66b004e4b4c321822e801b003400988a71ff9004e283842c801b3f54809850920010016006800505020142006c0052cd60a2407487a100ba0a04082912e800b0014006820b002e03a4083812b00262e3428780ad02b21e840854013801a041c097800501d21c840108013086e032405186190c1a19d4098800314b90086083898d00b6023a009c0e9001a07e4051800f82722682002c1bf01d20014010800f118a00f409680130442010c08180c8807b0034051400f801a005c00780a5093607fc39c81c6801f0084006800f06e2010c01e800501d20aec00b825d03824742007c00f002e2e32007c00f004100f60108005001a005c0308067042e505401e4067818a400a030d0031ff60fb47b9403d8042001410d800f0439008600280e9001a0aec00b80210126073410b803d00c2400a01ec00d002e024c07180e90576474409e81368043062401e81f901921864306867500424744068402194ba00843a1403d921a263406a400f808601fa002c0e9001a041c122812f001e00f4033816b04ee4d94020800500da57744868f8702020b7404b80c080db0034083809300b6098a033d42f00da019c0d2403d839a07e40b780771181003e074800d0576003c026807f007a01cc0b7407f801a09040838017022e256439e928e80e70dc404f80a12bb900f602681532bbe23ec214400f82e2010c9b2400d81d20aec006800f01210036074800d02561e8408d803c801b005c25780e9001a1e840df803d81d2062a006c0cd002e0034036807301a9003607488c111e600f4157867904ce05b4006817b057602ac03e816502b6058403f81f51f0e10a407287d706ae0d3416d89bd018206bc0fb40ab81d22304479803d055e19e41338104807b046c3a1400d81d205ec00b81351342083c15d800d1182012c0c881e08057467c8c183f11f69005e07482bb0056005c073817d04da02ac01e8063051d02ae98580aa8057005c073817b01d2230415d800d016e4a6c71c8192802f012c073817b01d2005c01580d901f60b2c08681e102ee064206cc02b002e039c07480af02360a1c0b680f10e8204fc47940af857610a4b3589f1015d00ae00b804b01ce05ec0748165007a032403681bf2806066406c81b9014a048200bc0e702f603a4079801701320b2c02494250376079c0158079020a046c3a2402b82f60124a12860d01d20aec0b2815b037e10a408e88fb0fae019cb3a95df040e282a00bc0e905760c040b2815b037e00ac28784290a1a59ac9dc87a1002d03ce07380e9057603cc180816502b606fc214966b27721e84094801681e703a4073817b01320b2c02491ff284a4db40dd81e70e8a03a40bd812f0236041403c918d219a05840b2907905ba03cc8a540e781d20aec0ca8167007a039c0558067033606e2073c19501ce024c051938881cf059c01e80e71c7206ac052813d145e03b20d5c167007a03a415d81aa81cf059c01e80e90576039c0d5c0b703720362073c167032a039c033819b859a05b414a416781d206540cd837102ce041a0cdc1cd063e0dc20cac0e90576028c05b82af1182183488e81f9037200f406c40e982e6082c07440fd82e2107c1b8845f009a03f20c9c6dd052d064608d88c502da4db40088179043e1e2a0b3c05b02cd048603688f3026a048493881c90dba29ea0c7c173031704140c0c063225d033638580cc82fb078402d81fe80a7097c15d4011814a043417b947d00a60044006835e80d710ec035416788d605b454881fe812f025cb69415fa14a0a0c7bf40eb83fe07f401688d5061d037e7cd914707e2453a03dd07301d641c2035d3710e02268437181c90a360294025891e805b05cc01682bb2cd610e2016c1730059014e244935e805b059c0af817b005a1034a3e8052805b05ec0af806b005a056c553846b1342095cad0807b042a01e603c91a080f72a4c467406b82be056c0bd80b9014a032c4d0840d04ae01ec55386110c1a070c3d18f1d01bd00b6025815f02f600b48ff8aa702f2047445c402d82be012c0ae81570576056c0bd936d05ba01ac01681bd0f4208543c58179023a))) (q (ReplayFast.packedGroup 6 0x5ec0b98001000e00340918105002259ac3d0807900d601f2008c001001e00240ab945108510036010800e800f00140a1808102f6001c0be84f2800f00140a1800f000e020400640078246001a007c009028605ec0b98001000a003c41180110026005401880a71c72562455340158012050c0bd800302ba004c9b682250059004e0028143001e00044118199002600c405395890851004e0008199000a050c00780031046077c1804011800205ec004815d028605cc002800f104605fc1dd809500060a2c016400f8012091c008815d02ae000c0a1817b000a05b40f084ad00620c0403d803b001d0046004815d02ae000c0a1817b02e6000400288c514e210ec1288f872b2a00cc43e400f81be1bc406e802a8013050c0bd8009000a00c404081ff09e6029c001817300020664287800f27720a4c0af80390179003e0a1817b00120014018808103fe13cc006c0a700060a4c0008173020900260048003028605cc0008199085259ac9dc81050f4201e2004c003028605cc000800901f602ba004c143000a000407f800302f605cc0b6800f002206d4006800900f9003e000817902ee10a2004c105090a0022001c15b000500367318019298900260008050800700040cc842911f604743eb834d277200240008005000601d410c82bb001a29ec007817b104602740c4400f8146000a006c003023a4ee40bc80090432029400080050136208a001c8fb023a1f5c1a6800301860194ad34003823a068447d87d7277259ac0048001001a003c1788005000606e40008505020a1e8407a84f9225d003e05c8228801b000400280092772208a004c001051a10a4b3593b9017e000408387a1031d001e05380312b29000600b800f0002050c0bd8013000a001c0bc966b244e231c0a0813b02b6003400a87f70196002400f83a3003609b49b68257005a28dc110401b8002001c913815b02860054002817b001e0ecc0a0813b002659ac00680cb0fee002400f8003019e076c00d81f106020a4c011801c803f04740bc846b0b2a146c1af93ab03fd005600b83da801b0ecc08e811103ca02544f895a103c20422003c01b002e0054000817b000a0034092811126ee363c378805b070a03c405286ed000e469a006c015003e009400d8015001e00040a1817b0026001402c800c804b28fc21c401f8026000400a801f0f420602010c0b9005d006e05c8113005d005e000815d244e0cdc21c801580260aea007c001001e07440b184a6801f0ec4000817b000a003c089945929ba07840d4400f802a00040a1804b001e02941d8817b002600140f091db002e0f4400d80b1052e08ac9b6825480371acc02f81b501f208cc05a8ab8802f02942ff9537016a02c455c81b4802b473c00081430026005400b832d001e0ec41a7827d01d5005e19680150002547443f81ef02b619ca00ac3b10002050c00280270d4200c4338922110fd003e10892590002018c0098005001e17fc452885f003e44ba007c0bb23a20092006d1d10dda02ec00390068003028c000816d00190006009800100a60f6c4b6811102260aec00296fb017606e41c285ff118e473c3d0808d067a00d40ce801b1b4e36946d18d9501ae33ca006c00d0026000402983db057600140078085010e010401f86a1000604dc0b591d10026000402983db12da008408f83af239e0d3ca6c400f801a004c000805307b625b408982bb000a003c0019269002a0084b3591cf069e0d440128299292a09f4045811f00621dda00ac01305764742007c139001e005c00080890026014c1ed896d0226001400a93c10dda00849bf86f1029a3fac80b843d1fb1009637680071fc5008608980050dda044400987a1011a3f9c7f1801d854e1adc038401580020224009805307b6044400283850bfe473c1d287a10029005e000808900a6004c15d91d1070a0f4c1d98438801f0004044801300a60f6c08882bb03ce003c046801523a20e143178a0e802b08547f3400f8026000402983db0222079c3068089075e2acc00e81a7299a080a006c0130002014c1ed896d02220aec02180ed047a140c0cb840d270a04d430681e7010602240078137261a47440068015069a005c559801d040623541fc40178002014c1ed8113000a0234202401587b6004c8e783d30762005a007d6fb00de02ea000c01502da000419691cf26fe36140b8816f2a6e0d5402680ef028e00a4485812680030004012800f06e2509c01040258146005400987a12b4204441388235029e095a007c00106e20054007816913a2489c00082ad00420ccc0f2816d0412004c0028107006e08f43fb80c304ea0094093400f802a00041568021066649ac0b682090146004c002815503a200f442e8049020e003c11e81d708061bc40c6403d804205540e88077002a0004156833303ca05b410480a3002600140a88aa701ee08d401b823d0fee140c012c02509521ca41538054804b05b411e820901460054002808f2df604640eb4021802a004c0b8816f009a03bc03b885d02a100560fc8001800a009401e8015065a05c400e8671004e00dc010845f000201340cb4021869600da00ac025007a1a0400981070fee044c00a833702e225b4051801305760794002808d008a0a9c255807107021cd401040459f2e038406d8fe7207a011498540158146018400286a1004a) (q (ReplayFast.packedGroup 3 0xc645a786f31aa60aac7039589050a0c6c5a188a12bad000e0068009029e030c05c80a5001e10a44f38b5d1bb6377400183c100ba0e0418c873509021a041f786570735003e0528db6801b0024061842900120294008829d035e165c0619259001659ac287801506ea004c0068b49001e061c02b8aa316160a1459e87590636072a00ac009018602e45ca4013835e161c06b80a88023002405c80a500a249646db800b2cd6004c28780111bb5004e06180b916be035c594401181ae268cb1c8ce8801b003459581af19e900260b68008801f0dfc023400da4b20452004c00301d9001e3fb81070007003c00480030286) (ReplayFast.packedGroup 1 0x1c00080050006002406180c6800700240528003053a06bc006814f0b2e030c05c842922662dd40ee8b7d172a49641e0800b2cd622b435d8b3513ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36887 : (runProg 6 (evenMask 217) (s36887,get4 s36887 0) p36887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h40 h60 h76 h80 h88 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3273,Z7007,(R u1 Z3 1)⟩,⟨Z984,Z4351,Z984,Z984⟩,⟨Z1753,(R (R Z5311 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2492 49),Z5800,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3528,(R (R Z7312 u40 40) u104 104),(R u76 Z175 76)⟩,⟨(R Z1195 u88 88),Z4603,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1947 u40 40),(R Z5413 u20 20),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2628,Z6184,Z2628,Z2628⟩⟩,⟨⟨(R Z481 u12 12),Z3760,(R Z7637 u88 88),(R Z481 u12 12)⟩,⟨Z1394,(R Z5074 u20 20),Z1394,Z1394⟩,⟨Z2187,Z5541,Z2187,Z2187⟩,⟨(R Z2812 u39 39),Z6512,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u16 Z682 16),Z4156,(R (R Z7772 u40 40) u104 104),(R u16 Z682 16)⟩,⟨(R u29 Z1510 29),Z5177,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),Z5661,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3011,(R (R Z6798 u40 40) u104 104),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3311 u124 124),(R Z7056 u88 88),(R u65 Z29 65)⟩,⟨Z1039,Z4427,Z1039,Z1039⟩,⟨(R u103 Z1797 103),(R (R (R Z5337 u20 20) u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2516 113),(R (R Z5847 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3585,Z7346,(R u8 Z262 8)⟩,⟨Z1254,(R (R Z4664 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u103 Z2015 103),Z5441,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2679 u124 124),Z6260,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z503,Z3822,(R Z7657 u88 88),Z503⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5098,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2223,Z5577,Z2223,Z2223⟩,⟨Z2840,Z6552,Z2840,Z2840⟩⟩,⟨⟨Z776,Z4196,(R (R Z7806 u40 40) u104 104),Z776⟩,⟨(R u29 Z1557 29),(R Z5203 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z5701,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3048 u124 124),Z6841,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,(R (R Z7120 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z1114,Z4511,Z1114,Z1114⟩,⟨Z1833,(R Z5358 u20 20),Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3642,(R Z7510 u88 88),Z300⟩,⟨Z1332,Z4703,Z1332,Z1332⟩,⟨(R u109 Z2116 109),Z5480,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2754,Z6378,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z543 76),Z3857,(R Z7686 u88 88),(R u76 Z543 76)⟩,⟨(R u29 Z1472 29),Z5122,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2247,Z5601,Z2247,Z2247⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6604 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4235,Z7852,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z5242,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2381,Z5736,Z2381,Z2381⟩,⟨Z3182,Z6883,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,(R Z7176 u88 88),(R u1 Z102 1)⟩,⟨Z1154,Z4547,Z1154,Z1154⟩,⟨(R Z1867 u104 104),(R Z5385 u20 20),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2587 49),(R (R Z6072 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3716,(R (R (R Z7570 u40 40) u88 88) u104 104),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1359,(R (R Z4727 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2166,Z5511,Z2166,Z2166⟩,⟨Z2778,(R Z6456 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z606 76),Z3885,Z7734,(R u76 Z606 76)⟩,⟨(R u93 Z1494 93),Z5147,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u76 Z2283 76),Z5623,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z2969 u60 60),Z6660,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z934,(R Z4277 u20 20),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5283,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5756,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3229,(R (R (R Z6974 u40 40) u88 88) u104 104),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3280,(R (R Z7012 u40 40) u104 104),(R u1 Z15 1)⟩,⟨Z1017,(R (R Z4359 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1758,(R Z5316 u20 20),Z1758,Z1758⟩,⟨(R u49 Z2503 49),(R (R Z5808 u60 60) u124 124),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3536,Z7323,(R u76 Z187 76)⟩,⟨(R Z1199 u88 88),(R (R Z4611 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1956,Z5420,Z1956,Z1956⟩,⟨(R (R Z2652 u20 20) u60 60),Z6196,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z488 76),Z3765,(R Z7643 u88 88),(R u76 Z488 76)⟩,⟨Z1402,(R Z5078 u20 20),Z1402,Z1402⟩,⟨Z2198,Z5549,Z2198,Z2198⟩,⟨Z2820,Z6528,Z2820,Z2820⟩⟩,⟨⟨(R Z718 u80 80),Z4172,Z7776,(R Z718 u80 80)⟩,⟨(R u93 Z1530 93),Z5183,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),Z5667,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3021 u60 60),(R Z6819 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3315 u124 124),(R (R Z7087 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u29 Z1056 29),Z4455,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1809 103),(R Z5341 u20 20),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),Z5852,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z282,Z3595,Z7367,Z282⟩,⟨(R u93 Z1287 93),Z4679,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),Z5455,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2708 113),Z6284,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z3826,(R (R (R Z7662 u40 40) u88 88) u104 104),Z512⟩,⟨(R u76 Z1442 76),Z5104,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2230,(R (R Z5581 u60 60) u124 124),Z2230,Z2230⟩,⟨Z2847,Z6561,Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4204,(R (R Z7810 u40 40) u104 104),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1567 29),Z5217,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z5712,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3105,Z6850,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,Z7135,(R u65 Z68 65)⟩,⟨Z1127,Z4527,Z1127,Z1127⟩,⟨Z1846,(R Z5364 u20 20),Z1846,Z1846⟩,⟨(R u113 Z2554 113),(R (R Z5922 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3651,(R (R Z7531 u40 40) u104 104),(R u103 Z342 103)⟩,⟨Z1343,Z4708,Z1343,Z1343⟩,⟨Z2136,Z5492,Z2136,Z2136⟩,⟨Z2762,Z6408,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z547 76),Z3873,Z7698,(R u76 Z547 76)⟩,⟨(R u29 Z1478 29),Z5129,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z5605 u60 60) u124 124),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u49 Z2895 49),(R (R Z6612 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z905 u20 20),Z4240,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u16 Z1625 16),Z5259,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2386 45),Z5741,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3197,Z6899,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R Z7231 u88 88),(R u65 Z116 65)⟩,⟨Z1167,Z4555,Z1167,Z1167⟩,⟨Z1871,(R Z5398 u20 20),Z1871,Z1871⟩,⟨(R u49 Z2591 49),Z6093,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3726,(R (R Z7589 u40 40) u104 104),(R (R u8 Z376 8) u40 40)⟩,⟨Z1369,(R Z5057 u20 20),Z1369,Z1369⟩,⟨Z2174,Z5521,Z2174,Z2174⟩,⟨Z2782,(R Z6468 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4126 u20 20),(R (R Z7743 u40 40) u104 104),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z5643,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,Z6680,Z2979,Z2979⟩⟩,⟨⟨(R Z959 u20 20),(R Z4297 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5296,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2454 16),Z5779,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3237,(R (R Z6984 u40 40) u104 104),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,Z7019,(R u65 Z21 65)⟩,⟨Z1025,Z4368,Z1025,Z1025⟩,⟨Z1762,(R Z5322 u20 20),Z1762,Z1762⟩,⟨(R u113 Z2508 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3545,(R Z7334 u88 88),(R u65 Z221 65)⟩,⟨Z1205,Z4619,Z1205,Z1205⟩,⟨Z1968,(R (R Z5428 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2661,Z6208,Z2661,Z2661⟩⟩,⟨⟨Z495,Z3794,(R Z7647 u88 88),Z495⟩,⟨Z1408,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1408,Z1408⟩,⟨Z2211,Z5567,Z2211,Z2211⟩,⟨(R u103 Z2827 103),(R (R Z6538 u40 40) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z722,(R (R Z4179 u60 60) u124 124),(R (R Z7798 u40 40) u104 104),Z722⟩,⟨(R u93 Z1534 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z5673,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3037,(R Z6823 u88 88),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,(R Z7108 u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z4463,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R Z5346 u20 20),Z1818,Z1818⟩,⟨(R u49 Z2525 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3615,(R (R Z7374 u40 40) u104 104),Z292⟩,⟨Z1307,Z4687,Z1307,Z1307⟩,⟨(R (R u103 Z2026 103) u104 104),Z5462,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2731,(R Z6356 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z531,Z3843,(R (R (R Z7666 u40 40) u88 88) u104 104),Z531⟩,⟨Z1450,Z5110,Z1450,Z1450⟩,⟨Z2237,(R (R Z5585 u60 60) u124 124),Z2237,Z2237⟩,⟨(R Z2864 u40 40),Z6574,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4215,(R (R Z7815 u40 40) u104 104),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1581 93),Z5229,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z5718,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6858 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3424,(R (R Z7146 u40 40) u104 104),Z87⟩,⟨Z1141,Z4534,Z1141,Z1141⟩,⟨Z1853,(R (R (R Z5370 u20 20) u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z5996,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3674,(R (R Z7540 u40 40) u104 104),(R u103 Z346 103)⟩,⟨Z1349,Z4715,Z1349,Z1349⟩,⟨Z2156,Z5499,Z2156,Z2156⟩,⟨Z2769,(R (R Z6420 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z564,Z3877,(R (R Z7707 u40 40) u104 104),Z564⟩,⟨(R u93 Z1486 93),Z5136,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2269,Z5612,Z2269,Z2269⟩,⟨(R u113 Z2933 113),(R (R Z6624 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z921,Z4247,Z921,Z921⟩,⟨Z1645,Z5266,Z1645,Z1645⟩,⟨(R u109 Z2409 109),Z5745,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3205,(R (R Z6924 u40 40) u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R (R Z7257 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1172,Z4568,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5403 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2605 113),Z6132,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,(R (R Z7607 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1380,Z5066,Z1380,Z1380⟩,⟨Z2178,Z5528,Z2178,Z2178⟩,⟨Z2786,(R Z6485 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4134,(R (R Z7747 u40 40) u104 104),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1502 29),Z5160,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),(R (R Z5647 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2992,(R Z6719 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z968,Z4314,Z968,Z968⟩,⟨Z1723,Z5302,Z1723,Z1723⟩,⟨(R Z2482 u104 104),Z5785,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3260,(R (R Z6993 u40 40) u104 104),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3304,Z7034,(R u65 Z25 65)⟩,⟨Z1035,(R (R Z4410 u60 60) u124 124),Z1035,Z1035⟩,⟨(R Z1788 u39 39),(R Z5330 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),Z5843,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,(R Z7341 u88 88),(R u65 Z233 65)⟩,⟨(R u8 Z1215 8),Z4655,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1973 u104 104),Z5437,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2673,Z6240,Z2673,Z2673⟩⟩,⟨⟨(R u76 Z499 76),Z3811,(R (R (R Z7652 u40 40) u88 88) u104 104),(R u76 Z499 76)⟩,⟨Z1412,Z5093,Z1412,Z1412⟩,⟨Z2217,Z5571,Z2217,Z2217⟩,⟨Z2831,Z6543,Z2831,Z2831⟩⟩,⟨⟨(R Z771 u80 80),Z4184,(R (R Z7802 u40 40) u104 104),(R Z771 u80 80)⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨(R u45 Z2330 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3043,(R Z6828 u88 88),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3333,(R Z7114 u88 88),(R u1 Z44 1)⟩,⟨Z1102,Z4479,Z1102,Z1102⟩,⟨Z1826,(R Z5350 u20 20),Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z5865,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3633,(R (R Z7493 u40 40) u104 104),(R Z296 u72 72)⟩,⟨Z1323,(R (R Z4698 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2083,Z5474,Z2083,Z2083⟩,⟨Z2745,Z6368,Z2745,Z2745⟩⟩,⟨⟨(R Z537 u12 12),Z3853,(R Z7679 u88 88),(R Z537 u12 12)⟩,⟨(R Z1461 u124 124),Z5116,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2241,Z5591,Z2241,Z2241⟩,⟨Z2868,Z6588,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4228,Z7830,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5233,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z5723,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3169,(R (R Z6862 u40 40) u104 104),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z7156,(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R (R Z4541 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,(R Z5377 u20 20),Z1860,Z1860⟩,⟨(R u49 Z2577 49),Z6020,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3708,(R (R Z7544 u40 40) u104 104),(R u8 Z356 8)⟩,⟨Z1355,(R (R Z4722 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2161,Z5505,Z2161,Z2161⟩,⟨Z2774,Z6432,Z2774,Z2774⟩⟩,⟨⟨(R u76 Z599 76),Z3881,(R (R Z7711 u40 40) u104 104),(R u76 Z599 76)⟩,⟨(R u93 Z1490 93),Z5143,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u76 Z2275 76),Z5619,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2946,Z6636,Z2946,Z2946⟩⟩,⟨⟨Z927,Z4252,Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),Z5279,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5749,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3209,Z6954,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3503,(R (R Z7270 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1190,Z4595,Z1190,Z1190⟩,⟨Z1941,(R (R (R Z5409 u20 20) u60 60) u124 124),Z1941,Z1941⟩,⟨(R u113 Z2615 113),Z6148,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3739,Z7630,(R u65 Z452 65)⟩,⟨Z1386,(R (R Z5070 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2183,Z5537,Z2183,Z2183⟩,⟨Z2796,Z6500,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4148,Z7757,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z5172,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z5654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2996 u124 124),(R (R Z6756 u40 40) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z972,Z4332,Z972,Z972⟩,⟨Z1735,(R (R Z5307 u60 60) u124 124),Z1735,Z1735⟩,⟨(R (R Z2486 u80 80) u104 104),Z5796,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3266,Z6999,Z3266,Z3266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3274,(R (R Z7009 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z985,Z4354,Z985,Z985⟩,⟨Z1754,Z5312,Z1754,Z1754⟩,⟨(R u49 Z2496 49),Z5801,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3530,Z7313,(R u76 Z176 76)⟩,⟨(R Z1196 u88 88),Z4604,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5414 u20 20),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2649 u60 60),(R Z6188 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z483 u12 12),Z3761,(R Z7640 u88 88),(R Z483 u12 12)⟩,⟨Z1395,(R Z5075 u20 20),Z1395,Z1395⟩,⟨Z2188,Z5544,Z2188,Z2188⟩,⟨Z2815,Z6516,Z2815,Z2815⟩⟩,⟨⟨Z696,Z4163,(R (R Z7773 u40 40) u104 104),Z696⟩,⟨(R u93 Z1527 93),Z5179,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z5662,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3016,Z6809,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3312 u124 124),Z7057,(R u65 Z30 65)⟩,⟨(R Z1040 u88 88),Z4435,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1799,(R Z5338 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z5848,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3586,Z7351,(R u8 Z263 8)⟩,⟨(R u29 Z1255 29),Z4667,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),Z5443,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2680 u124 124),(R (R Z6264 u40 40) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z504,Z3823,(R Z7658 u88 88),Z504⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5099 u60 60) u124 124),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2224,(R (R Z5578 u60 60) u124 124),Z2224,Z2224⟩,⟨Z2841,Z6556,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4198,(R (R Z7807 u40 40) u104 104),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1564 29),(R Z5204 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3049 u124 124),Z6842,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7126,(R u65 Z65 65)⟩,⟨Z1116,Z4515,Z1116,Z1116⟩,⟨Z1834,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2551 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3644,(R Z7511 u88 88),(R u8 Z308 8)⟩,⟨Z1336,Z4704,Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z5489,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2755,Z6392,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z544 76),Z3861,(R Z7687 u88 88),(R u76 Z544 76)⟩,⟨(R u29 Z1473 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2253,Z5602,Z2253,Z2253⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6606 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4236,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R (R Z5244 u60 60) u124 124),Z1606,Z1606⟩,⟨Z2382,Z5737,Z2382,Z2382⟩,⟨Z3183,Z6888,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,(R (R Z7207 u40 40) u104 104),(R u1 Z103 1)⟩,⟨Z1155,Z4548,Z1155,Z1155⟩,⟨Z1868,(R (R (R Z5387 u20 20) u60 60) u124 124),Z1868,Z1868⟩,⟨(R u49 Z2588 49),Z6074,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3718,(R Z7573 u88 88),(R u8 Z365 8)⟩,⟨Z1360,(R (R Z4728 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2170,Z5515,Z2170,Z2170⟩,⟨Z2779,(R (R (R Z6461 u40 40) u88 88) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u76 Z607 76),Z3886,Z7735,(R u76 Z607 76)⟩,⟨(R u93 Z1495 93),Z5150,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u76 Z2286 76),Z5633,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z2970 u60 60),Z6664,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z936,(R Z4280 u20 20),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5293,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2424 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3233,(R Z6977 u88 88),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3284,(R (R Z7013 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z1018,Z4363,Z1018,Z1018⟩,⟨Z1759,(R Z5317 u20 20),Z1759,Z1759⟩,⟨(R u49 Z2505 49),Z5809,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3538,Z7330,(R Z190 u72 72)⟩,⟨Z1200,(R (R Z4612 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1957,Z5424,Z1957,Z1957⟩,⟨(R (R Z2653 u20 20) u60 60),Z6200,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z489 76),Z3767,(R (R (R Z7644 u40 40) u88 88) u104 104),(R u76 Z489 76)⟩,⟨Z1404,(R Z5079 u20 20),Z1404,Z1404⟩,⟨Z2199,Z5550,Z2199,Z2199⟩,⟨(R u103 Z2821 103),Z6534,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z719 u80 80),Z4175,Z7779,(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3022 u60 60),(R Z6820 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z3316 u124 124),Z7096,Z35⟩,⟨(R u93 Z1070 93),(R (R Z4458 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1810 103),(R Z5342 u20 20),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2522,(R (R Z5854 u60 60) u124 124),Z2522,Z2522⟩⟩,⟨⟨Z283,Z3596,(R (R Z7370 u40 40) u104 104),Z283⟩,⟨(R u93 Z1292 93),(R (R Z4682 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2023 103),Z5459,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2713 113),Z6288,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z525,Z3827,(R (R (R Z7663 u40 40) u88 88) u104 104),Z525⟩,⟨Z1444,Z5106,Z1444,Z1444⟩,⟨Z2233,Z5582,Z2233,Z2233⟩,⟨Z2853,Z6565,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4207,(R (R Z7811 u40 40) u104 104),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1568 29),Z5218,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6855,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R (R Z7137 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z1128,Z4528,Z1128,Z1128⟩,⟨Z1847,(R Z5366 u20 20),Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z5976,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3652,Z7532,Z343⟩,⟨Z1345,(R (R Z4710 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2150,Z5493,Z2150,Z2150⟩,⟨Z2763,Z6410,Z2763,Z2763⟩⟩,⟨⟨(R u76 Z548 76),Z3874,Z7703,(R u76 Z548 76)⟩,⟨(R u29 Z1483 29),Z5131,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5606,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u113 Z2921 113),(R (R Z6616 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4242 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u16 Z1626 16),Z5261,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2394 45),Z5742,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,(R (R Z6909 u40 40) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R Z7235 u88 88),(R u65 Z117 65)⟩,⟨Z1169,Z4556,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5399 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2602 113),Z6108,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3729,Z7590,Z406⟩,⟨Z1370,Z5058,Z1370,Z1370⟩,⟨Z2175,Z5522,Z2175,Z2175⟩,⟨Z2783,(R Z6470 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4130,(R (R Z7744 u40 40) u104 104),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1499 93),Z5155,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2301 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2989,Z6692,Z2989,Z2989⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4302 u20 20) u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5299,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2456 u40 40),(R (R Z5780 u60 60) u124 124),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3242,Z6987,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3298,Z7020,(R u65 Z22 65)⟩,⟨Z1029,Z4376,Z1029,Z1029⟩,⟨Z1763,(R Z5323 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2509 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,(R (R (R Z7335 u40 40) u88 88) u104 104),(R u65 Z226 65)⟩,⟨(R u8 Z1209 8),Z4620,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1969,Z5432,Z1969,Z1969⟩,⟨Z2666,Z6216,Z2666,Z2666⟩⟩,⟨⟨(R u76 Z496 76),Z3797,(R Z7649 u88 88),(R u76 Z496 76)⟩,⟨Z1409,(R Z5086 u20 20),Z1409,Z1409⟩,⟨Z2212,Z5568,Z2212,Z2212⟩,⟨Z2828,(R (R Z6539 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z724,(R (R Z4180 u60 60) u124 124),(R (R Z7799 u40 40) u104 104),Z724⟩,⟨(R u93 Z1535 93),Z5188,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z5675,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3038,(R Z6824 u88 88),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,(R (R (R Z7110 u40 40) u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4467,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R Z5347 u20 20),Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z3619,(R (R Z7375 u40 40) u104 104),Z293⟩,⟨Z1309,Z4691,Z1309,Z1309⟩,⟨(R (R u103 Z2027 103) u104 104),Z5463,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2734,Z6360,Z2734,Z2734⟩⟩,⟨⟨(R Z533 u12 12),Z3847,(R Z7670 u88 88),(R Z533 u12 12)⟩,⟨(R u76 Z1451 76),Z5111,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2238,Z5586,Z2238,Z2238⟩,⟨(R Z2865 u40 40),Z6576,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R u16 Z793 16),Z4219,(R (R Z7816 u40 40) u104 104),(R u16 Z793 16)⟩,⟨(R u93 Z1582 93),Z5230,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z5720,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6859 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3427,(R (R Z7147 u40 40) u104 104),Z88⟩,⟨(R Z1142 u88 88),Z4535,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,(R Z5372 u20 20),Z1854,Z1854⟩,⟨Z2574,(R (R Z5998 u40 40) u104 104),Z2574,Z2574⟩⟩,⟨⟨(R Z347 u72 72),Z3675,(R (R Z7541 u40 40) u104 104),(R Z347 u72 72)⟩,⟨Z1350,Z4716,Z1350,Z1350⟩,⟨Z2157,(R (R Z5500 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2771,Z6424,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z593 76),Z3878,(R (R Z7708 u40 40) u104 104),(R u76 Z593 76)⟩,⟨(R u93 Z1487 93),Z5137,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2270,Z5613,Z2270,Z2270⟩,⟨(R u113 Z2934 113),(R (R Z6628 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z922,Z4248,Z922,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),Z5267,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5746,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3206,Z6925,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R (R Z7266 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1173,(R (R Z4579 u60 60) u124 124),Z1173,Z1173⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5404 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2612 113),(R (R Z6140 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3735,(R (R Z7609 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1383,Z5067,Z1383,Z1383⟩,⟨Z2179,(R (R Z5529 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2787,(R Z6489 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4136,Z7748,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z5161,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z5648,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2993 u124 124),(R (R Z6723 u40 40) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z969,Z4320,Z969,Z969⟩,⟨Z1725,Z5303,Z1725,Z1725⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5786 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3261,Z6994,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3305,Z7035,(R u65 Z26 65)⟩,⟨(R Z1036 u88 88),(R (R Z4411 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1789,(R Z5334 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2513 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3575,(R Z7342 u88 88),Z244⟩,⟨(R u8 Z1217 8),Z4659,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1974 u104 104),Z5438,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2675 u124 124),Z6244,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u76 Z500 76),Z3818,(R Z7653 u88 88),(R u76 Z500 76)⟩,⟨Z1413,Z5095,Z1413,Z1413⟩,⟨Z2219,Z5572,Z2219,Z2219⟩,⟨(R u103 Z2832 103),Z6544,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z772 u80 80),Z4187,(R (R Z7803 u40 40) u104 104),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5196 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z5698,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3044,(R (R Z6831 u40 40) u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,(R Z7115 u88 88),(R u1 Z45 1)⟩,⟨Z1107,(R (R Z4502 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1827,(R Z5351 u20 20),Z1827,Z1827⟩,⟨(R u49 Z2531 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3637,(R (R (R Z7504 u40 40) u88 88) u104 104),(R Z297 u72 72)⟩,⟨Z1327,(R (R Z4699 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5475,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2748,(R (R Z6370 u40 40) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u76 Z539 76),Z3854,(R Z7681 u88 88),(R u76 Z539 76)⟩,⟨(R u29 Z1468 29),Z5117,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z5593,Z2242,Z2242⟩,⟨Z2871,Z6592,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4231,Z7840,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5234,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),Z5724,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3176,Z6863,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z7164,(R u1 Z99 1)⟩,⟨Z1146,(R (R Z4542 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1864,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z6060,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3710,(R (R Z7545 u40 40) u104 104),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1356,(R (R Z4723 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2162,(R (R Z5506 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2775,Z6440,Z2775,Z2775⟩⟩,⟨⟨(R u76 Z600 76),Z3882,Z7716,(R u76 Z600 76)⟩,⟨(R u93 Z1491 93),Z5144,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u76 Z2277 76),Z5620,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z2952,Z6644,Z2952,Z2952⟩⟩,⟨⟨Z931,(R Z4253 u20 20),Z931,Z931⟩,⟨(R (R Z1657 u80 80) u88 88),Z5280,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2420 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3211,Z6956,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3505,(R (R Z7271 u40 40) u104 104),Z141⟩,⟨Z1191,Z4596,Z1191,Z1191⟩,⟨Z1943,(R Z5410 u20 20),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6160,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z3756,(R Z7633 u88 88),Z455⟩,⟨Z1388,Z5071,Z1388,Z1388⟩,⟨Z2184,Z5538,Z2184,Z2184⟩,⟨(R Z2808 u39 39),(R (R Z6502 u40 40) u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4151,(R (R Z7769 u40 40) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z5174,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z5658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z6766,Z2997,Z2997⟩⟩,⟨⟨Z979,Z4336,Z979,Z979⟩,⟨Z1736,Z5308,Z1736,Z1736⟩,⟨(R (R Z2487 u80 80) u104 104),Z5797,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3267,(R (R Z7001 u40 40) u104 104),Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3278,(R (R Z7010 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z986,Z4356,Z986,Z986⟩,⟨Z1755,(R Z5313 u20 20),Z1755,Z1755⟩,⟨(R u49 Z2499 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3531,Z7318,(R u76 Z181 76)⟩,⟨(R Z1197 u88 88),Z4608,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1949,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1949,Z1949⟩,⟨(R (R Z2650 u20 20) u60 60),Z6192,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z485 u12 12),Z3762,(R Z7641 u88 88),(R Z485 u12 12)⟩,⟨Z1396,(R Z5076 u20 20),Z1396,Z1396⟩,⟨Z2189,Z5546,Z2189,Z2189⟩,⟨(R u103 Z2816 103),Z6520,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z714,Z4167,(R (R Z7774 u40 40) u104 104),Z714⟩,⟨(R u93 Z1528 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z5665,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R (R Z6810 u40 40) u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3313 u124 124),(R (R Z7060 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z1041 u88 88),Z4447,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1800,(R Z5339 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2518 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z3589,(R (R Z7354 u40 40) u104 104),Z267⟩,⟨(R u93 Z1281 93),Z4671,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2019 103),Z5449,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2682 49),Z6272,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z505,Z3824,(R (R (R Z7660 u40 40) u88 88) u104 104),Z505⟩,⟨Z1440,Z5100,Z1440,Z1440⟩,⟨Z2225,Z5579,Z2225,Z2225⟩,⟨Z2844,Z6557,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z780 16),Z4200,(R (R Z7808 u40 40) u104 104),(R u16 Z780 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3050 u124 124),(R (R Z6848 u40 40) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R (R Z7129 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1117,Z4516,Z1117,Z1117⟩,⟨Z1838,(R Z5361 u20 20),Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z5871,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3647,(R (R Z7514 u40 40) u104 104),Z340⟩,⟨Z1341,Z4706,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z5490,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2756,Z6396,Z2756,Z2756⟩⟩,⟨⟨(R u76 Z545 76),Z3866,(R (R Z7689 u40 40) u104 104),(R u76 Z545 76)⟩,⟨(R u29 Z1474 29),Z5127,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2263 u60 60),Z5603,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6608 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4238,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),Z5253,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2383 45),Z5739,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3195,Z6890,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,(R Z7229 u88 88),(R u1 Z104 1)⟩,⟨Z1160,Z4551,Z1160,Z1160⟩,⟨(R Z1869 u104 104),(R Z5388 u20 20),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2589 49),Z6076,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3719,(R Z7575 u88 88),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1362,Z4731,Z1362,Z1362⟩,⟨Z2171,Z5516,Z2171,Z2171⟩,⟨Z2780,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z611 76),Z4123,(R (R Z7741 u40 40) u104 104),(R u76 Z611 76)⟩,⟨(R u93 Z1496 93),Z5151,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2289 u124 124),(R (R Z5635 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z2972 u60 60),Z6668,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4288 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5294,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R (R Z5771 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3234,(R Z6979 u88 88),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3292,(R (R Z7014 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z1023,Z4364,Z1023,Z1023⟩,⟨Z1760,(R Z5318 u20 20),Z1760,Z1760⟩,⟨(R u113 Z2506 113),(R (R Z5811 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3540,(R Z7332 u88 88),Z194⟩,⟨Z1203,Z4615,Z1203,Z1203⟩,⟨Z1960,Z5426,Z1960,Z1960⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6201 u40 40) u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z491,Z3774,(R Z7645 u88 88),Z491⟩,⟨Z1406,(R Z5083 u20 20),Z1406,Z1406⟩,⟨Z2209,Z5552,Z2209,Z2209⟩,⟨Z2822,Z6536,Z2822,Z2822⟩⟩,⟨⟨(R Z720 u80 80),Z4176,Z7794,(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),Z5185,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z5670,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3023 u60 60),(R (R (R Z6821 u40 40) u88 88) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,Z7105,(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R (R Z4459 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1811,(R Z5343 u20 20),Z1811,Z1811⟩,⟨(R u49 Z2523 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3613,(R (R Z7371 u40 40) u104 104),Z290⟩,⟨(R u93 Z1293 93),(R (R Z4683 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5460,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2714 113),Z6352,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z529,Z3829,(R (R (R Z7664 u40 40) u88 88) u104 104),Z529⟩,⟨(R u76 Z1445 76),Z5108,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2235,Z5583,Z2235,Z2235⟩,⟨Z2855,(R (R Z6570 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u16 Z787 16),Z4211,(R (R Z7812 u40 40) u104 104),(R u16 Z787 16)⟩,⟨(R u29 Z1569 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z5715,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6856 u40 40) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3420,Z7143,(R u65 Z70 65)⟩,⟨Z1131,Z4531,Z1131,Z1131⟩,⟨Z1848,(R Z5368 u20 20),Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z5988,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3671,Z7537,(R u103 Z344 103)⟩,⟨Z1347,(R (R Z4711 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2151,Z5494,Z2151,Z2151⟩,⟨Z2764,Z6412,Z2764,Z2764⟩⟩,⟨⟨Z551,Z3875,(R (R Z7705 u40 40) u104 104),Z551⟩,⟨(R u93 Z1484 93),Z5133,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5607,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u113 Z2927 113),(R (R Z6617 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4243 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1628,Z5263,Z1628,Z1628⟩,⟨(R u45 Z2395 45),Z5743,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3199,Z6914,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R Z7237 u88 88),(R u65 Z118 65)⟩,⟨Z1170,Z4564,Z1170,Z1170⟩,⟨(R u109 Z1905 109),(R (R (R Z5400 u20 20) u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),Z6128,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3730,(R (R Z7597 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1375,Z5062,Z1375,Z1375⟩,⟨Z2176,Z5525,Z2176,Z2176⟩,⟨Z2784,(R Z6472 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u76 Z615 76),Z4131,(R (R Z7745 u40 40) u104 104),(R u76 Z615 76)⟩,⟨Z1500,Z5158,Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z5645,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2990,Z6696,Z2990,Z2990⟩⟩,⟨⟨Z962,(R (R (R Z4304 u20 20) u60 60) u124 124),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5300 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2467,Z5781,Z2467,Z2467⟩,⟨Z3245,Z6989,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3299,Z7024,(R u65 Z23 65)⟩,⟨Z1030,Z4380,Z1030,Z1030⟩,⟨Z1765,(R Z5325 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z5816,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,(R Z7336 u88 88),(R u65 Z227 65)⟩,⟨Z1210,Z4652,Z1210,Z1210⟩,⟨(R Z1971 u104 104),Z5434,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2667,Z6224,Z2667,Z2667⟩⟩,⟨⟨(R u76 Z497 76),Z3799,(R Z7650 u88 88),(R u76 Z497 76)⟩,⟨Z1410,(R Z5087 u20 20),Z1410,Z1410⟩,⟨Z2213,(R (R Z5569 u60 60) u124 124),Z2213,Z2213⟩,⟨(R u103 Z2829 103),(R (R Z6540 u40 40) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z729 16),Z4182,(R (R Z7800 u40 40) u104 104),(R u16 Z729 16)⟩,⟨(R u93 Z1536 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2328 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3041,(R Z6826 u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R Z7111 u88 88),(R u1 Z42 1)⟩,⟨Z1091,Z4474,Z1091,Z1091⟩,⟨Z1821,(R Z5348 u20 20),Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R (R Z5863 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3620,Z7380,(R Z294 u72 72)⟩,⟨Z1321,Z4694,Z1321,Z1321⟩,⟨(R (R u103 Z2028 103) u104 104),Z5468,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2742,Z6364,Z2742,Z2742⟩⟩,⟨⟨(R Z534 u12 12),Z3850,(R Z7671 u88 88),(R Z534 u12 12)⟩,⟨(R u76 Z1453 76),(R (R Z5112 u60 60) u124 124),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2239,Z5587,Z2239,Z2239⟩,⟨(R Z2866 u40 40),Z6578,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4220,(R (R Z7817 u40 40) u104 104),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1583 93),Z5231,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),Z5721,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6860 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3428,(R (R Z7149 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),Z4536,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1858,(R Z5373 u20 20),Z1858,Z1858⟩,⟨Z2575,(R (R Z6000 u40 40) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z354 8),Z3677,(R (R Z7542 u40 40) u104 104),(R u8 Z354 8)⟩,⟨Z1353,Z4719,Z1353,Z1353⟩,⟨Z2158,Z5501,Z2158,Z2158⟩,⟨Z2772,Z6426,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z594 76),Z3879,(R (R Z7709 u40 40) u104 104),(R u76 Z594 76)⟩,⟨(R u93 Z1488 93),Z5139,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u76 Z2272 76),(R (R Z5614 u60 60) u124 124),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u113 Z2939 113),Z6630,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z923,Z4250,Z923,Z923⟩,⟨(R Z1654 u88 88),(R (R Z5274 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2411 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3207,Z6930,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R (R Z7267 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1186,(R (R Z4580 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1924,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2613 113),Z6144,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3737,(R (R Z7610 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1384,Z5068,Z1384,Z1384⟩,⟨Z2180,Z5533,Z2180,Z2180⟩,⟨Z2791,(R Z6492 u88 88),Z2791,Z2791⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4139,Z7749,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2308 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2994 u124 124),(R (R Z6740 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z970,Z4327,Z970,Z970⟩,⟨Z1726,(R (R Z5304 u60 60) u124 124),Z1726,Z1726⟩,⟨(R Z2484 u80 80),(R (R Z5787 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3263,Z6995,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3306,Z7036,(R u65 Z27 65)⟩,⟨(R Z1037 u88 88),(R (R Z4412 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1791 u39 39),(R Z5335 u20 20),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2514 113),Z5845,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3581,Z7344,Z247⟩,⟨(R u8 Z1221 8),(R (R Z4662 u60 60) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1975,Z5439,Z1975,Z1975⟩,⟨(R Z2676 u124 124),Z6252,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u76 Z501 76),Z3820,(R Z7654 u88 88),(R u76 Z501 76)⟩,⟨Z1414,Z5096,Z1414,Z1414⟩,⟨Z2220,(R (R Z5574 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u103 Z2833 103),Z6546,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z773 u80 80),Z4188,(R (R Z7804 u40 40) u104 104),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5197 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3046 u124 124),Z6839,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R Z7116 u88 88),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z4503 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1828,(R Z5352 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2532 49),(R (R Z5867 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z3639,(R Z7505 u88 88),Z298⟩,⟨Z1329,(R (R Z4700 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z5476,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2749,(R (R Z6372 u40 40) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z541 76),Z3855,(R Z7684 u88 88),(R u76 Z541 76)⟩,⟨(R u29 Z1470 29),Z5118,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,(R (R Z5595 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2877,Z6596,Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4232,Z7847,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5236,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z5733,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3180,Z6868,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,Z7170,(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),(R (R Z4543 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1865 u104 104),(R Z5380 u20 20),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2579 49),Z6064,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3712,Z7550,(R u8 Z359 8)⟩,⟨Z1357,(R (R Z4724 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2164,(R (R Z5507 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2776,Z6444,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z601 76),Z3883,Z7731,(R u76 Z601 76)⟩,⟨(R u93 Z1492 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2279,Z5621,Z2279,Z2279⟩,⟨Z2953,Z6648,Z2953,Z2953⟩⟩,⟨⟨Z932,(R Z4254 u20 20),Z932,Z932⟩,⟨(R (R Z1658 u80 80) u88 88),Z5281,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3216,(R (R Z6963 u40 40) u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3506,Z7281,(R u8 Z154 8)⟩,⟨Z1192,Z4599,Z1192,Z1192⟩,⟨(R Z1945 u40 40),(R Z5411 u20 20),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2617 113),Z6164,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z3758,(R Z7634 u88 88),Z459⟩,⟨Z1390,Z5072,Z1390,Z1390⟩,⟨Z2185,(R (R Z5539 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z2810 u39 39),(R (R Z6504 u40 40) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4152,(R (R Z7770 u40 40) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z5659,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u124 124),Z6770,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z980,Z4343,Z980,Z980⟩,⟨Z1737,Z5309,Z1737,Z1737⟩,⟨(R u49 Z2490 49),Z5798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3268,Z7002,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3279,(R (R Z7011 u40 40) u104 104),(R u1 Z11 1)⟩,⟨Z988,(R (R Z4358 u60 60) u124 124),Z988,Z988⟩,⟨Z1756,(R Z5314 u20 20),Z1756,Z1756⟩,⟨(R u49 Z2502 49),Z5807,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3533,(R Z7320 u88 88),(R u76 Z182 76)⟩,⟨(R Z1198 u88 88),(R (R Z4610 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1950 u40 40),(R (R (R Z5416 u20 20) u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2651 u20 20),Z6193,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u76 Z486 76),Z3763,(R Z7642 u88 88),(R u76 Z486 76)⟩,⟨Z1401,(R Z5077 u20 20),Z1401,Z1401⟩,⟨Z2197,(R (R Z5548 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u103 Z2819 103),Z6524,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z715,Z4170,(R (R Z7775 u40 40) u104 104),Z715⟩,⟨(R u93 Z1529 93),Z5181,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),Z5666,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3020 u60 60),(R Z6818 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3314,Z7066,(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z4451,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),(R Z5340 u20 20),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2519 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3591,(R (R Z7362 u40 40) u104 104),Z281⟩,⟨(R u93 Z1286 93),Z4675,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2021 103),(R (R Z5451 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2693 49),Z6280,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z510,Z3825,(R (R (R Z7661 u40 40) u88 88) u104 104),Z510⟩,⟨Z1441,Z5103,Z1441,Z1441⟩,⟨Z2229,Z5580,Z2229,Z2229⟩,⟨Z2845,Z6560,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z781 16),Z4203,(R (R Z7809 u40 40) u104 104),(R u16 Z781 16)⟩,⟨(R u29 Z1566 29),Z5213,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3051,Z6849,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,Z7132,(R u65 Z67 65)⟩,⟨Z1119,Z4519,Z1119,Z1119⟩,⟨(R Z1840 u40 40),(R Z5363 u20 20),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2553 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3649,(R (R Z7523 u40 40) u104 104),(R u103 Z341 103)⟩,⟨Z1342,Z4707,Z1342,Z1342⟩,⟨Z2133,(R (R Z5491 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2757,(R Z6404 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u76 Z546 76),Z3868,(R (R Z7697 u40 40) u104 104),(R u76 Z546 76)⟩,⟨(R u29 Z1477 29),Z5128,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2264 u12 12),Z5604,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2893,(R (R Z6610 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z883,Z4239,Z883,Z883⟩,⟨Z1624,(R (R Z5255 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u45 Z2385 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3196,(R (R Z6893 u40 40) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R (R (R Z7230 u40 40) u88 88) u104 104),(R u65 Z115 65)⟩,⟨Z1161,Z4552,Z1161,Z1161⟩,⟨(R Z1870 u104 104),(R Z5397 u20 20),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2590 49),Z6092,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3725,(R Z7576 u88 88),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1368,Z4732,Z1368,Z1368⟩,⟨Z2172,(R (R Z5518 u60 60) u124 124),Z2172,Z2172⟩,⟨Z2781,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4124,(R (R Z7742 u40 40) u104 104),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1497 93),Z5153,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,Z6677,Z2978,Z2978⟩⟩,⟨⟨(R Z958 u20 20),(R Z4291 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2442 16),(R (R Z5776 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3235,(R Z6980 u88 88),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3293,Z7016,(R u65 Z20 65)⟩,⟨Z1024,Z4367,Z1024,Z1024⟩,⟨Z1761,(R Z5320 u20 20),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z5813,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3542,(R Z7333 u88 88),(R u1 Z195 1)⟩,⟨(R u8 Z1204 8),Z4616,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1967,Z5427,Z1967,Z1967⟩,⟨Z2660,(R (R Z6204 u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z492,Z3793,(R Z7646 u88 88),Z492⟩,⟨Z1407,(R Z5084 u20 20),Z1407,Z1407⟩,⟨Z2210,Z5554,Z2210,Z2210⟩,⟨(R u103 Z2823 103),(R (R Z6537 u40 40) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4178 u60 60) u124 124),(R (R Z7797 u40 40) u104 104),(R Z721 u80 80)⟩,⟨(R u93 Z1533 93),Z5186,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),Z5671,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3024 u60 60),(R Z6822 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R Z7107 u88 88),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R (R Z4460 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,(R Z5345 u20 20),Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z5859,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3614,(R (R Z7372 u40 40) u104 104),Z291⟩,⟨Z1304,(R (R Z4684 u60 60) u124 124),Z1304,Z1304⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5461 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2720 113),(R Z6354 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z530,Z3830,(R (R (R Z7665 u40 40) u88 88) u104 104),Z530⟩,⟨(R u76 Z1447 76),Z5109,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2236,(R (R Z5584 u60 60) u124 124),Z2236,Z2236⟩,⟨(R Z2861 u40 40),(R (R Z6572 u40 40) u104 104),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4212,(R (R Z7813 u40 40) u104 104),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1580 93),Z5220,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z5716,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6857 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,(R (R Z7145 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z1140,Z4532,Z1140,Z1140⟩,⟨Z1852,(R Z5369 u20 20),Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z5992,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3672,(R (R Z7539 u40 40) u104 104),(R u103 Z345 103)⟩,⟨Z1348,(R (R Z4712 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2152,(R (R Z5496 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2768,Z6416,Z2768,Z2768⟩⟩,⟨⟨Z557,Z3876,(R (R Z7706 u40 40) u104 104),Z557⟩,⟨(R u93 Z1485 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5611,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u113 Z2928 113),(R (R Z6620 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z920,(R (R Z4244 u60 60) u124 124),Z920,Z920⟩,⟨Z1639,(R (R Z5265 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u45 Z2398 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3201,Z6923,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R (R Z7240 u40 40) u104 104),(R u65 Z125 65)⟩,⟨Z1171,Z4567,Z1171,Z1171⟩,⟨(R u109 Z1906 109),(R Z5401 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z6130,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3732,(R (R Z7605 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1376,Z5064,Z1376,Z1376⟩,⟨Z2177,Z5527,Z2177,Z2177⟩,⟨Z2785,(R Z6484 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4132,(R (R Z7746 u40 40) u104 104),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1501 29),Z5159,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z5646,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,Z6713,Z2991,Z2991⟩⟩,⟨⟨Z967,(R Z4308 u20 20),Z967,Z967⟩,⟨Z1712,Z5301,Z1712,Z1712⟩,⟨Z2473,(R (R Z5783 u60 60) u124 124),Z2473,Z2473⟩,⟨Z3258,Z6992,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3300,Z7028,(R u65 Z24 65)⟩,⟨Z1031,Z4402,Z1031,Z1031⟩,⟨(R Z1786 u39 39),(R Z5329 u20 20),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2511 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3570,(R Z7340 u88 88),(R u65 Z232 65)⟩,⟨(R u8 Z1211 8),Z4654,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1972 u104 104),Z5436,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2670,Z6228,Z2670,Z2670⟩⟩,⟨⟨(R u76 Z498 76),Z3800,(R Z7651 u88 88),(R u76 Z498 76)⟩,⟨Z1411,Z5090,Z1411,Z1411⟩,⟨Z2215,Z5570,Z2215,Z2215⟩,⟨(R u103 Z2830 103),Z6542,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z750,Z4183,(R (R Z7801 u40 40) u104 104),Z750⟩,⟨Z1552,(R (R Z5191 u60 60) u124 124),Z1552,Z1552⟩,⟨Z2329,(R (R Z5690 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3042,(R Z6827 u88 88),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,(R Z7113 u88 88),(R u1 Z43 1)⟩,⟨Z1095,Z4475,Z1095,Z1095⟩,⟨Z1822,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z5864,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3632,Z7395,(R Z295 u72 72)⟩,⟨Z1322,Z4696,Z1322,Z1322⟩,⟨(R u103 Z2029 103),(R (R Z5470 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2743,Z6366,Z2743,Z2743⟩⟩,⟨⟨(R Z536 u12 12),Z3852,(R Z7675 u88 88),(R Z536 u12 12)⟩,⟨(R u76 Z1456 76),Z5113,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2240,Z5588,Z2240,Z2240⟩,⟨Z2867,Z6580,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4227,Z7821,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),(R (R Z5722 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R (R Z6861 u40 40) u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3430,(R (R Z7150 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),Z4539,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1859,(R Z5375 u20 20),Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6008,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3707,(R (R Z7543 u40 40) u104 104),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1354,Z4720,Z1354,Z1354⟩,⟨Z2159,(R (R Z5503 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2773,Z6428,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z595 76),Z3880,(R (R Z7710 u40 40) u104 104),(R u76 Z595 76)⟩,⟨(R u93 Z1489 93),Z5141,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z5616,Z2273,Z2273⟩,⟨Z2942,Z6632,Z2942,Z2942⟩⟩,⟨⟨Z926,Z4251,Z926,Z926⟩,⟨(R Z1655 u80 80),Z5278,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2412 109),Z5748,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3208,(R (R Z6951 u40 40) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R (R Z7269 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1187,Z4587,Z1187,Z1187⟩,⟨Z1930,(R Z5408 u20 20),Z1930,Z1930⟩,⟨(R u113 Z2614 113),Z6146,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3738,(R (R Z7611 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1385,Z5069,Z1385,Z1385⟩,⟨Z2182,Z5535,Z2182,Z2182⟩,⟨Z2792,Z6496,Z2792,Z2792⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4147,Z7752,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z5163,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),(R (R Z5651 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2995 u124 124),Z6745,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z971,Z4328,Z971,Z971⟩,⟨Z1733,Z5305,Z1733,Z1733⟩,⟨(R (R Z2485 u80 80) u104 104),Z5788,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3264,Z6998,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3310,Z7055,(R u65 Z28 65)⟩,⟨(R Z1038 u88 88),Z4420,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1796 103),(R Z5336 u20 20),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2515 113),Z5846,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3582,(R (R Z7345 u40 40) u104 104),(R u8 Z261 8)⟩,⟨(R Z1223 u20 20),(R (R Z4663 u60 60) u124 124),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z1976 u104 104),(R (R Z5440 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2678 u124 124),Z6256,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z502,Z3821,(R Z7655 u88 88),Z502⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5097,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2221,Z5576,Z2221,Z2221⟩,⟨Z2835,Z6548,Z2835,Z2835⟩⟩,⟨⟨(R Z774 u80 80),Z4195,(R (R Z7805 u40 40) u104 104),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5202 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z5700,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3047 u124 124),(R (R Z6840 u40 40) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R Z7117 u88 88),(R u65 Z63 65)⟩,⟨Z1111,(R (R Z4504 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1832,(R Z5353 u20 20),Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z5868,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3641,(R Z7509 u88 88),(R Z299 u72 72)⟩,⟨Z1330,Z4702,Z1330,Z1330⟩,⟨(R u109 Z2115 109),(R (R Z5478 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2750,Z6376,Z2750,Z2750⟩⟩,⟨⟨(R u76 Z542 76),Z3856,(R Z7685 u88 88),(R u76 Z542 76)⟩,⟨(R u29 Z1471 29),Z5120,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,Z5599,Z2244,Z2244⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6602 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4234,Z7849,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),Z5240,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3181,Z6881,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3458,Z7172,(R u1 Z101 1)⟩,⟨Z1148,(R (R Z4544 u60 60) u124 124),Z1148,Z1148⟩,⟨(R Z1866 u104 104),(R Z5383 u20 20),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2586 49),(R (R Z6070 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3715,(R Z7567 u88 88),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1358,(R (R Z4726 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2165,Z5508,Z2165,Z2165⟩,⟨Z2777,(R Z6454 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u76 Z605 76),Z3884,(R (R Z7733 u40 40) u104 104),(R u76 Z605 76)⟩,⟨(R u93 Z1493 93),Z5146,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u76 Z2281 76),(R (R Z5622 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z2965,Z6656,Z2965,Z2965⟩⟩,⟨⟨Z933,(R Z4273 u20 20),Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5282 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5752,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3228,(R Z6971 u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3527,Z7311,(R (R Z165 u12 12) u20 20)⟩,⟨Z1193,Z4602,Z1193,Z1193⟩,⟨(R Z1946 u40 40),(R (R (R Z5412 u20 20) u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2626,Z6180,Z2626,Z2626⟩⟩,⟨⟨Z478,Z3759,(R (R (R Z7635 u40 40) u88 88) u104 104),Z478⟩,⟨Z1393,(R Z5073 u20 20),Z1393,Z1393⟩,⟨Z2186,Z5540,Z2186,Z2186⟩,⟨(R Z2811 u39 39),Z6508,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z671,Z4155,(R (R Z7771 u40 40) u104 104),Z671⟩,⟨(R u29 Z1509 29),Z5176,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R (R Z6771 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z983,Z4347,Z983,Z983⟩,⟨Z1749,(R (R Z5310 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2491 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3272,Z7003,Z3272,Z3272⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36887 ok36887)
