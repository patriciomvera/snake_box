import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s40608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529118) (lf 8781541966586139164680) (lf 57349)) (node (lf 10847144907794593103878) (lf 123151745310750) (lf 8707908128071660404772) (lf 10847144907794593103878)) (node (lf 17114341567) (lf 8855355975473992138780) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 140747891392526) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490004103) (lf 3260711) (lf 6493920524759159963662) (lf 13490004103)) (node (lf 130304007577765) (lf 1008906383028650038) (lf 1153049059767681072) (lf 130304007577765)) (node (lf 14027399367) (lf 1144031961552699422) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 1130517866820010022) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 3228003) (lf 8560036929110215540756) (lf 14161191059)) (node (lf 1482805) (lf 9371648634557661675544) (lf 1153052359779008582) (lf 1482805)) (node (lf 16040845455) (lf 9371810779537410097204) (lf 16040845455) (lf 16040845455)) (node (lf 110621361578709332567834670) (lf 1130533262130511942) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12416393353) (lf 864774695835664408) (lf 8707745990788493377558) (lf 12416393353)) (node (lf 12953526455) (lf 9298077831044803428376) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1130517864806744072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 1152999579059339272) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 141304358904033) (lf 9076861008551869251592) (lf 1597587)) (node (lf 11879637129) (lf 819749701120606252) (lf 7674728331454972461094) (lf 11879637129)) (node (lf 1153027620231119024) (lf 1080958476085461022) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 1071941933398343700) (lf 1876131) (lf 1876131))) (node (node (lf 5167620109) (lf 3408183) (lf 9002749776382260445198) (lf 5167620109)) (node (lf 91277957943850287122169894) (lf 1135012670153392192) (lf 1153030368606601272) (lf 91277957943850287122169894)) (node (lf 8560226109437932765320) (lf 8855247897879028072492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 1130512369932877872) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190661) (lf 3285391) (lf 1153029266679037972) (lf 99516071190661)) (node (lf 101716973625493) (lf 7379472332187444281368) (lf 8781713156148537688168) (lf 101716973625493)) (node (lf 7584096337) (lf 9298077847537477845046) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452463) (lf 1130538760359821392) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8117414155484147122316) (lf 1143997876692082712) (lf 9076861016248450646038) (lf 8117414155484147122316)) (node (lf 1564861) (lf 864776894657314844) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 698140415009931276) (lf 778323) (lf 778323)) (node (lf 8523800691) (lf 7674521149379438624776) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7231799293808627335180) (lf 10000375941)) (node (lf 1044936280432230564) (lf 819750800632234030) (lf 9076861025044543668262) (lf 1044936280432230564)) (node (lf 11953940561512599404548) (lf 1008905279020367902) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 1062934734277804054) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3547567) (lf 7674728318260832927758) (lf 1171471)) (node (lf 3288719405) (lf 1080976068271767619) (lf 8707755023276515573828) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 8855446056262632734764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1130511270958104632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834835) (lf 3506553) (lf 9076861015148939018260) (lf 100615582834835)) (node (lf 65424633159703) (lf 6715425574329711493144) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 9372081002112122585152) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510992432) (lf 140753327317100) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 532509) (lf 918841536836894748) (lf 7305703376888051138596) (lf 532509)) (node (lf 4362575925) (lf 7084333436405832597532) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667)) (node (lf 1144050110474928310) (lf 7231871349203642138632) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4764917767) (lf 3391773) (lf 1153018271025725452) (lf 4764917767)) (node (lf 26941055131685) (lf 918833285130903604) (lf 8707746005082144538672) (lf 26941055131685)) (node (lf 44535120453701) (lf 1135012667535654942) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 1130531060825522212) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 663567) (lf 3457357) (lf 1153051256509267982) (lf 663567)) (node (lf 12953460909) (lf 1144046257687216240) (lf 1153052359644790852) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 7527172397661583638574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1130517868833275972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677910025) (lf 3506559) (lf 7674593214670058078230) (lf 1677910025)) (node (lf 9076626847213796245654) (lf 7379562404179991855128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130484879457419272) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347121) (lf 7674476113383164837896) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10773132750418740527108) (lf 98966985670686) (lf 7305793448880598712356) (lf 10773132750418740527108)) (node (lf 12684992669) (lf 8264961085922410414108) (lf 12684992669) (lf 12684992669)) (node (lf 2072797) (lf 1130494775464869902) (lf 2072797) (lf 2072797)) (node (lf 2056435) (lf 7305739390291907379208) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138821) (lf 115457101795695841518534718) (lf 8560226073697495678984) (lf 1138821)) (node (lf 11745419399) (lf 131954482479134) (lf 9076861023945032040484) (lf 11745419399)) (node (lf 1581121) (lf 9371909845535072895004) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 738675560972320788) (lf 15101321425) (lf 15101321425))) (node (node (lf 900803497552822404) (lf 3391789) (lf 7231799294908138962958) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 1144021519950659638) (lf 9076870037741356564528) (lf 6936768500368374268044)) (node (lf 13490512009) (lf 1135039055815114782) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 3211625) (lf 8560081965106489327636) (lf 29139004465171)) (node (lf 64324987412517) (lf 819738698689265688) (lf 9003056057440805912656) (lf 64324987412517)) (node (lf 1071978771065159822) (lf 9298167918430513791028) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203907735787) (lf 1130538759688732742) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 221195) (lf 918841536568459288) (lf 8707754997987748134934) (lf 221195)) (node (lf 106115288703129) (lf 9298122867041077215256) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101255881) (lf 1130533257969762312) (lf 15101255881) (lf 15101255881)) (node (lf 7852679221) (lf 6789068426640514777096) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1409359877) (lf 141304224686273) (lf 1153055654153191432) (lf 1409359877)) (node (lf 15637733513) (lf 900827139401121836) (lf 7674737338654227218470) (lf 15637733513)) (node (lf 614467) (lf 864786790262095902) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 140754333892628) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093899) (lf 3309881) (lf 7231871352502177021966) (lf 112710479093899)) (node (lf 131403519221927) (lf 918844286085726280) (lf 9002947957855609290808) (lf 131403519221927)) (node (lf 13758980235) (lf 8264961094718503436332) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1130531061630828592) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147990677) (lf 3408241) (lf 9076689878363098628116) (lf 12147990677)) (node (lf 6936804533563976614036) (lf 8855211858086892765208) (lf 1153052362060709992) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 9298167919530025418806) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 1130533264412213352) (lf 1974385) (lf 1974385))) (node (node (lf 253981) (lf 774708756574732316) (lf 6494001601647080685604) (lf 253981)) (node (lf 2056381) (lf 1008892084880654364) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 1130494775330652172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800631) (lf 9076473698983914684424) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 1153003977374351372) (lf 13221666949)) (node (lf 1044936280432214152) (lf 918841538044854318) (lf 1153055656166457382) (lf 1044936280432214152)) (node (lf 1630279) (lf 900819985864507422) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1130538756467507222) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154370575) (lf 3342661) (lf 8707754993589701623822) (lf 3154370575)) (node (lf 7583703087) (lf 1135019269370642508) (lf 8560226106682844512324) (lf 7583703087)) (node (lf 112713566560397) (lf 7527082325669036064814) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 1130531062167699512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782145171) (lf 3375485) (lf 6125057705276382412822) (lf 118209782145171)) (node (lf 135802102669491) (lf 7896017195049270280216) (lf 135802102669491) (lf 135802102669491)) (node (lf 14161584277) (lf 9372026965513663807564) (lf 14161584277) (lf 14161584277)) (node (lf 132507192107241) (lf 140754334629998) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 794649) (lf 1008913529384468508) (lf 8781442902787499622436) (lf 794649)) (node (lf 4094074909) (lf 8264925057125391384604) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525)) (node (lf 7986815033) (lf 8707610875103090622472) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 7674728317161321299980) (lf 11208302727)) (node (lf 59926672416805) (lf 1008905283517022260) (lf 8560181059691454447664) (lf 59926672416805)) (node (lf 44535120453641) (lf 1008916274136809502) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 1130534359360454692) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435924489) (lf 3424599) (lf 7231799298206673846292) (lf 5435924489)) (node (lf 1080969475564880044) (lf 702645106767003672) (lf 8707800060372300988486) (lf 1080969475564880044)) (node (lf 14027415695) (lf 8855446057362144362542) (lf 14027415695) (lf 14027415695)) (node (lf 8855504637150434525356) (lf 1130533261996294212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825410069) (lf 878287699444989976) (lf 9002803823975835500566) (lf 3825410069)) (node (lf 35737953558581) (lf 8855301930079440338968) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419007622332438) (lf 1130493675550572552) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303419117745) (lf 5460875831733246869512) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88255274414894044026257412) (lf 105564055535646) (lf 8560181053094384680996) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 7896071240443822080028) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 1130511268139532302) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675216444) (lf 1153022668803866632) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138823) (lf 9445881521099734106334) (lf 9076734907762302648328) (lf 1138823)) (node (lf 100617059360903) (lf 139648916504606) (lf 6789194543922755797030) (lf 100617059360903)) (node (lf 141300197744817) (lf 9298239962830412316700) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821457) (lf 1130504671472320532) (lf 17248821457) (lf 17248821457))) (node (node (lf 13624254603) (lf 3408175) (lf 6125057700878335901710) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 918839882200670272) (lf 7305793459875714990136) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 7527055302971760164908) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161895) (lf 1130538757541249062) (lf 7584161895) (lf 7584161895))) (node (node (lf 10182836931262867980292) (lf 3178861) (lf 7674674278363839266836) (lf 10182836931262867980292)) (node (lf 64324987297813) (lf 963853888912605208) (lf 9003074071839315427408) (lf 64324987297813)) (node (lf 62127843418185) (lf 8265006136212335362102) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 1130531063778312272) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286173) (lf 1008913529116033048) (lf 8707800033984021921814) (lf 1286173)) (node (lf 516157) (lf 9371954879332323426328) (lf 516157) (lf 516157)) (node (lf 1843353) (lf 1130537656016338952) (lf 1843353) (lf 1843353)) (node (lf 139104664576181) (lf 8559955857719852957704) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630618117) (lf 1157564759124345024) (lf 7674485122781442850828) (lf 4630618117)) (node (lf 12416491657) (lf 963864884029186092) (lf 8560226090190170095654) (lf 12416491657)) (node (lf 1663171) (lf 1008901980485435422) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 792718756635082774) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3506491) (lf 7674638246268285353998) (lf 112711552835717)) (node (lf 131403384938639) (lf 1008916280780783688) (lf 9003074058645175894072) (lf 131403384938639)) (node (lf 59928820162629) (lf 7527172396562072010796) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 1130534360165761072) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650343447) (lf 3506545) (lf 9002947938064399990804) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 6715398552731947221016) (lf 9076870070726705397868) (lf 9002857884217955877012)) (node (lf 132506252353741) (lf 9371846814931498893376) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 140753058881640) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4362330137) (lf 810737553593761820) (lf 7674593222366639472676) (lf 4362330137)) (node (lf 2056383) (lf 6420241642551826022428) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1130504670935449612) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 7231862342004387381256) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 9002749775282748817420) (lf 1006706695)) (node (lf 3154468875) (lf 1080971124630487086) (lf 8707691961886615994416) (lf 3154468875)) (node (lf 12027736550504384708614) (lf 1080963973643681822) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 1130494776941264932) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739465) (lf 3293511) (lf 8707800029585975410702) (lf 1006739465)) (node (lf 7583834161) (lf 1144031961552699459) (lf 9076734940747651481668) (lf 7583834161)) (node (lf 114912724033677) (lf 7379517380278345973806) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091621) (lf 1130537659237564472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963870386017198226) (lf 3473789) (lf 7305649325995941199894) (lf 963870386017198226)) (node (lf 135802102669479) (lf 9371756720948718764056) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810581) (lf 9298240000213807661152) (lf 1810581) (lf 1810581)) (node (lf 132507192074449) (lf 140753998405750) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 319523) (lf 1135014318951071772) (lf 7231952429390097743908) (lf 319523)) (node (lf 8389107741) (lf 6715425576528734748700) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1107970729880502284) (lf 8389369933) (lf 8389369933)) (node (lf 206716105818168) (lf 7231916385199915925512) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 8781587004781436207116) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 1144013272338382900) (lf 8560226095687728234544) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 963882476215304222) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 140754334023716) (lf 7449927719) (lf 7449927719))) (node (node (lf 401417) (lf 3440987) (lf 8707538824106122330132) (lf 401417)) (node (lf 7717953587) (lf 6715317487938654404632) (lf 1153035867104346182) (lf 7717953587)) (node (lf 16040845521) (lf 9372026949020989390894) (lf 16040845521) (lf 16040845521)) (node (lf 1957999) (lf 1130538759554515012) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 774708756306296856) (lf 7674674279463350894614) (lf 84122774184073)) (node (lf 3825655833) (lf 7896107267041817853976) (lf 3825655833) (lf 3825655833)) (node (lf 14967038151) (lf 1130500272620437512) (lf 14967038151) (lf 14967038151)) (node (lf 9445818464106941382832) (lf 6493893499862860808200) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12148056197) (lf 109962102112286) (lf 9076689887159191650340) (lf 12148056197)) (node (lf 4228309039) (lf 9371810766343270563868) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1130517865209397262) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719069) (lf 8707745983091911983112) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204363) (lf 9408965512754617893054) (lf 9076842994153359736840) (lf 1204363)) (node (lf 12416508069) (lf 783720897659125804) (lf 9076590809066900946982) (lf 12416508069)) (node (lf 869299194305118384) (lf 864785690750451742) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 1130512368053829652) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3375413) (lf 7305649321597894688782) (lf 1155085)) (node (lf 61026184060943) (lf 1008911876090257472) (lf 1153029269094957112) (lf 61026184060943)) (node (lf 15638077641) (lf 9371729710346070769708) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960349040712) (lf 1130504673351368752) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10537312403) (lf 3342701) (lf 7305793440084505690132) (lf 10537312403)) (node (lf 101716973740181) (lf 1143997876691779608) (lf 9076870055333542608976) (lf 101716973740181)) (node (lf 7583965261) (lf 7896107283534492270646) (lf 7583965261) (lf 7583965261)) (node (lf 16175194287) (lf 1130534362313244752) (lf 16175194287) (lf 16175194287))) (node (node (lf 846763051944411276) (lf 1134996726496591896) (lf 1153035863883120662) (lf 846763051944411276)) (node (lf 516139) (lf 774704900767727644) (lf 516139) (lf 516139)) (node (lf 778333) (lf 140754333794312) (lf 778333) (lf 778333)) (node (lf 16980549813) (lf 6124994647185017716744) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 9463472261) (lf 1157563658807279808) (lf 8559955859918876213260) (lf 9463472261)) (node (lf 15637881009) (lf 1135001675037114412) (lf 1153035864956862502) (lf 15637881009)) (node (lf 42336097181701) (lf 819754091852234782) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315726437) (lf 1130512368188047382) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 3408193) (lf 7674674275065304383502) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 1144024264971190339) (lf 9076897063737167347768) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 8265060173910305767468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712109) (lf 1107982275759226928) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 47832447049751) (lf 3408249) (lf 9003056024455457079316) (lf 47832447049751)) (node (lf 65424767508519) (lf 8264925054926368129048) (lf 1153056760375722092) (lf 65424767508519)) (node (lf 1990867) (lf 9371909865326282195008) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 1099008061853302892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6510092319) (lf 878307490923020316) (lf 9076545771971115532324) (lf 6510092319)) (node (lf 1400987) (lf 8264916049926136627228) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 1130512367516958732) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365782) (lf 8707601867903835865096) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1543626759) (lf 3162391) (lf 7674638245168773726220) (lf 1543626759)) (node (lf 11745452171) (lf 864790095440904244) (lf 1153022671488221232) (lf 11745452171)) (node (lf 14430036103) (lf 918839882200645662) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 891802896575283236) (lf 15906676901) (lf 15906676901))) (node (node (lf 122889) (lf 3424585) (lf 8707908115977032499214) (lf 122889)) (node (lf 132503030849709) (lf 1135030264486920288) (lf 1153049061109858372) (lf 132503030849709)) (node (lf 130305886822541) (lf 9371765740242601426990) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 140754334187576) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253401) (lf 3383707) (lf 9076536757075279380502) (lf 1253401)) (node (lf 135801968320663) (lf 8264961083723387158552) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832672917) (lf 1130480481410842632) (lf 14832672917) (lf 14832672917)) (node (lf 132507191877809) (lf 5534653800828964536328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1466531) (lf 94562496643102) (lf 8707691955289546227748) (lf 1466531)) (node (lf 16980123837) (lf 8855247889082935050268) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 698139315632504846) (lf 15101305037) (lf 15101305037)) (node (lf 1040507) (lf 8781442887394336833544) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1122313) (lf 3326245) (lf 9003074034455920082956) (lf 1122313)) (node (lf 97318390292621) (lf 900819991971561526) (lf 9076734929752535203888) (lf 97318390292621)) (node (lf 114912455614661) (lf 1144026463994478622) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 882796796832153638) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3490145) (lf 7305649324896429572116) (lf 1204243)) (node (lf 12282388627) (lf 7895909108658213191704) (lf 1153049061244076102) (lf 12282388627)) (node (lf 13624729743) (lf 9297978767246163886132) (lf 13624729743) (lf 13624729743)) (node (lf 62129856897071) (lf 1130517868967493702) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12416393367) (lf 810737553325326360) (lf 1153022669743390742) (lf 12416393367)) (node (lf 11511056563710617616408) (lf 9371846792941266337816) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16577650839) (lf 1130511267736879112) (lf 16577650839) (lf 16577650839)) (node (lf 111830139851395719213236274) (lf 8707502788712033533960) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368103) (lf 112163272884254) (lf 8781587017975575740452) (lf 1368103)) (node (lf 8523341871) (lf 8855337961075482624028) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 1071941932995690510) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345000124) (lf 1153029265873731592) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902529086) (lf 9002902895471056437256) (lf 155653)) (node (lf 10847144912192639614982) (lf 123158389325854) (lf 8781695104366632828964) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 9298077833243826683932) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 140754333843470) (lf 2089183) (lf 2089183))) (node (node (lf 10268778629) (lf 3309863) (lf 1153002877996924942) (lf 10268778629)) (node (lf 103915728511117) (lf 1080963977066709046) (lf 9003074054247129382960) (lf 103915728511117)) (node (lf 128107132035271) (lf 1080987063388209182) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1044926383417786406) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3309923) (lf 7231916391796985692180) (lf 14161207443)) (node (lf 31339638579237) (lf 774702701744472088) (lf 1153055658313941062) (lf 31339638579237)) (node (lf 1071978771065159878) (lf 8265060178308352278580) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13503521126143666995246) (lf 1071965573368102982) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 237595) (lf 878307490654584856) (lf 1153029266813255702) (lf 237595)) (node (lf 106115288719513) (lf 9371864807339775852568) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843415) (lf 1044920334828765192) (lf 1843415) (lf 1843415)) (node (lf 9224480056519836713138) (lf 5534689829625983565832) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7158066364012550996100) (lf 141304358904001) (lf 1153051256106614792) (lf 7158066364012550996100)) (node (lf 15637815463) (lf 864785697394393132) (lf 8707745999584586399782) (lf 15637815463)) (node (lf 1153027620096901296) (lf 1135001672419213342) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925351) (lf 1098963531162615828) (lf 1925351) (lf 1925351))) (node (node (lf 5167751181) (lf 3424567) (lf 9076536752677232869390) (lf 5167751181)) (node (lf 91277957943850287122169870) (lf 1135012667535679552) (lf 8560226100085774745656) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 9297969755648862617644) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 936845489918836784) (lf 16175145161) (lf 16175145161))) (node (node (lf 12147957909) (lf 3309935) (lf 7674737328758622568468) (lf 12147957909)) (node (lf 134702591025317) (lf 7527046284777389129752) (lf 9003074085033454960744) (lf 134702591025317)) (node (lf 14027432137) (lf 8265105215404137693238) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 140751448268880) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080563215) (lf 89620666892316) (lf 1153051257046138902) (lf 2080563215)) (node (lf 1548467) (lf 900805692213149724) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 738675560435449868) (lf 778315) (lf 778315)) (node (lf 7986896951) (lf 8559964864919107715080) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074117765) (lf 3293443) (lf 7305586270103599759372) (lf 11074117765)) (node (lf 1044931881714614408) (lf 819750794189783086) (lf 1153051258119880742) (lf 1044931881714614408)) (node (lf 13758963909) (lf 1080962874132037662) (lf 13758963909) (lf 13758963909)) (node (lf 7315693637) (lf 1130534358420930582) (lf 7315693637) (lf 7315693637))) (node (node (lf 2080497675) (lf 3178821) (lf 1153029266276384782) (lf 2080497675)) (node (lf 62125695688749) (lf 1080976073842098252) (lf 9002902928456405270596) (lf 62125695688749)) (node (lf 114912724082885) (lf 9298167914032467279916) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 1130512370469748792) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879251) (lf 3539321) (lf 1153051256911921172) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 7084360455804573614104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728709) (lf 8855355999663247949896) (lf 1728709) (lf 1728709)) (node (lf 13577312605488510795824) (lf 140754334613612) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 794653) (lf 963856087936163868) (lf 7674638258362913259556) (lf 794653)) (node (lf 4362575917) (lf 7379481341585722294300) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1062926485121359884) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 7305658325498614562824) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 7674674273965792755724) (lf 4765048839)) (node (lf 24741897609229) (lf 963869287243235380) (lf 9076680886557006659632) (lf 24741897609229)) (node (lf 57729259987013) (lf 1144019866924613662) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1062939682415673380) (lf 1892455) (lf 1892455))) (node (node (lf 5436219407) (lf 3490125) (lf 1153052356020912142) (lf 5436219407)) (node (lf 16174686381) (lf 1144046255204073539) (lf 1153055658179723332) (lf 16174686381)) (node (lf 8707854109071898083468) (lf 9371846805035894243374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 1044942876092203076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825410071) (lf 3539327) (lf 1153012774138593302) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 7527136356769936703512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 698140414741495816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303419314385) (lf 8559919828922833928200) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10773348927599370608674) (lf 98960543219742) (lf 7674728330355460833316) (lf 10773348927599370608674)) (node (lf 16980091053) (lf 9371765730346996776988) (lf 16980091053) (lf 16980091053)) (node (lf 1810589) (lf 792718756098211854) (lf 1810589) (lf 1810589)) (node (lf 2056427) (lf 7674674271766769500168) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204357) (lf 141304358953199) (lf 8707800026287440527368) (lf 1204357)) (node (lf 15503581351) (lf 138549404860446) (lf 1153051257985663012) (lf 15503581351)) (node (lf 4362543153) (lf 8855446047466539712540) (lf 4362543153) (lf 4362543153)) (node (lf 17248821471) (lf 1130494775867523092) (lf 17248821471) (lf 17248821471))) (node (node (lf 1138699) (lf 3440941) (lf 7305586271203111387150) (lf 1138699)) (node (lf 8707709976289488486564) (lf 900825489529700416) (lf 1153052358302613552) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 1144052852273938462) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1071947981182058534) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3228009) (lf 8707655917696434176020) (lf 29139004497941)) (node (lf 31339638464533) (lf 864774695634059288) (lf 9076843033735778336848) (lf 31339638464533)) (node (lf 1071978771065127054) (lf 9298239976024551850036) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194347) (lf 140750777180230) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286299) (lf 963853888912908312) (lf 9076689879462610255894) (lf 1286299)) (node (lf 12416622745) (lf 9371909843336049639448) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 1071941932593037320) (lf 15101255833) (lf 15101255833)) (node (lf 8389566517) (lf 7231790284410349322248) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483101701) (lf 141304224555201) (lf 1153056753664835592) (lf 2483101701)) (node (lf 12416589989) (lf 918828892922937388) (lf 8707755006783841157158) (lf 12416589989)) (node (lf 680003) (lf 900815587817930782) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 738675561106538518) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3359035) (lf 7305658328797149446158) (lf 112711552835723)) (node (lf 105015240155279) (lf 918844288233209928) (lf 9076734934150581715000) (lf 105015240155279)) (node (lf 1925323) (lf 9297978762848117375020) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 1062946279485440048) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147925125) (lf 3441009) (lf 1153030366190682132) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 9297933715856727310360) (lf 1153055660595642472) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 9371954895824997842998) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 1130534363923857512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4362330141) (lf 878296495806578716) (lf 6789149506826970382372) (lf 4362330141)) (node (lf 1564851) (lf 1080949679992324124) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 792718755963994124) (lf 1827037) (lf 1827037)) (node (lf 7986667575) (lf 1153003977105915912) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 6493992581253686394892) (lf 13221798021)) (node (lf 1400875) (lf 1008901984982138926) (lf 7231952435987167510576) (lf 1400875)) (node (lf 12027736550504451858498) (lf 918834384642424862) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6778560549) (lf 140747891458070) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 3162439) (lf 9076689875064563744782) (lf 11745222795)) (node (lf 4362477613) (lf 1080981565829988419) (lf 8707800059272789360708) (lf 4362477613)) (node (lf 130305886871693) (lf 8264952088618760306734) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1062950677531951160) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145159) (lf 3391869) (lf 6493992586751244533782) (lf 118209782145159)) (node (lf 105015777091751) (lf 8264952076524132401176) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443400341) (lf 9372081008709192351820) (lf 16443400341) (lf 16443400341)) (node (lf 141303419363565) (lf 1130538762775740532) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 794689) (lf 1080953531236483100) (lf 9002803831672416895012) (lf 794689)) (node (lf 8389107765) (lf 8855220867485170778140) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1130534357749841932) (lf 6510321741) (lf 6510321741)) (node (lf 7852597305) (lf 9002758780282980319240) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 7674737324360576057356) (lf 13355786375)) (node (lf 59926672416781) (lf 1008913530995081268) (lf 8707755012281399296048) (lf 59926672416781)) (node (lf 57729259986953) (lf 1080973869248479262) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1098968479434702884) (lf 7047274535) (lf 7047274535))) (node (node (lf 401421) (lf 3490135) (lf 7305586274501646270484) (lf 401421)) (node (lf 1466419) (lf 6346382606463792283672) (lf 8781587036667273412678) (lf 1466419)) (node (lf 14966988999) (lf 9298167915131978907694) (lf 14966988999) (lf 14966988999)) (node (lf 9298240007368015970476) (lf 1071964473856475204) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31337759285257) (lf 89620398456856) (lf 9076590800270807924758) (lf 31337759285257)) (node (lf 31339772813337) (lf 9298023787849274884120) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104422856248573974) (lf 747682759421771784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445818464107210014896) (lf 5534662808028219293704) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12148121765) (lf 105557613084702) (lf 8707755005684329529380) (lf 12148121765)) (node (lf 4362592303) (lf 8265006121918684200988) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 891797947900542990) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 7305793433487435923464) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 1153035862943596552) (lf 1204359)) (node (lf 127005875364007) (lf 139646432993310) (lf 7674638259462424887334) (lf 127005875364007)) (node (lf 141300197728441) (lf 9372026939125384740892) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 882790749048438804) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3457327) (lf 6493992582353198022670) (lf 11476787339)) (node (lf 1433647) (lf 918841539252813888) (lf 7674728341350577111096) (lf 1433647)) (node (lf 15638012101) (lf 8264925065921484406828) (lf 15638012101) (lf 15638012101)) (node (lf 7584161893) (lf 140754334040102) (lf 7584161893) (lf 7584161893))) (node (node (lf 86321931657363) (lf 3195245) (lf 8560117993903508357140) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 1008889885857398808) (lf 9076861048134287851600) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 8855301946572114755638) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 1062963871671484496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1946329101) (lf 1080953530968047640) (lf 8781587010278994346006) (lf 1946329101)) (node (lf 499763) (lf 9298239960631389061144) (lf 499763) (lf 499763)) (node (lf 1646745) (lf 1107970729612066824) (lf 1646745) (lf 1646745)) (node (lf 16443662517) (lf 8707529810309797806088) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483200005) (lf 1157564759124213952) (lf 8707502790911056789516) (lf 2483200005)) (node (lf 15637880997) (lf 1008900885470511148) (lf 8707800042780114944038) (lf 15637880997)) (node (lf 1728707) (lf 1080959575597105182) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130500273559961622) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 3522875) (lf 8781442890692871716878) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 1080973874818842696) (lf 9076861034940148318264) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 8855337969871575646252) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1098975076504469552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836387863) (lf 3424627) (lf 9076734914359372414996) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 7084333434206809341976) (lf 1153052362329145452) (lf 9002857885867424645268)) (node (lf 1080987069898653896) (lf 8265060184905422045248) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913457) (lf 140754334580840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6509813785) (lf 819744752848519196) (lf 8560036937906308562980) (lf 6509813785)) (node (lf 1466539) (lf 6641602571436743295004) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 882790748511567884) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 7305649318299359805448) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1543577607) (lf 3326217) (lf 7674593209172499939340) (lf 1543577607)) (node (lf 11745468587) (lf 1135002774548742190) (lf 8781478938181588418608) (lf 11745468587)) (node (lf 14430052551) (lf 1135007169977434142) (lf 14430052551) (lf 14430052551)) (node (lf 15638241445) (lf 792723704772952100) (lf 15638241445) (lf 15638241445))) (node (node (lf 122893) (lf 3342663) (lf 9002947934765865107470) (lf 122893)) (node (lf 11216124835161333678124) (lf 1080987066810892384) (lf 1153035866970128452) (lf 11216124835161333678124)) (node (lf 130306155323533) (lf 7896026214343152943150) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823949) (lf 1107986671322202139) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026202252887867526) (lf 3506557) (lf 7674584207470803320854) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 7084369463003828371480) (lf 135802102669463) (lf 135802102669463)) (node (lf 2007237) (lf 9372081019704308629600) (lf 2007237) (lf 2007237)) (node (lf 132507192074417) (lf 140754334695542) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1351843) (lf 1144003926019784732) (lf 7305739405685070168100) (lf 1351843)) (node (lf 12953559221) (lf 7084360458003596869660) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 1130538755796418572) (lf 6241755165) (lf 6241755165)) (node (lf 206716105719864) (lf 7305703361494888349704) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 9002947933666353479692) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 1144013269854871604) (lf 8707800048277673082928) (lf 90673421184014633310388236)) (node (lf 57729796874249) (lf 1008918473160097822) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 792724804284579878) (lf 7986798663) (lf 7986798663))) (node (node (lf 663561) (lf 3473755) (lf 1153003977911222292) (lf 663561)) (node (lf 12282405043) (lf 7084252369413516525592) (lf 8707908146763358076998) (lf 12282405043)) (node (lf 14966988943) (lf 7084369478396991160372) (lf 14966988943) (lf 14966988943)) (node (lf 69826572574827) (lf 140750642962500) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 101715094462613) (lf 774702703288090648) (lf 8560117995003019984918) (lf 101715094462613)) (node (lf 4362543157) (lf 8265042148516679974936) (lf 4362543157) (lf 4362543157)) (node (lf 16577716439) (lf 828747552714588168) (lf 16577716439) (lf 16577716439)) (node (lf 9445818463007429755056) (lf 7231763262812585050120) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 15369412773) (lf 109955995164702) (lf 1153030367264423972) (lf 15369412773)) (node (lf 4228309023) (lf 7527172387765978988572) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1044920335231418382) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653501) (lf 8781532959386884407304) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1335435) (lf 141304359002353) (lf 1153049057083326472) (lf 1335435)) (node (lf 11208532105) (lf 878297596391964716) (lf 1153018272770555942) (lf 11208532105)) (node (lf 9445602264933595545776) (lf 900814488306286622) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925349) (lf 936833944576983060) (lf 1925349) (lf 1925349))) (node (node (lf 1946263563) (lf 3391797) (lf 7674584203072756809742) (lf 1946263563)) (node (lf 61026049810471) (lf 1008913531800387648) (lf 7674737348549831868472) (lf 61026049810471)) (node (lf 14027399305) (lf 7379508371979579588652) (lf 14027399305) (lf 14027399305)) (node (lf 16175145191) (lf 882802294390292528) (lf 16175145191) (lf 16175145191))) (node (node (lf 86321931657349) (lf 3162479) (lf 7674728321559367811092) (lf 86321931657349)) (node (lf 99517816152213) (lf 6420241640352802766872) (lf 9076897076931306881104) (lf 99517816152213)) (node (lf 62128917192777) (lf 9371846809433940754486) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 1098992668690514000) (lf 17114718443) (lf 17114718443))) (node (node (lf 990878240020267148) (lf 1134990677303123992) (lf 8707908120375079010326) (lf 990878240020267148)) (node (lf 417835) (lf 783712100156686364) (lf 417835) (lf 417835)) (node (lf 761939) (lf 698136016963354636) (lf 761939) (lf 761939)) (node (lf 16443547829) (lf 6789077433839769534472) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 8707529812508821061644) (lf 10000343173)) (node (lf 15637815433) (lf 1135014320024813612) (lf 8707908129171172032550) (lf 15637815433)) (node (lf 11953940561512800755778) (lf 864790088797028382) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852597349) (lf 936833944711200790) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828892453707914) (lf 3440961) (lf 8781478919489890746382) (lf 918828892453707914)) (node (lf 8781505959783715618958) (lf 1144024269602144328) (lf 1153055657374416952) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 8855355984270085161004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 1130538758212337712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84022336846697872777953286) (lf 3424633) (lf 9076843000750429503508) (lf 84022336846697872777953286)) (node (lf 65424767508503) (lf 8855220865286147522584) (lf 9076897093423981297774) (lf 65424767508503)) (node (lf 1728659) (lf 8855446067257749012544) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 1130537662727225452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 237593) (lf 900827138327379996) (lf 1153012775078117412) (lf 237593)) (node (lf 2056363) (lf 8855211860285916020764) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 936833944040112140) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365750) (lf 8781388844198808289288) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 8707655913298387664908) (lf 2617368583)) (node (lf 15772016811) (lf 864790088998453300) (lf 7305793455477668479024) (lf 15772016811)) (node (lf 15503777927) (lf 963875879145439262) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 1130512369127571492) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288457225) (lf 3457353) (lf 1153049057485979662) (lf 3288457225)) (node (lf 12953460911) (lf 1144037461594194016) (lf 9003074065242245660740) (lf 12953460911)) (node (lf 8707854109071898132676) (lf 7379562416274619760686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 891820488761327684) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1677910037) (lf 3408255) (lf 1153011674626949142) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 8855256894083166552088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443285653) (lf 698136016694919176) (lf 16443285653) (lf 16443285653)) (node (lf 141303419347177) (lf 6493884492663606050824) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1351717) (lf 107213926793246) (lf 8781478931584518651940) (lf 1351717)) (node (lf 12685058221) (lf 7084369465202851627036) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1130485979371716622) (lf 16980386013) (lf 16980386013)) (node (lf 1007731) (lf 9076590792574226530312) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4899151881) (lf 3162407) (lf 9076861010750892507148) (lf 4899151881)) (node (lf 130303739125925) (lf 900827140072210486) (lf 1153035865627951152) (lf 130303739125925)) (node (lf 13490512069) (lf 1008923970718318622) (lf 13490512069) (lf 13490512069)) (node (lf 16577798375) (lf 1130511269750145062) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3514795) (lf 7674584206371291693076) (lf 1543675923)) (node (lf 16308953267) (lf 8264843990133075312664) (lf 9003074066341757288518) (lf 16308953267)) (node (lf 16040681615) (lf 9371765743541136310324) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 1044943975603830854) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715094446217) (lf 810731500307120152) (lf 7305793441184017317910) (lf 101715094446217)) (node (lf 106115288719541) (lf 7896125281440327368728) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 891797947497889800) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 8781289765007005958152) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724199943) (lf 117653516083230) (lf 9002947946860493013028) (lf 30239724199943)) (node (lf 8523341855) (lf 9371846795140289593372) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 1130534357884059662) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 7674737322161552801800) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902398014) (lf 9076689871766028861448) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 131952334995486) (lf 1153049058962374692) (lf 88859811120685952352403462)) (node (lf 17114325175) (lf 9371864809538799108124) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 698140415546802196) (lf 1843297) (lf 1843297))) (node (node (lf 13490004101) (lf 3326247) (lf 6051207674188580175886) (lf 13490004101)) (node (lf 130304007577741) (lf 1135007172595253302) (lf 9076861030542101807152) (lf 130304007577741)) (node (lf 114912455614601) (lf 1135030259721961502) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 1130531060959739942) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7305703368091958116372) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 783709901133430808) (lf 1153056757825585222) (lf 31339638579221)) (node (lf 999913480043151502) (lf 8855355988668131672116) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13503584177088541540398) (lf 1130534361642156102) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 253979) (lf 900827138058944536) (lf 7674737329858134196246) (lf 253979)) (node (lf 12416639129) (lf 8265105198911463276568) (lf 12416639129) (lf 12416639129)) (node (lf 1761481) (lf 1130531058946473992) (lf 1761481) (lf 1761481)) (node (lf 2007157) (lf 6051198663690790535176) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 141304358772929) (lf 9003083039456151584776) (lf 1089541)) (node (lf 12416508041) (lf 864785690951942188) (lf 8781532975879558823974) (lf 12416508041)) (node (lf 565315) (lf 1144008871808172062) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130537656821645332) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3178809) (lf 1153011674090078222) (lf 42334217805837)) (node (lf 131403519221931) (lf 1144019866924638272) (lf 8707800052675719594040) (lf 131403519221931)) (node (lf 1679563) (lf 9371756731943835041836) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 1130517867491098672) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516339626117) (lf 3342703) (lf 8560181044298291658772) (lf 99516339626117)) (node (lf 134702591025301) (lf 7895981166252251250712) (lf 9076861061328427384936) (lf 134702591025301)) (node (lf 15101206733) (lf 8855401025763917086774) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 140754334384208) (lf 17114718383) (lf 17114718383))) (node (node (lf 86441664369572064459407374) (lf 85766403506204) (lf 1153052356557783062) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 918820090991067164) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 1130493675819008012) (lf 778267) (lf 778267)) (node (lf 8523800679) (lf 8707538817509052563464) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 7674521151578461880332) (lf 13221601413)) (node (lf 1044936279761125512) (lf 864786796906020910) (lf 1153052357631524902) (lf 1044936279761125512)) (node (lf 112713432342661) (lf 1144013269854748702) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1130537656955863062) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154239499) (lf 3195205) (lf 7674737325460087685134) (lf 3154239499)) (node (lf 4362477615) (lf 1135019267223158860) (lf 9076689904751377694788) (lf 4362477615)) (node (lf 114912724082829) (lf 9372026947921477763116) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 936849887965347896) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615582834823) (lf 3187075) (lf 1153055654958497812) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 7379508360984463310872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2007251) (lf 8855446073854818779212) (lf 2007251) (lf 2007251)) (node (lf 13577312605488242360368) (lf 1130537662861443182) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6510092317) (lf 1008895937198424092) (lf 8560081973902582349860) (lf 6510092317)) (node (lf 8389140541) (lf 7527055294175667142684) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 1062934733606715404) (lf 1663131) (lf 1663131)) (node (lf 7986913385) (lf 7674593206973476683784) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 8707691942095406694412) (lf 9597689991)) (node (lf 59926403964965) (lf 963869282075697204) (lf 1153029268558086192) (lf 59926403964965)) (node (lf 40136939708425) (lf 918844280247222302) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1130533259848810532) (lf 7449944167) (lf 7449944167))) (node (node (lf 106505) (lf 3359063) (lf 1153055654555844622) (lf 106505)) (node (lf 132504104607917) (lf 1144052854756982908) (lf 1153056757691367492) (lf 132504104607917)) (node (lf 14027415751) (lf 8265060175009817395246) (lf 14027415751) (lf 14027415751)) (node (lf 9298240007368016167116) (lf 1130531062973005892) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 31337759301641) (lf 734172511369134104) (lf 6789194535126662774806) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 7896071238244798824472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996332616565440534) (lf 1130485978969063432) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419314353) (lf 8707493781512778776584) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10773348923200854310916) (lf 100066497314846) (lf 1153029267752779812) (lf 10773348923200854310916)) (node (lf 16980091037) (lf 7379562406379015110684) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 1130504671069667342) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 8560117987306438590472) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 141304358887647) (lf 8781587002582412951560) (lf 1335429)) (node (lf 12282290311) (lf 138546787147806) (lf 1153055656032239652) (lf 12282290311)) (node (lf 11806208975238779568176) (lf 9298167905236374257692) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305041) (lf 792718756500865044) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3457325) (lf 7674521152677973508110) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 900825483422752832) (lf 9076897059339120836656) (lf 8707655931444491223180)) (node (lf 14027399365) (lf 6641611587432091074604) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266164902) (lf 1130534359494672422) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182728842672787832836) (lf 3309929) (lf 9002803822876323872788) (lf 10182728842672787832836)) (node (lf 64325255864357) (lf 900803493189894168) (lf 1153049061915164752) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 7379562420672666271798) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192090799) (lf 140754334302278) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269907) (lf 1008889885857439768) (lf 1153030366324899862) (lf 1269907)) (node (lf 12953526425) (lf 8855446045267516456984) (lf 12953526425) (lf 12953526425)) (node (lf 14430052505) (lf 1130534357481406472) (lf 14430052505) (lf 14430052505)) (node (lf 7852564533) (lf 7305577260705321746440) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630585349) (lf 141303419248833) (lf 6051171644292049518604) (lf 4630585349)) (node (lf 11879620745) (lf 918828887084392492) (lf 8781541983078813581350) (lf 11879620745)) (node (lf 1614019) (lf 918829986595848222) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1130493676490096662) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3391803) (lf 1153012773601722382) (lf 95118293049477)) (node (lf 131403519221903) (lf 963880277192015939) (lf 1153035866164822072) (lf 131403519221903)) (node (lf 1663115) (lf 8265006130714777223212) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 1130533260654116912) (lf 15906726091) (lf 15906726091))) (node (node (lf 6641530511650192507012) (lf 3457393) (lf 8560226080294565445652) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 9371720692151699734552) (lf 1153056760107286632) (lf 9002857885867424759956)) (node (lf 16175079633) (lf 9372026953419035902006) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 1130537662458789992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6509813789) (lf 783715955829489692) (lf 7231871364596804927524) (lf 6509813789)) (node (lf 1564843) (lf 1134992876326076444) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1130500272888872972) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 6125057697579801018376) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7231862348606289805445) (lf 3178761) (lf 6789140486433576091660) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 1080959579020197934) (lf 7305739412282139934768) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 963870381587218462) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 140754333909014) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 3211591) (lf 1153030365788028942) (lf 11745222791)) (node (lf 62126769446957) (lf 1135024764781297750) (lf 8781587035567761784900) (lf 62126769446957)) (node (lf 121510062301381) (lf 9371756733043346669614) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 1130533261190987832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 819738705199775878) (lf 3416479) (lf 6789140491931134230550) (lf 819738705199775878)) (node (lf 135802505339063) (lf 8855247886883911794712) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810629) (lf 9371954913417183887446) (lf 1810629) (lf 1810629)) (node (lf 132507192107217) (lf 140753864188020) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10625756967207314882584) (lf 1080971123422527516) (lf 9076590807967389319204) (lf 10625756967207314882584)) (node (lf 4094009373) (lf 9297942725255005323292) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 1098963530625744908) (lf 8389402717) (lf 8389402717)) (node (lf 206716105818216) (lf 1153012773199069192) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 10134610055) (lf 3211553) (lf 8560226075896518934540) (lf 10134610055)) (node (lf 59926403915789) (lf 1080962877555081268) (lf 9076689893756261417008) (lf 59926403915789)) (node (lf 57729796874309) (lf 1135017065582231582) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 1130537657895387172) (lf 7986864231) (lf 7986864231))) (node (node (lf 663565) (lf 3539287) (lf 7674521155976508391444) (lf 663565)) (node (lf 3691421747) (lf 6420169582758764707864) (lf 9002947965552190685254) (lf 3691421747)) (node (lf 16040730823) (lf 9371954891426951331886) (lf 16040730823) (lf 16040730823)) (node (lf 9298226494919463764140) (lf 1130534361507938372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825410057) (lf 83567380250648) (lf 1153018271696814102) (lf 3825410057)) (node (lf 3825655861) (lf 9371810764144247308312) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 1130494775062216712) (lf 14430134471) (lf 14430134471)) (node (lf 8892402629997261095088) (lf 6051171642093026263048) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11611185285) (lf 107215269134366) (lf 8781541981979301953572) (lf 11611185285)) (node (lf 4362592287) (lf 8855301932278463594524) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 1130512367651176462) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 7674728314962298044424) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335431) (lf 9445881521099733975230) (lf 8707908112678497615880) (lf 1335431)) (node (lf 8486322024707295297670) (lf 139651063988254) (lf 8707655927592038826022) (lf 8486322024707295297670)) (node (lf 141300197728433) (lf 783720896249823262) (lf 141300197728433) (lf 141300197728433)) (node (lf 876645) (lf 1130511268542185492) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3178801) (lf 6789140487533087719438) (lf 13624270987)) (node (lf 26941189316623) (lf 963875879145463872) (lf 8560172056890246201400) (lf 26941189316623)) (node (lf 13490495625) (lf 8855220876281263800364) (lf 13490495625) (lf 13490495625)) (node (lf 7047258185) (lf 828759098861748272) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516071190675) (lf 3244397) (lf 8707691946493453205524) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 1080947480969068568) (lf 1153051260938453072) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 9298023804341949300790) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 1130533262801600592) (lf 17114734831) (lf 17114734831))) (node (node (lf 85837127663780156267462668) (lf 1080947480969371672) (lf 9002947939163911618582) (lf 85837127663780156267462668)) (node (lf 499755) (lf 9372026936926361485336) (lf 499755) (lf 499755)) (node (lf 15101141145) (lf 1130538755527983112) (lf 15101141145) (lf 15101141145)) (node (lf 16980549861) (lf 8781316786604770230280) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630683653) (lf 9482770506746634698944) (lf 5534689831825006821388) (lf 4630683653)) (node (lf 15637717129) (lf 1080958479508570156) (lf 9002947947960004640806) (lf 15637717129)) (node (lf 1613893) (lf 1135002771930857502) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1130504671606538262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774704907278172292) (lf 3350935) (lf 9076590795872761413646) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 1135017070347386952) (lf 1153051259327840312) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 9371846803936382615596) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1130537658700693552) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 3252619) (lf 1153035863748902932) (lf 47832447000599)) (node (lf 1499191) (lf 7379481339386699038744) (lf 9076897092324469669996) (lf 1499191)) (node (lf 1728595) (lf 8855355995265201438784) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 1071986464089030764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 532511) (lf 864780749122306076) (lf 8781397866791225835556) (lf 532511)) (node (lf 1466523) (lf 7527046286976412385308) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 1130511268005314572) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 7674584199774221926408) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 8707610877302113878028) (lf 2617319431)) (node (lf 11611234443) (lf 1144009973803499566) (lf 9002839867066505691184) (lf 11611234443)) (node (lf 13490512007) (lf 1144014369366392862) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 1130500274499485732) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288457229) (lf 3375433) (lf 9076734911060837531662) (lf 3288457229)) (node (lf 11879702701) (lf 1080987068958376032) (lf 8707908145663846449220) (lf 11879702701)) (node (lf 130306960629957) (lf 8264961095818015064110) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 1130538758749208632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386017198214) (lf 3539325) (lf 8560027923010472411158) (lf 963870386017198214)) (node (lf 135801968418983) (lf 7379517368183718068248) (lf 135801968418983) (lf 135801968418983)) (node (lf 1613973) (lf 9372081028500401651824) (lf 1613973) (lf 1613973)) (node (lf 141303419363537) (lf 5239505895649074839560) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1368227) (lf 1144000075715338268) (lf 7674674287159932289060) (lf 1368227)) (node (lf 12953559213) (lf 7527082315773431414812) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 140747891376140) (lf 8389369885) (lf 8389369885)) (node (lf 206715971502136) (lf 7674638242969750470664) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 1153035863212032012) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 1144021519816441908) (lf 8781587024572645507120) (lf 90673421238059478307651596)) (node (lf 12101532530700077023300) (lf 1080976068271767582) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986798631) (lf 1130500274633703462) (lf 7986798631) (lf 7986798631))) (node (node (lf 5436219401) (lf 3318163) (lf 6493992585651732906004) (lf 5436219401)) (node (lf 12148170899) (lf 7379400274593406222360) (lf 9003056051943247773766) (lf 12148170899)) (node (lf 16040730767) (lf 8264961099116549947444) (lf 16040730767) (lf 16040730767)) (node (lf 62129856929839) (lf 140754334285892) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 101715094462601) (lf 783709901133471768) (lf 8707691947592964833302) (lf 101715094462601)) (node (lf 3825639449) (lf 8855337958876459368472) (lf 3825639449) (lf 3825639449)) (node (lf 16577650887) (lf 1130504670667014152) (lf 16577650887) (lf 16577650887)) (node (lf 1990771) (lf 7305550239107557474312) (lf 1990771) (lf 1990771))) (node (node (lf 125906229502117) (lf 109964249595934) (lf 8560226089090658467876) (lf 125906229502117)) (node (lf 8523341879) (lf 7896107269240841109532) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 1130531059349127182) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131228) (lf 9002893888271801679880) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597579) (lf 141304359002337) (lf 8781713103371979554824) (lf 1597579)) (node (lf 15637733541) (lf 810742501865848876) (lf 7674674288259443916838) (lf 15637733541)) (node (lf 1153027620231151800) (lf 918828887084204062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1130531059751780372) (lf 1990885) (lf 1990885))) (node (node (lf 5167489035) (lf 3424565) (lf 8560027918612425900046) (lf 5167489035)) (node (lf 61026049777679) (lf 1080969474624847936) (lf 8560181064089500958776) (lf 61026049777679)) (node (lf 128107132035209) (lf 7527082324569524437036) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 1130511270421233712) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339658901) (lf 3211631) (lf 8560172037099036901396) (lf 99516339658901)) (node (lf 134702322573461) (lf 6641602569237720039448) (lf 1153055658985029712) (lf 134702322573461)) (node (lf 6510223433) (lf 7896125297933001785398) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485231) (lf 1130537660848177232) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 990895282651873428) (lf 1135014318682636312) (lf 9076843001849941131286) (lf 990895282651873428)) (node (lf 417819) (lf 810733698323562524) (lf 417819) (lf 417819)) (node (lf 761931) (lf 698139315498287116) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 7231799291609604079624) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 1153002877862707212) (lf 11074084997)) (node (lf 15637880969) (lf 1144008874291871788) (lf 1153049059096592422) (lf 15637880969)) (node (lf 97926681079912863791333380) (lf 900818886352863262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1130517865746268182) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980775231620) (lf 3473729) (lf 1153022669206519822) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 1008918479804039244) (lf 7674737355146901635140) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 9298077842039919706156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930605) (lf 140749300785200) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84023517438318590189256710) (lf 3449251) (lf 1153049057888632852) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 9297942723055982067736) (lf 1153056760912593012) (lf 30239992635415)) (node (lf 16309215443) (lf 9298167925027583557696) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 1108015261108060268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4362313753) (lf 918823944650850332) (lf 6789194542823244169252) (lf 4362313753)) (node (lf 2056347) (lf 9371720694350722990108) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1130517865075179532) (lf 1728715) (lf 1728715)) (node (lf 1144050111280234678) (lf 9002749773083725561864) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4764852231) (lf 3522841) (lf 9002803818478277361676) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 900827139937992756) (lf 7674728336952530599984) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 1008911876090232862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 936838892849070116) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435940873) (lf 3490121) (lf 9003074035555431710734) (lf 5435940873)) (node (lf 16174686383) (lf 1135039058432458864) (lf 9076861041537218084932) (lf 16174686383)) (node (lf 8117504253868195217548) (lf 8265006131814288850990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 1130512371275055172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13745439023113) (lf 3441023) (lf 6494001593950499291158) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 9297978751853001097240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269451923604) (lf 1130481580922486792) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507057856721) (lf 6789032397843495747592) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29140078338053) (lf 95668450738206) (lf 9076626836764408348708) (lf 29140078338053)) (node (lf 12685058205) (lf 7379517370382741323804) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 738675560569667598) (lf 15101304989) (lf 15101304989)) (node (lf 2072827) (lf 1153018270757289992) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9740205143286557491204) (lf 3211559) (lf 1153051256375050252) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 963870381587324982) (lf 8707908134668730171440) (lf 130303739125901)) (node (lf 128106595147973) (lf 1080981565829988382) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1130512369261789222) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3162467) (lf 8560027921910960783380) (lf 10134659219)) (node (lf 16308920467) (lf 8855139800492854706200) (lf 9076861042636729712710) (lf 16308920467)) (node (lf 14966907023) (lf 8265006135112823734324) (lf 14966907023) (lf 14966907023)) (node (lf 69826438291503) (lf 1130531063107223622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268876937) (lf 819744752580083736) (lf 7674728322658879438870) (lf 10268876937)) (node (lf 12416639157) (lf 8265060162915189489688) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 1130512367248523272) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 9002650693891923230728) (lf 16443662515) (lf 16443662515))) (node (node (lf 10846928735012479320070) (lf 123151745048606) (lf 9076734923155465437220) (lf 10846928735012479320070)) (node (lf 12953575607) (lf 7896125283639350624284) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1130537656418992142) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 8560181037701221892104) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 1106053) (lf 14093884496544365527102) (lf 1153030365385375752) (lf 1106053)) (node (lf 12282355879) (lf 131948912074782) (lf 9003074047650059616292) (lf 12282355879)) (node (lf 17114325167) (lf 8265105201110486532124) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348688) (lf 1130485979774369812) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13490135177) (lf 3375405) (lf 6493929531958414721038) (lf 13490135177)) (node (lf 130303739076749) (lf 1144014371850010678) (lf 1153051258790969392) (lf 130303739076749)) (node (lf 15638012103) (lf 1144037459110920222) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 1062940781927301158) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3178857) (lf 7674638249566820237332) (lf 1220629)) (node (lf 64325255864371) (lf 810731499300306968) (lf 8707908152260916215888) (lf 64325255864371)) (node (lf 1071971074081079438) (lf 9298077846437966217268) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13503584176538450182190) (lf 1130537660177088582) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 221203) (lf 918817891968114712) (lf 8560181045397803286550) (lf 221203)) (node (lf 12953526453) (lf 8855401009271242670104) (lf 12953526453) (lf 12953526453)) (node (lf 1761433) (lf 1062934733338279944) (lf 1761433) (lf 1761433)) (node (lf 8389566579) (lf 6124985639985762959368) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 872488965) (lf 141304224686305) (lf 9076870015751124008968) (lf 872488965)) (node (lf 15637880999) (lf 878307491996762156) (lf 1153029267886997542) (lf 15637880999)) (node (lf 581699) (lf 819750793317302302) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1130538756333289492) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3277113) (lf 6494001589552452780046) (lf 95118293049483)) (node (lf 97318524477583) (lf 1144021520621748288) (lf 8781587028970692018232) (lf 97318524477583)) (node (lf 15772262603) (lf 7527091331768779194412) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1044931880975925296) (lf 1925227) (lf 1925227))) (node (node (lf 10537312389) (lf 3375473) (lf 8707754996888236507156) (lf 10537312389)) (node (lf 134702322458773) (lf 8264916047727113371672) (lf 1153051262549065832) (lf 134702322458773)) (node (lf 16174948557) (lf 9371909859828724056118) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 1062977065811017832) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080612377) (lf 107212852936732) (lf 1153056754604359702) (lf 2080612377)) (node (lf 1548443) (lf 963856087935860764) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 747682759690207244) (lf 680011) (lf 680011)) (node (lf 8523800663) (lf 8781325793804024987656) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 9076473701182937939980) (lf 11074183301)) (node (lf 1044936280432230536) (lf 900827139535339566) (lf 9076897053841562697766) (lf 1044936280432230536)) (node (lf 8412634141899923931268) (lf 864791188308672542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1107970730551590934) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154239495) (lf 3293509) (lf 8560181040999756775438) (lf 3154239495)) (node (lf 62126769446959) (lf 1135019264605519939) (lf 1153030369411907652) (lf 62126769446959)) (node (lf 130305886871749) (lf 9372080991117006307372) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1130517868027969592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782161559) (lf 3219847) (lf 1153056754470141972) (lf 118209782161559)) (node (lf 101717107957927) (lf 7527082313574408159256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728661) (lf 9298167931624653324364) (lf 1728661) (lf 1728661)) (node (lf 13577312604388730732592) (lf 1130538762373087342) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 532505) (lf 1008892084880957468) (lf 8707655926492527198244) (lf 532505)) (node (lf 4094074925) (lf 7895990175650529263644) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 1130533258238197772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986913337) (lf 8560036922513145774088) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 1153022669072302092) (lf 10134560903)) (node (lf 26941055082509) (lf 963877534721294388) (lf 7674737344151785357360) (lf 26941055082509)) (node (lf 57729796874311) (lf 963880277192015902) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 1071946881670430756) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288440841) (lf 3408215) (lf 6493929535256949604372) (lf 3288440841)) (node (lf 16174817457) (lf 1144052852273938499) (lf 8560226107782356140102) (lf 16174817457)) (node (lf 16040730827) (lf 8855355985369596788782) (lf 16040730827) (lf 16040730827)) (node (lf 9298240007368016167084) (lf 1062957274601717828) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677893641) (lf 702645109250031640) (lf 7674638250666331865110) (lf 1677893641)) (node (lf 1515577) (lf 8265006119719660945432) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 738675560167014408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132506789224625) (lf 1152998479547695112) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10773348927598900822020) (lf 100060054863902) (lf 7674737337554715590692) (lf 10773348927598900822020)) (node (lf 1564735) (lf 7527136358968959959068) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 882790748645785614) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347516) (lf 8707691939896383438856) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1597573) (lf 141304358887615) (lf 9002947931467330224136) (lf 1597573)) (node (lf 15503515783) (lf 138551552344094) (lf 1153056755543883812) (lf 15503515783)) (node (lf 141300197744825) (lf 9371954881531346681884) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821469) (lf 1130500273425743892) (lf 17248821469) (lf 17248821469))) (node (node (lf 11476770955) (lf 3359023) (lf 9076473702282449567758) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 918839888039215168) (lf 1153055656837546032) (lf 8707709976289488486540)) (node (lf 128107132035269) (lf 7084333445201925619756) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1130537658029604902) (lf 1908841) (lf 1908841))) (node (node (lf 10182836929063844724740) (lf 3342697) (lf 1153018271562596372) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 918817891967811608) (lf 8781713142954398154832) (lf 64325255864341)) (node (lf 1712209) (lf 7896071254737473241142) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 1044949473161969744) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269899) (lf 1008889885857701912) (lf 8560226081394077073430) (lf 1269899)) (node (lf 864792845495992472) (lf 9298167903037351002136) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843401) (lf 1098963530357309448) (lf 1843401) (lf 1843401)) (node (lf 16980549875) (lf 7674512142180183867400) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483134469) (lf 1157564759124345056) (lf 6493893502061884063756) (lf 2483134469)) (node (lf 15637815461) (lf 918841537910636588) (lf 1153030367398641702) (lf 15637815461)) (node (lf 1630403) (lf 963865983540641822) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1130494776001740822) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 3473723) (lf 6789194530728616263694) (lf 112710479093893)) (node (lf 105015105872015) (lf 963880284506996808) (lf 1153049060304551992) (lf 105015105872015)) (node (lf 1679437) (lf 8855301941074556616748) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1071953478740197424) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3482023) (lf 8707800032884510294036) (lf 1237015)) (node (lf 9002839869819446395028) (lf 6641611576436974796824) (lf 9003083094431732973676) (lf 9002839869819446395028)) (node (lf 132505178579145) (lf 8265042170506912530496) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946225) (lf 1130538761970434152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 253977) (lf 878297595318222876) (lf 7305658340891777351716) (lf 253977)) (node (lf 1564827) (lf 1144000075715035164) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 828747552983023628) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 6493992579054663139336) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1105927) (lf 3211529) (lf 7674584201973245181964) (lf 1105927)) (node (lf 7181017131) (lf 1080959575597277230) (lf 7674674293757002055728) (lf 7181017131)) (node (lf 98531217821732469624815622) (lf 1008906378532012062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 747687708499165220) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667109314694) (lf 3260743) (lf 8560226076996030562318) (lf 95667109314694)) (node (lf 7583703085) (lf 1135024762163740739) (lf 9002947964452679057476) (lf 7583703085)) (node (lf 130306155323589) (lf 7084369475098456277038) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1130534360702631992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963853893275631750) (lf 3441021) (lf 7231862349700968775702) (lf 963853893275631750)) (node (lf 101717107859607) (lf 9297969744653746339864) (lf 101717107859607) (lf 101717107859607)) (node (lf 2007261) (lf 9372026971011221946454) (lf 2007261) (lf 2007261)) (node (lf 141303419363561) (lf 140754334679156) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 303139) (lf 1134996726765027356) (lf 1153018272636338212) (lf 303139)) (node (lf 8389107757) (lf 9371729701549977747484) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 1130537656284774412) (lf 6510321693) (lf 6510321693)) (node (lf 1693418338862825528) (lf 6789194527430081380360) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 8707800028486463782924) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 1135006073083625524) (lf 1153030368069730352) (lf 90671650296583557193433100)) (node (lf 44535120437257) (lf 1144024264971190302) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 1130538757407031332) (lf 7449927751) (lf 7449927751))) (node (node (lf 5436219405) (lf 3391835) (lf 8559964871516177481748) (lf 5436219405)) (node (lf 3557187603) (lf 6641530511643681980440) (lf 9076734941847163109446) (lf 3557187603)) (node (lf 14027382927) (lf 9298239972726016966702) (lf 14027382927) (lf 14027382927)) (node (lf 9298240007367613317292) (lf 1130537660042870852) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330428896601853558792) (lf 107212584501272) (lf 7305739397988488773654) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 7527172385566955733016) (lf 4362543159) (lf 4362543159)) (node (lf 16577650899) (lf 792718755695558664) (lf 16577650899) (lf 16577650899)) (node (lf 9445818464107209818288) (lf 6124958618387998687240) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15369347237) (lf 109955994902558) (lf 9002902910864219226148) (lf 15369347237)) (node (lf 8523358271) (lf 9298023790048298139676) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 936833944174329870) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719085) (lf 8560172030501967134728) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597575) (lf 9445881521099197104318) (lf 9003056017858387312648) (lf 1597575)) (node (lf 11879637157) (lf 783720904101576748) (lf 9002803832771928522790) (lf 11879637157)) (node (lf 141300197695665) (lf 819749693805658142) (lf 141300197695665) (lf 141300197695665)) (node (lf 106994141370981130044981282) (lf 891797948303196180) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3244337) (lf 7231862345302922264590) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 1008911880586788928) (lf 8707746009480191049784) (lf 61026184060967)) (node (lf 128106595131529) (lf 9297942734051098345516) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 828759096714264624) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516339626131) (lf 3309933) (lf 1153022669609173012) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 1134990677302820888) (lf 9003083079038570184784) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 9371810780636921724982) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735727) (lf 1071971070926241872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 103914386137229) (lf 1080971123154092056) (lf 9076734915458884042774) (lf 103914386137229)) (node (lf 516147) (lf 9372080980121890029592) (lf 516147) (lf 516147)) (node (lf 123159665246360) (lf 140747891343368) (lf 123159665246360) (lf 123159665246360)) (node (lf 139104664461493) (lf 1153002877594271752) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630814725) (lf 1157564758318907584) (lf 6493920523659648335884) (lf 4630814725)) (node (lf 12416589961) (lf 1080971124496269356) (lf 9076734924254977064998) (lf 12416589961)) (node (lf 55530505183301) (lf 1144009971319816222) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1130511268676403222) (lf 1876069) (lf 1876069))) (node (node (lf 918820095354028164) (lf 3375425) (lf 1153018271159943182) (lf 918820095354028164)) (node (lf 8781442908838841073806) (lf 1144024267454660680) (lf 1153052358839484472) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 7896125292435443646508) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 1107982273275625499) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 47830836371475) (lf 3375481) (lf 8707908119275567382548) (lf 47830836371475)) (node (lf 31339772698647) (lf 7895990173451506008088) (lf 1153055660864077932) (lf 31339772698647)) (node (lf 1761491) (lf 8265105220901695832128) (lf 1761491) (lf 1761491)) (node (lf 62129722695761) (lf 1130534364192292972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 794655) (lf 864776894858919964) (lf 9002758795676143108132) (lf 794655)) (node (lf 2056371) (lf 7895981168451274506268) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 891797947766325260) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 8560027915313891016712) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 6789194529629104635916) (lf 4764803079)) (node (lf 15772000427) (lf 819754099167117364) (lf 9076626843361478115376) (lf 15772000427)) (node (lf 15503909063) (lf 900825483422728222) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 882795697320525860) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435940877) (lf 3408201) (lf 1153035863346249742) (lf 5435940877)) (node (lf 106114751783085) (lf 1135030262339436640) (lf 9076843027138708570180) (lf 106114751783085)) (node (lf 121509793800333) (lf 8855256906177794457646) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 140749837656120) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870385950048390) (lf 3359103) (lf 8781388851895389683734) (lf 963870385950048390)) (node (lf 135802505322663) (lf 7896026202248525037592) (lf 135802505322663) (lf 135802505322663)) (node (lf 2007189) (lf 698134917183275016) (lf 2007189) (lf 2007189)) (node (lf 141303419363505) (lf 5460866824533992112136) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1400995) (lf 94568939094046) (lf 8560118002699601379364) (lf 1400995)) (node (lf 12953559197) (lf 8264952078723155656732) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 140754333827084) (lf 1843421) (lf 1843421)) (node (lf 1024123) (lf 8707655911099364409352) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 8781713105571002810380) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 878307492667850806) (lf 9002947953457562779696) (lf 90673421238059478307602444)) (node (lf 12101532526851584983048) (lf 1135019264605519902) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 6912794663) (lf 1130504672680280102) (lf 6912794663) (lf 6912794663))) (node (node (lf 663601) (lf 3375457) (lf 6789140490831622602772) (lf 663601)) (node (lf 16308936883) (lf 7526974227183351070744) (lf 9076843028238220197958) (lf 16308936883)) (node (lf 16040681671) (lf 8855256909476329340980) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574823) (lf 936857584546742342) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268893321) (lf 783715955561054232) (lf 9076626829067826954262) (lf 10268893321)) (node (lf 4362543129) (lf 9298059816646293913624) (lf 4362543129) (lf 4362543129)) (node (lf 14430036119) (lf 882790748243132424) (lf 14430036119) (lf 14430036119)) (node (lf 7986913395) (lf 7674485120582419595272) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412526040113556504708) (lf 112155286855710) (lf 8707800041680603316260) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 8265042150715703230492) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1062934733740933134) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131196) (lf 9076680864566774104072) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1335443) (lf 141304359002305) (lf 9003074032256896827400) (lf 1335443)) (node (lf 12416589991) (lf 810742495423397932) (lf 1153022670817132582) (lf 12416589991)) (node (lf 1153027620231151792) (lf 1008900880973791262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876163) (lf 1062934734143586324) (lf 1876163) (lf 1876163))) (node (node (lf 3020136461) (lf 3359031) (lf 8781388847497343172622) (lf 3020136461)) (node (lf 91276186993368266130636814) (lf 1080969471201927232) (lf 8707755016679445807160) (lf 91276186993368266130636814)) (node (lf 15638012041) (lf 8264952087519248678956) (lf 15638012041) (lf 15638012041)) (node (lf 16175145189) (lf 891809493645049904) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537345173) (lf 3244399) (lf 8707745989688981749780) (lf 10537345173)) (node (lf 103916265447573) (lf 7084324427007554584600) (lf 1153056758496673872) (lf 103916265447573)) (node (lf 7583965257) (lf 8265060179407863906358) (lf 7583965257) (lf 7583965257)) (node (lf 16040943791) (lf 1107999867945271376) (lf 16040943791) (lf 16040943791))) (node (node (lf 990895282651873420) (lf 1144003925751349272) (lf 1153049058022850582) (lf 990895282651873420)) (node (lf 94905178124558540946620442) (lf 819740897712521244) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 1130484879725854732) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 6493929530858903093260) (lf 13221568645)) (node (lf 828759099600830600) (lf 810743601377476654) (lf 9003074048749571244070) (lf 828759099600830600)) (node (lf 11953940559313576148996) (lf 963869282075574302) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 1130531059885998102) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828892453707908) (lf 3522881) (lf 7305793436785970806798) (lf 918828892453707908)) (node (lf 1450033) (lf 1080976071694614604) (lf 8560181070686570725444) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 9371864818334892130348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 140754334122032) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517546404981246148614) (lf 3473785) (lf 9003074038853966594068) (lf 84023517546404981246148614)) (node (lf 65424633258023) (lf 9371729699350954491928) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134419) (lf 9371954901322555981888) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 1130538762238869612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6509797401) (lf 918820090991370268) (lf 7231916400593078714404) (lf 6509797401)) (node (lf 9224227824150015983770) (lf 6641611578635998052380) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1044920335097200652) (lf 2056403) (lf 2056403)) (node (lf 1112522164304265398) (lf 1153011673687425032) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3375389) (lf 9076590794773249785868) (lf 2617434119)) (node (lf 1417261) (lf 918833290969448500) (lf 8560172052492199690288) (lf 1417261)) (node (lf 1646665) (lf 1080969471201902622) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1130517866685792292) (lf 15369543845) (lf 15369543845))) (node (node (lf 401423) (lf 3391821) (lf 9076861011850404134926) (lf 401423)) (node (lf 132504104607919) (lf 1135039060579942512) (lf 1153051260133146692) (lf 132504104607919)) (node (lf 8707854109071898132620) (lf 8855301942174068244526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 936856485035114564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759301653) (lf 3473791) (lf 7305658333195195957270) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 9371765728147973521432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 698139315229851656) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 7305541231908302716936) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 55528894341157) (lf 95662008287262) (lf 1153022670682914852) (lf 55528894341157)) (node (lf 16980091061) (lf 7896026204447548293148) (lf 16980091061) (lf 16980091061)) (node (lf 1810637) (lf 747682759824424974) (lf 1810637) (lf 1810637)) (node (lf 2089211) (lf 7231952413996934955016) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10268778631) (lf 3227943) (lf 6051198666989325418510) (lf 10268778631)) (node (lf 97318390243469) (lf 963877534855512118) (lf 9076843016143592292400) (lf 97318390243469)) (node (lf 110514274869385) (lf 1135024762163740702) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 936839992360697894) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3195235) (lf 1153011674492731412) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 9297861658262689251352) (lf 1153051260267364422) (lf 8929043885775664726162)) (node (lf 16040648847) (lf 8855301945472603127860) (lf 16040648847) (lf 16040648847)) (node (lf 13503584177088541573222) (lf 1062958374113345606) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12416393365) (lf 864780748853870616) (lf 8560172038198548529174) (lf 12416393365)) (node (lf 101717107974297) (lf 8855355973274968883224) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 936833943771676680) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 9076437670186895654920) (lf 16577880275) (lf 16577880275))) (node (node (lf 10847144912193109418018) (lf 123156241842206) (lf 1153035864822644772) (lf 10847144912193109418018)) (node (lf 12953575599) (lf 8265060165114212745244) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 1130538755930636302) (lf 1827031) (lf 1827031)) (node (lf 2089087) (lf 8707754990291166740488) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p40608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x531632d879ca9870d341a483bea97f52fc5b481b516295306a60897f036a25aaa60c1af038e27a2a5fc1af038e317aa5ec40306b552ee07e814ea973186430d8726a96f52d40d781c9186152d659c94b3836e2c129b1c2a30fb24d8a0cfc18b033d52c632b939ca95f20f448354858cd219ac91441e5839e00bc13681e4833f178c0cf5481a902521481880eb216152b604680cea95717fc2e354a9811a02e23e0c7df0fba20ca3dec7bd0c4a1f02a53cb27035e307aa52c1192921528ea518b8d036e2c52a51c1af0392320a10ac6890429501611282b495fb50140dd8afd03522c52260c3ff098152862d585af0a055256a019494a93f0e941d6949d85c2107a4b1c96311670e7c46088b2a9370d144ae88a3927a228aa4cc7ab0f4e2d7aa4bc68110161eeaa4ad49315f606a45895493835e06ec5d454918bc64d0aa47d48d291e072c0db8b0aa91f523458981b516cd52360d781c9038e3172a45c18b033d203e407940187fe1c9a579d401039607240e18af2a90f521ca44c1c7036a07045745487a90e2bcc0d48b0aa90f06bc0dd8ba0a90b037c0699058a907023405b548181c203b407b902e84ab075c12a8022a8ff062c0c780b6a83b4d44a0e547d812202daa3dc339040551e61ff8418907b20f4a3bc8cb28dd51d629c8782a8e7005431a54718cee51be213844ca8db16ec282546b884e018c227546980aa018c801546785e60efaa32c1d50d0a18d2a31d365109951861d385c6a8bf125c352545d8bf6141244bc935112d516e6e981931c4d516634c820128af4d944834895928a2252a2ac0f701d641caa29c5430b8d514675a944f8f8a3aeaa26c7c51e41512e23984671af9512612982b2a88f0194282535b8fae4d6aa22c725019e1412a21c6350fc21dfc2e35441884e074443d88cb04061eac227543f89261a92a1ecc0b0352320a686c37106ee3432a1dc58f107150e61f5840ca86f1a5c93f493b929e1f44423c847127550d61e287e6a867109421e444b884e112aa18c86f285f2514465542d8b66171426e542b839e07923f3c7d70fcd50a60338088a84f039407980f120b150962a285c6a847019403585049c0b38146b1815b1abd38160b381611c0950863eb83cb0fcd507e33c86a4a83b0e34096541b884a18f4236843ca833129426e5417861618fc01981e6a82b21ec4a288a48127094c04980ce817f1e643fc40bb8176002405f54138bbe110c26e54118fbe18043da8814a81f1e543c78634a81b1f643d38800a8130f3c36087ea8ff71f7c20085fd104a205434083d90bb61fec35584228b3b17f4a0444c184a60b5c15c44bd897a1674260540b8ba21aec9ad54098fbe2094a03c401102d501657e81af1755500e0e481c3036e2ba2a00d40115f607045b354018376071c5f553ff8bca1fea211c7dd0ff21fec3bd86550c69108621183a1084121060028841107d4ff604884c5017123de9a988f6a7170b5c9c553fb880e20629fcc63f03c94f5e21793d6a7ef101440953f58aea11729f9c35927b14fc62a685c6a7df0bec1df53ed8bbe137a9f5c2f306b94fa618791faa7cf231421f53e581fa054a40cc7df1031229e49088a6a7c710b40e9804b00454f8629b85c6a7bf177c2e3491b928a246a2bec4e509d615f42e353dd9bf637e42e353db8cbe012c22348c791ea231a438c94710e14f663bd87bea7af15dc240845ca7ab03fc1df48798aea1efa422c84510f1025e0c78096a7a71764252852509b94f460f68022a79f13bc27682b8a79b16c41df53cb8fbe0854342868910314f260ea8214a78f03f40a653478bba4d1a9e2c3e103394f0e093811900454f0675184ef1d3d4efe315879ca77b094c15c419d8bc606729ddc38d07aa0b8420c53ab83164eaa9dcc7df0c061c9440b53b783aa1a2c10a53b587ae107a9d9c3d9083d4ea60c593a890af248442b4915926a24529d8c7dd0ff54ebe4a388c491cb25644724889929a2222475c8fb11d54eb642388e8a743062c9d053ab8bce4ea61eb819ea74f231c47a8876a74b179427053498bce4d229d0c5e92741204e3ef8812a74723144a38908a7430f940cf539f8f160f2c3f4539d8d561b9a9c4c2db27114e6e4ab8742a733227449e894ea72f094c15a53958cf61a92370c2530dc207bc14553938c321eea9c8c6810f75255e4ab8959124d24b69ba86bd12a21d0c424c84912594dd61e69374a71f4d4c4a4538d835231ba9c5c3d508314dfe1e4937ea7130e3420c534f87124d3a9c3c0af033d4e160eb81d9077d4e0e129828ea7031f741f186e30ff94da63eb9368a6ff1f5c2ea878b0fd121864a68860a6e34dc4206537d83d60f6c144489b929a226a9bdc4310866171a9bcc2ed06294d669ac8746a6ef1af413a53758baa1af43f553738fae0dcc3c5840d0fce4dc69ab88b8a6df2e8c5868c3d26db0f7408e9342a6d70bb41a253698baa1fa29b3c86f26cb251443d48bf92c61034425c84b117d23f641e88fd0c2d4d8e403895f112724bc4495361880e0ffc418535f8546249c447c959111d4d7607e8022a6b71d0c3f5935992524d5e4a6894a90cb2564432535592c221ae47d886aa6a725644ab5351870e4d3e1e98418a69b0f6c145534b873209d29a4c18b01664d1e1f0819ea68b0f942f4819d8316047c0ce5343831606729a0c6b30772171a99fc4ab0a05) (ReplayFast.packedGroup 6 0xd401c8005209e026c08655ada3ea19ecad391b100c647548a9958b10fa251c42a883f0cee074421390fb29ca00d407d855f000a022c8a980fb23aa057c72f8e5d021e0c3c8fd877b0a9e1efc3dc840506b6076417c80232b57180c9bd55a980f208faad3d1f50446569a455c95911560e7aad3d1c323ea08a4a3144e38bbe138aa31c0f11f69135e26b946300d63ed4acdc0712a1d518e26b91f528c608f4acd55a58802208c20f559ba3ea566c26b55a380da568606d909aaa5b0744a96559f8ef61ee2aced1fd23f254cc3de559b9f6a518cabfc2392aa9518ea31807f00d20194033915323aa127c0b191b123aa454c19b909b16aa08ec8e182952afe2cd2a31d1e71f6a4754027946300e646c4a98816d2a4d518ea9891d5009e454ca31959b2361518e0b29462ab3701bca8755998c9a1aac3a486e8a8c701f4a31958aab2f426c06d91c2ab170cdca9b44d7a3ea135c7da958b047a15248a991d50cfa10bc245845d0abe4fd48fe9595ab2643ec11491b100be19d4a72559382fa563e01d8088ab17135c7da91f5047a562c11d91c32b1e127c044559188024d42ac7c0392b1b03ac827558ba3ce562c0bb9152a90b018ca429536ab17475403082292362074433b8337290a080aac4c16316a9561e031947b290b52144425585a1f647548fd832f061e2d12ac1c15b21f556063e391faaaff52f420183b3056555f6a17844eaaf7113c9f388ccaa8b23144a380632a8955e63e391fc912b225443d5577874a0acaabac3fd06b60e8c20c4859928a216226bc4d723e955ce19b8202aac710b40229562aaa315542ab955123c555c62bc835302a10c7e18f8319077d55be02b9527aa4e01f2ab6c4a50a1151ee0e8947aaad31aa4361434d86920d3413c555f8abe1ef2aabc0fb027d135e26b80552aae46c226bc4d72a03039482744d7aad2479c26b955f23fa555c8d895010a92454aa80c67503a20d04101887b128a2134a8045498cfa10bcab644d78cfa10bc72f8e5d004a00b401491e321f6194423e844709ae132422e8549295555b624394eeaad7189c3148022aad3015caaf91fd2aae46c4ab391530556015caab91b101e2470ca93807d02da08e48ea5567884e0d04a7d95372a3f547c4685565885e1934022847d2ac71364223555faabe4fd48f3556189ae13242e3555faaae46c402a80f12386549c11c91d52a6205b403e555d80fa213c4a388c52a794fd6217867b090e4fd2aadc66f0e055566337946eaaaf088caaac0f12385554e10387bcaaa3191c8fd435780ae51ba1aac35506ae0efaa1dc7ef0f3a50ec180840906f1553e4a388ff0c2d50ee3f7943aa7cf251c9f3554d8aa647eaaa5c76523fd552646289472a89551e0b390faaa8b2334a38554383a20154a3dc67528f54f9635586e882e705cc9f2554184be1ba2a9fc4252a7b00b421f46ff8e5e1bfaa9dc1d10cea0d04101553988160de2a9bc1d10cee080aa9ad1f92a67202c8ff5531805a00a487d952f8aaa478aa96c295040154ae405867703a2109ca4b87bd0c56157c393844f052654a6468951f0401549e4299485916a234ca38400380065214a9380d908d6426c03891e6a90b000ca4295279f6a019484d80df2386154c8fd87cb2a4552168fb804f01b2426c037807100da46c4a4291e722a651dc4a289070d321ca439591f923fe5466a829516800747dc02791e300063ed4016847101b2426c037807100da46c4a4291e722a654640b094f884f30a0c13c83beaa4b4f648fd48cba75e2332001c04f00d6019c0348065290a454c8d8909b1196000c06f81a323865384a91c23723a95416a828884a9c307440b183370276538410148cba3c601ac8f380692362019c8a9948523ee013c46555218f7a1efc340859caa3f23d4441551d8b6e136aa8dc83d1185232e23188cb2a33074423184250d321ca439591f923fe545c43e8885128e22d447f88c511a610f422794fb0d6e157c8fe86170d02202c3ba87b8aa2f074410194ff04020cd48fe82930d02202ca4b95158c561c9aa89c285017212bc26c91e3005a10f2a88c007002218e48fb863d050a478c26c80b8aa1f036484d550da85e241a155c02921f603f401691e3085a53f40128e5f1cba03c406c91c32136023401181d903ae54341df82ab2959543614181972991542e14b8200aa1307443358616aa0f1094323843eaa0b22d4469946e919f109403084630ac253ec467813eaa07014c09f800300f954060b0807ca9ff0d04a7354fd8056009c82748cf8666233aa7dc6730ac2113aa7cc90d29ef01f4a7ac8f510a10d8e343806b08b90d861b083ab06c553ce01c94a8827b01640d1813ca82f073ca0b54f180d61a0c2b8845ca9cf0744a7354ef8aee1172a76c00b000e0532a75c007029d53a60e8820128c601f2a73c66b00be080aa72c1d101f6057c19b820329c704fca70c8810667248442d432f86660e8c19754df8a5a53762fd8612a773101c9dc4155891e1944352415182aa004c0a854db894a1412377c0fd02591bae377861b0dd553661d483a1103a205aa6bc7d70ba2028ca0486c104ea53564a8888d925e22324a5c78b0fce252c4a8894d125e24a4446874301da09d2465c907128a232ca3854d3849a0a8aa68c65f03ed533e1ac8353048153362f1819aa99715242e354c9811a02d2a63c77b0f39)) (q (ReplayFast.packedGroup 6 0x470c10f91b129fe0d0443d8881128a2484426885b02c2540a028d46323863ed402886a700aa551a37ac1d1053a0802353c6a71f6a026c37a91fd0f8a47ec2ab957e8deb1a9c15586f522a601d40288fb506a654a4a9846a785561bd48a9807500a23ed404d884f10a62144a9e8947116a23d48d888ff118a243c44181d10cd6080c19a817321f600a4aa491fd01361e8c3e291ff23f61a9c35bc55323c51a9e04d84250c7a10f430b8699095e1a9c39486b723ee1954aae554981361a1c26b93d908f647ec8f1863b2a13109421f46f59f6a1bd40b095308deb0aac217809b109e214c4288947116a23d447f890f110654f48d881d10cd653fc10094e723fa0cd434393d90f7a1efc8fd87750c761a64a9991f9053a1bd484d950900e21094ad1845caa7b213c4a388c5055610bc7da809b00ee1a2c22e847b23c622a6212863d2a79014604d91d52b36518c8e18fb51152015402980512362454c84d82a72a2522a64548fb502da54c6a988fb49153518c8e18fb5013622a402a805300a246c48a9909b054e544cacd48a98556026c42888f5110622a4acd868701365494adc833506b247e48d8866529fb074410148a985563ed48a98165115150ee0e8866b2ae522a642888f51152220c42988b5121e10bc04d87cb0f9247ec8fe91ff0d0e1deca9295b9066a47e4a738665236201dc22e847b23c618f434c87290e5647dc32a943aa9c7109c19a844d2a6d0aae8f394e32a92454ca7e91fd1f6a015c04d866928c6470c3e291fb043e46c4a208945109a230c15581672ab3155c87d5549a9fa47f48f394e31f6a015ca3191c32ace551e10f91b0a9fb479ca7e93e929c554a60b99546aa230744aac829d2a5153f68f391531f6a0584add54e39f6a015cad891d51f6a05b48ea94e3236256f48a98fb500ae5524155cfb500ae109c155807d000e5444a7e55bd9f6a015c04d8669084e562c226c885116a1132addcfb500ae56a445a88532a6156e604d87cb23f647fc3bd95b790161ee2a98d53100f9538e8ea8fb500ae538c03995a9116a214c0b682ab80ae0aaaadac7ff0f791136469844caa2701cc0ea83590429538e8ea8fb500ae454c0b295b500fa00a4a7190faaa23518c8e18fb501360044a8895130005549604d87cb2a4956d67da80572b63214c45a95a991a6026cad3c66928dd185630a86988197032c01142ab855601f2a85c1d12a155606ac091d491e3109431e843e91d3158c2d488e9127a23c2ad1c47b23c55686335952cab371f248fe55978c7a19943998698ab2b4fa48fe5581813655363e5954caaff43ec014957982ce01f2ab8c6550d5655763f786e4aaab154c3e291faaa971c949fd54e58e721a62a71c09b08d6109c2aa955123c600b4aae51f58f8a244e2ab91fa813747d404d89132aa924d64428617116a24122a4c0750a91244e8fa957f01351c062a385c689fb13f42e344d7885e01d42bf845c8993017ca72409ba3ea026c264806b0a92454c9fa91fd0cfa135c22f842f08ba157caca91d489933ed404d959b23aa47d404d84c923f61f1c9fa91fc8993026c26b845f23ea19f4264864f0d4a552c11f44c9a3ea08a47da91f50992088c8e144c9ab42135c22f91f5013619f48ea807727ea47f4217845d0ada17fc72f8e5d09f2171c2a795808137026c2648fb50e02470c032810c8e0313247da823b23e9132604d91e709ae47d423291e30aa615548fd90fb099219fc33d91b123fa1f1c8ea89350e02470a264d1e709ae11948f1809b23ea194422f855521f61a94a718935044e470c8d884c923fa1c06a8095a322a5132604d804f09ae479c23291e323ea117c32886a529c624d48e18227236219dc00b80070a86111c2ef855323f6005421391ff03a21ca425786511cbe1d3c3ad91f923ee0a5c3548641040221f44428947116a244c47f89250d86185c380826b0eea1ffc82787b90c6a13242b99340a9c747d4aa5809b2b5201bcacb450b894a171a283c5070b6e142a04dd4e30135555611e8fb4a9c7538c49ac23923e9247e49a891ea9c747d411e94e2aa1f09ac32184b72ad1540602b815d01f62292a71d5551f694fa60bc9570914b0d042b094e32a6d03e633b806303a20a5c452409ba3ce47d404d80f904763ed207cd1e709ae11948f1855501f2543a452c6a9040221563818885116a249207cd1e72b4e46c48fa84d708ca478c8ea953100c643ec0b588a50c5219ec8fe947b10fa251c42a9501085a011404680230aa603e49f4810e914b479c8fa84d708ca478c328809b08be1a9416e94ad2a01026ead395a91f6a135c22f959323ea229432791fb0ca2026cad395a91f6a475426b845f2af205dc2bc85970bae157429d814e914b569cad48fb509ae117cac995a72b523ed404d81772362475403184d708be47d445295b123fa51ec44288b511a60224005867700c6109c0a795b38abe1142ad8c1770cf615e435285970bae56c43bd877f0ab956c63dc95af904256b62fe8612914b00fc044409bab4e46c403191d522a6562c44288b511a619dc213809b23fa1584228410d81be426a04dc4d708be569c8d8806323aa470c8a9958b10f6251445283372b523ed4ac990fb02be026c8f1855323f60c3ca9c409ba2a64754ad395a91f6a135c22f91b100c6562cac990fb02be03ec43e894710aa20fc0e884272b5a) (q (ReplayFast.packedGroup 6 0x501a490c07527ad244e0c59346820b063408247838fc21e0a12ec1d704b920463ef8810902b1f7c40a48178fbe205a0ccc18b0331066e0c5819a8343062c0d041f783a607da359c7e30d651fe63ee87f88fef1f743fb47f58fba1fd222ec42f08b90bfe0ec82fe8ffb1f743fe48c587a24da2223c42d088d2216301954a89af1a1c26b485b880a504241fc077276d10fe21693da852317949c0413f80ba018c848410d89a2111a04dc3b3075a0d72001c09b23ce043403191b1027e000c112843e8137000c09f809b1cba397c1488177027a15dc2cb91fd0bae17ec3e487c523aa47ec2a285c709f2426c11b80df23850a462448002827f04fc8ea800322a6026c42d8061107e479a146c28d074a0a4242dc10d000604fc8ea883f01351c1638c876c827f000c112915323622314001809b00be043409e91fd027e1f148fd815b2ab104fe001805f021a04f48fe8341013608dc8e194e7110a220445a8921124a216c382813f01f647d487d47058136000c09e91fd091201ac217866b0abe117434191f90e660a5c3d38704918b454c8d891d50136017c0868003107f04f4acd46a7806a23c221ec12d042b006405a4203891201ac217868329e211742b684f702e7153c2e3413d891210bc2ba8362821b026c8f386a7021a118c8f1855323f61f2c3e2959523a9043608691d5000604f4353810d23aa05cc87d82030136479c3348427042a47f43e291ff23f6154c8f18035107e46c4487944123f225144618907087a539434c84af23ee1ca4ab848518d561b9241fc10d107d0856101810d23aa1a9c04d91e70cd2000c112857906a646c43de890f2a690436353810d0136479c3348371042a46c4a8295368d4f04348a995830d4e470c00188512a451a9e8f3809b118a454c04d891323624f9c31d863d0d4e47ea9f3d1e70136043433484272b5222d44429537026a113c46888f5121a4f9c8ff491380062144489483f907e47529f4c5ab0b5e141235bc6572ac5080e04d863b0c7a1adc8fd410d821a479c04d8203118b118ca974203821a554400191e7118a46c442891d502e6454c8ff8203128a241c09e93e7813619a4487869923f21ca4a8c533f916a2212827c80b0f7905ce001809b00ce155c8fd87c523fa0d4c2bc8172918b000c4628913844a4752462c10d10a3026c3e5891282770d1c1df410d90a246c408691e70006026c462845f08c6478c34b813b027b08dc8e1413b8136000c2a991fb23fe1f148fe803f085a060487d8e5f1cba4fa48a980fb027a0cd41a494e71102248442d813f0276157c2cb854d0a86182c2e381050346426c0328095004618cc314899310421ee209ec0030302026c3348427209e221444088b51242234c492885b027a0a5c8fc880b2b661ef209ed0fb01f6000c01f8181013619a4213808900ca426c09e91f908a21c142af95b4827b202c3de855f0279413e001803f03a2080414a909b1f6b01940444947894a137a462c10d10a246c487d91e7118a251c8a949758d0256da4a3c09b0cd2109c00182372ace470c8fe894723f618ec48791ff23f2202cad488b5110a539ca8b83350e521ef434c855f2afa241a4a3d56723fa026c33485530ef6478c31e8035128e0cd448791f9292e47fa487c1d1121d251e04d863d084e539c9f3887c918b43ec0e8809b0cd2000c11b91c3118a47ec31d87c523fa0d4c2bc87bd2a6647e4487c2970e66516247fd4570d31231604d8669084e154c8f1863d006a55ec00182372386074404d86690abe2314a9b8201066a1eac14b959c919f1aac99f48c5813621ee334950490a3043441fc2250005113633494ae8407026c3349476821b475404d91e7021a118caa691e2821b475404d91e70cd204348a9844d236207443e491fd2a0a080c19a857900061a560bb8150889b04348a9843fa3aa085604d959b0006088404d868f0af2533c3449524821b475487d91e7000610fc8d8806921f647548f38003089a10fc8d882212386043400190fb23aa10fc8d882212386075407d809b0cd2109c34a849504291e8ea868698887f026c213943b0f9621f48fd89470aa623148f1863d006a10fa10ad1e30c7a00d43d1883f23fa085415891f90e661a649f38908907f0cec46747a3813618f43348427040e033c045946f119a23444a388f5107e24340028699059225d234ac09b0d1e09040ea91c323aa000c72f80892b0a002434a8b55067647f4344877b042a1eec3df82b1055e0dbc30091f9102e2d84399882316e91a5610380ce889b475404d91e70cd2109c0018695044246c4226943a8d2b475404d91e70d1e470c120958d021a161c00180870d2a52b4105952523fa0cec2b08d188d2b081ca5642ab894a140a001cfb50136014422f847108d6478c8f3842d0006013c02a80532362454c34594ee80073ed404d805108e2478c2aa8fb50136014423891e3085a11ac8f3845f000615dc03a845d0d0e2142001cfb521f61e8c04d805108d6479ca3191c322a603ec0ae80030abe15d48fe82ab027e216c490888129ce551a001cfb500a2026c23891e308d6479c22f869500062146aaa91fc800710b404d868708ba01c484d800301a2195cab1904e8f4701447da809b08e256048f146a78ab6478a2acc55929950aae1a0954680a3026c7da80510abe0aac2ba91fd0aee454c3e491d528c6) (ReplayFast.packedGroup 6 0x427c9b294e7066a413c852405980062294040813f09124524452845f000619ac02c94e50e7a220c9b288d1120e43ec87b405980b2117c8e0893d23ee521484a91c9066a413c8e7413f8102229422f8003091243e48489093213219ac39e813f092a425ca5794d0a1f3000c45280810912117ca9e90f92293038c8d450f98006021c02d938b0cd6117ca7e948526ca4f9c48390f7892a53448f0509580b647c4a0591cca0ff539439e94568103229422f8237010241fc8d991d72a6612248f4507f810208dc452845f20fe424484a8337290a122484c507f81022294001907f21ee19a424491aea1ef08dc8d58495235a18f402c845f0f921f2c8dc91b7237612243bd91af12ea46d4842d46f0e621e8a83fc059046e117c24a907f0912474c49e91f7290a47748ed83350f7a202c8ef507f8cd6016422f943b11064d94468890721f612248f094d10f921cc48f887cb26ea47b2040c8a5010e117c040908521221224a6b9098a05b5514a3a46a7920e1856a1790fa810308dc452845f000602048aa9149229a016c335848922a243eca428615285e0cd48ac8907092a453ca6887292682456a040c237114a0204043808508be40b4a4994cb20fe000c35391af235646b402e866928de50bc48394d10e621f243e591b5237646e485091b68d4f000caaa86a723a6474487d863d290a2334a178335275e241c0a994d1003203f439b90f723b200d414290f88d4f016c9cf8153066a53f444186a711a243ec3e5855723dd4e7e02d80fd0d4e4e7a87cd433095e02e2353c87d11064ebc46890fb23c21a9c87c54cb892a2292a49c489114941fea6c91e8914b54bc0019523114a41fca87908504520894110909d21261cf4849909502c6102c5ba8b61287e165aa3ac03128e94dd68f791f321431dec4ba507fa14241fca9490992122543c84288a5047a552a850d07f114a548ca8790a126e94f6e0b191bca6eb08f49ed9537292608f48d5951926e9524e02e940b2a6646f29edc23d2a52474c8a881a326eb058c58650a1847641fe83f90a0a2af53f4a8f844ea1434dd4001507faa5e4274a8788a5210a424483f9099046e552a83fc36321461f2411b90948c2b45548a4915700b60a74398820110fe4d9448f89070c2a1c0a452c0032a5e2294848806926ee08a4a6548a5aa1e54bc84280032a464284a9495110aaa41fc07d9099047a42540af88a5214619ec28393db11f14286a65909d29260d8c2a990a30f8a4282ab1c03f2abb194422355598b6e184aaaac66b0cee47a2aa6c03f2a4b01ac0445523aa5e548ca87952500065534aa8c22126e95536842909121320604aa5d533212955261eb9342aa8f00d4a83553780ba54dc8a4553da292016c8a89537a816452aa99c3372909548e001806b06c64d1c0c080e12a45549600195252a66000c0709510aa6b1d3c352553380d64d1c0709492aa4b000ca979525299608ec9ba552580d64d1ca9255318cf6567aa97c0e1000554ae32b8946aa5301ac9a35525a13a06042a990950f964282254c4a9012d396672c8e5b0b8d548e851909d0f924252816d02d000554660d19148a2b30cdc19c9158aa2f019c0a75511a132118484b550f8006501c01c902caa1b4e8ca685457a8ae5342a82d4d10c7a00d4a7dc90929e34ebca8454ef8bf6165aa74c4ad0a11539602d95a0a9c319ac10054d9a366535e9c59484a9a318f434c54cd8d061172a65d09d08ce4262a49d09d08da425a901c73d0e6a480aa3bd51f238551d6259941aa8e30174a055463a81243eaa2cc657088d51062da85bd0a0950fe4168420a82317740cd502d81c203b4816540d8bb2184aa05d0fb0cee0a54a04c8d3267e0802a03c06727ff05dc04453f98f9247329f3d1c10e7a47a29edc74f27af165c9e5c5d729b94ede2fd94daa73f53f49c5c33502a14e1e19a8156a70306a45fb53778d1611729bac0e101ee424a9a3c67d08b94d06340952aa3ff19aca7051fd80aa53a28fdc7d7281524b63eb892c921f19ac48751f98c7253928fbc66f2a21229603188a4a3eb0f3ca6b51e783aa4f2a8f1c7e3268125661e79376821b10b4086494d8e5e543a4a2c0552a5924f603195669267109ca7d492f80c6562a482c1cf27f1240e0e4949292031f5ca0440bf8fba02fa3fdc7fb0b3923ee2f9940c91f31944a1f48f58bce4e1a3f6c7d70fd9078e0e781e283d3073c0f441e1839e07820f3c1cf03cd06560c181948877109421d4441884a11020d2c185034908160e8820483fb07440fe444f884e113a100c1d1040107fe0e881fe90071f6440148098fb22022402c7d9100920063ec88008dc30b5437048f38fae4dd2460c7d7273d1fa63eb87e888a3109c22847eb8fae1faa403c7d9100d2176460885c91c723ec47c48dd91f6238a45ac8fb11b9214e45a8852908723d442148d191ea2342470c92f11c1236e49788da8ef324f43bc48d9927a236244ec93d113922be4a688ae9077253441d48df929a237a44fc959113d00164a280048ef324cc3bc4617920a185a477c9030c2d22c648086168b5323cc2d448af91de16a21cfc8b1073d22b6457839e907722b41cf400590760012421c843000947560c594cca387018ca9b4363885e0d8a8d8c1d329a1454e3f0947483cb19140f250fb80c651c284dc5fd29b1397e3ee93fe9cbb0ffc9c549258fbe)))) (q (q (ReplayFast.packedGroup 6 0x13fc97e939f236f1cf42338698840741ec04592b3013a4a14118823d044a482499292410c7e19aca9b886f26ca539486f820301de4c4a101c49b2a6646da0b9c3fd26a1022e0b993130116437c04e80e32509022e045849f04060274942806523c200e411480892b2608d4920815902ee4504205920923420c2c19b9523282a0de28f0c1732626027494280ef20f53cfe02d93672a5905ce04e928502e6019406f90de82e747440b9943b21bd05ce04e928502e64904045849f040613bc27a959325fa4cc48a08063052e08044408883114e2344228855f0b2e05640bb91a108160cdc1bc830b046a48220b9c22901173cfc79e93250f964cd499c855325ba4784989849b0c22022c97e84632746018402e91a121be05dc2cb854f09d252aa045c08b248201a499291e12626126c3e593351e7e3cf49bb856d0ae213940b947a38f4651ba9d1c08b248201a4992933923c24c4c308849b0f964cd42a992dd2a3e027494282032b26450401a95050e52515c29992fd119712bca3788cb286547fea1993a30d31022e99287cb266a154c96e809d250a022c027806b00ca4bf486f84632815022e99291e126261f2c99a855325ba547c04e9285011641ec8ff92fd08c6018c487933109ea502c86f51ffa3c24c4c04e928509de524a045d3250f964cd42a992dd23c24c4c24d9593228200d40fc81d1084a547c04e928504060d9c01c808902b205dc120840b2342197402f83372a4603ec43e887f1102220c42191ff275e225c453808b03460de486f8301019e54240fb82930d2e097c16951e18f964cd42a992dd013a4a14101873d08da534448391e109124bf48da91f18c2a49028dac46d013a4a1439e915520f65344483942f28de01748da90dea3c3478490491f1043649028f8c09d250a1f2c99a855325ba080c236873d22aa41ec01c94d1120e4d9483f952321be468403293fea3c3080c04e92850f964cd42a992dd08da1cf4a68890910e2505c2ab914084073cfc79e91e1264a1f2c3328669266a4cc410192fca3c34784a9e9312a3c347c433b867123c24bf2a9ed1f1013a4a1433b867125fa4cc427f80e321bd54de0178267285554d601a830b03cd54ce031806702ee02749428089004a00f401c920920f6099ca15886f26ca50bc8e1833502a254be2af8450aa47017c19b94fcaa3f18f431d92dd0aa64cd28dad1b5043648220a1c1430209546643889090d3152ae29b94aaaa2300dc32595090616543e464884503cd536611e9324a9af018c33b950aa9971a9c34c549381aa437aa2bc73d0e664784989543b813a037c94253f3a6264b74328810ca7cf14ec082539f89ea4c4a9bac4ef26254d0633c9534a3e308a492051e990ea215c08751db807a0a328ebc64b2856474e9d39508a3770f5420c83ad051d027604e91d2a05b2bd4a088b72813b08dc959809d23ae450411d822d264a4824a0b863f006621dc46391bb2a124b7204ec09d21be016c8eb914123b64c4c11b92b3205a4b7401a822d2412192c18581e710de4d9411d93250cd650ec231820123424bf414e89210d064cc28f0c4ed2661476e11d8237264a4acc23691bb25b9475e8eb92fd00d61224ac951d782fa088492091d72b2608dc033823b25660d848d0932523b6118c2aa92dca3b70cdcac451d7892a4b7424f9325013a437c02e866908be51bc46688d3267e21c431e8237045a4acc8e1920906da00dc0f351ad90e2079a141c009019d027611d9325205a4b7404e846d08c60a0a04ed02d25ba08b4904823b264a475c11b92b30442490404e91ad00764c4c8a0941710de18548db502d846e4acc11d91bb26490a0e8db9312813b027411d9324813b40b421282830c7a41ec018817d030205dc8a092b3234203ec110924103a2017ca1d887d275e210404e9432a3af19ac8e9c221248140b60328089047608849929241050641ec24d8489262640b497e51d18c224ce28d7d4fb29a10a0e1419313235e088411b822d2482482433591d125ba11b48da51d1a56646ee2a987cb266946e608e83dd2367179c9a14283811a019427a93310cca00e424d822d236648248dc92dd085a0434268862129e6520c0118283294946e68da8463236f13bc97e51b5806e18fc34c8909275e21c4a19942b095e097ca7951b3844249041169209046e4acc8da845f092246cc96e51b5a6721ca401c8065011213bc97e91b508c64b7430884d10a6546d630a953310de4684a0b8171228146be39e928500ca46ba8d9d1b309364c4a8d9c63d0e621cf49989285046e08b4959920909fe00dc97e94850c2a0db443781e6a35f1cc499882ad295946b601e803b007248248a0907b28ea4554464873d108a4a14a0b8237256546ae01b9508a0ff19ac83f515b8cee018c14b9462a2b316ac2815155aa1a51d2380c5510e01016602c95510005454634493f2a29f0e0c20c514d877e09f613e86af8d5e425a456c88d1159452639e8731239143e617d9152a1ef096c31a50a5820a008a851d3f92379427e2dd85c50a09427631186e48d631ac484bc08f04b942560a08022a1231a9ca68504f8802107a452c5e72a911fd6258941a827f176c3fa408180be50ea02cc8a5093e000c0408059213a038c8e240598102229422f8003027e0164848909300be19ac39e8489213224f48518495212e18f4a68890f120e) (q (ReplayFast.packedGroup 6 0xbe49f355c3904e570a5fbc7a710092f764a488c095eb2bd45fb83d517ba2fee170959c869b0f54ace818b2a5217741a6934297bb2bd45ee83d517f54e3618a889d129e1fa25fdd38d033a2feaaf1c40107aa207caf0841ea70306dc9c055e1a74217a414293b0abbf07acaee87ef051557760f5832aab0b0f5416b958497bb2f745fb8af4abb7048c0f5832897ef0f540d481b7033a2fdaaebc38d287d2f7657a8bdd17f30e345fac2e108412f76aeb8af5071a20b45ee81a917f12f7672e85f707f62f7440386fb17e92f765ee8e5d17eb06a45e14bdd85c20f5420c83fd0352258443585f707f62f7406481a50272162c5fa55d982460cb2aebcaf507aa0672aeac06f0045573637d95bcaa971874aa555c98a3247ea57ac3d5035e571c5ba95c905ae2cd40d481b707ee032457a8b7303164d24a9485dd26862dbc142834d16f217dc37d95d51056201c5bb895b0ba24d5cae655d596ea2dbc28c93b116ee1aec98a933309ea43821a6c3d50fbe10042fe882504f2205420e878101fe0c641a682feab9306bcae495d3836e2dcaae4c1af2b8e5724ae8c1a915e9573e2eb8612ab930f54ace8b790bee0fec5ba93490bba2dbc28c95c910562ddc2e895cd12924d4c403957f0df62d5459a83811cb9573646095cbab362d12ae4d59d16f2107c1ff8b350df6032416490b7251613d493d55c7835e06a40db8af516e657162ee95b8ab871b649d855c192a6238c30355bf8f520d12aded39b100d56ee2ab87f891bf237c25f55b9905a537aadbc1b5038e2c32adacc6b0d763192ad9c3f907f630aa9ccd399062956c64ad9357118156a619895a387660a2aad0c4192b3f0eb4145559d8802209420f559b82524d0aacac6c1182156369c787e8ab171f44ac4c84712b956161ff841eab071774aa455818f5a2012abfc3f50f522012abec2ed115555ee423894eaaf323ac4b0557391ba254aab3c78b2aab253c42387d4aaa3254447084beaa9718ac372553d87f60694402812f0f3e0d7aa99c207056554a62ee93a8aa3f069c5fc550b8bba522aa6cc3fd070610728afd15f29b2018c0308f98a9b3457c7e1805f1f3d457e029805500ae457aa65c64b2a6d4d762459528a5b7193c32892daa50b224c15150df80da4d72810c6770401027607f82fe8117022c81090df013a13d494254938cd618fc39e8698a66b146499a54578e52532a8abc55f066a455aa1dc89906294dd60b2833706f14ce6455888704e94cc627684dea1bf4cc486f5335aa8a50ca992c45f2a114c4e32591aaa5fb0efc96ec77d05fd239e4738562a41318fca9b51d1805a01f28dac63f0cca1ccca8c9536a0f715dc23d9376813b02748da907aa34313948a0c5710ada171a04ec09d264a022c81091d108be11cc235847126264bf496e84d123c210fc31b86190cb648242aa8921266a00ac8a091a10622057407d91e9a3d2079a942c0f3262547468e892fd2662437c9429374a663022c06c9020a5670a74a705285811603cc81051e188f204328e8c08b2042015c998809d264a19948e88025008a010c02092dd2412450431e91e10f4549060ae807ca3c3022c810805723c253d4abc51e1813a4c9499893390e664a14394863d110621dca9a89052566097c20b82e9043e0a4ca709240a3a3022c81091d12662022c8108057013a4c94332946f23c24c4c046808b2042015c4698853287601f4078816d02c2059c0e381c9250a4acc8d0914100da03f499c8611082e2a5c54d8022a877022c810802b005a482496e94158cbe123408651e18116408402b9331013a4c9484291e10c7a18ec01492dd266a156c8a051e18116408402b9331013a4c94332908528de18fc07a88d324124a14429807d0456478495950858cca421204ec08b204202740789284a7ff1944247810d808a04322d4c8e10b5113f627c84fca7e719c4a8551f1861a47c29d1c64f0d4902760459021013a039483d539f8c9650ca8f8c64903cd129e25386b2821f0bcc1af409d84724acc8f0933104464904338808b2042015411792090056043c8f88201053a437c27792fd013a549a8f8c08b204200ac44194f500fa02748f892fc813b022c810809d08ca011496e51f18116408427791d181b2437a087d33101164084989822f0472088c90492b3248200ac33891d108de11a496e92fd0aaa15248a091a102d603ec1859523021e215c44051d1a662088c92086710116408402a822f241200ac11c92b32626037486f808d23a2478403e884d26ca548c8d0806d019d4786045816d204147460459021052605b48fe4203840601f28dac08b01ca4082101d4f1109d07a618081e8813b022c810845f08d211949f9408b8406027497e806b0072022c95981810912022204ec08b2566027433494d8813b022c95994d9040600e404592b3013a4a14a8f91b5002201a4032924121be539443e936510e2241c8db9313046248248e8846325ba134405c855504be45040198904a3a30274942951f236a01a4920806521be53949b28907236e4c4c24d888311a2013c04592b30302113c2af91d10b2d46d6101803901164acc0c080892a3e0274942845f0936125498992dd236e46d48f889068407022c95982252482027494282032342017c11e93250cd608c4904907b005e099c482886f26ca54b486f8201052e4cc443889092a3e) (ReplayFast.packedGroup 6 0xf5c5d188f312a222344a4888f26a60e941d083a30d7a0f3c61e8c492c360d743cf95b3056a1bc440182cf013e4d2aad9cc2b2b66587637d8802ac3707e41038c2b2b660934161961eac33081c15a4c3d93de31bc1a68c57281a042460d886118da0f5c5d188f3129e211c44e8949113e0f4c61e83cf05da0fd43c5836d0f520c4c3e7834303b61a3c0fc824093df0d3462b940d08420f5c5d1882513dd58561d283a10746081c15a880b06b9583e1eb841ca81b0afc1a68c5705b630aca068c3d2c1e4a169428c6eac1f0d3462b84010212306c126886118da1af41e7960f083a0f5c5d188f3013e25444469616ac1f21846368109183647d463283cf069a315c4128c690b9a070c4608ba312a24eac446809904e950360848c1b185609344308c6d069a315c18083d3281a47d4632928518de209463481c926df070c5d185e726dd4a160848c1b185609344308c6d0d7a0f3c37d95b3250a16643f5935b1292038444782a2a81b042460d824d10c231b435e83cf069a315c20e83e7080231bc37d91f518ca4a142f585990bde4d6c634850f28194a1637d88072b7a257c070928490c30d3462b810918360f6443083c7079a30f45d185e92b35575e41495b785ce1082430c34d18ae586c43049f5857e0b0c20c83ff185527c632e86590ff921861a68c5707b227c463481c9161a218463784012c3921861a68c5707b221844f88c6903922c34a6c8c490bca58541a68c5707b20fd417689f518ce30aa4fac109183609344f88c6910c20d3462b83d91cbe1b5c63586b50bca1fe43ec85ef0df6201c4ad95b7107602640c1960e93e321841a68c5707b2397c36b85e50ff21e1435a89f513e21fecb0c8c6b0212306c61582c318de588412695b3069a315cb12841d07fa31243d4880312b6257c44488932bae034c1515625869a315c1b3838118921ea4ac58802ac33315c1ec8c6787fe0b6c20f4861869a3194430895b127258646348c5710560f642ed87f90f0a27c44fa87fb18de160c63385f30f4e58941ff841d06ce1f42b12cc2b2b665884404562387fe0b7c20f56218df6537c635561f8df60a82b0cc34d18ae0f640e19619174558761c6841c90c30d3462b88612c3720ac63495b518d20d3462b83d92c3306740e48b0cac2f0934161827490c30d3462b83d910c21ad49d885db0bd256d46344861869a315c1ec88612c2717843fc48618212306c1a68c5707b22224b0995d7071a2c3443085db0bd231a40df8ba290c3042460d9613069a315c1ec88612b6e31a2b09c099014a583e9d08ba2ab6f1e1444d8889069a315c0848c1b2bae0d9c1c68b0d037e2e8c9a18107064a56dc61e4861911221841ec882b2c1e584c5d180a50ba60654aeb838d161a042cb0ac0bf1879575e210841d057e0ffcaeb8274ac270f64b07882b0f0a4e8404c9343020e226c08f959b161a30f41ba95b7aa160c5415f82ed083e0ff4624434d821256dc0e0815903962e8c63485dd26de0dcc1a656118d8217443f6560d87ca4ec257ac5d112010d3660d82cb2c22177457a86b52c1a31941a68c6d07ca4d0c3fe855b0a4a582e25284da869b0f0c35e8c6b0a6256bc63783ef081a22dc45c935326ae23042cc858306992bd6b05809927422bd2b08c78b2c21582e2ee960b020e4d0c1f28af598da2bd4a10560dac1a58469a28c6cac1f1ad435f93b1104e31aab05c3c32c1558362e888c10d822bd2b05d50b117210341cc83972c1309d418a889d1115542e444889b2a15581e1cd8261062558161e182cd12b20e649b95603872e0c52aebc24d1855570e2fc8612aa1709d41cd8314a29f209ca6f4af58786253c4a88955113a2234425840d07320e5c13a80992a1650441ee8107187a1e2c18a4109821256dc57a810903824f145d146c98daa1b2431a4bfb87de2fde2f98bf6869b20143d38c6682132bd41a68ba3021227be0e18c6884a30ff48a7410995ea2fec637834d1746315c1ea95d718da20acae185db18d61fe43c28109189253640dd8b0c8213561461586fb2b661f644f989ef04be1ea4401895b12ba228c4238109187a0e1c5fa41099136060c1e482ed06da20ec189831506861f3c1288033021207ec349800510de50aaafec387187957663c595eaabaf2bd45fd8c6f069a2e8c62b81bb161a57f4aec95d718d557661ea838d1cba106461595b307560ff437d8c490f52200c4ad9357118a4dfc3c295d9187957f657a82e118ad2fee57a8c5707aa57f45fd8c68abfb2bd41a695b583862e8a1a6caf518ae178c57a93c5161a072463495fd29be0d34afe95b4ac0355e42b355b598de56146158c6b0df60f54164934918ca1464ad9948b01324d0cada95bb18d956d66358c650ba256d4affd5bd0e86168c46f8928abfb0d3463783d5291602649a48c65105620b46368c6b2b6a1744afe88c12b3630f2afec5190ba20f544a4895126a6238425f85a32afe31241fe82e12bf70e0420c55f98bde55faafbc2e52b49579e2ed83e30bfa207420293b1102a205c36695e6abeb0f8cae155f38cfe1a92af8c6fb100d57be2db84dea6e34dc43f455ed8bee55fa25cd573097157ae176938d87964e32434c3f30bea04e43d581a5068a228c43455c38bb6570aaf4c5dd26852f963d488052b121f3a57acaf5035e06d45b081a9278a2f92af3c6810845579638c82b4a7cf))) (q (ReplayFast.packedGroup 6 0x6341d785b3031e594c998883d056659840e993e30046138421796651b4e366c6d98db700b6502c23184651b7e08d46ab566584d6599450d5661875e0e9c1dc828f2ca620f415993310b8a06342d9818f2cc609acb308a1b004610b42709665acbe12dc73c82951bcd598e6d38d9b1b460a541348a1aacc30ebc1d383b9051e594c41e82b3266209ac50d96612cca149cb315665831609ac4d480a12cbd598e1648a34acc30e9c1dc828f266220f4b2986210b8a16ec2d984df0a0a597c23e9654907b4cc41d383b9051e594c2e285b309ea137c27f84f5031a063cb30826b2cbe595425a842d27c639fc77b8023000619dc031862103ca111c437845f1079598627a818d031e36ec39d96631b4609a4b2f9655085a008cb308a34acc713d40c6818f03a64f8c01196551586598638c80ceacbf06340c78a2b145e008ab2ad655096a12c46d956559b7612dc76f5331874e0ee4147818d031e59540118dc503a6398c133818b13524cc4b2ec0a114554cc66e285c50b66137c27a80d51bed11f62e285b308fa4cc4223447d88fe11f41215659acb213b477f56598cee018cb2c5655874e0ee414796531d0e37142e285b3085a10bc2708ee71dfe00c433b80632caa398c133864b145e50ac259886f1e264d94b2cd52d09ea37dab2ad6551e4e08d4b2c56559d0e10bc77f80630cee10b477384632caa2344a37565580c619dc0c7888329ca08046fb8293019d594e2e2818d0b66063c0ea8023085a1384b2a8dc52ca6398cb2dc21b2cb3039c6c356538316099cb2956558b66171421684e1085e46bc1348645145e59546d98db7006e59646df87390cd2118ca8cd519120959662d985c5085a13841348a2f2caa36cc2588dbb0d0a0e9c3a88a370d7628ec3fe84992745595621684b7096a3b7cb2a8ee30452595e0738d76acab09a42168739146e1d5477951af885e10b40c591af04d6594e5179651814226aa8d7cdb31b6e368c321821b043a355c6df802d08e21ce433491ae94530e9c1dc828f1b8a1a3c6d58dc90eda28a4b26cdc91b8a18e41d383b9051e36ac0c683af031e369c15a8297143609a46d181d327c6008c6d9842f1b6e018c231890e943706340c78a1b142e008a514c6650c721ca40c6818f03aa008c216842f1b6636dc2318699120e50bcb268a292c9f09a46d1564d831e06349f18db30cca0754b258023085e36dc231821b06ae355ab25c18f031a4f8c6d9803d008e355c6ce84712a0959262778db6945310bc6db84630a5628a205fc5e107be02fab14c1cb2c51591e1038385048d1b1e36386d30c6959160eb81d50565590e1d4948aac834e8402095d2ac7f0c9cb0d563d84b20ae2b1dc42d0862136a3cbc6d10d8a18d23c8c7910f2e18d213bc0af034109ce13b839504e558e6293956cac53070c0db8ba0a7cb12942704d2fa592402423292e6869b1d349f24109ac520424697834d035e2d82b1bc3e50ff134be084834d0b2206d4697560d8bd25832ae9c5e92ba558d620296338c062052697c1b71a5d586e32e81f6857717a4b0d42b785760eb415b5631823e47520ccc3dd033124062e595c1120158be2968830ac5b2084b10c7172c4158ae3cf835cac5306d41a65627840e026c15a56258d1e1f32b10c407102d587e2ee936cac370474ae955fd8bb617f440e8612aba70f949a155d187ca4e842698e5ea29f176c8a755cb8132041ca0855c7913e22629aac5db26a956de37881f907fe0ad2434c2ed06da03244345381849a0b048fa410982120d34adb9380a7130ffc9c45381ab5a4e02adbc591021156ce1ec93b0ab5b0f5c0ce4c578bee0fec3d68c56aa3f0f4c1c4841caa2b1e2c3e8536f89ae4ddc1ae4b738df627be1fd85f7100d0c66200881f0839066608e819882130d340848b7313de06bc18c535590564ec2312c6252a2931b62e887ea98d7093499c4b798fb21ea4176896310092dde3c5938c86330c64ae94b218fbe52aa1a4c2c32b990c6659083d70bba4d0c18c8b77105656ea18cd52901320f5c2ee934303160f3c35e82cf18da2544446961712b22cd412583ff18d62de43ef88250bfa0efc20e881506320d24637c781013931b63f3878b2b9531ae1ff85f712924d4cabf8b5505b657ea4f7c9ef069931a61e9841c96e70d345b98c692a3e2dd2634d5c70699231649d88c498cb1f44ac4880498af04e4404935503492dce1a68b730bba315cadc8b7498af06bc1a64c49904a56b25b9c1b7035e2dca60dc3fd2bf52e8e455888704e12c36301892493df06bcae8486185ce50fa1a6c9ef18d604244308c6d069a315c5d18b0d2b6631a41c695b7104631bc2f78c1b12924d4cabf8c4907fa0b9c20c83d72b69306e4f78c6b069a315c0848c1b10c231b45d195b318d21734460890126de3192adbc34d18ae2e8c58689ef18d60e34adb55b3961a0e344168c1b287e0afc16f8c2b049a537c2ec91f518c92e8e4f78c6b069a315c0e48c69105a06ec5d1940d8bba537a9fec5d729bd4d2e29885d92b5d27be0848c1b10c231b41a68c5713de4d2cafe53798b321faa9a5c3670d7a0f3c3c587e7129e22741c68381161a31249bc810702162e8c942c3d72921168e25f85a30c0d30f61cd831293eb4ff438049ef8212306c1a68c57281a27bc4fa841907fe100494249ef93de31bc1a68c57281a042460d886118da) (q (ReplayFast.packedGroup 6 0x62c1da85551c1a154c75983310622064c4d853318eba1a928f1c335238546be0c6818f2ad541ee2e285bb0cf219f42814eeb88c2042275ec6230dd938866b780e51b5536be6d583b9075e36bc33c867f056a20f46e8c0d31bc536be23e8dab1ba200ec6d74dd188fa36ac6e88e210932127c7518e8b81d235ba6e8c47d1b56374401e8daf9ade36bc733c64d0eba12643524dd19ba211f4326804d093e1a946e8804d08fa36ac3ae8ea307720ebc0c78229056a033c06b8de29ba311f4326804b007e01242498dd1096a1a92710c64d0e921a926e8ce0d1ade198c33f867d0cf639cc74f8eb900aa540471886c30abe08fc0bc94ed066a37368e186fd9106234422846c3831a0ebc1da814f02ae05e41ae44b58eb63af223ec47d096a36ac36186fd1d3536be0748ea296473a7c75184ef01a2378a37ec03f0df91b0e25a8dab1d5611f4361826d1ca600f437ec0e51add1b0e2d985c5086a138425a8dab1d5612dc23e83a707720a3c6d7803d008e35bc70686c31d2a05ac59186fd03e2327237ece0d0dfa32c423884650b0e3a9c9a38e9e8d871b0c7068323193a08cc37e8ea708e232c2361c4350d8536be25a8dab1d5611f40128e53096e190c22088c9108a079225ac4b501d637126d0c923191b13d4514c0d51ab5248e0778d7e896b0e9c1dc828f08fa12d44918a2897634d9c0f24a2981d600942e283a70b660ed46ab803f007a00ec2708db32816368c5148dbf0d862ec4b2a8083047a2c8c6d7832906ea32725d8c679093a1d449d14a298c861ce4482887710e2231c48487f51b7613b46db84630cd21a624a6c0f51b75248e07384b51223323407a84f51b7523f625b847128651bf60c58bb50216164c59146c38b6617042ae44b5896a11f401286fd122223f41348645285621bc439891b122a1b0c6c5803f1dd51b0e47e864504d20a4c1dc83af0d521cbc38186c30cde248c01f9655279e3b6a491c3b9075e355c6bd80ef279e35fa488c3b905260ebc15c892314521aa43978bb11aae03bc4a68d7f12224f3c48d955b1af52ec601e80eb1b4528a66c5803d1ccd248e321802504d250ac437887310ee246c48a88c7124626bc6e449238c8610d4354872f0e062534361866f2c92595247ec8fd009600fc6b348fd9aee00f472b46fd896a11f401288fd28161bf4322942b10de246c1dc83af052603d40738dbb1b924f3c354872f0e0619bc6db48fd87720ebc25a82b9052606340c793e301ea039c6dd8dc911fa4f3c354872f1b6e19bc02b870328de234449148fd9b66119447e4a2789de3c5a47ecdb31b6e11bc2778dba8dfb039c6d144b5896a28a40c780d50dfa033c6ad46fd81ce12d651483a707720a3c23e84b5144e502c2d985bb0b8a17048f180251b46355c322942b10de4d9437e8da710b301549f946fd8d521cbc6d18645004a50ac43989150d8621c4484886f10b2073c006800f074e0ed45d88dbf0cfe089c9e48daf0dfa36ccb2a84251b4223f43ba86350c9e1a7c6e6832b061a32826d0c66f194b36dc2778c8d81b6366a37ecdaf1b46073c006800f074e0ed402486511b3a0ca431a830b0eea287c64688fd0cda1bf46e887af19492ec6332869908be11c42358db31b6e012483d9377107e36746d0855f066a2926029815d2aad28a61d383b9051e11f425a8a27281628a40c5883d1b360a64523cbb103523052514c5b30b8a11f401f84e1074e0ee414784b5144e502c0c78a2903ca21cc48a894d01aa033c6f34a29807e063c72b84b719220a640678ddc944f399c3228dc903ca21dc4638a27007e039c6c549178316245a513cdc9004a3bac4d7c4b7088112d623e83a707720a3c2e2818d031616cc0c793e3008e138425a8eeb1b92388425b826b122f064c5da44b588fa00f40c7818d27c6009425a9657096e190c4a6891710ab231c22044b58e5e1aa401e8d57096a369c10e8dbf0cca592a25ac2970ce2015442a820088fb0e9c1dc828f0b8a06341d785b3031e11f425a81d303b64f8c998802309c210bc51389af04d646bc6e48db31b6e369cb2682b50e5e0a5c6df8a51046a1a8c6ab8465148d26be2d985c509c20ee40c583af1b8a3cd4b2d82b51d0e0a5c52480a5135d289e1d383b9051e12d40c7818d03a6008c30f81f703160ebc4ed89ab26a206ac51344b588fa0e9c1dc828f031a0ebc0c784b52ca6502cb2f8e8b056a0754011842d2c9e5954b288dc90e5e28dc5148dbf0ec63752b28c18b2ca1593ea05818b135602846e24e8ba816286c41e85c5031a16ec0c78e8b03aa008c217850ca817502cb278dc4aca712d423e83a707720a3c2e2818d075e16cc0c784e1085a008c0ea82b5107a3a2c50d940b2cc63712a05c26704d6398a745d40b05320a54745540b8b8a16ec2d985c11bbe0a5c9ee483d831e033a25ac47d074e0ee414785c5031a0ebc2d9818f1d5636ac7578e53096a09b4270842d0046075415a8e7314360a740678de288fb0e9c1dc828f0b8a06342d9818f107a3aac6d593311ca609b425a84df09c210b401181d50c4239cc23e81e51d3e21bc33b806326ca08044eb84f50192378a25ace5304da06340c7965f096a12dc7518e9b085a008c0ea8621088e12442478242a66336ac75583a707720a3c2e2818d031616cc0c781d327c6008c2708e9b096e28bc04f89c0907b0e9c1dc828f0b8a) (ReplayFast.packedGroup 6 0x1a9e02684b303aa42440428edf0c7a36ec23e8da70d5617142d984dd096a0ee40c683a7031e089410d82890d4e000ca9b88711212245c011842f0c3e3bdc37484630cd21ca4a68491780063b141d3818b076a00ec70d8329122e0c2c0508bb2810b12d407780849b47119c2368eda810b013425981d5212236cc25a8229043636fc6d1846d010a00dc31e846d031a063c011842f1b6e19a4a7d91b69b4f013425981d5212212d46d3822504363c7c8da8da31b7e37246d980370c7e11b4a7d9596a36b12d402684b303aa42446d38225043603bc78fcdbb1dbe3c5c7878ec5000646d42318ef7027a1f2478f4e17885e140a6d3c04d045212ca353cdbb04ce000a259c3b9075e063c70b84b3056a033a259ce1708fa12d402694cb09660e9c1dc82890d4e369c2e285bb0b66170427f8db71cb23bec13392090e7a21dc46394751db63c2c848874b1469385ea6584b501de385a848c18d031e10b401f80229c2f532c25a80e31b351a9e70b83a7077212cc14494cb009a12d423e80ef0d4d41ee2308ee2810b02140844da788fa0e9c1dc84b305120134326907b2b321d24a2f942c8d4f11242e285bb1b4e368c848942d0d4e36fc24b8b450a051a9e23386a7292542460c6818f212236cc32b803f088e008c22f862f22b61ba46e4874b1ba9424633b846122b63724acc8dbf0e7a424270bce170c5a0e9c1dc84b3051211f430f85c50b6610b426e86e9075e579441e4e178b8a1124a3644b3809a17140c685bb031e074c01e8023085e1414a65818f031a4f8c2e285b309ba074c026803d004612cc25a80ef1b66369c2308e16aa8326444e481a71405385e33b8063031e033c1499462896710bc02683a703160ebc6db8edb096627044fc8193034e06ac70b8989152605ec20c551b83a600f401154ed87720ebc0c780cf09fe0ad2a65cdbb01d612d2a0fc18b13ae26a40d38970a77f118c0844cb3889211125a2c64d0e92507a514c2890dd5248e0b5830b16890d5e1d783b527ea15241af404d809a248a0abc4ef1be501360ab8cb3277e0ee41ab83a7009a0a2451481d3031a063c21793d0a82f46bc35253bf874e0ee4026828906ae0ebc41e821d05692946013802d1b6528a62e285bb0a1921569df86e6809b11f442a804d01e212d250dc64d0dd2188c35248558eba193426786e90c460552026c3571aae12d41dc83af009a0ad441e8a28809b12d41ab847d0c9a1d746ab8a1b0dd61b9c0c7818d0c5e18b40118855031e063423e864d0dce18bc31680230c560874026812b0f3921566bb8a51095e08746c786470062359ca9b885510ed29466bb8d8f0c8e362c1dc83af0b6617046b582b5107a356c02d8a511ad6359ca9b936727e5286e6bb8d8b07720ebca0b821d056a08746b582971b2e1fbc0e985b30b82286c528c0470ab9286e3ae818d031e008c50d82cf14a1505e6c58e671ace198c33f867d1ad635ec14b806329964f069b38200996712d46df80e71b053236023963e86af0d5c25a84f519650d5e25a8c8d1aad055e23e83b9031a0e9c0c7815706ae248ca0b93e305124f02a0bc4ed194a11c42359416994b35ec2318d76929b253423884731dbd25366bf846d1aed0d5e1ab8923896a2534491435782ae12d41ab846b01ce32921abc3a707720d5c1448157096a11f41da8d571b16359c399826701aa356c2778d7b08c635dca0580491abe154c6c783310622365c3af8ca086af055c25a818d031e4f8c1ab8d571aee118c6bd84ef14510d5e0c7818d27c612d423880e71b65055e25a81572a36555c0738356922312bcaa04357896a24440c7818d27c636cc25a86652b2e53b44838db7285e0d5aaabc4b502ae555c399955b122324446e453c18cae4f02aadc4b501ce055aaabd51b096a055c0738da30c7e53b46db866900ae1e8aa8dc4b5129a055a727c2b11c9d53b627784b51967036c0738d9a9247248c6ab415782ae12d46ab892309020422222c5c50b76140a0abc4b51aae32cc6bd80d51ab611146bb81571b153686031890e82af1994347818d031e565c483942f28de112c030855f1ac6053c0ab9647019d32ce6ab8da1096911166ab84b508fa0ee40c683a7031e4f8c1448d6704ce46d46c586ab088a1d2c6cb44458cae10b40c6818f0dd2133c6bf873d196628d42228022a82f13b476d53c1899e0d324a6c0e5129936be0c5896912de06ac4c14bf39d363a8c591c6571d1512d625a8ea71b5e36ac5f993c11ade11cc2358b22a78300fc01d8e9b1c1a118c2368e9f03264f046f1808303163884718815b03462ba2710c18d0aee053a5f9c4b51d4e36bc6e880251b5617140c585b31c4200fc01e803b29da3a6c7298e0d1d461374a3a84b3119221140f394171d2a0604a8d810b010a2fcaa8dc08516dd374631e863f1d36012c7294daf831e06346e88023085e3a7c6d784b51d4e11f4a058e9b08c653b46b780570cd218f46d580312a3654226e8c47d1b5e502c74d84b51d4e36acaab84631d3e13bc6e8555783a6075412194ed89360422a05c657091a3a2e26784469b5f3a8c0768daa896b36ac2e2818d0b66063c6d784b5004610b42178e9b1d3e502c75184dd09661184555849f1d15502e6d791af1cce11f225acdaf235e11f473383a70772074c144862f08fa19346d585c50b66502c26e84b50dd1502e0e98e53074e))))) (q (q (q (ReplayFast.packedGroup 6 0x97c14389051ca5232e02b847d0316063c8f4847d0316063c46580b71c3e02d425784d91d46097c1438e9b2836394c46488451209232e334818b0086394ca2f80451d36374433488caa92717142dd8e1f0a05517e05d825f28632414a18946ea813134c26c8edea3d30094016802b1d36394c26c907b850e02f27a0cf411e6a108a7a0c5bb075e0ed42e087830fde205279ec63d28653ce633b89449e6b1aac405874b0e4d3c9e75384711d3511e623c84cf087d3c4e20b88309dff1fbc6cb4ee7850a134c05d4dc59b8a3c3a755ceab035606e44e44eab937206b454d4e8783163902731c9ed134e07145014e419c8227b40e089a69c8306a40da89b89c3f134ca3f4df7831627164e281a913fd371683d8efa9b77033c2864db78316525248bc18d031e245a6c3c3a70b661bac37486550ff121e6032909e8ecf17142dd9423009911f63b38db71e2639046dd8eff00ae21e4773847d1cc600dc3b3845f0316361c03e89031b6e3c4c3088f409b0f1d9c6db8f1309323c9c6dd8eff0cd2015c43c8d871dcd36ee3b38db709023c4a6c3ce1f109911f63b38db71e2612647938dbb007a361c003804308fa371443c8ee701a23a1c6fb4dbb8ece36dc7898dbb1c83126c6c34dbb81ca36ea70fd42f299536ee3b38db71e26062c0c78dc50a4602da43ccdb71e2612343b3cdb71e2636ec00387671dce042443c8df700e201940368eff1b0e39042358f2727fe15542a98dc51c3e3ce4755802701f605747318ecb8c920c448f44eab8aaa4ffc1dc83a7076a08bc119828f065a46c243cc7671dce36dc789945f01a637123b3c1091b76001c00b8db71e260ebc1da8f351b0e11c42328f271dfe19f484880751d561d9c11c93a31d960d6c79c87c70d4a3cf430e88789d5736ec0388df701b63aaa79acdbb000e01940358df71dfe118c793823507720e9c0c5818f01a6371405a823b051536ee6dd8f271e6a371423e94931dce3a1c0698df69d0f36dc789818f09de033c77f82a70cd2118c74380632811524ea498d871e6a11f411b8ecb1b763c9c2a987cb1e71524e6dd8f27031e0634216949300460754743866b1e6a11f46db8f1300aa53ec6fb84ef1dfe11aca0454fb9e6a03446e25409831e5022a49c18f1b763c9c01f8d871e6a11f46e294931dfe19a4235805701a237dca04c0cf05260a9ca3794091d0d524e01f8d871e6a37146db8f1309de03446fb4f359b763c9c6db8f1328be3b9c79a80391b0e51b623881089e6b36ec7938db71e2651b477f84ed1e6a1994217945f1dce18f40c6818b031e02d4848802309de097c74381d31bee398c02d829d006e4f02a36cdbb1e4e51b4084545f808a517aa36cdb71e2611ac2318d871dce00e4a2fc4d128fd50b61dc83a70316063c05b80bb00860a2a6ddd42d1b76361aa16cdb71e2650b49ff8ee728be3aaca368e1f2926398c32594fb1d0e089c765953510de50bc06d8df709de13d477f8f3500ae19bca6554fb877250b4a2f83a728da387ca49828b1cc63aac6db8f1300aa53ec461936527e6596479a54fb9b6e3c4c9ff8ee7005a062ca7d8eff08ca4e7ca8dc4af017553ee6db8f1309de036c6fb54cb88ca51baa49cdb71e264ffc773802d031a063c0e98043043a08cc0118e871d9610bc02a816b292551b6a2f8db71e264ffc773802d077206341d3818b031e0104a36828b03a608740f580231d0e04b4217805502b2524e77f84652a4d51b60c5818f0169517e6db8f1327fe3b9c0168223045e08e47438e631d960154a2f886f10ee4d94463947b1e7a51b416a94ad01b237daa36cdb71e264ffc773802d031602ec257939f08ca4fd477f545f8c96062c0c7942b2a6a097c70f8041016950b66e28dbb01ca361a8dad545273d3a2e23281089b770ee41d3818b031e08d411d804d051600e405a4db78b8a16ec2878dbb0a0a3a2c6db8dc5008a46d423f806b235e11742c38088a12306340c781d500ee008a745c50f0b66171426d8dbb1bee36dc6e2947f00723a2a6ddd0911b754f069e0942a9b77143c6dd8eab22aa01948dac0f31b0d45562e285bb031e033c1568502a12336dc6e2850f1b763aac6df818f00e20b540674dbb9b7636dc6e2850f07720e9c15f8f1f851636fe2e2818b0b66063c05d80b5008a136a6ddcdb71b8a143c2e2818d0b66063c0218dbf1b753a2e06e8d869b7f36fc28785c50b7614146db8dc50086062c0c78e8b1d5609fc05a4e8b80ca03d46c34dbf80d601c46c380dd1bed36ee9f184db28fd36de6db80e91b0d36de06b8df70a1e17142d9809909be16ec0328db708fa0ab41538f351d0e140c6dd8ee71b7e19c4398846d22a937260c6818f2a3536fe11d8f269b7701ac01f909108fe18842234db7831e01940674db38c721a626cdc5d507a21faa3c8c017002a1aac31a8007074e16cc1da85c10dce07dc3c887f90f06202c06687269aaf1d7428144b5994a360a042c04d010a36ac07280d31ade01946f1408581e203ac06f8d5700ca366a026c085009a126c25a80eb096a04246db883d1b6536de23e804d010a1a9c1dc83af1b760ae415a84ef1b6d36ee23e804d010a1a9c1dc83af09ea13b41598db784522eca6d9c0df1b35369e0c59486976736cc6df84631b6d245e30f862100451a9e32b803f09223a2a259c9b9035227b2042c04d0966021435382291e1d) (q (ReplayFast.packedGroup 6 0x140a6bdc5c50b763b6c76f8e570cd21cf431f8699120e377430a94ad1cf20ac42814a7980c63d02488c0371ce51e467298e9b006e29e2249c06323ed120e22a805108fa062c0c7808509261284241804509b2517a249c051010a117c24684931aed1b0ea8383112a1d124e23e84d30316387c05d80250086097c8eb8d668907360c6bd866903aa117c23e818d0316063c250842d008a136401180bd009e155412f82871abe359c019943088ab11f42e285bb0906126422a87490a0511560288483093e124c6bb8d7b1ade126422f847d0c9a1b0c6b584550d56427c3c882331ace00dc30a886f1186232c488939e8f2319e423e86ab00a2127c2498d771ade021422f864d031a0e9c0c583af031e35cc6f18ddf03a60a1c02187910046106420589ed13723aac0d385951b5d378e042864d047e0a1c77f86e68d870144241849f092635dc24c845f0b8a16ec10e82270d86377c281877b1b2e16144ba4ddf9ae6359c01b864b1b1e474c8f846c3844e127c02884931aee08746b3845f1ae61b0c98988c9108a37642ab8d5e8d8735cc6c987c71b1d120e23e864d090657cc23e8b45010a11f436180072925377676f80e31bcd355e00180e31bb9232e01b864b28551b0e028847d0d86013435b88cb00723c9c22a48cb88fa120c32694168d8717142dd8d6f1e2e17142dd80650a19120e23e87490b8a16ec6ab44559af635fc6c58d771ad611848ad44458316063c05a81578db602da028c47d02ae014422f8b4508aa386c222445582ae11f42e285bb0906013403884551195120e24186c308fa10bc84880f501b6387c6f78d9d80e253b2465c8cb0a112fce0b08e3a9197014422f847d1196055a028c48300a229466ef808480a31b0c02891e9090610bc8488a5129da378c3614a518d8601c46f144558cfa19343a484550d4901465f98051004e00a46ce855514a12fce23e8157090601445f9802b0d8639fc07a80029cff11f4241818b031e32ce14380b497e700ac016818b031e123c5288e5709a641ea028c48308fa021470f8cb3010a1124361847d02ae19342dd86ab0e922fcc37286e7095e134c143805129b6384c07a8e7f236a5022709c18f056201bc0674de381ea384a028c07901ea01425f9c483010a11f40c5818f016e1b8c05a4b23802e51ca361c47d0d862c8a53cc47d0316063c05b80b5095e097c1438e530c9639ca361ce1b1d4611f42418a791d3e2fcc0ab86c30cf64cc48d746c3810a055c2498e9b005a386c23e848314f23a7c5f985c50b761b0c6f18503002a005c23e864d074e16cc35587491d5e18d4211877b0dca1b9c75984af04be0a1c3238e531ce750cc9d3942a9bc7021470d847d090629e474f8bf31d463a7c02b85c50b7603746f194ad0a060a4c1588f411ce51b0e70d8a790b8a16ec2818a791d3e015c23e848317e6386c75193310d86021406e8de3056252b2361ceb90ce60634739893d1c621b0c2af858d089e05344698335267e470a998ceb901ba378c037806d1ce624f47184eaf8b8a16ec79a80cd0a09386e23e84831b57387c0424b23890629e474f8bf30211123e2478b2297e7117c232846917e529e653c80711bc6120c23e80d11b56037470f8ea294f310bc241909102ae19f423e818d031e013401195651d36386c73983af076a4fd42a484871d720d94718834114f1386e326845f08de4cc4751448382ae11f4003804d008a03c474d8e1b08ca11bc74f84831d45386e003804d008203c470680431ca6011474d81571c36089ca888e949c3703c470d8e9f000e055c23e84832a4e3a8a70dc007009a01040788e0d0086394c0228e9b004a11f40ab805727ba3a541138e731d5e19e470d8ee385263d02757ce731d5e3b8c8fb8de2a7bb37640b594f710ed47a607a8ef69e8319dca314f27800e17142dd8e670cf23c5e2868ee387720ebc15a883c9c370034007864d074e16cc35587490c6a1c9c7a086e501621b9a6ecc64b2a69120e33e864d0eba120c35248cb8cfa1934998415780f211f404288cb08be1adc793815708d611c44a68e1b1db5055e465808508fa117c35b8f271dc611940ab8efa9ba3074c0218022944f097ca8d48cb919603c4753415781ea036c0ab8f0e9197374446593dd010a232c6e88a27085e376484880451dbe3a6c70dc0db09de379a6ecc085119637445138dd908fa06340c794fb27c647a40018f171d4639fc31f8e1aa9f753b474d80db1bcd47a632b91e09bb311f4a04800728fd289e6e888cb010a11f4513800700e2387c8f44a279ba2232c9ee8dd90c7a3744465808500f2289c7518ddf0086090a6efce1f08f9289ea7680db1bbe289c70dc055121d37666e888cb085e021484880412a8a036ca7d8e1b09de3762aa2cea309de03646f154fba7ba036c51386650e6654129eec4ff09da47a67518e1381b637ba513c5c50b7616cc2e08a2727b9374646580851c2653ec022847d031603d406e8e9b1bc613fc75786650e62534448493af10e247a46e880baaa4f0374a768de2a9f7384c04294fb08fa062c0c780f5016a37449d391e8a9f7232c2179091010a01e423e818b031e517e05e82870485384e465842f010a01e423e8025005a00ac01490911c2611ec35b4e139cae384c32c828703ee0c8412348cb810a03c44658e9ea3d312bc26984d91d46506c74d4dd188fa) (ReplayFast.packedGroup 6 0x593612982d5051557fe28c82c907f21becaff564ba95a001ca41564980aa53f2b1fc5e927420a143fe563784fe0ca2b0ec06500d20acaacfd59f083554ae1f8952aac23180c40b88150e3636fab03c8290841581641480beabe709043ad8420abe31eb409a8fa89a471e9c69155ef88c63feaaf0c2f306b512fe28c84bea05f055c1444f719ee240bc07490b081af3dc47ad80d71fa95776252850cabab1a6c31a55a38bfe140a847c7bd211d566e01c8088ab3319ec3dd55818a3e55ae34b8744aacb0fe45fb556380ce054a6d7c4010839024e036809283eb07d46d750918c9600dc848555b8be6379aaabc0ad051155160988344aa6b0f143f450958f6a20620a2c145212954ce2d28804aa5b17843fe552b8f5258729c3c29b1005387e12d938686ff0dfc1798e1eaa4f4dec211551b83b60caaa7dc5e107be53eaa88c715292504860908328aa0f1b5c72f54fb8f321ff2a7bc7170a4e15eaa78c7190a4e1dc2a76c5ab2bdd0cf619e829e867f0cfc15054e18d7a0934138545f86de4962674d45f19d147a605991e8a997076c1224ce599ca032463954938c06205a14dc39b05360d0a065c0cd019504960918328822f045c09280228af7062c30184a50bce15ec28154738bbe4acaa31c3eb07da30c2a30c123065d0c6e1ed83b306360a22a2fc0c9190550c616282d119d1505e1d983a5077243daa04cb8502722c4a9f1c3b3074a0caa9eec20905794ef65ac8d230266313a569cad315aa18d29d3c6bd19714e7e2e885d517fd4e1e25586b2a6ef320c6368c72a6e70bd401151e98bce06826dfc7b323d11dfe2ef84da8887110c250457b8fbe4fec2e386870efe15ec3df44df8b6617146df84dea6ab4d0c9aa948aa1ef4e1487b83bea6b30fb41f48c4ea6ab010405c5335a9164d0c02094a8a663101c9de52dd8c3a18643df4e178862385a96dc60310214ace22184daa3ef0b441658cc08e431c8431a51e98f5e18d272cc5e31cb11c46360871084af095c25351d78a46504a8e9c523128d46de1f080b3051d3b6e1ee8edaa36b1aec28c935918d946c62de84da98db1aec63651af85ba1c343b54711814609d2385c70b0e2218d28a8c3dd26851c4e2ff85088e1b1c34389863486930fe41a450918a3e4cd25f2c3f517c9421635e9604899f1794267491188ce24426d9c66b1b6541fe1e39606a0f7119c84250218cd246da6f3c3f92be137162528de6922f192448b4a5194a23712652c057299525364a68ca49e830f8caf04f3587b65772793c05525651f6e02d952c8ef31f6c3bc4e3b8bee38ea709c3f51c2537ce2fd8df29b5717646d54f17806e4e7a77fc6811e693bee03190209c4301d47104ef78c9a4b6a18cc3d906313b8e1e796109db7178cacd4eb98af24542499c06112653abe1e293729af71cbc33782990d521c0a47ac18b11e9135632c84d4863b0c746bd4ea787b24d5274fc5e92c6d3a6e24b95629d0701dc9bb4e7f809646c2267c7dd099e130ca3093b09cf3082c9cb4c3d987a09ba739c43f0d6e0a22733d48b2c8202e272cd343291602349e14e57841a01941214e4f824e068271dc3fb1009387e1ef81230f320cb270dc2072979384e2f995809be7129429285089bdf1a1c2bd845c9bcf54ac26e433fa6a6201c40185a5067e22aa6f1c3dd0339377e41493b29bbb100ca994dd187660e8c0f5828a9b930ad415c808d2ba936be1ed95a3065536ae252852509bd364e6c985089b471b8c72f4d93a95a01c42814813880e1c5c40944d580860a1c0fb44c7898e13542e34d8f80ee11ec2ba93769af703fc96e4d7380aa53826b7c5df1ac71294a554d5f80ce03f40b881529aaf06340c78dd0996715d43de4b458fde289e308882e929b11ac2388eda922f0c440f3491180c6421247fc22b065921e601b94f08f2323fc10047678a46536a361c4cf0dc911561c6823e888b192c488402588fa115421780250f2201ac2449091122e46bc0268dc9088a1a94028435788da0422028c08903020902012c455085e014423e818b010a35bc1ab845f0902121c23d8d7f1b0635dc39e863d0ece424401280410086357c6b386c31b1e195443c89092b2e1a646c586670d5651943bd8d9290f34ebc438941b144e232a3b3c47b1aee121c6c1863d1ade12046bf873d08be35ac335907f29a2356c483936509fe01c46b5866b08be35bc0c68d8b121e0a5c02f81ff08a64e1c6b1448386be20fa1abc10900a2021423e86b71ade11541ab8d83129a13bc06f8d5a86af0214326867d06ae111435243578cfa02140038b450082010c9a38e6727ea364c6b38d5f0a92358c2e283a70b760ed46bf850929da089c6b983570652057c19d830b168214742c58cf488ab014423e848308aa1d9c04286b7194a04223b3c455090611f43b38879009a1adc0848a519b463bdc2318ede90f321e43b3c79114a1115622a805108fa360c3c88dab08aa01446c1848308fa17142dd9447009a1adc6e28108890711542e285bb08be120c24a849b0f221d9c7538efb19663a0c28285c50b76384c2814cb39966063c03194711be63b8c0674cb380d2019474194711be51e46003803900991d9e3c8847d0316063c65987668f231d9c22f85c50b761e44a23818b031e02dc25780b504be17142dd85b30b8235ec31e89111cb2000c33491b7120e355ca5686151c9e))) (q (ReplayFast.packedGroup 6 0x404b4e82bd07660e9470d88f5028904068dc82932b1204043c58855263904062f384d32c860402ac4c6bd079e490c98a81ff09de220c97f88d100c611445fb9067a71e5c42279ced9256a046c95684d30202419c06990bc8237147c0798109010e3fa2080c4a50bce062c27984d30b8e066c080811b01952fae5f581c1036a2ea25f5cbeb035231726a3c33f23ee351c17481b5183e59cc6184ced867e523a675c33f10bf34ec0da8c82867f217c19f838d2e550cfe42f833f2b0a0c141c08ced19d64d241c6972919861bec16485190ba21aecaff95c90e86034c1ca935e99d70e34a4a4cc398e606bc5be4bf5ab121f4a42fcbf5067d1d0608e963703310cfeb96838d2e5a0c1421082bf067e330c64281a907f630341eb94d9083a0ffc67586fb049a0324151889312be5b6a19fd72d067e307c0d495ad17710cfeb9683050e825ccc19f83ff2a3e107462083d710bd0cfe21082bf2b5a0f3cb9a833f2e6f2f840d48c4eae671d041828421057e5cb416d95ad079e5ccc19f97348e835cb41fe94d92a3e0f5c3a08d519882217e0d48bd68e835cb4a6c83d7060a1af421082bf05b65cd437d83f910be35444ad892910061f243a05735986206a45e457338d7a33b43ec8be119aa027c2ea824d032a217ab96c305294e5cb4b9557319db62d2aa4dc13929355cbe62081af16955cb6167972d079e52541eb83812d7a0cfc6339728ae5b0f3ca4a83d7083a10841fe83ff057e5af419f9728ae572e3c0d78c84ae5330c40d78b38ad7b313c0d78b5898d30e1c634433f8df61f6435e824d067e221c493961701da1d0a42fd6bd274e4ad2182d43d2b5a528a0cac18310be0c140ca56bf87c247a2727c5e307c202b47274263878e098c18683032d7d5c4635e9710ae4f0a7490d57258d7a3aba49ac1d1126a07fab91c28505d15c861e295c8ae3f0f143f5571d8c9250aab1ed3a12c82399ca54963cae370f2c9c3d353270e1694abf453d8a7a171ab8cc5e329555c5eb51959aa8871a1ca215715871a575ab89c24d078e20eab88c78b0fcd5c3e36d91b6aa8b0bb41b59544ae1b126cac9539b8df60b24639952b0a324e6ab85c36b06295c261fe838108395c1e9ab87e70613222441d830904e1354635e83cf26ae3544b82c59f0fd54e9e9ce86ab2dbd354612683cf0fae222441d830329c1351e6568d3d1a7634fc66e82e92ce535166a28d4719861afc6a84d459a8a1aec9d34d459a8a33026d1c3e31b455c0e39296f4816307b4058570187c60efab71c4f5128d50c6a1896e319b9575634f95d4adff0a2435586590dc91be600d8015019d1a4637c86910e8959f61cd82eb2cfa0a7aa4ec3d5293955f61f8957c816302c414456fda71e57b2b68d6fd2da233f2b7ec37306da3442b7dc2fb06b95be662e82d119055bde1768312adeb0b5410396f388064e5ab78c48501115bbe2a08782addb435c93d80db2025348e3d48d22add71f8417e83beadd3006400580b6a70f0bb49c356e7879631b2b72c1d303aa0902b71d431059234eab62c39b05d65b12b70c039016d5b7e30c8726adbb04d4a4d53878fb21ea49c356db9aa633ac694952b1aa15b1e12096c7048d5b661b98c5cadaf197402181f6adab0b6c1ff95faa12b101484a478d87fa0e0420d47898f121e3430b56d38cfa18d2b68c36f19e922b69a98de6860b0c2c18288ad04dd217e1e3885eacb71ad435f8e5f17fd33b6b2d8cd507ea33b2b67d61508310da66208369189d10f6020843cad9b0be470d56cb8a7614e417f48638702108242fc85f10c622ac44696c0ad93495442a9250ad8f00f4b0d56c586ba5b0e0fc82a0ad830e6c181826ea9370fd43d6949b1c255afe45989550fcd215632a8854ad7b1bec95b56bba6fe5ae69c78bf6ad6f194c14656b591360c4a97ec24b25f95ace2ea95b12bd95ac6327879cad5f33ac0648c849a9b35346918d2a9a9b1ea43d58d4cad5b207c9dc56ab87fe0b7c6ef48ff8de256f2390c8ff06611c7638e8720ad531ea4ac556a78c7e079ab52c3c304e95a8e008800701715a8600e800f016904860f881208af71c942bd569fa78e4d0ab1cc7192c7135163608d448acf166c2b3569d84b202a4254569b84ca1f9ab4cc4d30dd547de8fb8cad059e34eab4bc135026231eab4ac6550dcd5a4e34487bead23075c0ea82b4aca3032cb28568f90921d02b46c4ab29555a2e1e782cf0d7a2564b44d4d50fcd5a1e3008818a0af49448de826d20ad5a1632c86e6ad071c7c3918634ad03188c3735651856e58f41088022a7c3177c9f051d7894a475a7b8d6511d3d035e06b8f7101a2037482c567f8a6e15742c286b6aaf355e42b1567d83f20d6ab3dc6bd0df63cda55ec18b26f6179c55e551b8f0a546ab3cc3290cba0cb2b3bc6030e2a12942938d92ace71becb3994b9251559d625680b8ace71af437d9287273a4a2a3f6c3cf04ea53543f6427381461b0413946af8d5e0efa36bc5e10dae1ff2b38c5d3014257fab37c7dd1add0cfe1fc888f067d59b6036814ca70f0fc49a9889f270e22aab29c4012ca559ae20088232a3d59a6a5680072991599e1fc96658df60a8ab31c4a50efd598634b87468e230f3c77194d50e21597e34387baacb70fc41fc8d2aacb31a243dd565787ee0fe4643565587a60eac092565390465442b28c3252ba5593e219842d0ab9) (q (ReplayFast.packedGroup 6 0x1c05a56338d1618d2b0bc045088d584676d9402ab8f04a490d5377a6ee1572ad4c3df0ff956261d583a10655529e0e994a6aaaf17a43fe55278b72170c281547987a651e23c9d12d032641b217bc2f70f25045e08b9342a9970a2c02180b6a94f075c145549d8d6a0092a49c68b0d8d50c6134826720dd509e2f493a1011a399aa12c64f0ca60caaa04c38710654f663d48bdea77b211c3e94f5b9ec2402c25b8fec9a8f351ca1380ed01ee3d6a9dcc5e509b54e6e2f384da828714ec0a1531583a64c529bbc43f065d0bd6310862f0dd9050e17a81429d7b186475e5373807e111a3cdc79b06551e4e3c99152a673002400380ce8a9f153ca12531583aa08fa90dc3db2b5142961d583a106611ebe20287af2df505d60bd8175214947de051809f174947a69d7953ea21b0f740c5938526e60efa827c67109913d76302948e99d317d409c81a499cb1444b3048bf87de22fc5fb471b8e36585a586d5c70629159e2b388c095b35a3c4af4abd834a04bcb3e48ad983e069c59347418bc2503c3fc471b915a221a357d38f0fd50d1e0da8c1e867f06d4620411b877e0d1c159410182360afc19f8101277250c41eb904e82371abc19f811b268a523a08dc71b0202180c9dc86af02360cfca478ad907420f7440a8817161a1a0485b84f509fe49ec93787411579332e0438532961b5abca478ccb0f1644349474ad98d5e523c0ce833e957b03cc08480871fb91c6e0808603067e062c3ef8405102a205c3d9871b157a0f942f493852a4d2af60808603080a205c37893b90d5e046c19f87df157a523c1c2925915b242dc7ae8b0d2c22332c1ee82f3023a59e256cc11b0202180c2028817102a1ecc19a93b909ea13fc93d926f0e82521490d820d295a03b4830474188ce118494088f924c91ac656c93bc8d5f046c19f83d7209e040208dc6af067e046c0808f4127720ba2357c33f02363a7cb0683e502021f7c200841d05b60b841f2818b0702574c9d0831d0d5d046e19f81010d62046c1ee8c69291e0e2c9b685ab102a0eac203874105d131a62008c68823704049dc86b123ee046c1748ce5278a0cfa672c1012c6a0e3a08dc33f23ee0ba41f086b10202523c08d8ce92d5e332c30183cb10221bc4ae4811f23d2339208dd1f7291e1ac408086031022205420296d1217a13d408d51f78d6204042009632a21b161c88646b18d624ee4080494b8d2e042242fc65d0f391ac6358894b071a217c19f510d8ef61e7430c93d89b5f0f148da4b0dadb20dcc0648cdc92970cfc08086b11b5e217e9e282e88237040419f8daf255a046c42f46b1a91e0404170910d07020e1c3588601124a1bc4b9494a729465cbc4a5972a8d630404200833f07ae1f7c586818b0d021efc3c083bf0d62067a586cb0d02014436080833f1b5f0f5c6d75067894a148c26d4f7187020e1c17f4ceb8df233ac31a428380ca0a0c0444f678cb207da7aec9ff0192292a6a8c0192cd92b66b4b940895ab07b4aab4abd957a2b6456a972115350cfe19f8bea9a8f509c7b080eb1fa934ee69d80ed01e63d7269dd06301ca3f8a19fc33f02021004a4e4ced98f606a460340198032004c0674ceb964600740674ccb988203246654cc38c0613b4492433f867e2faa641c241047e021c3524c0b861a0c2c886433f867e0404a4a838d06310cfe19f8bea90ab34ec0e08c0a867f525408084012a3e354419f8c0d0352321219fc33f292a0e3421082db02021004a1e9735049a215437894929297093442ac6bd059e0f3c4a541018202215469f81b5190d215642a95ad02022e440d78c8690ab0404182cc0f0352321a151c78b0fd9051606682b68203040415183e5033a0514a4742a397d605160a28bf9028a56b408083d9028a0c149c483d9067e2154a6c97372e6a093416486fb07ea0a8a5eec183030a2ea2445c3c72671215635a965b0d7e397c0d48c72867f2ee40d48c1e828b0c1408083d9028a368cac294952c1a3d0435a841f2e520f9c1fe96bd1986146416486fb273617dcade4145860a051416794a6828b040418283d9292a319c9d080992ba6041cb0686b51d3e1e1419f8f710fb25ca4a53972f07f205141c096bc867f0f64210841d057e0f9c1fe83ff2e525254b5e86fb2c1a3d0435a94a7049a0a8ea95895f1126212415180e10e85051612682ed078e4ce4b0b818511162c4c44e970a82030cfc1b4810106ce0cfca478beb10aa06d41f783c519065be420688b926ae4ddc9a4814490ab0cfc0808beb291e31749e28d3b195a0e1468883cf071633f483395ec89e75c6c5ee4101867e04041b4cd3d022706d46424101867e040467693c517d504066768ceb067e351c0808113036a307c62786bd06d21bac1b792b486d306d450189ff17d646e41b484f282270cfc6758ced1a8e04046568d1118ba044c69986f7adfa2bd2089cbeb237232b435e8101152e2a6cb6884f282032fac8fb8101036a0fbc1e28c1f0d7a05143758c7326ee14640894145983e46e4b928c4082830504b664101a3ee32b41e786bd02021bac699851915ea044e8da931512a21a3c1038533111a021ca658272820347dc62e83fb195a17dc54b8a9b17d646e467e91b90d7a13cc080851f01c203b40798109010e3d9c8118f81015e02a426a80cd00463efc089830b1f2d040610386bd08060cd4ade86f10dee) (ReplayFast.packedGroup 6 0xce41db83b106ba08b475483bb075213fc15a84858832102c667444b845a08d4754821b1d0a07fe14b81fe80bb08c4116821b046a0ec41db950926ca01747648e851d52112c71f84851dfa04f42448f2f06ba3344a49448580ba08d4a84821b0c2a3a12225c05f125e0cdc9f98efd03fa07febb08f2a80bb5424a179365046208b410d976300ba112ca72866b090a38d46ed86411c920ce48e181ff1c720a5c27f8e428c8304f487d8e38890b19aca9194ff1daa04f487d8ec28897086c02e9509285e38bc22597651cfa0184a37444b89120422169c7bb1d21017610d822d04625424bb18b4512124ebc02e86630cd6112cbb2405d843608b411895092ec64d943f087df00ba0b4ca7294fd066a121432086870afe1f0a320d42f26ca4fcca7e83350fc21f7c2bc87c30d0243ec7824485aa124d949f98231090a379476784ff0c2a3b0a242d50926ca4fcca17947b1bfe3d1c27f90fb1e110b4e02e821b2a1250bc169946f1cf90b4e10d82311cee08b4a849763168a24249d782d32ebd112e1db83b1043608c4169835d085e1f8c3f081d32ed218d473d865d1d1e551c70585771abd0b4e21787e30b860ef42dc85b103a61a1c26b94432ed2121432c865d1cf63a0474486411d1d0176bb6813d2eda000410d822d04625424bb18b4512124ebc9b2805d00c65dd4169844b052e3c1434097691dba13d479e976f095e1fd4a3a8f011b720a1ca79444b80c65dc41d483b103fe0cd420c840b19b605a470c85791abd0b4e1dd83b1056a1a04bb488f11db9017610d82312ee25db4000822d2a125d8c5a2890b112e24249d7942f07760ec473e805d1bc2112c14982b50d025da473d8f3d095e102c169873d2ecd0b4e16980eb04be53cc6d4444b9cfa5dcc02e8de100ce0064225814eaee7021c0844cdb99b6021c599576d843608c4bb69772aeeb53940318decaee75dc4bb9975e8897157c225577380c61f2478457719d86018c73b576f9d02018c77c576d876e0ec410d823106ba5daabb1d3652ec639d2bb5c5770d295d8e74c80811c661f7c3e48ebb027a15e475091e3a3c61ef2a84c231045a08d446197631d523a643e58eb50aa63a7431e95090aae00d470747318e623a843418eb0aec7241c118822d043608d41d883b7168a3b2474297631dfa018cbb5879f127a0ce4a3d835d1c7e220c0bb88d128d6157c6af8e1d1d920ea41d88419081605a45a9576b846a086c1168231120e2d14bb18efd2ed629e4742576b846a3cbcbb18efd04363a143f087df052e3caca42833527215da63f187e103a610b432f86348c831904258843aaec708d4bb1813d1e5d5d8e11a821b045a08c42178ec90fc61f841d883b703a61e7c1ae8cd10c6a19743e38f2caec30a5427f8df4a8e30a5c354893499a33a1419c83bb07621a0c15a8f2b052e12246684b458fc6170c1de85b90b62074c5a2842f28e2197ca21975ca8e31f8c1dd83b10fbe51c473b8ec10cd6565ca688ecf0e521cf43418727279e3b1aa38c42f0fc6170c3f083bd0b7216c40e99471288618d434197610f923bc2bb0d5970f923d1aa38c6590cba51c4335974f8f963a3aa38d1f90f963cea5a2c3bb07625d3cbb097652ec60a4c1599471168a39f473d863d20425d9e27a8e80968b1f2c8fc87df14f23c0476e8f0729a21cf47868b451df15d8ebb2976328e33b0c73b8ec10c7a408476384f528e23792bb2c6690cd639f2bb1c7e30fbe47e4bb186810e4e1ca4a688ee91dfe3bd2bb1c7cb23f21f7c3e48ef101163d2c784863d20423c845a28f52aec31f8c3f081d3085a197c31a86812eb95d7e3e48e90aebb5d54badced52eb3154cbabc7c51da15d563e585530f923d2aba7d74f1d863c14acb87cb1dba5d462a98f06ae9f19a4ba78ecf23f21f2c79b8f452ea25d4e2a98eecaea31f7c31e90211e322d147a4574f8cd21cccacb86990c765d3c8ad8e7aae9f456cba5574d9d9a1a9c763574b8aa63a3aba4cefd1dca11946c257478c7a18ec77757458cee1f6c9b388caae370f64b8d479180c61e42ba1c26928555d0630691408d0b19e43428242ae7f01842b084508f2319ac3c8573d8bb2537a9efc4a527bd54e60b19538a9f300b433494f929a12256031829727e62254169573ba6ce24baa35c67728d55ce6a178450ae6f0c34967573386224442b97c5df09c15cb61eb819eae57070c5d5572987a6562420d572580064c7418692acab3f0f54acf572187a6562420e47f787b21fdab8dc82b0ff15b7617696dcaa6b0f64415841e927724eca9a56f985c20f5412856ef859a1032b75c3d91052541a475c8eb12815b6e1b988be894f1b2c25356d98dba1e543fe56cd87f62fda4b1c7d9049a258c6f356bd87f60692b57c7a70ad558fe1f1963e968b1d7c5a24ce987e633a20a0c38502814e7e2e6939e922f00cc48b4e1f85fa5bba38fc71f1c3d5a5e1dc80250d6a0e9c14755df8056000aa9ec5f72a793726b488dc8987b0f1c61e550b878e542a5bcc3f516f10f6e1ed95dea6df01d49b7568f831a5baab1bd637134e06fc4b75637835a06cc4b441f58c9e07d2a49c5772c6d050e21781d52925045608a8142acf3154c196567381e603847bf50d5a022036486a566d80e652ea06ac0d701b603540718f60acb716e42e18508ac871d8c3a785069eab03d40778f54ac6f01d422e56358022)))) (q (q (ReplayFast.packedGroup 6 0x1ca439582d31d99244648393651e4e379407984ef1d8d23f63f187e103a618d40f98cce84371f843ef857f01a31a1c3dc408180ba1f841d887df076e0d6c10d822f010235d473b8ec91c6a19ac0688ed5191a244476088fd1a4e597c76148fd8fc21f7ca68872905a64e4447e8ecc9a4f19ac02a8907121a4d94a1794f52386113c09a88a8922301746ba822f1d92323402a87e30b860ef42dc85b103a610b432f94431d861134bb486811d9e16e40e9842d0b621f8c2e183bd0cbe510c761804b00ba35d41178ec9191a24442a98ed0922319ac31d89110d323b1c395940b1d993236238846b1d823b0c343976881a301740408d751cee015471a821b045e3b241d483b729fe220ca7a80d1191a11c476085552cf239fa646c7c51da2323470880292481333e3f087dd0f8a217c76840d1843608bc0408ec91cee38d4a7f887d275e01746ba828104fe3b346d880d12eb23b0247ec72b1d9d0346013863911f9020610d822f00ba1f8c3f081d301021e7c6678d271d0a38fc02a954302ca21f444194f51b523b94212802d00fa5d24237842f1e22376c18080d11c3207bc6af86349c3319d40e8961b03ee3cb431b86590eee3ca4aa786a909da3caa068c0431b8203446ffc4ef1be9376eaa18881114e0ce43ee87df06f210247998769106136a611787c70aa63cb26afc22f04fe370406880e91bea3c4427784f50d19349e3e4808085a71f8c3ee82d2999f08bc02e87c91b09225e3f187dd0e521cac6c482d385025a12040c21b045e0edc1d8835b00ba1f843ef82d30102597c6ca40818fc21f7c040965f1d21020602a88970d0e3cbc724808102ca220ca7a88a91de229fe2a98dfe915311c48e84897885e1f8c3f087df03a618d432e88a9112e37fa454c7e10fbe3cbc44bc5750f850b4e10d822f076e0ec41ad805d0fc21f7c44b976905a6333c53f97490f865d942af88a9127b11ac2388edc9153017449e8d7c85a7457c3f087df05a61eec6ca42d39a4e22a41694d278fc21f7c3dd8e4891530cdc0b288a9125e020477e48a98fc21f7c4408883066653d4a81807d0abe00b43e18ef085a71f843ef82d2912f01748af821b045e0edc1d8835b0fbe198c44b8e851ada38bc73e8e9108d622a4426942f2abe113a454c16508d6039403e8da9005209fc7058c8d2e9d225e02e915f043608bc44b86811e5e36547248f0908d602040b2888329ea039403e87cb1ba600a47a5827f191a389a44bc05d22be086c11783b707620d6c3ef868d112e0cdc6b28e3f0f7a38e423586630abe113c46693af0f9639142a988a91c6d225e331822f00ba53f44408883066653d446888970abe349c77e8e391afa13240b28e192a0611c42aa8edc9a4f0174227893d08d638fcba484c90aaa387249ec05d1b0a359423184c91af215546b0421b876e0ec41ad805d0b7216fc12381ff0436198c34d86790cfa160449e87f51ea524f68af83b1076e0d6c49e8d2707760ec415a87df1d4239f47828339052e336a693c3bb07620ad43ef8d5f1c5e3a3419d856119b6349c37d8d249abf1f7ca3d833911062344b9f8e4319b60a5c7194cdb99a61e9c66c493d87760ec415a83b706b63a6473b8e351d863b3c1a085611abd190677a84651b31086e0e983b707620d6c02e82470ca607fc3f187e12ed218d412385b90b7e10bc2c083b707620d6c320821b14fe24f4667cd951e121194778493d8fbe24f419c83411c6929fe6b68e7d08ca39ea320c42f076e0ec41ad845f0d4619043fa8e930b7216fc21785810fbe3d4c19c893d95121e9c53f47f587520ec43ee87df083220c2320ce771c6a3b0c49e8ed4843716e42df842f0b020edc1d8835b0fbe29ec5578abb0f5a3b5474883371c9107fe3f087df2b31017610d822d046201740ff8641199e00f41d483b7027a336c32f85530aaa0cb40fb87f51bb63b0a3fac13d19b615542a99765076e0ec41ad845f07760ea43ef84670f7a157ca9c974d1d8e1ad43fa55398f963a3c71284c91c89336ebb283b707620d6c66d84631c6e39ec76087df0f961ef4777855f099254262ab8e1499b75d941db83b106b63b0c73e8e39112e157c2648e190f96155c7834ccf83fe01741188ccf2eba542466d87c91d85336e2318cdaaa133c242318ef09bc3378476a8dff8f963d2a6f0c7c92ead376e3e58f069abf0a5c6694ccf80d607fc02e845f046208b401e83a9076216c466784191abe11b466d8555268602242c88bea9abf3c8468ac7c91d8d336e7788cd18f923b02667c1ff00ba08c411683b100d60ea420c85b108be564c9a18beb0c222d125f5d62917d520d641a8b459db21f247a9490b8a621f043b546418c820172478c8f108ce11b476e48f19df2118c77048978fbe1ef23fac10d051d07fe02e81ff0c8300f422f9406890b1f843ef844b8af21ee20ffc23504363a140ff8efd045a08c476483b1076e0d6c71f892f066e22044538ea91d921f841d483b10fba106420595391a2a0c043c5885f1e5907fe11682351d52086c7428231089607fc7428ec91c7e0cdc1db83b106b60eec32084ff056a1212320ce851d9238fc19b83b707620d6c1dd87f4889708d410d8e8504623b2402e845f045a0eec1d883b709ae3cbc1ae8339089619043fac2b3090b3aa476483a907621212320c44b046a086c74282311d92017422f84d71e5e) (q (ReplayFast.packedGroup 6 0x242213fc7e10fba09fa191c21b004e08ac3f185c30fc20ef42dc85b10fba074c216865f06460de4a218ebb0f8a09fc75a437986f25da433580551d4211342a98eb4889b1f743ef863b0f8a1a6475d87290d023afc758882f20f61844752437986f203cc7524379920e0de40728dac86f3197c8f086151d410c8e02a93f306f20c8c20dc0f51e310c8e1bc821b2ed2009c3f087dd0d02039c23c844d08361f14191844f09aa217c6e7444f8fc21f7442f8f3a8647197c3f187dd064607ac79d8dcf09b21bb2226c21b004e0154226844e88f303d4790444faed21a0434187e10fba3c243e2827f1e0d0de602a93f304365394bb48379120e039c227868308f213d46f64479843601542268378889f197c6e591e10c2a3c121bcc05527e65da4025821b004e08cc20d83790d02502c79b4379883601549f994e52ed2197c3f187dd089e1a0c1bc808b0e9a1b0a227d7690d1a11e479b441b8e7236ca1bcc7c52ed21f843ee868d09ea37f413fc32310bd08be3418efc8437009c119805d1b0a08ac101c0f11d510206a0a940b051d009e1178027043602043f187e10fbe074c101827f085e18d432e8f2d06f215fc3dc43798f8e3cba13fc22f004e080cbb48e8500ba3bf4ba482d306f1080e1018027045e3a1402e82470102189c30c83790d0e1a0413f80e51b8109fe7958efd00ba010c13f81f7083637d4249845f08d25d240868f10883709fc02183a90b62074c036808d022e53221bcc027045e3a1402e82470406086c1d883b706ba3cbc19c95431102229c1bc82e71e661da43e08f110f8e3cb42c8858f0aa6123c2378ee486f31f843ee87df0f8e3ccc796883110be0c9c20483011c3a05ac1bc422f8406086c02e83a907620edc117844f0d3619ec34e835d090a1c843fa841b0b0e123a390c3a907621f7c3fa841b0e42346c68c87378f4e3d4a390c7df06de34c43d48f52891f34345aa836f16c112160e9865301a2121424787371e11123e23487f500960eec1d483b71e4a15542a9848f27fe0cb41478e7e890b1fd43208f0c889f074c32980d1045e080c10d80810fc61f84bb48635089e3b74242845f08de3be435287631e19121675087e10fbe112c73e83b1076e0d74784833914f603d424c8ef8889f0ec41db844f005a1194242835d0f460edc1d8835d0fbe1c8441a86a315761ea453d48358fea3a4a390c33915121e9c39047a39d763a4433b87a30d4624448ad8f468f471a9453d837123fa3d4c14b874f1e8d1c86a3b946a889f1f843ef844f08963bc2227ce7b0cee0ec41db879f2a860ce41ae888311a21f7c54480570f4e3bd422787f508d21d8c7704203804e086c040805d03a63614117865301a235f43909769040635e2390cd6d0cee018c6b883bb07621f7c1db867b0cf20d746ca82b51b1a51ec19c82971106336c468952e840703443f087df0406112c6ca42d38cee018c3f087df0f72455c3dd42039afa35b419c94851afa117c2308d810d4a1d8c6cc40d18fc61f8421796d2804f086c040805d0d1e091c01382031ada35e402e82d31afa15dc41a87e10fbe0342169c66b00ba118c3e48d9505a653443e588971b2236642bc90a11b190b4e23180630899080e013805d0d1e091c10d80810fc21f743ef81d30f921f2c390865d10be0c9c16982030f4611c4a9f88c311924d944298a270af21ef43dc83350cc61a1cb248e7c944f3a44713805502d622a23d1c7e30b860ef42dc85b11de23b74217944285a718f431c8ef51dd21d84169420388d6015c040805d0d1e091c013821b0f921f2c39087e10fba217c19381eb06021e8c7058e7b005205ac10147a388d6015c33487c9144e515c16987a2944f19a43ef8b450af2538c3de47a38b860ea42d887dd0fbe20bc41886050c22160c2c7859108124d0c26d80bb0f460cd41b887bd28b640b23d1d1c31102229c0b683788e431f843ee87df2e8e3d2c7a78e8f0af225d402a87b91e8a1a1c783907b1e3a1da451340278436009c3e5974a804f349c3d1976900ba1a3c123821b14fe1a042a983a9076e15543908e7f05c60a0413f8d5f004e36a40ac816b16ea03a46cf4da988d655ba013c0270052367a6afc7cb1e892dd623587cb1e3a389479d848d02d61cac5ba4a7f8f46349c10d8a7f08d6561a693c21b0aa60174667c7cb1b2120d63e48d948f47017434782470f4620d478082d30ec23c3241ac7a30436017434782470cbe10b43f185c3077a16e42d881d3288620d41698761168920d63e4808a8f47017434782470cbe012c21687e30b860ef41d485b90b621f743ef83b703a61ad43d194430aaa11ec22385530e4239fc17182e104fe36ac41a47a384361f2cba847378aa61f1c783421b81021e8c76087371d86086c76a97690cfa5d6476447378f463b04bb487371d9208bc34d8c8d8fea3b6239bc05d1aea39dc02a868f08d6091c39b844d1b663b3416987611db123f63ee87df144d1e8e73b805d11fa3b0c64682471d9218f402e8d7508ca19dc02a87a30e6f1f743ef872905a63b3439b8ed9144e3b1a646c05d1aea23f476184651cee08bc74c8c8d0cf2333a646ce991cee3234667d15b1d9d3236488874f1db124463f187df0e4e0a4c53c48fd8fc61f840e9842f11fa3b2432996d291fb39dc040805d1aea086c76a8675085e1a3c238824711fa1a0c767891129a2) (ReplayFast.packedGroup 6 0x3bd42318641047a3cca52ec985137606fc558434f869e24cc2c28ab314b924ce3ef8a750c4e18c43dc873714cd0d3e0138e71085a3bd4323842f1e1a1f7c3138021002e18c41868ed9156a117c2c291ab0f72230c7a9942f126639340a9834f21f63a4a55ac7dd15661e2c55a4ab3885e3c342168017001e022432049b9886210cc7a68f4f0b8d23de47b860692d325a44c181a7137125a60d881ab12d12aae5558ab30c5a187c2188433156a1b9435d847d1e86171a6d8c1af038e27b26d4c96f036a260a6cfc017001e51fc0264d659aca0394078905a9acb3f5c0758f649ac327440d48a0e9abf062c2ee834a9a634d243734a37941206a44e64a2f945e2b0c3608a36945f1aec35e8a2e9a4f0f54ad04d1b871251e2686c3ff289133be257844099b707040da89a6999f1914ba14cb3847a1082652c26911953236134974496eb58dcaa04b6187aa57da5aac4d3050a02e2544d6a92afd29fe2ec963a94f717ec70b4a4f8ec61a92513c4712bdd24f62ea84b91b352446307860b26f50d2e3ef85fd26f504ee1a5813a9217186431186e880a7014c485490f8c7e1a62485c02b02ca01f244bc3010f3921ee1eb962290bf0f3c35e85cd0fd5214e1eb8e58906b108420c83d9105d1f267558e628f4718fc81047878d565b7c37247698bb65c6a398cb451e651c862e185b9288d1b0e6c887c504563652346c7dd0fbe1a263b48f128d0f1f14783465d9e3a18ee3e2863984563c82242d42f0909123e3b488fc890b19a465241898fc21f7c34483510f7500160c38189000911e6799844f8f8a3d3a1decef1011612dc6e9437986f211a42328ee086f336042308d78864f18443ee87df0ec620ba191c93d1afa118c6bc4321a692525210cc7dd0fbe20ba101d44b1b0211ac77c405d9dfa3b942308f108053154c3e28d90804f080c0148027042e3a84078805c840701740138219042e08740e980810cba080c0788e990f963ad2040c7e30fc210bcb19405d8052009c10c821d00ba1f8c3f081d31b0a35d46be842f0d160c8c31a4029805201740408d790642009c10e8d850cd208646ba82170fc21f743e58d911b32217c19387f51ac21ca4a8243238cba333a040c02708921f8c2e187e10b7210b432f94650a06009c10c821707520edc0404321804e087402e80291b0a112410c821707520edc231944b1af23604040c5530aaa0cb404040298052009c10b821d040507c630881eb88321f02014c02700525da43449755004e00a4bb4868904325d6a014c46b0cd2009c10c8217064600a474c8ec11da20de40f881eb077a0c84a6843bd805a24249d78f3d095e039c06d8db129523792014c323004e086410b8029077a113c0b28e450f923d2c2bc827e889f11ac02b94f90e521fd47a743bd80ae009c1bc8327077a22a442793af03a10ef60b581651c0e3ae43e48e2686f31f843ee885e80530c8c777802902d65422014c3231dde009c10b8e9d08d619a402b946f11a62344429890d00fa03948fc80291b6a3ba470a832709a90c8e013821906461f2c7604323804e0864235866900ae085ca57832284ff1f843ef827e864719a4a6887cb06431ca4646427f8d121ee2115c7e10fbe0de2025c7c51d1d009e0258027045639d402e80f11ad9086e3f087df2cbd012e190890726ca0174013822b009635c410d827f1b221f146ca8323066a0d4ca738d6486471f843ef8cb3272235f4a6b8d8c86430174013822b009635c410d866b0fc6170c1de85b90b621f743ef81d3064235e4216865f064609fc6c8863b0f8a1a646ca8d992886512c6c0861128120202191c7e30fba1ca439e87391b021b0c6c4432180ba009c115804b1ae2086c33583211b221f843ef87c51b2a366419184631afa0de634385750f710c8e3f087dd0fbe5344acb87291b1a20c41c09390864309fc013404b84360c8c025846b00aa21ea0e8c63d08f1012e1919365120e21f410d866b004e08cc1158367075216c40e9827f06f210b4025865f2ed218e42278081091a502ca0a837d06420e1c21f81a1090a1a340e884ed0d023c1c3e28f0883a31ce433581d107760ec43ee87df056a242c24782970d52293c6788bcb19de335caa787a90f0e2312346c7e30b860ef42dc85b11e763c04a2187c5011518e631c863b1d6a3c1c79d80e708f61adc6e7444f889e11cc34c873d0e61113e3f185c3077a16e42d88ef91e3a510ca264379804e09fc1919365120e21f49d7821b04565d1c227837908e6124e2388ee086f319ac34c83791d3a1cf477043798cd61a6402a802d1e7a14647528ef9121e036c1bc8f18889f009c13f832310fa4ebc10d9747089e11e6238953e889f1f743ef8edd1dde1f1477a8ef10c2232cc1c088328647015410d802704560c8c22f847308e211ac13f847903e207cc2bf84931d3a3b749f9844e89270154249857f9d4a53949f9844c892710fc21680550b62074ca059415090a53949f9848f09da5b8c6f6448f8fc6170c1de85b90b623d1478294430f8a3d1a242c7e30b860ef42dc85b11d423ad4a21944e88f311e474e80811d4911e6a7293f3089a020476e844f89da3bb2040c0811cfd113678c8ef906f313fc6f8408180960eec1d480808647009c115821b064603c4335805529fa0cd43f087df1d3a09fc75a83790f8a3aec3dd8cb3089a3a821bcc63d23d2))) (q (ReplayFast.packedGroup 6 0x4dec4a68f308c5b008453d401d8c5a187ca6f801d12de34c4372401d87ae4d0ca94800f003a1f24ac280b90aae29fc30483308f9300842178017086200742fd8dba804300843e4899112221774adc896893574e3c57a49699b6225a46d4496f8bf629d24b4c7c90b222642198c3311371244601087c913223904406c82d27f91f260e589ed1c1656b44b746af870639722d9c557065110ce2168433023e2aea25acff91356401a1a7c63d006e47fa1a5d50d08750bfe06482c1210d0ab635789ee854b207c9d94021854a0084156850f05fe357c313861f085e10b42d98c49069e16543528a5102110ab64b48e10854b0084156834b13821f2471787df0c4e187c217842d1abe17f4152834f0b2a1a94084880d0bb2183425a92e92596118c983480d801e007405a8910854b176c15283a727611f264e0834b055a008440687c90c1e178441c47c98fbe4dec0c5847d139a12d440e87c8939b062c218842d09b618443e449c186960ab4316861f0dce1ba471780210a4a57f24d5c46320352446316861f0dce10c4216937b09c212d423e434b92d200841a58825103e0ab4316861f0dce264437896a113b612d448889c1038626aa4e0c9c1139a0f3c167935a939b070c4e844b5945e2b7c51d86bf15910d2e4e68969055a0d2c70880210fbe2acc2f095b30c5a361c21696a127a50d2e4e68969055a008431686270c3e10bc00b800f085a1b9cb5089db1c1626442eb85910b1e2aac1a580890d4a2ecc07284b493b710c4216972e939b180c010496992d200824d3c61510de329218dc3871e6a0b8418d42ad804225a4156499d9d3e265e2ab95d292d3062c3ef8a6a8a033dc41df434f92d20d3c4d342ad8042384428082e1055926262c594d92a41140674382ff869618346fe42ad87aa5672152c5db069500861528431085e0ab401085050bf60bfa010c021054a18b430f8431085a140470a939b14ea1b9a156c2a5055a00847128a36922327344c842ad8042189c3168727054a0a4c30f842f086224442fd85d914fe141435a82b1055a00949bd87dd0dce097c4c480f7004e10bc2168ea11caa3a748488e749313009c217842d1d025dbc7708ef9000619dc01b864b2781244601082a50de2264448881b71429244629085ef1c1606dc21684310bce137404c939b0d6a389448889db12520b3c44495bd07320e4413a4911886210b49cd8e250d6a276c2ddc2cf0e850ef6ad68e0a823725bc4c840218c4e18b439382a5052610bc218802105fe17ec28282b1055a0ef408d845f0b2a16ec30f862d0dca244450781af1339244621789110d7614649748a79246524464fc81af131116ee50481af132d046e6cf8017001e042453b8ac30a2616ec08d8089122206043fa4a779b3e005c00785bb0a3e01440138911023516ee54d85130a3e2b0a1dec61f0c4e163c352434d804e0a2a17fc6270c5a1c9c4c88e0b12de38641eb9388823710bc21692d325e2118c98640218c4e18b4393834d0b5617ec4c885010b761f740108631003a382c1f295d326aa094c1de883707fe0b5c72e811b077e0c7c17f43bdab0a38621a6c7dd0c4e18b439382a5085e10c42828a75055a367c9bd85db1c210a96313862d0e4e187c27882a50c2214a43068525077a1f749bd83a727620d34ac28e86877b1834308862d0c4e187c217842d0dca2aac6b0937b077a1a9471a43bd804e0ea41db8627002e003c318842d011206040be81770b164e24b2693431c361ee4b508cdb154e2a4c53b87a907793586316861f0dca11f40c58e872b0a28bc6b04ab3886210b421987010a9e2aca152c99109e2189c3168727004218c471783ff1c1625bc0c583d71c6e107420f951f29b205fc15282ff279a4d0a71bc9911c1629d44174e3586465d22717ce191321389e01383bb07520b5c1454e25886210b42f380b309b938660e589ec9c2f0b5c6864e158c5a187c218842d2d42137427185e50dcd38464c88e0b838606dc4d34e0787ae10624b7c1b7039225ba4f6c1b713d9273650481ad139937f6301842f002e10c400e94450a052a6e217842d153634bc2318ab188d63fb254dc42f085a4af451392e694d7178cad54a038bbe15724e4c37b083927062e785cb138126465358a9b15622724ad68991035e280a6f6c3d72bf537963d4808a9b6b1e743c5933694d736d453584091db61f226dacde51bda0c0430f8631085a10cc0e38991023e36d26f6cde507ca06744c881b11405379620487c88db317a41f2960d2a0e1b626edc68f0fa91b6636c8e669ba720a46e8c6d92b65372e9c789ee9b6b1e7455d4db387ca1e725bac3e503412aee2f1855c92670f4c4994ab598da1aec4a888e109792ace2f0855c956306a45014aaf878a4dc253ac7dd031617a49bd4a5d9ba23cd2499c2f306f60cb22c6c2f306f60ff41ad434f92d227b40de896e86630cc49bd834f085a3bcc2178f0b0316005c0078b750b1e042423280891b2d0d3e198937b085a10cc2ae842d1de610bc785817d1b2e164c7454331876e0ea4013834f0662593c0138e71085e3c34216817d02fe190476c830d021216344994331866205fc19547378f721cda1a7c42d1dea009c73880370c8e0ea41db84330aba0d3c180832b0252297422f8a67aa1e46aa52ec7df0c4e18c45338abb14ba160c3dc8737155d299e2178f0d085a) (q (ReplayFast.packedGroup 6 0x30c2e185b90a064d0432883790211030e1938ef9047a03cc6be40538cee018c6e6404f83c2013c0298f0d01863ccc09b8201004e39c41dd83a90b621f7c2aa8e29047a08e46cc8ebf08d23c949ff8dd70512068413381931779080611e864083c3014c786804f04020af40c48e930cee078215ec20101863ccc0298f0d009e3d4c33982271d2607860298f0d00c604dc0618f33009e009c738823d047236643208ebf005611a432885551e4a04347148dd704ce0784107d73910dd07860138e710fc21f7448b81e1112e3d3a100c13701863ccc0298f0d009e009c738855f044e3a4c1008f530f5a470c11e887d0c8221c42a985551e9e245c71442018fc21f7c33d87b8826f030c799804f0402003c02780531e1a030c79981370fc61f843ef820f1e9219e411c8ebf057a18d455b855f0fc21f7c39b42bd804e39c4328864d1dea269c7a1420f81863ccc0298f0d009e08e48ad8ebe826f030c79980531e1a013c09b8f49041e234c99f82271d26018c9f982391d7d083ea358201844e3a4a09bc0c31e66014c786804f0cf21f8c3ef8227047a08e47498d991d7e19dc031946b11a64cfc100829301ea1c9c3a88f248187014c78680271ce218fc347804f0fc21f7c09b81891d26083c6cc82bd08c6119c77a8f25046e1a9c75f8f430e720b4c9c88335238621f443880c313d90b4e0138e711d7e3d0c13483bb07520a2c74983b11e920ad43b5829719290af61078d99009e04dc0c48e93004e39c431f80531e1a0b4c3408f491b4208dc75f420f80a63c340e8c46b021104de7a9810900a63c343478463026e3bd2039c4670211014e007822b1ea6013c3f187e107620edc02980731e6619f42a486510aaa39341138b230c6a38a411e8e9306ca4d1c6cc834102ba161c4be41378aa611e2061c0271ce200cc3f087dd03ce245c18094c51e9d01ce029822b1ea6154c227405382123bd402780531e6611c46cc806b0302566c6eb823701d63afa029cef5009e014c6cc846f1e4a13bc11c8e0301b63afa029c23d009f013c76c805303fe3d4c3e385b31e9d014e76c80270fc20ea43ee87df076e3ccc3e58b451e9e1eec30c8a08809f01cc0298f0d1d06013c79985751689013e03980531e1a1a2c02783b1076e4fd4a49835e80a7003c03981d50e623b640138e710fc60eec3f083a9076e014c799867f0c6a193c328864d284a088c7a786411e863afc145830d04d2326a029ced9004e39c43988d99005611ac31f80c31c9a014c427887113f2079a061c07306b22d12039c3351db2009c73887311b3200ac1d887df076e3a4c1ae835b09ae3c348e1887d10e247c47a789f90af2079ca98863f1e65013e76c80271ce21cc46cc802b07621f7c1db804f066a01cc0618e9306b6052c03a8f0d238621f443891f11e9e54c44fc96a71e65030e106804e80e70ec41db835d00e60d7a027ced90e6236643f187e10b7216fc027807700e63c3472680c31ea6160419d85611a32083c320846b1646194479940c38fc21f7cb2c404f809e3d4c061821b1e19030e0278f531d263b643988d990fc6170c2dc87df089219dc06188831df6548c1498e4d00da380c4a2829d1d7e3d2434087270eb21412061ce930cee013c7a98ed9004e39c43988d9900561f843ef88c701863d3c8f8886f26ca3beca918e4d00da15e470187c3053a1a047a440c38aa607fc77a81d11e65013e749804f1db2009c73887311b3200ac19c947b10fa21c48f88f4f018601d478681372909030e76c80271ce21cc46cc802b1d26013ca3d887d10e247c47a7888329ea0ce47268053026e3c3422c80c2826f154c32040c39c9a3a4c02780271ce200ac0e783bb076201c470180dd1e4a13b47a482bd053a290c6138cd3026e030c42147318e62283c114844b8fc20ec43ef83b706ba0d6c33d844a8b67009c3f083a90fba0edc2d94a0f8e62009c1d487e10fba0edc50785b38b665ac2507c1ff1ea63b643e38f4e8e633b644fc8730941316cca6349f9804e39c4186830b1e9e155c71447319e661cc409e8f0d004e39c431f89f90aa63bd401b846314cd27e67998ed90f963d3a4f6c5551c51276e01d806702e202224e8c6190f71273623781088af7149425285fb0e4a4fec2bd8df30a061ecc3da80cd08b915662ac9418851f003c147828b011a4f424e0c2531bba100c1df8e1b004a01b435a861f0515260e20096868c631f743ef88308c3f003c6ab804c8967002ca7544338ef65bea0dfc433173206fc5814433835a06cc575400f8866336c00784339db6260c30f8631033a36cc219400f801e12ca4c1c00f138236c44c149c1801e071c6d449bb880a205a4dcc2c907f25732087c3fd021d26461bd93ea930b17bc6f3496fa16e5c9c945496987fe0b5c9cb4963a676491c14b928c929b486414e9288924b0f549c4491191ee57e21dec2e70f19046e40f8924821f0dec087400f8236003c1de89908f930fe44b1462d8b9a189eae088c08237003c08d443187ae0942217ce8b201510b6136826724e50d2635f8348869b38d40844021804e000c1348ea4801f00842178431001e182c308850286630eec1a6400f804210bc218800f0c1a456200ec46708e63faa00bc1810111003e007852d0c59003e2c8801d0c4e005c007862d0c120cc42c793a3011210b44dd81bb130910b6217842d1c6a) (ReplayFast.packedGroup 6 0x39ea115c3a90b623bb4107c555268652520a1c04f0286005a0c4cd6d1b1a0b4c44a404b9afa012c0bac75511f9012e0c48e7d057e0eec1d882b51e0a0a5c02581811635012e3088c9303663052014c04f002e008415f810903420144bb2802707760ec43ef8029009605d472d863f031223f43aa875f056a3c1478086a9052e326450c87a90f4224d20c4c0271cb61f7413482671e0236e43af969882eb1e7c0108017009e16e42df817511fa18440c0818883430ea4198875f11f9064e2dc85bf11fa18440c4c75f0b2e04dc2c080672b3505d6231804f002e0084028804b0d2e1f1447e86110eaa1f0420488952ea63d12025ce7d08c639ec2a9804a80a3008415f8017009e0624112817500a23654014810880a3013c00b8021057e05d4112818900a105d61dd83b1279e20fc0a1c38102e90146084846b06463c242a98686805300a41914021802e030c0278143004239d402883bb076218443e0810908d63a849e78381107d008601381f90486008433587dd0fbe0424308882f0ebe3ab40c085970abe064c750806308c63a742a985551d6a383c107891683270604035822b0aee566c75d8e331b5a2ec4a7f41758fba1f7cb1787c08287013c34680168043009c3ee87df0d12395200bc1090186005c0108ea91e2208dc0798d848043005c0618021046e050c2a9817508e611b46bc4175892636020a1c2030d8611cc32e40219d4a00842368e9d0456154ca28405d91e20172074c2031e2236142348efc80a308946b840219d523a942338ea0802f00842e185b92846030c00b8021007e0afc013822500a1008615f801702ea030c0278027028600840748193000603d46b44193857e009c3ef81a1040632d412181931212241c438942f120a000401595a71af9064e0c98f151df21ce4334890e83271cf43d1890f0f4a062478440e9857e05d43f187dd0cae1b9c3a595268043009c01086b70326000c6b480e91b49064e1338dbd01ea3562010c2bf004203d41694143802e030c013814303260b4c15e8e6104d23ca2169c0271ad209a46c442bd857e030c00b8143032608bc010c0211e29064e22482bf004e068407b80031b0200ac0c9890484030afc0138242834306847884137804e080409b8e64840309a41338dc6832721bc9b281931d020754040865b05a5064e02a857e82870afc0ba80270fc61f843ee86570dce1bb40a1824282eb009c1dd83a905121adc19840178186064c7888ee502ea005c0d0c0f51b09005e1dd82bf0752009c144825f1cc2192c01b82251d0a50ac43781a1002e3bf20d0c4610c2905d606181931dca3c440d082bf009e1f743ef810908c211bc77e8d85030205d40f082832cb507863a593a682eb0eec1d88201057259143a5817503c108061dd83b109fe50120c9c1a1057e013c01380f700063b8432582011e32064c15f80270006080478c82bd1dc223c42388d8100d606041a592092b3636f21a5c0270006192c01b87e30fba21dc463863b1e3a195467786ec857b009c0018ee1006e0afc1dd83a904be0a2448288711212565c47884711b02005e01c806b002d0806770802700061f8c3ee87df0e9608046c084710696097c37593a72d2a12bc1498f1d1e2e230c9b28d7305790d2e238874b004e000c01b87e30fba1f7c2228905095e21bc3c386e526ca0a4c32a8d7305a73c7415ec7c5069508060f087e307621f7410081750c4259149ce86e509fe097c25788f10889078601383bb0b860ea42d887dd09ba28a20bac2bd07760ec410081e1001e00e41db85bf011a05d404442bd80d61c820c9c1932b2d08be239810884031f8c2dc87dd0fbe1c9c3c3868329b60194a5641e1844a0aca0d0c1a101ee3b820d0c5b10b86136c06180270342080433082bd045e0b4c0018f1d03c218ec47842d3801e08bc39c82bf004e1f8c3f084b108da350c0f08aa90eda39b431a86810f8a39ba117c00f004e0eec15f83a905161f8c3f08e611e2209a4258873b196232ec51584610eda08bc31a42bd801e16c42e184db004e0eec15f83a905161f8c3f086630c6a0af47308f1104d212c451542bd83aa199c33582d31d0212c45544201818606842d885c309b6009c1dd82bf07520a2c15e82010cce19ac169834b096232c41348e6f031239421a5cf2103123a02169c46d0c7223c215ec785004e0eec15f83a90516030c1b387df1cc23c4413484b10e7632ec65f876d0faa1bc449b935313de3072100c6430b62170c26d802707760afc1d4828b0e720804231846d08e2000c0108d81006e2414437887326ca245415e84b71b7a53cc6f887db044a3a0215ec2bf004255a4112844d0fb63a02100c7390c86009c0f0800309620d2a0f0c7390c8600dc13495188343009c78a8e651e521cf4325846d0342199c335808b03123a220d0d4d1032721e448440c3844e030a09bc26b1b49030e02787e307760ec43ee87df0186064c1938136832719f427f874f0e4e20c416d82b2826f0eec1d8822b047a08e415a81371d4a03cc6b84137876e0ec42a48365026e064c07b8e80832706840c980f71e4106862a480f71c79064e0e78193083636320c9c67500be0d04a7e933f0fbe0a5c5218a4119b203443d086370d3e185c3798cd6826f0edc1d88365004e39a40018e511cde38b414b87350682290466b869f01a1030e027823d064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e36280e7102e16ac2db93b1074a1aca073c3a1075a4ec42d786b281af0aa49fb40d581ae03547aa8f7701ce40c230bc0a301422ef230ac6151f4245c40b590ec8c2b18547c78165222118560af815d1fc516ce01383bb06620a243a582548aff004400380b688a717fc22987668a0b04e41b687ab07e64daa253c6e3236d096e12d84a6891f123c68981b518a113761e096da891f56b424744db8e4a1302249c3ff05b64d42247cb5b035e3142074c0e91029120e2fd85250c2511e6ab1800b280d09de1f285e9024e09da23bc5fd104a100440a44738bfa176c40a80e9102d119e3c5837312750cee19d83372431118e8b5833922b9113e8aa909e889b0234020800e88970194ac940e98d024ec435580e888471aac3418080883759cc86a400f801e437a08bc00f022d0de6007910c86bf003c3a04359801e59421a6c00f2d050d2e007871c864f003c38540cb801e032a191c00f21ed0af600794168553003c6df4255801e3722115c00f0d91086e007870c841f003c8d74203801e1e5a100c00f0d8d07fe00793c283e3003caf341eb801e09520dfc00f28c90686007940e82eb003c3fd40e9801e108a040c00f0c69008e007802280bb0a14a54404f905e0402014c03f00d611fc22e8d6f088d005e027801700520204084805d091e03a202ec68f004e0ec41db805d02ea135c1ae976b048905d602e83b1076e0d6c10d81750aa60684790846d1de106860d0846d1a2906862a98cd082eb01741d883b706b6086c6f0405d804e1a3c12083b704061a3c02e8553007e0ec4a03835b1bc21f7c0ba81898b061ef20bac7dd0fbe20bc17387c0826f003c42940818212013c00b8029010204dc110848f040504de027801700520ea41d8813703e21a3c040805d00d20ea41d884190f8200fc2c88088826f013c00b80290102080c074c04f0c22005c1d483b103d5020607483b71d0615d41d8868b29260d7c41f87dd0fbe05d43458e8300ee0edc1d894930aea0d7c41f868f0312075404081370cae009c2d885bf0492064eac9855c826f1f743ef813683130edc741857507621a2ca49835f107e075404087dd0fbe19540748137826e05d616d82dd106104de1dd83b1279e1db43fa40e9876e3a0c2ba83b10d16524c1af883f0e320aa43fa4029805203a411d81368287050c0ba8c9d0d7632820bac6c10d7a34120a1cd0719461afc6854137805203a400b81371aea16cc1118d91089607fc3e38d94826f00a402780e9002e088c193844b0b6607fc09b80f31e3904de09b80f31e4104de3e380f31d8d03a60148017009e1f8c3f080e90fea003c98a95d481d300a4027801707620ea420c86310fba1f7c41980e9021b160c9ae40e98e9e0c9ca9340c38c9a012a028c027026e39546d6826d1d59012e3ad86e68053005c01480510096009c1db83a906523aa476483b10b6210649a1840b17a606a461d404b8096009c120817d007601f6034808880a3009c7308ec900960904034830b1c3a05f40138e610616563c70e404b804e0922014c027002e013c02582450212361402880c300523b94237848f1e2100a61d883b700523c4406e8df51b1e0a9c241405180a215dc7414051804e39846c2802b1d923bf402b80c300a2056403e884f275e21c48f88f2d01d23b94325953e81d3009c3f083a90fba0edc2ad865b06521e72028c0c31b0a01441a640c3891e03a2028c555004e398476483a9076e0ca44918e1c8097005c02580510442009c7308ec91d0a50a4005803b007e38747728dd910de4d9406195630af23cbca3d80632ed63bf2061ce8507620edc19a835d2386135c77e4051804e398400b8ec907520ec41db8e3f00a20c0419583290ab63b94110864b006e0d6c742805f03ce21bc9b2947b125e3cbc10d8efc80a3009c73080171d920144186830b1e5a155c70e40518096005c1108e3f1d920ec41db835b1d0a0cdc0b18b40809705dc027848f00961d5cb2d8f1100ca0b74a5680ed1b81012e00b804f091e04240258ee51c7e3c440138e611d920ea42d883b702fa154c1948e1d26863cb4019830b00a23bf40138e6104423a14b9d91f080a338fc03c8ec907621f743ef83b7089204f423b8f2f06be235446b833b26a64d5c61c8cfb19ee33e45e889ef0e5a366a025ce3f1e22009c7308ec907520ec41db843500ba04f40be8f2f06be0ca470e833b0616147c67b402198a21af46294017809e1f743ef80c3002e008402886891dfa012c6c28ea9021a060403280271cc2566c04482251b8200fc74282671dca018c465886f26ca4fcc27a8f2a821b3aa406f8df480a30084061804f002e012c6c284ef1bea08dc06f8ea880971f743ef80f10d123aa2014c0d91bfd0086061802700420afc028802900f2090a014c029018600840288201009e005c010810d0302012a086c72911f9012e03583a90b62566ca45804b290e20b457e404b87760afc1d4802705121f743ef882f00961d7c09b404b837e22b45dc4029809e005c01082bf034201441dd83b10052012c0ba82b5021a36547488f470302064c14b86110e66324c0e58894821b013c00b81090042014415f81a1009605d423187e10fbe050c3dd8619057e0eec1d882b511fa1844394875f0f8210240c481810456083c031889527e604dc43f810d123e0a0c7748d7b1bd1083e1d485b1041e) (ReplayFast.packedGroup 6 0x295a297c5311b56582c2fd84e38a86558217ac78b13c106ce3c581b3035a18e4ad689b080a3177c2eb870b05ea2b945378a0b150a294c2f783c7030a014217ac6330c521eec17a44918c6618a43dd80c305eb0bd4360834f81161e2c53887a914ad0bd63c58a5e81872b945378a0b150a294c05ec3c7030a17dc028c24d16f100a6006801b00521f7c3ee85b10752170c9a8849109c6106420f882f002e18c406182f500a214bc05e95ad133206cc50542f5a6a200a43ee80c314de1f7c57286210c661e741d4841f09c620bc00b841906ce170c2d885bf05ea1d7ca0984d90aba05fc2c2838113322b34b6e8a84818700a49a886210c661f743ce84910752107c3ef84e3105e1ca4061878b14e200a49a886210c661f743ce84910752107c3ef84e3105e1ca4061878b083218c42e683cf002e17bc1a7878b079e005c2e185b10c6a1b0452f852f8a5e4aca31ac78b0fd625249a9957f0702295a1a7c1d503ae1ad43a587eb056a252451f93530b0a559453140c3802e117c3ee862f03aa074c7368e8f1d6a099c1348dcf1e760bd406184af09b23cb4777866b069d18c631086330fba1e743ef86290e162b6c1c087bb15021ea47a544e380520ea420f849126a2188401487dd0b8616c4317882d002e1b9c27187310a4a4aca271c6210c661f743ce8f3b1d5a0b3c3864491a6a2188431980290fba1e743178a390c763ad47a78491105a1b9c51a8f3b0d761cec51585251e3912469a886210c6600a43ee879d0c7628e43ef8a3d1e9e005c50e8a33105e17342f786a311825b944a4838126a655fc5104455870e5b92014c02903ae07641ec872080531884319802908aa138c39a863107a60f5c20986350f3a00340e9801b09221ad400680150c721cdc35e870d047a1dcc24d80888e6f273c0d38a0a8c6b0e3427146318e6a138c22a802903ae07641df83870302074c31086330f3a062c31a8015003e18c41c0814d0c721cdc1348e0902b638aa39bce0d02b638c239ac4e303ae076439a87218e420efa39ac3d713520e340dd89708c6b003400f817b0259138e22a80290d6a18a4310800d003610641eb863514725b9439a8a350d76138c515473587a6287451c83d713525b940ea81d703b21084a1f88230e9e28cc9bf8a3d056a25242f78a1726a60fe4afc88052c56288231ac63508311cc63988add0d7e2b12398c6c10d7a2afa31ac45500520f4c1eb86350d7a18ccb7296b10e6200340e9801b0e1a1242398c6332dca5ac400681d3003650fc39889b10e6a124605a84908e6300340e9801b016a12440e1870a8c6b273cb728635287e070c56b46358d6a18a4310800d00362b7435f8ac509c71a9424b849d016a138a248c49104da09ac8e54491a0a209a482e44558052115431a842107ae0f4c248463fa51e09a490644918c42003400f863303a6012ca0e879d092218ec31c863f21fe09a4887463f8c7e09a40b38fbe8c7f059c7ee449183a64a3c9068491228918d622a841e8c63007c0c5800d025a074c7598e231cd61246134863488ab00a40eb81d908aa0efc22a84190316003400a801f26a2012c1c0941d283e05347028965133218c44be897912d6208cb59899e88ab104c98a4155a3b249441339064809707540e98454805300949c283d7001a006c05a83d303aa005400f80290096359482d921501da49cc0aa9261092249f433596e5071a5074044910b0e62117ca8244918c52188424e823d149e10820aac629001a00542488089071a1084b72876302a9012e9c283d7001a006c05a862f0c42005437382f50e6e03b42938d470e7a497402596e5092a18fa025c62f0c42012a39ec2f5095e18bc31086e70e521cf4025c04b19651cf60e980030c9600bc0ea9213001a0054938866b23fe1d44b7247378a4e18bc314862103aa075c31994810e6e0ad467547378e964182014c025270a0f4c1eb8737001a006c05a862f0c42005407580f70e821b9c17a8729095e149ca408d470e7a1d2c3a4842120da1be414980290ea3117c31fc38d011100a60ea90530cd6074c001863f0c5218841a7879120d200a4835473d81ee0754075905303ae0ad439e90708e83037c07b80eb20de40cc27a81d501d641540eb82b520ee1cf614b8a4b038626b239bc00d003602d431086330f3a1cc439e873701d603dc83c906f0a5a1c3239ec62f0c421b9c17a882d2e791cde39886210c661e74006801b016a416c94180ed0e1a18ec93980a3013e14c44de47318c4218cc3ce800d003602d431787290dce1cc482d92830c76027c4d887358f16273a398c62f0c421ca437386330f3a03ac167863b20f11c8600680150036062c05a804c8e3b075c0ec83d5294e52741df470d94da1e2c56e470b94d21e2c56b46f38bb2120a376c1af14091b261ea800d03ae074c00d82e5205e529a363c95112aa223442596a507321032359c6c70d6625fa363c1c7037626d2359c1c112c9199e33386b313d11b161f094a68d8718bc310934907c21b94a5346b38382268a344c6890352282c346c6bd13ad1a264e786bd13511a1e50281a9139519ce4d480a31379199e0da81a91369198614b88088cbb0b544e0464383161f741f293848c83003400d80b5236602e231dca1d0f1628e231cc9790f16266231aca1d12e2042c4d4463193261af44cc435b87420d6a2dbc3d72709)) (q (ReplayFast.packedGroup 6 0x1d7c162866708aa17749a182930df20afc4f48a8f019203dc07894c1024a05ec7bb441f857e0f54a5386b30526075415f80f701be107c37c86350eb6103cb724635817a1d3486b441f83aa0afc31a841f0e961d7c78c82971d011ace15f84830d860b2434340bd857e02f4871829524891a8e0eb81d90fbe10041df46738fba5c02092c6210c66074c98a96e5024a021c3ae875b14b21e7454585132e49111614981d5001a075c0e989690c7e0f546868e27002e0a24a41845f095e136427f81d503a619cc53c8e51088a39ea339ce5b088a3b72335c407077d198615f89d7005206d451146438c5e18a431dc401280118d638e8028890718d424184548c6b120c00d863b0c6a20a4b7583d90bd237449aa463b890618ec321866107b206dc0e4819d12d519861ff86f90c5e18a420087270c4218cc52589ff02022b4c56d80c908220b2437d90b28c7f0ffc16b871c8c77120c31ac9c5038606dc4d146318bde26e2297c2d105922912241c48307ca0674297882b29810c96192838e8be3155cac145b18dda264a297c99d090512469e294c086770cec3394483890620ac333448b8be626e2241c5910bb6453c3108483091618bc3598ea709220b84374449183ae074c1ec82890051122e006801b016a02dc3718291094a14942a993b888c7155c74f445588aa27a40e589fe88ab06dc0da8a96873f26b44e586fb13a50d3e2a184c68677027cb2e412583b2074c09242ff83820bfa184c5fd2c590bfe0da89a284c31eac3e84171903a3a7a0a6c6290c420754006801503a602243528242819f43d481b826d2215030e2bc859680a317a45ba404ba09e43d2014c051009600a41ff83fd08020e843148015003e18cc0ec81d30f76030c51e8a550582033c0a683890249033e0ea8387019d030e02583870185033e067812908c64592094c34106764842067d257067645aa061c1d300520e8402581d906520cac3c2805107ce115434780c30252048c0678a0b12d6268c3d483711189033e2fb87a9100a256c4ae9357108e1f3c1b8899912e225941e7936881874c54025845500520ffc200862f0c52188400a801b2bae1c9c352848b093a033c2834051809600a41fe83a103b2074c4f28387065204a409189b3034e25f2025c02907fa0ffc0b88a4108022a1c51080c300961f9402886290c42075431981d30f3a098420782ff19060d3a17fc261105a06dc5404261879e07540e9928f249218fc14b8dcb0fcd05c602587e500a200a41ff83fd080218a431086330f761e740b88261147e0db43d492b9081e4cf2130c1710c4218cc02587e504c21e7402880290c6610041fe86290f7607543d4933d12c6103c3a796e482e305c401483ff080228f41608a5484c305c402587e500a200a41ff83fd080218bc31486210c661c9c3dd879d04c228f452a82c315c1098631786210fca1b9c1308a17149a1af46f2426183aa1ea44b1417180961f94028802907fa100431486210c661eec3ce928d03aa485c00a801f06820ce48b49255071a0532061c04b0fca014401483ff07fa10044eb89dd0582279450886290c4218cc3dd879d0f524a32025c05100520ffc1fe840107ce005400f804b13ae282c4f08a1113ca277412682ed078e0c240a6896b06d6030c3d4817111320c54083810b2ba6268a0b8c7d926a6227c45583430b4a1982061c3fd13ca0dac2008a110fb20bb41f386290c661eec3d48eb722d622ac0ad943a809700a41ff83fd0802075400a81d30036030c5388a3d150e2954130804b071a033c06482c12126429c8578337210e0c2c0b8908084c300a420083ff147a0ff45438015003e05344cf813114aa005400d80cf05fd030e028802907fe030c1cf8a1704c2294a1cfc0c3069f007c01483fd002a05341ff801b019e100431486330f760d3c0d7897c869f0754064834f058206bc4b8434fa14e42d41a09086818700a41fe834f0352030a1a7c633005210041fe86290f760d3c1ff80150036033c02880c9073e124416482c12e2a28d2248c7a921690e7e310863314721e743d482c125190d3e01483ff14a60c26314862103aa074c1c695d7190509861fe83ff148228fc17683e712ee04c41b58261114256fa130c3fd07fe29041b582ed078e226c18a81070216574c4d640c3ab5a26ca05ec6f112de0a6414b90ac80a31e1401483fd08020f9c1d086290c4207540e980510ed202f451e8a1d13ae288451987a92bf225742f088a30ff25514414840f190625c205ec78500a200a41d0952d00a218cc014840107fa18a43dd86b50f0a0e84b09840107fa0ffc3c28769017a0f9c317862903aa20a4207880f018629c45438ae1142229541e382ed06da0b0c0c285f1049a495c90892531d2e0e7c14e834110d60692061c7d90bde030c5418a5713ca29041618de7078e0614126830912b5030e2f781d30f5257e44af889304c20db476980c284c3075451f8a6d049a0b0c4a6966481871ea41e3836d16f2495c13091dc817b2b6c4ff8a81149602f4534405180520ffc1fe84010c76030c02886b508020ff417a85b10f1629c42fb957f12b64d5c6cd89b12b5a06bc31c40518c6610041fe86290f760ffc028870d03661af41a741b395ca29bc5058a8514a617dc1e382ed030a1f22028c40107fa0ffc02883b1075e124406182f50a5e06cc38545b18f16) (q (ReplayFast.packedGroup 6 0xf942f4963c88471e3c0d9820f02890f763a2895713dd0e7e1b7837106da2d0a1cbc071268d0de62ed87fc86bf50c4216434d85aa37721a5c3c32ddd0cee2e695b12bf1053601b814c864f100c16d83812c4d0c8e1f2942685ff008c09680a7033d0aae1f0948a852b17ec29282aa83fb0a5402d81fc81d319543568080801b0034074411b801a046a17ac00d05fd0aa6006844c81af003406b428f801a108a092c00d024908ae006828e801f00340074137801a04da068c00d01a1045e0068116843700341af420f801a0d32101c00d0695080600683268197003406541ff801a0aa20f8c00d04550766006821a83af003410741d5801a080a0e9c00d040106ce00681fe834300340f84199801a06820bac00d02e90206006808080470034011414da626192ca87405f80be54ea014c0330e81006e1fc9362801b053400d814d001a164422a401f8bee2a2200dd4c1001b18840068029090618cc3618199070e1e741c6825f003e006c947863927fa06ca00dc6210c661e740068029105a103c00d8eb50c7206ce0e4870a8333003401483d5294e07540e995f2829b003433380290d9206641c6814d0b1e52520ccc667001a00a40e986c90c5218840ea8241047e127c35241978776065cae586c6823f0934b33411d8d7a4d6a00dc18b07c24e12006c00d05ce11542c894c0802b5634b66400d801a005454e81b5140900560068687001a56b42d8400d802a120c0068aa1036a282a006c483002a003456b81c30392273cad68998801b0054241862f0c420b6c17086e71472165400683fd0802282c0d781a91332273cb0f81b2801b120c00a82db05c228e4310862f0dce003400d811d15ca209435183d70de602d419d873120f90476529862f0c52188431987ff0df61c9c6758a0b019206a46fd85b7139d00560cc8667033212440cc8483073e005408f8a230d7a188431786e70c6604746da8a58823b0474a60411f823e1af40da89d6823f188431786e70c6606d40e3811f0f3a0bd499b411f823a25aa00ac199090620e41cf819905d2120c1ee8015001a006c418811f282202e42c7857a823f047c0e38970832f0dcc1e28eaf28420e5c9cc401587ba0e7c0cc82e90906188431786e7001a075c00a863300361af441893610fbe0de43ce819728220c8c0ec80ed0c224c42191c6210c661e7483c81d9838e047c31c41978c4206641cf83dd0c66120c0eb801b05d24d8400a800d10621f7c1bc879d03b218a40c583230d7a18bc37382bf0132065c32081d70036005400687df06f206d417a4641878a074c90387e7227e06d4363830b13c10f761cf819905d2120c310862f0dce20c451186bd0316120c310800d03ae005431981d300361f7c2038379270a1e7452c878b240e0f7483c8197017244fc18592b1046e407c079852526210f7607680a326221494547439f8cce0666241819907aa0f5c20a82db0c4218bc373800d003602d4314863319d61a2487080d320f90666241862f0c5218840cc839f05b60f7435193850e4e0b8437389dd142259ec4eb43dd890618bc31083dd08fa0b8437343dd87ba0e7e16d839e8b2b062c344847c873f066431786290c4218cc6758641019206dc346839f104a3804351439f8c5e18a439380c9035206bc2ca938503160e7c6fc4595802e37ec37d8595133d1a3606486330c4218bc3148ceb1bee1a8c9c2872715b61bec6fd46418c8206dc52546418c8218bc31488250e4e06a44d6818b270a190e2dc85c3002e14a42844641835206dc0d789ad020225dc08f95828333104420083ff033204040db85211422277431883dd85c21a320ccc6330c4218bc31483ff19d61004321841109060b843738199142227744eb86fb0d7a4cca0ccc00d0036066450b86bd21c2034c37980b920f9066606490e321c21bec35e8a3c823b0f7408e864103311e861b98aae8f2f07bcb264145841205123c8c5e50ff91e1e3d38bf517ed1dae31586e888f305dc23c475d8abe29223acc619088d1d566b78e828ea317ec9ef474d8b2214ca3a0c0fb1d951cf629c93de8e6f574c2ab81708e6b0b649c1472186ea1e2caaa83ba899b0f94aab44c3888e054e26684c328a5002e005800702a51c7630884990b2d10b621690588e1b17ccb57435988060d62361c4830d851be601a844088db11b451346ed86d65b721c5c2c307151b3e2eb95c281cf206c07346c587fa2642359c5e52db119862fb96bc857b0eb415e433187520cc212bc6cf04ad18fe0138d688c6b009c72a426384da098a0cac3cd032914be1b6958a88e70e5cb3e4445872e5b121acd69106b1045e1ee811687770f1cb88439387265b021c5c3cf29c10a6e1f8829a83eb19340fa41218716048215ec3bb0579107e1fe8dde85ff180408dc3d9080203a640f80e9023505ee40d950682af094cb874125903a11ca00fc483024a19840ea81d7057e0bfc00f83a107aa0f84af2817a803f003400f82bf02ae1114ad6852f083e5612297c977035e2772222d4c1057e4f140abc1d703a60a24006801b02ae529a20fc3ff0b6618fa17fc1250cc20afc361866705fe26b40d489dc85ff1b0c222417b85fe2912092c661083e037c07b817b024a0a4c0ea82bf0df2199c31a86c482f70a4c162852f1539049620f82bf024a120c3618666824b107c22a82bf2bea199c1f09349294e) (ReplayFast.packedGroup 6 0x14c438c8295090e1dc210ac215029d1e9629885fb0f491f0e2a193de8f831a5c3e947bb8b1e005a3d0c1bb0f4112fe35d84be8f4b1c64b1c8771072e0a523d1c24d058209d23d0c1af174d1d1e37d87358d76146416491fb0e860e541c8935e8dcf1a3437395c50d1a1cd43a0d5830316163c00b873d8bf612943804735835e1a342c7868d2a52026463e8c710bf61aec28c85d12b06062c00b8edb0e0230fc251955111811cc617086408e171014384c8212a211b9e0d78c5a8d933b6c5a4415785b2055a361d34916491a8e170959e8d1b1a345c281af18f51a360db81c916211a263d48c4c8d0f1e2c3d043ed8bba0fb46244667821e59b4362465daba60aa49d042a588020a92235c1f108d519061fe8dec8c5317a46e944e18a3655aa148c5e90dc60a4425280b32d7e156c270462184a60b5425342cd905a21ea0cbc2cd0386065a073c70901cd065e166819703522802248c8390201020e301849080ff020c0a0807f0045174e2919472815f02a405780228b37193c32684cc8853178c1554427849a006a166c429059a072421381b712d910ae25681b2859b065c2158429032e0b342cd45b781325cb22cdd5ad131d15966b78585002d12e602885e92cfe1332248c81510321c5441c442b9532065c0e581b5140110a60cb89c7036e269208dc6030235109e0db95ad084e072c4f54427832e28040cb95ad036a2a62212c7a708510f162f0811a859b065c0d78a00858f06cc8ea4197832e163c1638a8d0b2226041e289b7059a2a9476d873714b62a8c2128641153d10961ba878b07961a5c39087d5144a24e49a4935718da2a421e2c197058e0f142c88980878b065c16381a713d50b1e16682c7078a27540dd84b8878b160c0ba84770f3e16442128427030a262c4b3899b0bea17543eb83c4884f06bc212c175141a269441296530de6166a1e2c42b084e1242163c2cd078a163cad68edb084a20ac41282c715ce284c4d08ab914e60dd434b878b0bea159447587d4884b17744ce94dd0bba55242aa85571db6062c21284270c120fb45398ae70f163bbc961856389ca1c021f6c6090bba55240c587df069616721e2c5dd2a92062c166858315a21f7c2fe859d18920d2e2738700859b160c2c783ed06960b341eb83c5155a56b476d898b14ca0dd425d8acf0f162a2453e83fd2e120e044168e0715960b8434b872114610f161f682cd069656b476d83c50856109c3d385b70ac60fec472896d13c624dc1ba9514878b0f1425dc82b13390f161e28a0c859b0b342c189c3078a26921f6c19707da27aa214c3750fa10fb62c18197152a0f162f9842b084e1e9c2b193ad12ba38ea1a5c5830be617dc4fd42cd8306065c1e282cd07da27ac2138594859b0f141668183084e0d2c214859513ed10a61e285d3097610a22e9c1830baa0d2a25dc82b0de511d634b87cc88530f140c18427141a16541a543c58b0627ec2c183c4859b060c2e9834b05990fb62c1819706962a521e2c591034e262a1a5c7d90856109c21485f30f4e23a2166c7d90b06163c55689fb0a2617dc2e98425085610a40c180a109750b1e416882515c506ae38095d2832f16440cb81c713420fbc2c185b71315065e16381ab059a065c39b8ac6832f0b340d582c707da06ac1638475145a0b3476d8a610f160f141a582d10d7a065a23ac2cd03560b1c9e281c7130d0fb63208ac086970b340d582c706ee0dcc4c3961f14c10b360d582c713ee06ac163862883570b341f681ab06960ddc1b98edb0b2225ea0d5c59103550fb63f286330c421a5c23a859107d911d69a4868687db26940de896c859b18cc3108697084a109c2c8865d2bfa20746d1850f0cce11d416688d912561d143a386f10d6a426c72f434b87da18cc3108697084a109c344878b069622f446d851f08e90d2e1f69349069606c450f91b912e51a261e28697084a109c3ea8939127e250c9ab88db109650d423a873b08191a1e4ec8a0d1db6278c1dd83732acd18e6afe881d2ba118869a585910c710b1e16386210b2226840d88a128ccf25cc0d889d8858f164416386670382259a333c2c7037a06c44d244918922239a163c641058d19764cd81b114190b1e2c882c70c711906410940c8c43160c3104639838e2652310c5910c7206c431041ab835606c44b346218c4227ea31cc621131518ce2c78108897316444d042c7836a163c212842913e6144416384b914190b1e0e089a507ca177439484090b1e10943198a13103a0494b0689df058e522c35b972324c918ce16881c1134a163c4f98511084a109c34b8475116a1a5c1f287dd0a2224c44a08ce50e8a1ad435f86fb099a27644ef87850f9a1f543d4836706e6279c4f182f30cb918be3d592aa8c5306ac4df4125880e049225cc3c50ba212e2310c3ef0b6f10ac21387a717ee17ccabc459b8b3627da25cc6bb097231b22cdca07084a10a428c859a8b53176c41594dc897716a425d45b18d76366a2cdc6bb1279165622693ad12ba5b322bdc40502491596215842702661592238c3d328cd11ae12983a305f20a2c39a80430045119623592d908ca4be2235c47108d64b1a13bc5e30366157212dc4a507ca1acc13b818b0bc21f742e3873d041e096c29d808101965a74aee845b00451246214842b115d120e29293b688ab100cb13444d8b3616643d38562885b)))) (q (q (ReplayFast.packedGroup 6 0x172c47188dd0b450d2628a834892cf259c4c1c1c9296525f60db8b0292cf3d744be88290c0a500c6db86d912ce4e821dec82907b20ef24bec1c9033a25f44bf4981836e2c624bfc1b7162d25f60db9381160525ee2c2810892f317bc47b880092ef1afcaca49738d82355217ac5e905e925ae173864092c71aec35f8b2a8bc31aec35f8c2289731aec35f8caa88af1f744a684ad0bc2062c4a0845708b2066425c4905a9724d02457c5e912d5210e1fc8b04812f07ac04b45b58b6a210a420c2cf108112fe2e884be82531e7c09441f783ee258a312c2c5115d0a3e312828e91af0f8448243c98792235a08fc2c3023d11c61fe84708df31f9412a447f88fe55321a6c2530699191e32386f884c71f5c13146c787861b1a3d2c6710f4909861b8826092e300cc76548798c8e21e24b7cedb160d25b635d971e897306cc25c496ba7424d544b3c091123d24462f7891092cb331435d8cc692c722bc66f82cf191d22be16482c1195d07de16882c505963252028c8af2a49011e0fb804700860142457c039115d25669d095d32d464f1a147d4b9051d255e1208247007a02224a6c18b2e31080e129820292470094491969692870ff44e449418fc65a3249fc2e1127b0f5460d493b887e39cc1454935a02646640ae9134817b02f44b749318d3e0202355c6ab0cf21d2439348ef8cee1142462c3fd0f4103d6b7688c501ea038c7c046e187aa527c145446b861a5cca058c2530dc202c410588ef0195080e108846b0c3e0efa055c2530162094c370820904065a3c05549238d6a50b209bc0cd026d11ae17d821308d5247e3ee85e12955245632696b68b5716aca8e490f8c024252483c61d27252416a5286c291ab091c46a823e91fb091c11f865326811a161218685279123c60f7824291df5a3c04048eb8c324272474c18d27a91c4e356871291cf15fcacd48db8b9a172c5c048d989ce171a04bc0230d86025a46bc2ed02165c2a2d6c5ad236118c629086308f6b1ed41b048d58ca61a92469c4a50a4e140a462d27b216e03747ee48bd807e5162254c4f7228102ae25480ab004519ae3ef82530cd502ce05996be916b01b49e3455987c24d0a059c18b0bce02cc2528558873f0b141688b3a829722d41cf88bc8293052c0a48022917b0ddc1b98b40916b0e7c5a9837519e51ede36182aa895312a401147b18f6e1ec459148b184a60b5414444b59a5e11b455892bc88cb119425a44a983d612a2450c25305aa2282457c03b00a11b3636684cc915b02b40f6828c91430f8456a46c3814e1b0a44bc7192de9225617c8672910701acb78487f88024eea43dc2e52c0d06760ce86050b0e5252439c6f10f3e260a2d9c82917f10c7e10480cb1c2d04ee09d821303e2389a0cec19d278a3d7472e83672b0a0ffc129934907c2062c0e481b7161e16cc4398b170fba574cb20867301fe0c7c17f8209019a385a439c5cb031618143f2882f0fbe0efc17585e31db65524583810716ed16ce9a481c9036e2c3c2e58e5d06ce561416b83ff04a60f840c58629162e178c76d94a51c9e552458385b3020e1e2c1df82eb2719067676d81b7039206749a4860510e62c1458785170b9621ec58b86292bc6528c58c85ef11ee261243dd349036e072458785cb160e062c30288c112a2238429b85e30556026443d8b190fbe2d8430094a30b8e128c25f487b8b9623044a988e30a2e17bc3034873ab5a06761f0819d1eb90036166840104aa178400647818d1a1e02429c255059a20ac346878119d91a3616695ad0d191dae9aa808f077e027618e809d099a18743b5484b8a3226e23f5c62b0c461ee2346c255059a2674415868c801b0f64301800c859b212c16687ea9097095442981b5038e212a429c25518b606bc9a28b6490974d1458846c3815a008a0efc1dd03be1b0a421d56d2bba148c6f7484181461afc13a46cd8dbe1b3404048159a721ea46874809880658623e7cd4f0f5234923c0c1c30f9d0d561aa87812d251fae5f481a918b50b360e082cc84ab1fac2c882548fd71fac404407f8d3e0b7403f96469013202440a81b518f520560e58808832f065cab447eb902a1fac676481b91e6205ea6a8958902b06dc0e187eb174d203e05793aa901334dc0db8c5a900f208cb1047fb8a3e598239ac2d71a351b0e36187348feb4f6460446898d1232023f5d5ad04a91f563ea80a301422eda3eaccb7013e2ff23e7c1b7174d095612a8b89035e31fa12ac7cf04aa06d458847cf838e09523d0c7e127dd065e48a87a0800b065c00247a5832e51c23c4c1970f111e860cb88b08e6b065c47746e7832e553a361c197108514c60cb8840859b06d45d342558d1a1b9c5b286c304aa0b3441682df0a621e92166cb870e6a2c441f6934917162c941fd85f7059a25249a995ed1c76201c5ab86c98f3e1bc419342cd87761b2212ac6c30dce2d943468255059a1cd212ac6e70e6a1b9c5c3868d16ca1b0c5bd85190d7617442ee83d72a52560c58883ed00822e2c2fd8255164a4d5499a83cf059e02449ad91b50de21a5c284852916e109562fb83fb07ae2dec2e883ff05ae094c72e87a126a6201c37894a504a91e864a488c1070e2d22361c6e70d1a2d9459b86c30e6b2be40d48b108d872c441f680c9171617dc36195c5170d1b0e16486fb0e6a006c5bd824d0d851b9e37387a08a63) (q (ReplayFast.packedGroup 6 0x269c76d8b9716a217444608949113e14145af87310c822cb416d9381167d0c5e574813915e10ae637580bb132641f2156cb1703522bfa14dc84b167903a641580e9161e06a44ce8af681d312ec074882b2b0a05d414c8afd0ed21e1475386b50bb653742c7850f05c254d421083fd06ce26644d085f7137103a625d87690f1e3a9c415890b0176264c0748dd50bf61da43ee854e85332c040d48b18849f176c415861282770f2c1e88aee826f5ae409d40a5800a04dc052858316c6093c5b68299059a57d45b585d1290e2c2c1fd8bf712b64d5c4608edb16850a66166824f16da2d8c58f914f16d62c2c1fd80d6849f2084a06948681af26ac5fb40a5826e001405280d68277174457a88c116390296a4385dd0a5a453cad780a50ba204ec2c18edb059a1e9c23381b5160d05c63d48b56826f00140b88136834307045784171a97e0a640b88b6d16c6146458594870bba0f849a189130132062c2fd81a116d620c42e886bb29ba14a400b8583049d06860b88b0b05322db4a5f8b63290e244c04c858f0212235c0d096cd04e6257c3c288492c7e133435a814d03562ccc3788144853305c45b1948707c2244c05694bf0e6e2dac2c781090d2e3b6ca528b43079646d415f89950e4a0a620b8c0d7036a52fc0b88b1905a2521c76d8b0707820dcc45f81a18b060b320b8c2d1290e163c084869702e236bc58b41718bba0f849a181a1103a05c458483251e82517a14cc0cb266109ceb6687a712ba211c23a424f859a5b34380895b0946237a0d5c5110d2e1cfa0a6c519133d04de00281ab297e04dc0a68b1f059e0f3c8da86970c6505362e8896d12a22124470888d05a21f944b181b5160609cc28c80a319ca12f4842814c835700140529487031617743ee93a107ca4d5404885fb035504ee0da8b18826f2d8c06bc1b5161d02965b581b5162d0016a47800516fa2c4c6db949501ae2e3c0528b2716c22e442e8813716b257b44ad935711825cc209bc3d7014a2c9c5b08b9105ca17441fe817308322d2c1e5878b118200544a48b8510ca4d4c29b8e3b13de1e7c37881371672094c4b488c5027504de0648661025e17fc2c0845911ae5cb2052c0a505be4e0459c40d7a91e52541eb8db71626061400287dd2d5620a431483232742574c59c86d91d3e2c9c04c83f7049a032404780910582035c5ac8959063a0efc2008b910f52247c358908e81af20a4b0686b50c522c9c3ee83d707fa035c23883bf17222d2c17587d9111502961e786c10ba21f5c0c2813716961e2c0528ee31292253c4aa886526a622741278b5907e60db4176907f1165093e1e783fd049e306c1c08b9107460e94a9e82ad01820a6437882b91671093e4118862826f0f4c0b995a50dee2d62052c3cf0fae06143c58ee3129225549a9889f014a2d641f995ed05da14145c888b3170a09343008b38814b1e2c771894926a60f3c36085d1014a093459c813717220ab43648e3a83f71e7c193413787fa208c38b89011025029636085d10fda02943208afa800b2df4a47824f020236dc5c680051672525407f804f026e136a07fc25307fe19cc9d096412ba603fc019c31f0d85001628c83d504be26341648317171e1f5c2e880d31722100430182e118364d4420c8b5916960d9c1f883cb2dce1e2c17695c9236a25244a795eb0de21a4c44f889d10325bdc3cf803328560a6c1a1886f115607ec00240d38ba21aec3a380d32bfd0c5e16482e1103e2e4437d83d518362d64a9587a912b625744af889b108e21243a186b5085a0eac1d6840f05162c4ca4a83db03b603242fb95d3099a2d2c00d81070f0a0db41ca8316885b0f5420c8367292a13343c287d0849f2df45c6948f164e26b4080824f009e2e345be8b270d7e523c4d68101049e2e4458985f70a320b3c1fd95bd0de252541ff82db0859169e9a996cc849f0b3c0518519052626343ff881f171e0f3c8fa8c6d156a47ec8da839b049e253c4a886970cca1a4c442888d11c21c1c3cf8273097e24742d388790ef21b9a4d6cb8d16fa2c9c35f948f1672040428c80a327022e3c40f899f172126a61cb8508934f0fb458c49a58f4e2be24d1c3a504b24d5237bc6f71721268657496711609267e4dc85992bfd266e1f186df0c9e1ff244ac253080622524cccb05167e2cc459a85f70d2e2f924cac2c9073e2cca4c9c0a301422baa387c20903651b461a688a10195039e72781b327ce008a06bd60d0da2039c1f280d68b4704d40998c4a888b1e7c222421b9c2604d42d140d781ae1c3c10d4991826a04cc6234901ac4610841d2835105690df61be95e0915f3b6c61d43c58c060f123d6c81f017d0e4e1c997128b471eb4b0045158f5631521a4c13502661e9c62a42f592ce3d740db81c9069218144578601033a2c0c28a82f5162d145658a86bf0146145442f85a312a522be0db81c9163206740e18ae903160f5c48088af162d24060db81c9033a2c0c28b85ef12010bd617a9494931f30843608c8893170b6c320420391d20bfa013c0270405084610881b2900f2eac35d8bac8c03180440343498692259a2dbd55511810d267ae834928060bd40ce8983039225f44bf824d079e1b04b2988dd0586217c4a8888d0b6e09d24c3cce502110d261a48967836e07245874349930607244c085ef0392259c0ce897d0692237630294a28b47) (ReplayFast.packedGroup 6 0x7c414544c386ea026a1e2c94d0d190bd69e281c484ff0b441658b2881630bd40ce81c4815f02bc7ae80b1278a02bcb1440b1838a3d74057c0af078a067416b83d5110a1c940588969124609fc33540af815e07240e280bf06bf06dc58340af878a5ab40e480ae823b07144be40af878a594c057856705ea25fc261842b06be0952057c3c52ca610043ef80b1038a2374a01897f07ae179c9d588f50b9a4d0c04c81b70a4219cc3c582cf2d16047412586f111d202ba12bc2db0702585460d40b187aa100426d872512d2095c05843c5878a07243d68801033a09542f687f52c22594c4bf93490b9a10ac0db8627160d2006a0187f590fe1eb60e296530f5a52cc319c1c512fe06dc5818b150c664e0404c93ab12cd1eb60e294028f3319fc1b0435d870a081c70d835d2d8e051ca9847958bda17bc5c54779835a1fd236bd6352b351a4e16c939683ab1e3c0ea4607849a20ea2e9c7a70f56345a2b3c9250389119e3ff8466843717cc10d43558e52265213fc27f06a9153e3c0943c885710ac002451b831a2252261c8db000902c616a80b081570ac405544238f2a108a1aac3b306a9101624684c2838b07142e995ad0ef10d7e2f68626860f0d7c00141c5836e164c0e285d32ca6174cad695b5017e174cad6851b060e153c34988c112a6238c3cc851d0c0d0c1e2e99715038b174cad687ad078e1e0436b81c5071a021c18c879b10be253c44e8847060e159c319809923ae47da183c38d06321e6c3c5938905b61084b0a8307100107162e995ad0f0204241c683190f361af442f878b038a253c4a88255108e212420246d78ba656b4302838d0dae205c2b383ff05b620d240bc781130a1bec4af88490586205627088138b2604220e2c5ed038920362b285329003070c5cf47ad8ba656b405f873e8f3706dc3494781836e5caa39fc1b70a37070c5ce44058d2e146c3e688730e7d0c1e1b682ed060d020e3cf840501051d1e35e8d4a8ba706dcb1480bf039630ec9a28c610b9a161c2c98c5b021217b428e8626815f02bc06593dc83730b3c0dc45cfa54a09a492745178a2e189a2e4cbf11c262f6a0d6c7a70f562f8a05fd6110ba6172c2e785cd0b9218149b681b70e8e06b4b148ba5175a53ec05f87ad0d6a2eac3188bae8e8f174c2e4936d092658a228ac7a70a29174e76d96290ba6584239bc1c9161104761e7811c8ba73b6c0db87470f021e6cb35972b0ba617b439b479b8f360f4c1738c1b036e070c5d787ed973e164c488851d02111e6e0db87810926174c0d687992e561cdc3738c248f033b6c0db86932c0a06dcb95838906320dfc3c047998bde1b5a3c0c1c30a422e7c4888bae8ef306dc3a3c1c317311d0e432888f157a22aa39bc593038a0422398c965197d05c60b88b8a817f0f7cb7580be8d972c2c1688b148d3b1b2c34e4715a65a4be42b0919e8e0f0adc1598679057911162228b6c8def4664956815f22690bde17b80808d3b1a7435080808dcf17b429088f72ab51b7e1e989428a171f7c301850a8db31c5428345d38ba61e0236bc1c3175d1b2616094d28ba7161c2e9469383862eb2340cedb2929174e2e994028ce707245814633849a0b0c40b885e8ba705ec17a45b19db62faa2a7c5cd0b9e2eb20dcc6fb084d06b64c181b9035907162e6885f0a3657020dcd5ad0b4d06b64c181ad037207146f18b9a835b30a40d6854e8b4f06dc2b3c1c3173505ee0c58564817f05ec05f454f9db62f022a5c0a1013e3272288c4a50ba513ce11d8420897b1fa4abd826088eb152c9ef41f383e61e6a233c7a7102911167098b52885b1e9c4bc40bf87be1e6405f86d7106d10ae290851716fd0c4e01c94c8832f1aa40cb43078626076c6ed824886071e2c3e88937127223949ab856685730bb41e388b90572226cb7b42b98fae22dc45c88ab26ae5a6a138c3cb0fae5c1a131c24d0d7a1f5c138830304c60ae2138c7d717460c1cb44827087e701bc28343db9fce059c88a40498092111a1e0c075029d0e56340808086b7001c096435982b22bca193c6df0f2a1332192c3a306b50c7e297880485730b0c63542998fb24d4c44788ab088a200a023c3e50bd227c402340a588561c0204dc7a72b165592019c24b2d86026a002c005006602920d5c2c9003500ce2c1803282770db427941378df60b241ee4033901a00ca074c3fb108500ce074825500662dfc5c0813715ee06a4587413787da3b6c5878b83168e1e2c139858f16dd00ce074825500662e4c09b8b9515fa174476d8b1505362d3209bc3ed15f900ce0748255035600cc15682550be61e9c069813715d22c141e885b1129225449a9888d1c2620144008b0907321bc442096f5160504de06981a92d9a2bb44ad935718da124c09d403381d209540d582992a52026435d8255029a560c0938137006625249a98e132d9a2c22019c3d7294a3b6c57a96e7163a00cc5974137aa52026435d82551db60534ac1812707ae529409b8b05160e5b9c4a4935311f61bc416d8358826f54a404c86bb04aa3b6c0a69583024e0f5ca5283fb05722cbc019813685730954b7385a712910a6e3c583cb00290a6676d8b4f162e09542f996cd12ba228c2828b5d05321cc44b1429993160a6a0d5c31f05320ab42ce840108ee209435d86f10f3e163c15c810907aa1a5c0d5841d12560d9c9de431f87da))) (q (ReplayFast.packedGroup 6 0x81c1d194bd05b2032c0a082f485b316240a38af284575bd41a684f5004e5bd416a8897058a0f841ea825326fa08ac16c8af30b060bd637882550e4a0bd216cd7732c8d08ae04e822b03da009cb7a82d5112e0b141ea834d08be10fc16c80050282032a16cc45f09fe056439280cd011220c4232422b804e5bd416a8897058a0f841ea820704820e143928af310624f2a0f7cbaf0382318a013c2d5069a0234115818b07c207bc16c8797004d07beb81840304560f84129818b0f424f141a682d52dea081c19a81ef0c8220c4182806d029e0be427a84ff041e0efc3cb86571e4a3c3477a8e9308c25212182c2d5045619040f78255278a5bd4378820708060df417ac09d000a071c0d794bf18c230ec62c8c632dce4e3c47d41ef845622841a6808d02920b5417a81ef1cae039a0f7c22b08060f84129818b0f425bd40f7820e85eb08ac1f0840304a6062c3d096f505721e5c10742e58bfa573a115c34d2dea08ac1ea88970e4a070c41885fb09ea573a16fc08d2dc108ae1a6808d05aa094c11594cb05b31ad436a8025004d08ae16a96f5069a081c129808d0afe5ba4a4196e1045607b4428864d04850b1612996ff27050af663081af03522dac0e28bee8573193442842a38fc21f8c040410180d61172057c101015d0a2604e885482030f541c693bb0756576c0804235813a0c12080c3d505c25be49dd8401124a0eb41518bf9105e0a242c393c50a9e09ac16481010f7a0ae437185e5051608d47ed80f301b249e485a84ef09a249b493190671d1508d60438235286e042215cc54f04d60b24b2590b501b203847ed8ccb24f10a269e28bf927761004151882f0a9e249413582c9075a5be41c682e107aa46ec14487ef0b0e04043de928d24ae417c3e580e524fe08d47ed42a3a78a5be49dd8401124a0f9c1c6887b0b0e027412a826b05462f845d4886917ad0a8e04e81a91882321cb5d8c8484d70274b9a4155857e0554134826b2099096627c9140839717748a840218042305a0e4c6bf18b1071603f85870d1906e641f83f3279106de1f081eb0d860a220cec0f701be434a03fcedb00fd051616c87190289055e176836d161a141203fc59100fe56b40ce407fab5a01fa04dc219105e026cae9407f813a07140dc83cb010606dc03f96d10396055c9ac81c90596103445b935305461e2c1e5840d04b22aba151c09d17f653dc69541cb83721e2c04e81b9038a01fcb6893c5013a0f2c9ac81c90596072c557840d1a3e09662cf82b880ff06e43c581b7038a06e43f28083278a0724165807e83970b2c36080a30d8e2bd203fc40305ba081c1c2807f10664a3cb63835d0efa1a7c3ce41c9813a0d1a0dbc1b9013a06da0e2c09d03721f94041878b0386071469f88330f4e07246998c5d1c76257442387cd0d1e0b74a7841c9813a174414d8c5c838b02740dc87e50386020c0e28d11278a32b40e494f71a65072604e878b1dc6252444f850518b907160dc87e50386020c03fc717080e0b74103838508aa1ebc15a87b304b201fc15e41c3907202c20dcc09d268a0da2041c5912b5a020c76d819d813a33f404e833e817f0db49c3409ba7420f942f4818b0ed5020e2c8809d0106026c0dc8c31033a321a041c591013a026c20480bf07961f94a3181b918620b143c583730d0e50e42cf85d1117631cc4239349183e0ae462780830fa106e60da809a836f1f94248409b8b2256b404d4101813a353204dc09d19ba31741fb8185017e1f5c3c581011a7e2fdc4ad9631278a026465682c101a6026a080c09d017e1e2c66e8101278a32b4160824d0e2234ccb3b96308203164404e80bf0fca0404ad68838817f02fc9a2859102270274089419d858a137205fd5ad017d047606481b881a722241c940bf813a4d142c88d3c8163040404ec1cb013902be9e28bea813b070c0ce9403033a027406981c5039202c49a480bf06be02bc16f82e5036e0cec3208736816302c476d835e815f1f941eb80af0c0a20bc63340d3838a02740ce81c907664d2408e94b305ca12940698527058217bc12693ab01320bd42e6862d0a3a0424a3986b505450ece05882f5ac220d7a058c967015e02c43ca85cd0a2d034e0e488dd0fca52cc319934912ce034c172c0af130107167ae819d813a0ecc17a81c5015e067439a86af0e7e06dc5d7833b173d06760e283d50b9a02bc0db8baf033a0b9412887ec833b06dc2d380af175e1f940e2819d04aa1734373878087670bd4b14409d813a0ecc3cd809d0766500c04e81c50b6617b21d9c3b32ba6159c4148462813b02743cd83b385ea07244bf409d8a4217b404e9403038a1e041d989250b4d0ece16486fb130a257c4248814813b17b429095ad013a05ec04e842b274202a4ae981b307b21acca5283ff2c8202bc06582db2daa08241598423028a1ef41d99153041d027621583ff085a02fc2f495d303160f643ee89a3077e5b5404e442b885606dc0e488dd160a261437d86310592257c35a884909c21444084442b816210ac346442d831603fc0ce868d269210ae0e4842b036e23744b38b050df6172c21645ed8ace58a2212c425126e24e49a9889b2c0620122b3c2f51eb914860db80af175e14840db81c9015e56b458c4521836e02bc63144db87b20942109c8c1162d009e12984030f42076416c825308061e843498213004e) (q (ReplayFast.packedGroup 6 0xfd43ec836d05da4d4c44f80bf1156200c1a185ed011e092cadb44558b12005a089c2890c52044c22a80052dd6523a3d9c5b30f520cea22ac1130f660e3422a47b382260a24aeb8455a68a2faa089c113051a18a41b481a92b5a1732089c11308a918a6314948c8e7f016c9b286f4869b02843d9834c8c5306bc144862910520a32314c1af0c520a32051c0a309b918a614481af2c0a056431483d92c465bac0dd835d09c2124426884dd0bda093416080a3078e583474f95d305da0dac35a8785020e5822314c6292929153e2e895d88513528c2a78288812b02543804289838a0a22396c3d92a590d261a494988cab1954397872d24f1168e39f85a31a391fb60b08f928fd718744e847e3a29247123f0c7e1085905560aa90568fc30fcc35e81408fa31bac31892a48f67028c04f83048dcf097c37346f58ce21bd23d7c15b222d1eb60b3816121e51e867cb815b1f551e6e37d90708f2b566c8ed47878d3624c23c0c52d2942537a3bfc5650855028605080a3067d08ae3ec87d704551cee3c59282896b467c80d815d227911b639d8ba5037a3162230c5db1335007623084b508da00723b5cc5b0f0e318a3a3c58f087d1cee0d8873a8e7f168c0988c708e77069c5f347178cb60de2237c6fb0e8d118625a871708de11847fe47179fde11a495f4485890a21322d7c5af2ab11c463888005035e31d2388cc75036a34d463a95ad03523002321c3750c851c1e412885a8d2f08a4383446788ce174c69c4655a5121cec98c46438be61e9c181433f973206bc5758591067d18ae2e681a90519153ead6854e8be30bd42d4c1a9092112ee2d981a909a10a3e0ac868084e70f643c841e1867e06a41ae417589ba06a4182408f85b6023c13580d78bda56b40d794b4811f09cc16d80d7011e0784a948b9b02ea30dc75387690caa20ac1ec871705c20b9c29285290dd2242c61593a30c5606ec582858b131230bc3d38697265909ce2d4808e83c3023c2ed8ea70ed220aca6e85f11dcd023e06b808f05b630d206bc08f05b6035c0d481af179a56b459e40d785b605d406b81a909762f3a06bc82b0de6035a048c4a50a4a17ec04840d78ed21e142ed882b0e2e0b6ca6e84bb0a5204240d481af000a162c1398bc68123120c1478508811f0b8416d808f148e1c5c16d82e1011e0fb4a9483d705ce035c2fd8c990bba062c3f282bf0c2202442528d9303c2138a048cc150bee0fec38893551922024428c88ff1b25035e2ee95832a520f5c3f286f329ba1c4437593352d465c3487080d92045023e047871705b60afc39f858f0c861f942c182550ed6035c3798ce08ed7190c3f2858304aa1af43fd87a7124e24a4495935326ae211c5fb88f315ea1f041f386f306ce583c5e2474795b223ea39fc5d70b3a0fb46348c490de2143c49685910b1e2bb45df8bc30d2e1c82321c6bd0c85023e38b86bd05b60afc412808f0c87190c4a888490ff6163c671464391e60eec5e78edb1999023e15f82db05ce1c5c41283cf0d7a1f94170808f0de24e9cae4847d09c61cfc61695292b0656b476d89ef0132041c0028cc912b61e2c1ba950a89c717ec2c78525094a4fb43bf801709c5023e15f82db05ce1c5c2088417082a0b842c187e504aa175c04780190c8659a43a3858f0a4a129414a93ed00e21cd422e4643a66a203c0388294811f1f9412a85fb0bae1af46f986430dd611f43a395292b064d54ad68edb2d46024404794bb0a12171c28683bf0a525b2c7418def06c11d1e06b873f985a06a45e247378c56425c46247358c325a0238bc2e705b61c5a398c5d92c15035e8fa839901ad1c5e61981a9035e2f2cad68b3a8d831c4464a86c119cd1c4635e86bb19211b9e30b809f18091b5639886d50d7e1d1a36ac9731a911b1e5da86bd180517862f08c1d0d7a31da357c98f18e906365dd8977180101360c686af05b6013406546b3826604d4628404d804a1ad40c58007009a187ca16852529291ac61cb8f0e8c3f013430f83b9074e009435a8f1e8d5f0e9c9c4434785920b041a345b1a216059c7eb44bf9eca03b4805425d877e0d943f5825c88c740340b0919287b70f6c0b681691f250dce25f95732dcd0d6623183590b620dcc2068edb15e516c623185b1038a07041b982f488c70d642318377838a2faa1acc37706ea100c76d83588d27194432b877288cb11940844687899a0f948a693a082830504621409d813a348a002c09d0009013e04e804e8ce702743584633813a2f72318c09d1a8918b604e96568c4f02745894605813a2c9a2f7c09d192517b604e8c308b9b027460645cb813a33522d9c09d17c1169e04e8cf48acf02746944521813a31ea28ec09d180d073604e81cc8a2f02744fe44e1813a2ea226ec09d18e5134604e8c4e892302746204463813a2d9a22ac09d1a7910b604e8c9e88570274681440d813a2d2a201c09d19f90fce04e8d08876702745c243ad813a2d621c9c09d17210df604e8afa86d302745c7435f813a32a21aec09d183d0d3604e8cb8868f0274660433f813a2ee219dc09d181d0c1604e8bfe85eb02745eb42d9813a2f2215cc09d19b90a3604e8c8484670274643422b813a354a0a0c1af169a310c0a08cff2b5a06a45ec4141836a310a013c0272dea0b5444b82c507c20f54129937d069a08ac33c891505720a340f682330d4a) (ReplayFast.packedGroup 6 0x15cc187448780961f148e240318666012c8e28241277e470409e806b239a566c8258583239e00c431e894b0512017c3af887d238e4ebc4d74337870220da199c2410666165a187c15302b60012120c04b238a000c1ab8073237e47042a9813d23961f148e6407d8096471403e800306ae46fc061c5530f96472a03ec3670096471431a8e53018601f48df93bf23821d54120407d86ce012c01f807d048105f601f94068187012c8e28005018647049df91bf0aaa1322061c3670096058c8a589210d160902025c04b2382121c7d7849f018605f40018eeb237e00fc2c885831f6a01620bec0c302fa0c3c2928004861f121c7d7823d237a05f4061816302d2452c87a80fd0b06545a0bec5910187121c7d7849f061e030c2998763061d030e2438faf018605dc8a5817d047a46f411491a906b20cdc45295750975030e2438faf01860c3c24f8e530a3e473c406871c8a3f149c002430f890e3ebc11e84871f5e127c02591c100063bac8df82292352154c8e5855521ea030c8de832f061e10340bb914b066e169caba83588187121c7d7823d018513260b490f4818705648de816921ea030c0b1914a8187121c7d7849f0aae472c06187c72399121e07980030096470424c8e8b237e4ffc072904a866718448e74129a75e147a025c04b000615248a58487025213242a68227235220cc8e6805f11020ccc1a08faf139a201c8df90930aaa0e5c3ae90f48a9b3ebc31a8e53237a08fc0b28e830b1615b43a88004899304a49ae858b1ca618d42b68751000a15248a5823d27b504a62a4804b10661324849854d102604a22a6c54d1066473433e8487274608f48e587c723791536264909300962012264c04b0006121c31a8e5300e20b2c2648faf139a15348df44c99066473424384ff239219b41cb855f0a92452c11e8229237a46a4264844b21e904a68e491cd22960304402823d045204a41b091a9056e0a742e54805900a000a419c04b000604f49fa8faf00e2037606e909290271d3c8e74807847a201606e8fae8ec71d8c8e7404b89de424c2a4914b090e13b48e48805047a08a49ae806b237a46a42af95930095201606c8fae8fe315d440c47e9a1ea0aa48a547e3a02e4c241e192f48f834e9c4a34171a93205c210ac4b32c6a08523d8d65306751eb61c981af04651e8646985072cd253b23a0c5870a391c5e08490748dfb06ec0d78ba48deb06bc26e40838106162c34646efa34e4cf48a3920f01f6056c4b846e788ba0072369c06b0a0d0f462a9801c85ef0f441e7833e83ff07fc17b46af8ca24d021cac77b07290fd60e083f48d330fd40da8ba48c2f01cc9df92ce88bf117c34c443b88be10ea28fc45f2865144e22f946e8213144c08444698a3e042221cc439021110de21b8108878711a408440ab85aa02aa1bfc61706fd02761e1809c8d03480c3f1462b8f5a1e8230fc74f1209081633b8204889f113c30f45e182b2369a02dc05b0de9020e1498082835706acad4429987f20a62131c3cf04c5077e0e781de81ff062c07f40ab880e02aa102c0630dfa08122edc15b02d245c2024c65100910d6e009835a8b7712cc37745a1a6920ba22cfc853059a56cc12a454b97da06a462f43f598b206a45f34343838206d44038ba484974d3ca4a410f89221344119810f015e0d741e3856b0495043e41b88330e52043a125c49112920d0c125859f0c6623049a2828c868708cc2f985870a41092e4a484d109220db4176823307ea1ea45bc880512ba228c1a181f90a96189c12587e526fe20ccad684e08497092c49381130e5220dc057835d059e09342f6808f07fe0ad437895811025152e26882330f520fd41b682ed100a25744518345126e05642a5867302261f044bd456b87ea1ea49a995330c51152e11987a90fca1e2c1e588330a7b0c7c2cc85a50fd218a44a4453b84a60f541ff83be80f701ec08445238e820012250c4c527c1115e2f086ae865b3b6c22b4329879e0cb4194878503b61fa4a6a826e88af0784011845717d618ac0ba938110b50f7e13f8b68878b0a1c374437f8dce32fa165c67d0577096422e42778a96210a10bc16902c643ba0e9c03f28b21c5c22341ab8bb6008a090c53b04ed045636981d3054614f2087c7e50225027616588be803b128400e810880471a0401182bb0fca2fac401838910b60c64160824d046a0dfc25d81130e521bec05888531c2602743de85f312be06ac42480c12b0216ec0848175010e148c20d402385760f7c3ee8115078a115c1358beb063208d4316856905e6051c0b986df021e16341068121042e008c19585730ade063c25687f10b8d15a640182c10fca12ec08986fb2a56257c44988490d9256042dd80c10212114c0ba445787122faa1e2c29317d60e2442d43278ad616842b44149838a523a073c3271c9e178c0c5868d078a14dc22b89410bfe12b40a485810f62039a42fc0992756028a42dc08f28f209aa42ac5430b590c7e1fa831e884b0dd43d385f30849033625285250bf61c9444282950a1203346f7484d8b220012425c6f3000916ee35f85190b75210e0508bd4907f3d5c0b09034902f493c9268eeb24952056b29828885730e3440741b184d6035e06b85ed057207140d894b4901f097c35e82cf2d91200e0f08801815e52523fdcd47082e34ea3fac85302261ca405846298f52))))) (q (q (q (ReplayFast.packedGroup 6 0x86439d429f871a189c1c084d10e5202c420983c706020b3c14f87850432207c119856b0f52226418f852f079217aca9584e104b617b210cc7850e5202c410c838d08260e04207828d292a5a2ca52818b25f90a7e3c8828d0d7a1cea139c35d059e17b41ff808f06020a9c928836d09a2381c05d829f25061e2c139828c854f17b41ff808f06ba1af414683d908310a7eb6b83ff040e10ccb63823f0c9e1a5c703831284bb4eac270424f804612441b582ed03160f1c167856b1132249c18a8785099a1ad42b28585130e1372115c5b30262138210ad26524de3a2c7ee411ba0263a2c97840c1809a0014313811b08761b2c115894b08d203043788215162e18e4a4342158e8a24a49ab83a3160623cc1dd896f15d1030610a80c10c4e37cc0024215842a08ae2c78626842b013408d86cb0876189c2fe87df12960854392811b087611a44a58627000a176429280cd1be60a54358850a842b11a4313804d000a2c142528525042a1bc46f982951b2601c46d593d3107a0d3a10acb0b07d61d14493888f0d920e8c581411b873e189a026c04d0236047e19080048237013430283b3000a046cb2982e72dd60e4c1b487a7079e189cb66895b12ba4d5c423811f296a0ffc097878b081a055e76d824a825f149c3f386b52c4a1c1208fc04d0236594c1c980052dd60da41d982e70c4e5b344b0886b12be224c4ad83fb030a18141e785f30a4e110c11585df094a0a4c12682c10352032400d883b053e0df467486610de20bac0fc83d7075a04bc9d483fd0152364c2dc825c823701341d98627292a02c421d80050bbe181476d840d078e22949d481070132046c1b4804f0f16055cb4583ad049a095ca5a411b881a10ec302811b07265b344ae895f1146224c28283ad0c82023c064811e809b001402686f281d301c4165404d904a0f7c416804d1056148c42982ad042a148c57485f301d224dc49c935326ae55fc9bf824f16120dec58340e9905a10ec002858f12961e9c2f987cd0fa61e2c1b38b0707a6093c4a4935317ee55fc47d83e701d22c2437884190b1a0a9c6f9424f905a10ec2fd80050b1e252c234852315d214942ec84a511e6366c58186b51cba138c6d5960b1e1e1abc6c9421583520014415882d009a148c156885308762694b66895d108e0854241829501821bc462b8af10b1e1bc4234894b026e0f743e98aed057e0d9c1589574842b5b344ae93ad105a013429184490e1a165418b829b15de163c741858c809b001402682150bca046c1ec8393076604bc0a886272d9a2584435866101925b54a5a4215809a02c4002824f06fa179c45293a901fa0aa41e0821507be180c3b38596849f06a431342158ffe20ba048c09f0585013629180050bb217ec292824f08be024410a8dab27a6371439a94b10a860a8cab6804d098d024622f80050bb2149462485fb049e148c29285d9042a36ac3e08091052a00641e0445f8bf6001429287bb08be1214710844f00da536a242c5fb0f86138c14293d288bf054400285230a4a12942fd845f27da4f4c35a80250f85117e49e82148887527426f443ba97e0a242918afc886315bc96e43f5a11642247458f6a873f4d2c002435586aa0e7c5b443df96320f7c0da8b6c85870934161881a87bf2c641c9852303522c021d1c0052692521a1bbc3a12aed09fe1ef827f059e2c7a1a3c0f101ee3f8a199c0df01ee3dda187c06b0905090627682b6844b59549a741e186ee02bc15f828900c20b3c1ff838d1c0e200a00fc5930186164411295ad015e0afc0f084bb059e0b04144811304d6124c1c685f108421e2c1b68823046a007c08742258186164405782bf070610c4128842103c20e8c1d282c104d6081c70d880902ee23f203fc07f0d19012e2a581b5009507067fb8eeb2009060696892ef1d164042094d0031dd6403a06ed1b90659030e2c88376810f0fd434c407d8bf6536ca3e945c80c30a241a382cf0bdd015e3d587a71a59012e0e08baa8063073c338805b0d5221f499f8789235900b637c87f48003012c8e280310002126c240848d1f5e47048df8057005a056424288a8805b00c4000849b1f5e12048e08057091a46fc02591c500c200b431e88a9000a213c257812880c3039406c816702c2412c3f49092800301f48df8031000247042448faf005a012c8e2863d00c224249d7932480c3018400091c10096471403e91bf0c7a000c01884ff22924724332845e80c300c400091c109123ebc06e8002800301f48df80030096112400e80c300b2012c8e286690062021c0c0824112124ebc28994752096000403080632836452c8d484af0552089400290f502d246f2120c04b238a19a431e803108be1a04289806100c6452c8d48225056246f4a8993f8830319a431e88cd11a24ebc486845f0a3210ea061c585006101f603e8031092a3ebc23d804b08861554002816721e901f62c98031806201f47d781810096471406191bf277e470409e90a2818700c403e8faf030246f402580c3238901f602591c503a251b411791c1237e000c31a8e5300f900c602591c50c6a394c0188faf03a251b411791c1237e000c03ec54309d613949f8403180fa46f40188225235100c602591c5066600c48a585770af247048e693bf237e154c3e291ca806300c48df85532396090419986351ca6155487a8487239a) (q (ReplayFast.packedGroup 6 0xe9440441a588da1afc19f81bd034e0692107cf9100e63e320ffc20f03fe27341ab8fe4841f4a4c7f1946d254507fe7ef822f252907ee0b0919a83f33a2c4e692ea83e73a2c8c241df83be3bac1e18ff883bf401c4e692c6825304a4976900f1d164b3a0eed307139a40520edc35728da402a0e6d02325fe3a2c96f41c9891e12e469086bd194d069660c81c918bd06562fd93e90a0e1d5c30941918c8a192c965418d8006577c01b8fec825304a496183c31fe904a64e6812880af015c3e74187907e059c0ad8f58830b063419f86bf0d8d05560aa816702b63e920aac7ed21e1051e23d858308b904be9749493232104761bd83d305e65094173939504461b1206bc58d09ae1b12069c2f303e607fa063c94b0fa5006e5f5801b0b66031c16c83f1023a0b9c14480b1082e04bc06b83190b9a18cc2708803019209341e786bd01a61f5c0a388b310ce25549bc81a481a7047417380b1082e035c18c85cd018e0b64401828909c20f3c0649495082a006c2d982eb05da0bd4069886519d21d020a3c7d726ae5c1441d412f803616cc270949502721d0208ec0d7102a525406b8729023a0bd415285cd0f16006c2d9836d015e0e34407833e823b564406bc01b0b66031c16c83f106761f6406b836d06e20bd41be8023015e173419f82f70c66138412685f72bda256c08e883a81af138400d85b301ae0cec2fb80c705b255fc08ec96110d6257c449839b07e2032440182c1067a069206bc33b003616cc06382d907e2035c2e6949b0ad2147206bc33b0bee06143ec801b0b66031c16c83f10f6655fc4ad895d11460d14115837d015e0cfc17b8606818f138400d85b309260bd408e80d7018e252444f87e50526023ca4a8803025e0cec1b6878b0a0a1474300838d101e0a22097c0d7003616cc08e80c72dfa138206bc11d0526023c1ff83cb01ad04762e683d927125252063c0c710020cfa063c293011e0ffc06382890776035e17a934f09c206bc1be40c789c20a4c04783ff003616cc0c281af06fa4d3c17a82ed06da1e2c1c6842110462304a10833b0b3257b45bc895b04ca5ad2062d2a325264efc94d401b89c2006c1de80b1103e0cec2fb828907b2200cb6a811d05b1006e481837d0b9a006c05880c505b2095c02740c587fa031c12580c505e9031e00f801b016202bc17b833f07060a243eb84e10c660ff4047841507ee032412680c505ea0bcc069888f1156031c23985f5028e1472069c6bd110e25241c5951b0fcd031e1fb8742818b02bc19f824d09c203241fb801f00360a2435e863307fa098c138895b112224e45b986c906761bc430188190f3e5452054c64302b6109200dc8010f620cfc27080a905b20b04064801a81531384173833f018a149c05484430aca1472062c30515ea031c4a4871926a607ec71d401b867e006c28e82e7018e031418240c7a7020b62062c5270886159200dc01b0153594c19d87a709c20fec1fe82e70496107c17a85cd07961e2c14d8bf7273e256c4ae9357108e04ba00dc33f05b20934b29833b09c20fec2fb863307fa0b9c125841f05ea173414d8bf7273e006c2ca895b0a4e1bc422482710d6a1e82040c0d70102023c05483e5183502a6266960d07fe207c01193a12ba6026c0548422810302049e2948e81034f14a5b84cd07ca062c38f87dd011e0ffc29d877d0f2e083c73c8080817f1ea43c583cb0a7900ce1ae84090a2e0afc173808f017e0a24058824d019e1ad435e86bf0d72104420a8417032a0a3426e8023103e17943c88491046618b43c283c70df6034c0c8818b2ba6041c0aa84271bce031c062895b1112226c019826f073a061c0ee83150a620dd443681cc806708cc6f3895f11261bec1ae802309220f1c31687dd049a0a4c3e48b7905d613441df8737212e00cc311966f0f710556ae9818b0f221f742f5847481a70d7437d87d9078e093414986332cd2034c2f9859f08a6252c2348745124e55f40aa40d38c661bec3ec83c7084e1f246f380c7018a0bbc178895b12be222444d80d3109230f428881df08d21a4205fc2e70162105c208835d019e023c14482bf017e18cc0ed40bf86ba093476d8491078e09d4443888d12a207e4146881f04661bec38d80bf0b4a05520fccedb09220eec1ae4195819e023c0ca8dc303b64eac9d084dd27020a320edc2e70162105c20880cf011e093414482bf09c2525404883cd051a09d4011881f110e08cc08786fb0531065617380b1082e1044047824d05120afc35e86bf051a1374011881f0bca4e8424882330c660f1c37d91d3129611a43a289270c52055614c84d081470d7416780a30432033c82d86bf053e1372067c09f10be1382051c35d059e033c14686bd0e760d74067828d0d7a0f1c3c287e712a2223405180990f4609ca051c35d059e033c14686bd0146416c04f825c819f028c1ae82cf07b21e440ca8301094a4e942ad8e7f019e05541858000832b1ca4058881f0466028c1ec879106ba0f1c18082cf013209cc126862d0df612940ca8de712b6257c4448893109209bc15081db03f25b1c11f868f0e8a143c23484972771065625282330fb217942cc85f30b3e247c0c58e95032a1382051c35d059e1ca405884dd01461afc82d8273029a4e04119881f05190866180835d059e026439480b1081e0e0414f84dd01761afc04d881f051a) (ReplayFast.packedGroup 6 0x68c02f8675128a37ac845817901f507f6a4b880b066d068e06d90ca806b024c06a8227047a194c326861d006a3ecc7e18fff03fa329207dc0930d3e1a841314035806a024c113823d0d3e1a840d180fb1ad605fc131823d044e024c3088fcc834700d404980d5047a194c326869f0d4221bc1378fb902fe068c6b3863f0512165c39785512956139c7dd426f8126035411e864d0d3e1a8431b88cb194a54dc12f82d308fa3d940bf812b04c720342cb412b808217ec4fa40fb8d4208f406a8093006a19449b291c3066a19dc3ed806327e650bc14f81110abe165c2fd80fb1ef636346c584e90e0103ee27a84e71aba356c380403581260354113823d0ca6193432786a1025600d407d826f20063f2c80f8ccf191a51a44378f7d26ca4fcc27a902482573e347c38f851f26018c01b8ccf191a21bc7b4936527e613d47ca40fb81260354113823d0ca619443508263025605641c282a1053e3eb40bc897101f63e62150c0930d3e1a844618647095e1d3214fc67700c64d94a1791c327e61f6c088855f25ba0a7c27a902702f20d047d3429f9efe05e41a083f484c7024c06a8227047a194c326861d1f663f0c7ff891703fb21bc9b2891b04ae400427a8f7503fa1f6c19a8675200a525c80342578e5e1aa414b86710e0504ae01a809301aa089c11e86530c6e04ac22088c311924d9442289171f5a018c33b87db27e63db427a8fba82571a84049869f095e00142998257122e04ac4379365285e089c11e915f01260354328864d0d4218440aa82691f9a5d148e193f3022204d47d384f507e9095e049823d0ca6068e3088fbe825712bc34f80930d4214cc48b886f26ca50bc0498227047a18440958fcd2716470a095c55f1f9a044603188ee81270354113823d04ca194c328864d0d42000c0c6812b0536333c4379365285e068c0498ffb1f8a04441508efb191a05e419a82931aa23dda0d1cfed24424af402a91c3066a095c2af92dd0f560602095c5490222024e049865101aa193432786a1003e01ec00285ad14050446049865304ca08f4328818d00060354326864f2016403c7c78fa1199e0c4407d887512e2215c0dd81108127194c132823d0ca2063400180d5044e193434f86a102fe04ac13180050536333c437936501260a2403d82c90345024e095865304ca000c06a823d0ca20634350864d0536333c4379365002e089c0498edf1fda488495e88591e7207e486085fb09f61c02049c65304ca000c06a823d0ca20634350864d0536333c43b88c70c6e024c220429b854a4b2a120d2211d1648a20fcc1f92599068e7fd8efb1f8904ae2a886510c9a582c350817f0a92005c00281a3025508562b894ee8347099411e8bf31afd04ae0bf800504ca08f411c86a10255035611c823d04ca194c328864d0c9e1a8400080d524ba49dc7ea82a70a92459c014910702fe05840d141eb89ee1c020d1cea51d4600142d5819b8b5a4f7a014c15d0051035611c8227047a194434f86a101aa13bc27481a3042a07ac1c68597002e066a0f5c4f509d21944326864f1072166c0c3853307420e941f193a5056a59a20d1c6a10ca208f411c80d509de184410a40d58ca608e411e86510c9a193c34f86a101aa0e340d187690a4a00142fd86110dc206dc9308fd70b623a2c23e8ead0ac649aa0dbc1af08ad068e06a838d0d3e1a8400b8533094a165c0cdc94d2929061e3c8853281ab1a7c06a80b1024320e42cd8bea81ab08e411e86510d42184410a80d5047208f413290b101b23f5206ac549044e08e432886110482048406a926482431bcc27680bd216e45b40d18c2c81ab175c06a86a1095e048406a82390d42005c2fd84af047a19342a4819b017621340c385e10ac5061e0aa84b7030d066e4918915234215fc9a3412189ca005c2fd818b23424d1c380819b26860f84b5140d58bae1a840498227047203546ce81ea81ab1a84132823d0472024c0db84af047208f4350812101a907ae00b80e8836f005c257818b0bba0714002812b81d201ec1998fd4824315fc2c193468127194c13280030bf61a8421c84af044e08e411e864d0d3e0a9425b829b054e024c66796a3017621bc9b2858300fe001403d8ffb1b023f1477d80a52b061892049c5d70d42099411e82270ca6000c12f88cb10de4d9411c82a7055a193425782a5096e0a6ca16864f0d3e186c30c81210afe0f843cb828b0e4e0fb4ae381c5000a0a9c15683310bf60e3c19a82a11ff60a7c27d80930e0246140ae912282431a84132823d0ca608e432682a5096e0a6c3278651025622b40db80a7024104ae3508265047a089c329800304be232c437936504720a9c156864d066212bc15284b7053650b4327869f0c36186430e96e902560ac47b8853b18921c9a095d6e924364d3409581ea85630ac47fd8fc523860cd42c8838e856312bc2c8807b00090ab61568ffb1f8a535c80642ad9d1607e442c9228854f3f547459266854b10bc97442a19d16470c7e2429fa18a499c0fe922885373d84745906a853346440b0900a84eb1e2c2db42738b06015a137d1ef1d163ef2132c69f0d4209bc132827182121c42045c13d011509be350846884cb143c131c6510c9a598a12ec25d1dd60f0c7f8425da58227347ff425788a219dc7e28e8b244108ae62d81311a1d02960c580a4843346640b09012834f))) (q (ReplayFast.packedGroup 6 0x34c11f82e10fa200ccb0581a90bce006a069c4010c06005c74185750aa212a440c40358ca60994328818d021a015440f869f0512180c3508017005619343278619006a3c6c80781290a9246540b2811101a62352088c2e1033618c2069c2231d0649dc2ba801f05922214a5a4035821a015440f865304ca000c34f86510c9a47c443b88c7006a0b84b318630806b194c1328003061a043402a881f0d3e0a2430186a1002e00ac328864d0c6e034c35d8177006a07d476f819b0855034e06983f2821b10243298265000600ac328864d0c9e1a7c35086190c6e4a949659311006e0c348f8886f10ea21dca1788a7118e050c01a84af021a2354805829b1d163a0c097858702ca0012086c2292466022c2af859700fe0782045c1110f8e022c97440558542193413280550c2218643508137081200ac95286512596194c001864f26220c3401b91f110ea229c0a1927310de50bc9b2810d01e2402a086c229246604344978111238646442af83350d29043608692e8828708ec111900b24663a2c9ba812e826f015401582650ca61944326864f0d3e20dc41881ab0b3611843088003254a4c44398830d017609dc83740558ca21934327869f0d4201540c382730e6204dc418859b08c206944264137826e0e9c32686510d421a7c327818704ca09cc398860f0ca6000c02a801700561da420a83d707aa0f4c36a814303920b0418381e510de4d946a380a1290208a465e80e90f16515415241c98d3e193435082730ca2193c0c38731026e0f541eb80ba826f193432886a10d3e193c0c3826504e61cc402a868f06f220c409b864d0ca600ac350869f04e6193c1bc8831056209b432881870e621b5402a861b0c32106460d863b120e07243d4865485630b84ad0426d8d3e193432786a104ca09cc1bc8651030e1cc402a802b0ca61b5413680bb058109b6326864f0d421a7c132827306f219440c387310daa20c4329800300aa00ac30d861904da0b2c158841902860ffc31d82cf0df61b0464b42cfa62e0c3495342cb8476023c16d86fb0c3e039480642c19062000c8399063061a050cac493510926023c30f879a84e7193c3268272830f1844417883707b2061a000cc0b000104de17086d508ae04dc04742b5a7c611c2150c64d0c9e1a7c13941e1815e078405d834d20b109ce417872d106d079e0c281a908ad050e4188143033b0b84693405580560994329864d0c9e1a7c02a819d028206ac41883d306560bcc48382890c2209cc955419d8d3e0a24350802b04ca194c328864f0c22000c954846b033a3f8c0d1854922e205842c8843a833b08ec225924f01be42e202ac69f04ca194c328864f0d42067411d80550512005c308860f00060c3478d8129201e03a406c90d280ab1a7c0ce822304760afc14486a1002e00ac13286530ca219343278637028206ac41883d305b60474195861f120e0ed4308860f0006063402a81e701d21524437841b05424d9402f95431f410676350869f0c9e1934328865304ca00ac144861100061cc438882b102820c3418592cf24ee44c425b90730082007c0ce80f11f6a403a158c1ab2b124d4441841f983f240320bfd24f25264a6c11d817e8543487491a87c7246d01563298265000600ac328864d0c9e1a8402a887d10e207f411d826324b9015601582650ca21a84152823b048201540d1424184823f1202ac2a71ff64bac02a95430ce253f40c09523066a0a848c242a780c624bc8e1947b066a060496e85791f423a2c8be42a5a49e484c9338063125e470ca3d9167066a49e4150c57925b90a7e13181e32e6e4a4a137c2a724b9046e08d92d284c700dc46585cf23e249dc134931083fb000c0c6812923e2068e949929b02ff3a2c7f14179a542487c8ef8c8d2179034e01586530c9e1a7c30d861928c20da41ac83712e520f4c069856682ef1a7c144802b0ca6193c30d86190d7a1e2c21694610c0a0d641b8972907a60d7c069c0d3105d03ee326864f25f63bdc745901e81ab40a49718e8b2605030e0bb80938966501a01ac037088100ae06a80df006a024c01584ef01aa089c11e86530c9a03c47b78f6d1ef23294437891b09da095c7bd403581aa03c4049802b09de035411e865101be3dca015c02b0ca200d406a823d01e23faa015c02b0126184406a864d0ca208f401a80fb1fe2194c7d8864f0d421a7c04980c305121cbc7f9823d1fea35dc33b801709ea139c2788f730fb621f443889170e023e2a07dc0f101a900ae01a823d0ca23fe4963864d0ca200d496f80350ca619448f2869f0c9a194406a8093006a030c0158ccf10de4d9442c8f39218613d497040c3844e488c9138227047a3f0430882890e5e489427a80db215100d604980d5044e193434f86a1006a3a2c061922b01f648b427a80db215503ee39782890c2248ba061c6a1006a3a2c04980d50ca619340bc80c30c224c0442c887d10e2068a061c0350d423a2c06a817f10fa216478180fb071a030a0bfc69f051200d43508e8b01aa194c326864f10e207f423e92fb23d603ec48b817f224d07f6652872f23d905e601a86a11d16024c06a865309ea05e443e887103fa329406d909883fb00d43508e8b01aa193406d90c8834747cc65292fe82f3024c27a86a1006a3a2c06a817909ea036c8664179806a1a84745809301aa1a7c30e861103fa) (q (ReplayFast.packedGroup 6 0x56b435a882b10520a2440f816504be0a4402787ad035e4e8407f84dd01320534a5b41658bd21f740c58165009a358c0024165aba6041c415881f0f5a20a41448023035e0d7424880330c821344376824f0a4105269e28005278a0c820a1c033035e1f7417380b108224e84047829303161fbc343881f0bd2008c04d96cb0996171c09bc5ff00fe0132095c18b00aa06bc02685650009048608d87990d49046e00093948223077c08d410d86ea09d207dd2a1000a036e0b6816902c6401c89589db2319027e04c809f2756006a06bc14917d500c6033803081ab25ac26840d3a55e4a649df92a0816b49bc9df9264809f001430286e30db6013a045c0012681020e74180d680c7097414d405585c200ca025c555003900de32c83c4806b15fcb74814e806302242c1800a805700ac01892f31dd64c1a018c357277e4ba2015d2d5258201cc965402988d209c2000c64d0ca600ac00080290d461934018847d009600dc01a869f0002193c329802b005202c429286510d42186c30c84212e4208ec04782db0e4e018c00283db01060d6c02a85831fce4a5c9a38e8b253d020ea94960f076204aa02ac0bb00aa0dfc0b68f6480c702c404180bb00aa0dfc83e4055817601540a082770df641da02ad2b5061a482a018c0350d3e0004327802b005202c4292864d0fee1084170808f036e001404180308097000401580290842000432786510d4208ec06a869f0052193c000864d0fee00d4058852500960b8404784ef08ae0324872404b806e1a7c000864f005600d4014864d0d42186c30c84210476088c04782db01f648fc39384ef265e0a7486e4037800200a401a8cc30d3e193c01586510c9a1a8401b84f3039900de3fb80b10a4a0fb4018c42105c2079a014c0310d4200d400086530ca21934327802925be4cdc905803723e221bc9b2804b21c213bc27a81cd25fe4ccc11d8229250e535c921404b80964a1c02a81cd25fe08a492186770fb50156276933300b6490c11480db2045012e11d8223039a490c276805b266500a601a80010d3e02c4292864d0c9e04fc01440318d421a7c00b8035000200ac32986510c9a193c31b92bb23be4a6495a80370096496411d82231fd2487c74592a109de13b485e8031256d012e76b91df194a21bc48d804b04523fa474592a109da139474192b72e821cbc144404ba43e095c95b84ed09ea05e201ac03500024f2a01ac0010d3e02c2000c65304ca000430880030c1e01543ff86a1002e00ac328864d0c9e186401a804b0892018c04581fd025221bc9b2891b054e0904111826f016a07e440587c7030102d6354866f0dfd022e30c86a10c9e193432882650056005c00086110c1e194c00180350c6e08ec05a886f26ca022a05ac263053e09a492e408b845208ec02584490002183c30880550c9e180c01582650ca21a84152808b1016141c28180650b7a064a045c2290476018c02584490c9a194400086110e620154412802b0c9e1a7c350888503ee297448a8039280e0d840a581c505be01f2031c04b08921864350864f0c9a1944132802b002e0004308860f0ca6000c01a861d2526068c0bf8229194a4874437867700c64d94a17845129fa157c19a87bf0c5d012e350864d0ca2099401580010c221cc4025929b0a921644043d171000a05842ed8fe3222201acac7404b8d4219343288265002e0004308860f0e62015402580870b2200140b681691ff6448c01d8fb4810f180c074839709fe0ebc3f8404b8c9a194413280010c221cc402590c50a92022c846404b80020154350864f0c9a1944132802b0c22194c39888250096021c06c85491f42022e0b1884c810f03647fd404b847608a4025805f81be499a025c54926ba01ac2c587b52b260cbc0a540358e6211f49529311006a4ba409780e902c6434400280d90b164d748054035a59600dc8f8886f285e4d94224829b045248cc045892f2386157c8c8833508f100a601481c5000a52fc0d781c718c21aec62c40298686021c02586bb0579000601a80290056194c328864d0c9e1a7c350853300be4f94000818f0b82062c0ce80b50082280a02fc5df0a65000634f80290d420004406807f0b2d000634f86a1005214cc328864d27ca015428580350056194c30c819d2c6a0004392888505b616d42188313040e2352000c69f0d4200a429986510c9a4f94329802b00aa00d40ce9635094a180c000880b27ea59a428640018d3e1934329802b006a1a840ce8289002e193c00082b5003600b40d480a30be1000601a869f0d4200a429986510c9a4f94329802b033a006c000802d835200ca000c0550c0600d4200869f0c9a194c01580290d420674b1a91e7103213b4328864f00be00b411f86d72e1a089400085f080bf0a2416481b0805b14cc00b924b24ae493474584a11f9e00b423c856122c900d634f812080531a7c090865304ca000c34f828900aa00ac328864d0c9e0434014823b045200d495492cf24ee48d4131872f10de4c5c9b2880b263651ec02f8063232a15249764035805208ec0868055103e194c13280030d3e0a24015864d0c9e1a8401a832f08d61f841f983d5015e0a2c35d859707721dfa01ac02b0ca61944326869f0aa2582c0ce86308053015440f865304ca000c01586510c9a193c34f86a1006a3b149548fe3034615248b880292222) (ReplayFast.packedGroup 6 0x94c9a4893b03fe022c15b8583072e0d1c40b4091a9ba006202ac0190b1e006416a88a1278a0f8412985dd1f6a022415b82b300d601549a1408fa2fa46149df918e811b052c069405580aa00b400793c50aaa052c1c781450e464d8401980d2810300641f095e880ab00b402a805d8b06006202ac019278a003c1c7814b0c4200141f081252bea0b3416a804f8f7a0544027917724ae264416886b2809f0544233805706920b448b2402d804e146c368400f80320f84129818b2b0654a416b83ff2b0a029c056802d118a013cb798e17001e13ec046897506ca0be4065404f803200b4a9480a70422560a016c0192a52029cac1870f00320fb49a49583020e0ffc16b95351cba0d9c02a8081278a148c70b896909f60234346802d18a6013c61c402d80320fb4ac195291c2e25a49a484fb011a1ef434693c5116a041c1ff82d72a6a39741b3805501020174053852304a657c4b0e802c811b00642ee818b0bf214dc22a85c68103322c6228c790a9e315202ac019278a039a01cc15b225d00ce00086a4804712942ff8114803f4d1c003955c80373bac7cf401981ae0064b2982e70066006c0dd808f0352060c11a8803079a007c135808d2d561c642f8828d26fe252431484bb034e094200fc0330036200c0d480d7019e006417381bb011e007c126803900460f4c1258389051a0eac2ea8123065100e6019880301ae0064b29862d003606a411a82e70376023c39485f100720ef41288383051a0e9c1d484212d764e044298d6f02e900e608984d10baa04ea019c0d72b5a023c0d78edb0032035c17383d72b4a012c2488233051a02fc06a40098012001c01c82c6805b0b1c01c88d70171006606b80552b5a035c02a80af003600b402a801901ae136c06b8055015e00cc05d834d0036007c3758631005a416a019c01b01ae015405780b1051200641c183fd0122207c0d4808100665b3c135409181ae0154057802d1069006605880550036006418081a9021e06a426880d70162207c0d4801900aa02bc180828906da0d7414680330f160ae202ac055011f001406b804d1b6e1592040c0af06ba0a3404f82c2803300643f281c30102015404c8091296a023c1ff81568123026402a809b0c0a020400c828901223b6c00d409b80aa047c04cc08100320a2405780dd003606a4046809106b902361c4808f28f217b2040c5f1011a100c02a95ad0819006604680b10132006c040840300320fca040c055004602041b44099835216a4011828c811b102406b40558376006ca4680210c8206bc0dd801b291a012c14680b100aa214c0ac867309a21eac1b88edb09220c0c1e5878b0b3212f202ac28f035e0564a4680b100aa207ca4a818b051a124414485e31642128cb96809906e613749a484cb026d01560ac9495016220dc025882e80430234ad68523035e026c04695ad0a46012c05195832a5201041f682e700aa0f5c0c582e1002e0084b84838101fe036406480f101fa0aa4a5d83c109065a8a064c611019103fe00b873d005103c62a386111f421d440144021811e0b8412a82e702a203c407f81350d6631540108469091503fe3de8fab1f52184402b84691f4103c6170804101b1039e0d7852281b35c5c7da830f011103260b18fe28147160c046409b8b1e0236ad6812a804f4d24013405580aa190404d4055811a01fc02e804d035e015204dc05d011a01fc026809b0ce6054403d80f101ca03cc06c816d035e059c01990e722ca40fc8b3908700820e1ca54852b0922134c051828881370174046807f009a012c1eb85e31db60b8407881af02c2306c9a18491051a05442ab878b22d10236ad6858500f605ec0024081a37202bc196405d80ba56b429140618a5201ea02ec58f00f5013e1e5878b0849012eae985e907ae0064add40478692469200cc01901fe053200cc997009e006499c80471056008c2f483d70ffa012c9e295d327420bfc26a806500de090c41588290512207c02783d70bd21ff402582910046052437a85190032574c9e2933905fe019432e86ab00ba1264299405da96e1eb437d8462809720a441580610d6a013c144881f0bd20f5c9d09335295a129426984d900e2019400e868f0d56568c429807f0f5a11bca5b4047809e20a441585e90fba0f5c0c5808f082e1044ae993a12c821974149808d295a01c403280470ffa58fc343814316aa017402582fb0dba1a7409040478102013c4158411274219740478293295a01bc032881f2c82574c20b802310521f740c580c9008e52a404d824506c259bca9840c9810220ac0d78148810320ac02a404f905620a4011881f0fba062c0278081099a1e140a6814902ca03242488233098605dc20895d3274209e4073831c82ef20ac414804f0102059406480230922207c1448293029a052426687850466130c14884dd0a321bec164817724ea0364299849b1fb105de29082330bd21f740c594b9123e250407384e7072a13443d4927882cb20ac40f802310520a240278081029a052414884cd0f0a0b240c581af092208cc26e86fb098614642908165216642c4273891e82cb20ac40f802310520a240278081029a05240d78491099a1e1411984c30a4217fc14884dd0a321bec1ba85e90fba062c20b85372176236485c414dab5a059209bc4910066028a04dc18b013611d40d78136809f)))) (q (q (ReplayFast.packedGroup 6 0x2bc0e8902a82fb4bdc0be90191d164b5c0b381bc82fb4bdc0dc930b1dd64b5c0be81bd8aaa44ea0bec17d02b646720bec1b926163bac0be92d6837302bc99641b1a5ca4c14745902a830306040e089cd07864b12052c0a524e105fe0e880731f1d04de97c822f200d026657c809917bd04c633e8032821304dc0848130826f04249934131a6661ccc943410982121cac39c928a82134ca4397928081cf19e4019408d871e0232053c04f0b8d026609a8131174d01fe8c18eeb233101e63498446806f01e449a822f096900663ac801880270424a2c80e7002602b40579407006e524c2a4857700ea135c4758853013204dc067807f037a06e40d840378212004ca0380e700525164057801d0c9a4e540458a1b006619fc0c0825f0c4623ac3f7812902fe09bc0e1887d10e2029c01b8d46838709040fc82ad10b23fb20bfc01d057e08e43e3817e8213026c08441bd8aee52ea0dcd5d30ab21baa0dbc1691f1d0426009805d0965039e02e803180261d6c07380af036e0074033809b000a1d8406e80d510a6276cacd8031280e475401e846d299e071c0dd810917e21e9c04341b78136004c2599458835b06b40de85d281cf02b4009807501ce524c75e809b0232053e06a94868233156408c87b68027004c0d2407f80fe06c2093d25d24be01cc92d4117838644b2082c07322fd025682090451dd6410a012d1d5012a0b1a009c0130eb6009405780ad01aa1d2c3b0815901ce041408b801d290e017474181271db6090c26a82ab1ecd045e01d95931f6a1b4a082c15900ba521c8ea85592d463af4b8b86e6804b004c06a85550d6e47540964013820a02bc01288cf0026155432b86b723aa026c37280cf290d04067e2816122c1029693393bf24b9014605292710f2641b4133833e8027004c05780251436007404d80508027009405781010a0e55c405780250202141c045809b003a510412f8029015a045c2ae803b2b2601a400984291db60a14143800f00063bfc03b87c5010d045e984861725d90406057810105020a1c0f68d4701363ed2080c25f015a040403295930ab2045c1ea812d8136521a08bc25f020202b403295930ab20b7c458809b050504060578029004a0414467801d0c9a4e5404580330cfe1b940c085030cc6457c12087ef0b7a04a42c080a710a621bc9b287ab29f9029e0c6971d0005029605293bf24ce03ac83540a5a0d203ac92e4087a5de4c2c9df92d080ef4b24973927124625d148674013802615fca43812d0aae0c6a028c6eb2e2e033c9d09486804b009447587f3019e116c08280ad002e026ca4380a52685009608280ad015e005c01286eb019e1fcc375809b290e062c9a1832326aa07aca744025813600a40128033020a02b405780170202062c21480a707c24d0c143828503d6014441881c908b2243c08b838f0296021a028c429050a0a1c05687ef00a21b341218e8300ee15d470f87b682030094a43407180e20aea012c0cf2a960f5401980ad015e1ad400b82e1127e0094080814f1d0611741218247002609ec2078500829f1ad4170802504b212a40db84c1037223c2080c05d0201040e081814e839304047418242829f15f40a741c3a2464efc88d41b78dca214438941b18f4e07bc0da81a917e1051e02a80328033051c00c41ab90c2006209fc13f003100c60188018832b065400c407d80fa00620d3c84b003103360668018834b213400c41a38a4600620cec1d30031066ea2e801883271d4400c418f8f0200620c4c7070031061e2d78018830b072c00c41838e1600620bdc2e5003105e61f6801882ef1c2400c41758af600620b2c2950031055e2418018829b453c00c41498d9e00620a2c4770031050e379801882771da400c4137abfa0062095d5af00310496afa801882474d2c00c411fab3a006208ad5210031044e2ce8018821f4f4c00c41058c16006207fc609003103f62fd801881e3175c00c40e7904e006206ec821003103662fe801881af207400c40d5905a0062067c82b0031032e4128018819314a400c40bf8a4a0062058c613003102be3088018815b183c00c40ab8c1a0062051c5dd0031027e2ec80188137164400c40998132026c80883572031026ea3689cd2615026696b8ff7045e4b4204bc07303a24042040c1bb030901862c7801880ab14b400c404f8f760062016c1091eb5003e00c85830032244c016800f009e081c9e2815104120f84361805504160b540f8964d043a1e5c00c81d903ae18443b640558a820bf43c185570209013e00c83092aa5003e016820905aa081c450800f278a0f84129818b02960e3c030808100aa02642de85bf077e0abc04b853f009d026600c8253001e0b540308055005a081c10582091142062400c93c5071e052c1f085dd2d3e00642ee818b009e17e42c085890112005c01985c7049212948d0874703fd01569e28005094e0152040d3c5005a082445083e104a60eac1db82030101013e02782cc80c300641f085dd26860064030818b07c219ac20385fd024a1f7c016820905aa081c12988e918de1b0c16293fa80c300640c583e10cd617f4016820701565afc63793fa80ab0064418884a805b006404c93c52692001402a802d001e052c1c7805d059a05440308f9b038e264204cc0190b1e00642ee809100324f14016800f071e052c16a805507c2) (q (ReplayFast.packedGroup 6 0x1f203cc43f0486092402a87710d2601e40df8719000e1a141a890f8812f112402a809b003a15542a180ad00ea112402a801d0a8607446c08d7f012e064c21f409780aa00742a9818d0492078c12140758892015400e855500ea154c0c68543028e05ac0e88d811afe064c21f8003122e21bc9b287c50f96025c7f19013043e03748f18fc482d7051c2248055013600742aa8543015b40247888f0f032602b400241478892015416e809b003a154c0c6854303b201cc1e18d830326001421f8177048a051c0b595130f8e40620bbc44900aa026c00e855500ea154c0c680730786076417382cd0a86360c0c9843f1f6e245c4379365000a0d9c10f8fc723860cd409a838f214a05dc76d81ad032d078e3e2809720260d4406e87bc83c3075c8e1417b81ba05ea0eec9910455035e06b81a98236039c96d418f8ef206a4054c5150d1101b63c583cb0151009603682a9004906363f1818d03a201cc807418da00608bc976412f802604ba079c7650ea6063a076c0ed045e0632076c0f301da3d8a0c3c1870a11022e0a1808b02c9076e982931f078640aa084cfb50211045e047815b022d07660ec83c3045e3bf20eccd8500e635f20e7cff9045e4b6205cc5590172475206dc0db25410736032815682ff566c0874105a3320d5c8cf408f811e05fc082917a837b00140b481bc81f7001406980fb02c6460c9df919e83973ed40ab401b803645f40f98fa08037006c1e189cd22f501fe03f918c838701ac9ae8e8312ad05fe1ab8eeb230d05f611083252e110416082808e82d715540b58074828f051c0be929b045e4a720bec1d107864a8a0b5c17d0c2a05740b583c322dd05f603a81470c2a057c7d180731f3d01d60be817f224a0f0c896406380c601d20dbc0fd0a0505fe0be817f045e448a08bc1c3022d006e00d8f9c83570bcc741936f2bc1065e7d190191fca0d4c3de419181e2062c8ea85590b8e0114b3a418d80e603b47af416d81e202420b3c1ab083a0f54375808100b5029e07f85430aa603c4267813f0ff2195c1d383e3014e1ab402a86e8826f05b409b81670786406a0b6d30d25e20744809416780e604da0a3cfe31fc201cc7f240c5828e0312081c10304dd04a602d801d000609bc0c681f9039e0644134866d032e55a43ba8777123204a4422864f03d21e720aaceeb06ae49a20a3c1471dd60d5c94e4147a52a01cc948412f8e92063a081c1031dd627347e941039fa20f0c92d40e980d612a4a6640ad82ce44b203ac1b71fc5018e0b3816d2221016e03a80ad02060f0c03d8f1500b6018c2a1847d01d1040e056805b00ea018c23e8f010aaa150c893816701d3064c0d240e5808a557442a9560815b016c03a8063015a039481186af02c9039602d807500c602b4aae8045097d02b603a805b015a3ffc8058073202902b6056822f07864bca056d30703a24ba203ac05b00ea02b4057932703a24bfa056c0ad00b602bc0e640d1817e0012056c07501ca4ffc2aa903b02ce074a03ac0af2045016e02d80ad086a03a4081847d1b1201d407f80d109ca1c040aa4075815601d2081c0ab08fa51b4794812f00eb01d40e981e502b2040a097d46d03f610d406881a481d302b402d81db03b902b633e814700b6072c074812f015a408a0e5cd89139a3c52074c47d01d204bc80580e11ef104be02d89cd0a9210d406882990349034604f80bf2c15016e23e812f01a2016c05f81c92cc5016e097805b01a33ca4774865101a1016e02d812f25aa15240e581a480b703f402d847d01e2514a02dc43f025e13e427b805d1d06007c2a9855524024364990923b264644dc02d81d7a6ce245a097c12f1fe2075c2bb81d90aaa05560aa81a483b3075c2b68d8908fa064a0ebcd8908fa07247418fc91b1211f421f85551f723e4c07885530a8603f427e901f0b8e3de448b84f710de1cfc80e412f88fa08bc0eb81e103c63a0c0ec843f0aaa03c42a9854303ca44bc0ae812e83cb03f427280a6825f08bc224847d1e2a48cc0019311025e13f448b868321a221bc98793651e4d076623e81d883c707842bb855502a90786117847d034a076605f8f150391075e11792cb015e4b7a0e9c0bf0349042615b8109035e02f461941cba30205847f8403982aa072c030805d03a600e40eb913726ba3a6c8938eeb223d075e1ab8073223e006489341d3815e450a0e5c06102aa05a40ad9175047a466c0e59191015e468a0e5c35700e6460400c9188807300e48c841bd80c200140b1816d1f0606f487581cb03a506f60028163037a074e87680af21e506f6002816302da3e0c00c81bd06ae085c02e935c803301ac01f8018839701cc77582171d3643a20dec16321d100be224802f220e383c7069109037a3a6c0e4c543032500be224823b044208b411b90fd225a440488981c30cee154c01f940722723ed48778649061a548c43e887123e2078c017825f2072055cb8b41c3838601cc1ab911883874494775911c837b440c775910482fb083c7c7408782fa06e40de808706ae01cc96241bd837205f405792e5277e4c120dcc17d037a15540e181b9007e056c0e48073280e462a0e4c03f280e465a0e1d12900e644ca0e0c0f1031615648ea9561017106f60dc8553007e501c05780ff0aaa005c7a886ef0cbe10120dcc17d0372025e04b9005045e4bba0dcc0af260a) (ReplayFast.packedGroup 6 0xf6003809b000a027c01e8037200d00f6003901b0012008c0158032804719fc33e867b1f9a401c0ed8019868215840294007802e00240038f23261a00642aa9135126a069401192f1007a4c7c021867f2a0248e2021c02b11f100f600b8f23034a008c978811b005705240004023813e026c33e802b042a01c4ab64019822204c404d82151e46008c10c8004800f002400c80070136044410a8131139a3bcc01181610009008e33e809f2cc612943a480231351001e1e1809b002e00242aa8651000e00f4785804182ca064c0738539040100f604d83c30aaa001c04f8037842a02c2015c09b042a04c404f874901ca251a003d55d000a001c0a4815d268e44aa00cc9cd0136073c00c8027800a155401b4019939a073c79880170391004604d804c801300648cc80bf00324664064803d233e00648cc80551c9a026c0028009231a4efc0e891831f56155421f88bd00ba06f405380110026468c8bc8081046e1b82004c019233202ac04d8e4b1c9a079401591a1004e04f444191a70012151400e87a700f100f601e80192332127402a823d026200cc07381a9023608ec8bc8421231a186433f91a5234e45b4205812122c60a5c2e98339040900f600c919900aa3eac064809b026200148c6862b1d1601248c140198286143c03080191f5608bc4e683c3233e460c8c6801f8292007a00cc0610136143c01e80192306041411d916d00d6566c0779048807b143c8c6807f00e63a6c8cf402980c200a2015cfab005602fc31581a4805712042aa946d2305009e06c87df027a03a4408401d835e06ec5d740138136005c00685550a86521c07e91d5031655840c8401181fe15542a1818b02a60642006c01300360afc04d80ab01fe02bc0278031006a00341039487031626740138465001202247da801106ee00749aa400d803600c4009805503ee026c1aa8035001a013c05780ff01560afca4385e108520f8408c85591c9e083438084e709d226ec0158465017a030c084827d2986021c38a87a7129633c201ac0310136521c0188013015e026c76d808c80630034009804f015e03fc04d801b057e01540268421070200c40c5928502f2054438087bd09ce021c023805709d21ccc06f90da8063004c057801b057e10841c0804f01fe02ac0188115007a1ef429c8113023e15741d3834a8063004c057801b057e10841c0809b009a021c0a2818e801b004c057809b00360afc34682cd04aa003403c804d08421e3c1c08115031e021a00dc01b0062004c04d8035009900f63bd8114806b02bc04d8465046e034c06d8169005a276c0a180fa8063004c057809b0036119411b82210056521a016d121277e44f2015c013015e119402780ff0136062c76d80c3011a03ec192801d833e524426287008037004c0579281002602bc05a4013803a004c00d8067011e00ac0b180c5046e049c0aa80a48057007400d809b00ca00960ab80048037026c00e959b2b1e00f404d801d09660222009c031002600a40878029013600b400e4013806a006c0158013004a055a01ec09b23aa045c0269486804b026c00e806502fd006e15f809b003a1ad400d80651f6a566cac7803d00121e5402880028037009406f801b277e433a018c01d006200d404d800501aa000400e9487018600240478fb502c6006c062823701c2017a01ac09b27ad00c604d810f005b0734acd401ba18e43141ab90be8003015404d84490002002c002801b0d1a0b34429825511ce0b9c09283d90faa06743c68151012a1c5c2d1401b8136006c0a7805502d9006e000801b0136112402a80091f6a0654a40401b813600040788449003603f4005800500aa5c5cacd825f05c601a403280670a0e02c43a7808f02c603141188059005a049c9df8eeb00ed00b622480f700ee4efc012c0df2181006e000803f0036026c02a808908923ed40cd85c30022510407e85550381006e224800100163a6c04d800500aa00fc7da86d9088e1fac0dc85610cb602240338069288222f42aa814f01e2015404d8773046e0b9c9bb8361029645e2005c0010892015404d80fd29b601947da803f02fd0006224804501160114224805500021a6c00d800b0b7a14e410081b6803703c412a859f03aa01e2005c04508920154005818b0b8a113c0db857f0ea60212005c0fd008a000434d82a301e2171c2558787004a155c0cc877b00aa112403a80450302158400d80f3005a002cb2180f48017026c002807b00aa112403a804501e6040c25587870eea12b4078872909f604bc8ea80b901ee016c021800b1fda018c0fc8129066a10dc11387a5048100b6224804500aa03cc6a38055089201d40c085610036026c01a4025889201d407880450aba0104012857f0059009602a80f1012203f40228055089201d4000869b0546026c002872900621d3c3b29643004a016c081806f01ee118c07c8100808301d4078855d01fa0114000869b0546171c25681b3008202dc2248045005b04bc04d800500f601d42248055005a044404d800501aa11b2020c0750892026c02a80f10aba0114002804100f601f4097802d08d901f602a80d5022101d6022844901e601d203cc2cd0276095203ac0450ca2585c02a8d46808b112402a801d0a86154c2aa80f100ea025c0ec80730786360c0c980fd0b8e12ac03c803103221db407684fb008a))) (q (ReplayFast.packedGroup 6 0x33c057885300c611a401483751f12042c013806d0049000e003800f0006032c030805d001205cc041811d0aaa00c2003c05d0006003c0658009127e0564003843d0016000c00c800f015e06ec3fd83751739001e00b800e800701840068159000e01742dd8002800f003c0bc800707fa0174004400d80ba01840078555001a00b401d801500110036007800d0106004a00bc021002d00660308159004608dc110801d00320d8402e80928033017400c800f02b2008c16d828304760afc3f583630056006a00cc00f003a056401180cb0312024c00c401d801e008c0ac82db04760a0c02e8009028a4b7400e83630057055c9b9402382b2003c02e80230012032c0a2803b25ba00741b1803f03964dca011c15900ba024c0078381038655d40ac800f00d208a4044803f00610026004800b0151005e00581790c821a3428a8008801f002c0dd81c7174200ac00b800f0046318c030805d12963b6c61d83750ed60fe40178c2880470184011400f8016071c62c80610016071c01581bb174201744a58edb059a30ec1ba802318c61dac3d3839907220fe40638c291272003c44488411831008e00581c7002e06ec5d08edb18760dd4015894b00ba0f940ac8175007a0e3c0ee815122e5005e030800b002e071c630802b03762e844a58edb269230ec3908c18802f002c0e38c61005606ec5d08c590ba201844a5810d115d002e0308043038a062c0208017129611a40d7800b000a02fc0198193006a00e49388023019a4c3400fc02f003d010e0d7805d002204b2020c1af013600da01cc0390115001e01093b480030004003403d8002035a01dc001035100e60008130806f000421d4035800209fa019c0fd016500be07e825a805b000408d402b8002317a014c0010281009e0008c10804b0004609402380020ba200fc0011061005604d86668017026c0d1400180aa007c04d8001004a0012000c14d001604b415e805d0046095404d9349004a01845b68b1f00020f3c76d8b430f162c2c2ca8014804b0534005812d00ba008c12a81af18c60af403688ae8017017404d81c700c2002c0c183df029a06d412a800129123b6c5fd895b12ba4d5c9d68b07089a084a005c0250016026c0e381a0804b0154051812b0812026c02e8edb0296071c204800b01362d7c0b883ef0049002e07e800b01aa015407880b08017002c0e3800b06de0fa404d800502460f7c3d4805d004b026c0a6800502460f7c12a85f3013a319409693491db62cac3c58b1c80170cd40a6809b0046009400283df00c21ea402e8255001611144ae93ad064e04e4585402580c2053402e8255026a00940dd8371066a000403d832711da4eb4472885d12ba24dc0b781071c2617246a081851a021e2c1304025866a0174233402380aa05ea00ec363006900661c0817c8027026c0a880610005002600480110136004c09a813318aa06ec5cf804b18a63b6c0368c3880271a340dd8098801300243de809b02a2392472380110042004c0c985350286214c0d781bb003a086c5cf401380120b9c3de809b02a2004c01491968027008400880bf00321bf2004c09b02a21ef48b58013013605440578008803f03540b6401980420b8405d80a1208d004e07b9196800f1684a434003803e00640098003000e00240ac8023046e00940ac802700d6566c0ad910f01d640f2013c15b005a44aa012c03b1106003602e800c8047056400c80130006001c00480230076220c0b180d28047008c0044019800e002400c801f047a008e0b187ae803f074c00940198136006400280bf00250066003809b047a08ec01d8fb50012058c92c80df2179004e04d81a7000e026c001800902b6058c00c823d003e01acac98012803f05240064019a22e4a64956958f1dd601ac06d4013a24244d41ab913c8007026c00c8007002600fc23f80891f6a01a40118237047a007c2aa8002803f001c01f847f0cb6007c2234003800647cc895922f219a4c0c97c802724dd000e012807321ae44d491c931d000649ec013c1d729c9009699590db247a481489e9281122e19dc79f4023802605242aa8007007e02240348fb508fe0064009800900b2154c03c80230dee04d40129083225601cc071802e804b057c95092bb03c2487a011cfb50049007e0e580068033001c21f803f013611fc0e54013800e1a9c02a803f0012026c2a9847f0aaa04fc05f805d000a557421f8079002600e4099845705c21b82003c09b000e007c003809b01a2008c0038055001200ac0138131023619fc0d88161200e00647e6402b800e18ac07f801700121a3c0b0802b08c9008e00380ff00aa026c00b80090066008c23280d10c560584015cd970ac5009e0b0901a8047001c04d801f8aaa18ac06840078136001c3478137003e404c1ab8ff9004600142aa862a8047404c1ab8ff91b2e1a3c0118136803f1a3c00b946d045e4b4c791801f0136009a011c017003f026c10a87c2800f0024003901b0046001c80d80330056401c04d8215007a365c00b801f09f21c04315401f800e406c019801f0e9200ac803809b042a061a00fc007203600cc0159007003e13fc3a980f4803f001c80d8037202600cc0159007003e3fe402d84b10136085401e8d970ede0b9c0c3801700e2028c2364037800e406c6cb9013002e00dc0ef8651008100de04f809b006d) (q (ReplayFast.packedGroup 2 0x7c00580030136017406040098006026c01c8004800f000c02e80108007017400380030032003c0ac800902a2032c3154007801e0ff40018019000e24cc1bd81730dbe02bc030805d023a06ac1e84007801e018402e8381000e003c1fe841d07b2000c94280190286059a003c07b001e000c94280190196) (ReplayFast.packedGroup 1 0x300c20002001c00303a500060058003000e002404d8037129611a40028b0b05a24c3493894870002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40608 : (runProg 6 (evenMask 217) (s40608,get4 s40608 0) p40608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h79 h80 h84 h103 h106 h108 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3232 u64 64),Z6852,(R u1 Z3 1)⟩,⟨(R Z959 u20 20),(R Z4235 u79 79),Z7552,(R Z959 u20 20)⟩,⟨(R u93 Z1583 93),Z5161,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),(R Z6166 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3503,Z7041,(R u84 Z177 84)⟩,⟨Z1134,Z4494,(R Z7677 u64 64),Z1134⟩,⟨(R u108 Z1849 108),(R Z5302 u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2612 113),Z6420,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3769,Z7221,(R u65 Z441 65)⟩,⟨Z1307,Z4920,(R Z7793 u64 64),Z1307⟩,⟨(R u103 Z2023 103),Z5607,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2809,Z6584,Z2809,Z2809⟩⟩,⟨⟨(R u108 Z611 108),Z4079,Z7357,(R u108 Z611 108)⟩,⟨(R u84 Z1444 84),Z5027,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,Z6000,Z2241,Z2241⟩,⟨(R u113 Z2934 113),(R Z6747 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3298,Z6876,(R u65 Z32 65)⟩,⟨(R u84 Z1021 84),Z4322,Z7589,(R u84 Z1021 84)⟩,⟨(R Z1657 u80 80),(R Z5218 u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2510 113),Z6218,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3574,Z7092,(R u8 Z262 8)⟩,⟨Z1170,Z4546,(R Z7704 u64 64),Z1170⟩,⟨Z1867,Z5439,Z1867,Z1867⟩,⟨(R u84 Z2670 84),Z6460,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z499,Z3823,(R Z7256 u64 64),Z499⟩,⟨Z1347,Z4956,Z7833,Z1347⟩,⟨(R u8 Z2050 8),Z5678,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2831,Z6624,Z2831,Z2831⟩⟩,⟨⟨Z722,Z4119,Z7390,Z722⟩,⟨(R u93 Z1484 93),(R Z5062 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6038,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3000 60),Z6771,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z6922,(R u65 Z66 65)⟩,⟨(R u84 Z1037 84),Z4374,Z7625,(R u84 Z1037 84)⟩,⟨(R Z1737 u42 42),(R Z5242 u79 79),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2527 49),Z6274,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3620,Z7129,Z300⟩,⟨(R u8 Z1204 8),Z4607,Z7736,(R u8 Z1204 8)⟩,⟨Z1950,Z5499,Z1950,Z1950⟩,⟨Z2754,Z6496,Z2754,Z2754⟩⟩,⟨⟨Z541,Z3863,Z7285,Z541⟩,⟨Z1380,Z4979,Z1380,Z1380⟩,⟨(R u109 Z2128 109),Z5752,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2862 u64 64),(R Z6686 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4156,Z7503,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1501 29),Z5104,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3050 u124 124),Z6808,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3452,(R Z6981 u64 64),(R u1 Z103 1)⟩,⟨Z1096,Z4435,Z7647,Z1096⟩,⟨Z1819,(R Z5266 u79 79),Z1819,Z1819⟩,⟨Z2574,Z6380,Z2574,Z2574⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3675,(R Z7166 u64 64),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u84 Z1238 84),Z4718,(R Z7765 u64 64),(R u84 Z1238 84)⟩,⟨Z1975,Z5542,Z1975,Z1975⟩,⟨Z2779,Z6540,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z570 16),Z3885,Z7324,(R u16 Z570 16)⟩,⟨Z1410,Z5002,Z1410,Z1410⟩,⟨Z2209,Z5964,Z2209,Z2209⟩,⟨Z2881,Z6723,Z2881,Z2881⟩⟩,⟨⟨(R Z904 u20 20),(R Z4202 u79 79),Z7522,(R Z904 u20 20)⟩,⟨(R u93 Z1534 93),Z5133,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6120,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6830,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3237,Z6857,(R u65 Z20 65)⟩,⟨(R u84 Z968 84),(R Z4240 u79 79),Z7559,(R u84 Z968 84)⟩,⟨Z1606,Z5182,Z1606,Z1606⟩,⟨(R u108 Z2466 108),Z6178,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3528,Z7058,(R Z189 u72 72)⟩,⟨Z1142,Z4512,Z7683,Z1142⟩,⟨(R u108 Z1853 108),(R Z5308 u79 79),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z3794,Z7232,Z465⟩,⟨Z1316,(R Z4925 u79 79),Z7805,Z1316⟩,⟨(R u103 Z2027 103),Z5645,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2815,Z6596,Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4088,Z7365,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1451,Z5045,Z1451,Z1451⟩,⟨(R u108 Z2273 108),Z6012,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u60 Z2950 60),Z6753,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3305,(R Z6882 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z1025 84),Z4332,Z7597,(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5224 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6232 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z282,Z3586,Z7097,Z282⟩,⟨Z1181,Z4554,Z7709,Z1181⟩,⟨(R u109 Z1906 109),Z5449,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z6472,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3827,Z7263,(R u106 Z504 106)⟩,⟨Z1354,Z4962,(R Z7839 u64 64),Z1354⟩,⟨(R u103 Z2061 103),Z5700,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2840,Z6656,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4130,Z7489,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1488 93),(R Z5068 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z6052,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3006 60),Z6777,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3335,(R Z6931 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z1041 84),Z4388,(R Z7631 u64 64),(R u84 Z1041 84)⟩,⟨Z1765,(R Z5248 u79 79),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6288,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3641,Z7140,(R u8 Z308 8)⟩,⟨(R u8 Z1211 8),Z4616,Z7742,(R u8 Z1211 8)⟩,⟨Z1957,Z5512,Z1957,Z1957⟩,⟨Z2764,Z6512,Z2764,Z2764⟩⟩,⟨⟨Z554,Z3873,Z7307,Z554⟩,⟨Z1390,Z4985,Z1390,Z1390⟩,⟨(R u106 Z2171 106),Z5813,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2867,(R Z6700 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4172,Z7508,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1506 29),Z5110,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨(R u60 Z3061 60),Z6813,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,Z6993,(R u65 Z117 65)⟩,⟨Z1108,Z4450,Z7654,Z1108⟩,⟨Z1825,(R Z5272 u79 79),Z1825,Z1825⟩,⟨(R u49 Z2578 49),Z6388,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3719,Z7178,(R u8 Z366 8)⟩,⟨(R Z1251 u72 72),(R Z4904 u79 79),Z7771,(R Z1251 u72 72)⟩,⟨(R u103 Z2007 103),Z5577,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2783,Z6552,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z577 16),Z4052,Z7340,(R u16 Z577 16)⟩,⟨Z1414,Z5008,Z1414,Z1414⟩,⟨(R Z2213 u44 44),Z5976,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2886,Z6731,Z2886,Z2886⟩⟩,⟨⟨Z908,(R Z4210 u79 79),Z7533,Z908⟩,⟨(R u29 Z1554 29),Z5142,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),Z6132,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3181 u64 64),(R Z6838 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3258,Z6861,(R u65 Z24 65)⟩,⟨Z979,(R Z4250 u79 79),Z7567,Z979⟩,⟨Z1641,Z5188,Z1641,Z1641⟩,⟨(R u108 Z2478 108),Z6192,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3538,Z7082,(R u65 Z227 65)⟩,⟨Z1147,Z4519,Z7688,Z1147⟩,⟨Z1857,Z5422,Z1857,Z1857⟩,⟨(R u60 Z2633 60),Z6444,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z484 u42 42),Z3810,Z7240,(R Z484 u42 42)⟩,⟨Z1327,(R Z4931 u79 79),Z7809,Z1327⟩,⟨Z2042,Z5658,Z2042,Z2042⟩,⟨(R u103 Z2819 103),Z6608,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z671,Z4104,Z7372,Z671⟩,⟨(R u29 Z1468 29),Z5050,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6020,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z2979,Z6758,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3312 u124 124),Z6893,(R u1 Z42 1)⟩,⟨(R u84 Z1029 84),Z4347,Z7606,(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5230 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6246,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3595,Z7110,Z292⟩,⟨Z1193,Z4572,Z7724,Z1193⟩,⟨Z1936,Z5464,Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z6480,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z518,Z3831,Z7269,Z518⟩,⟨Z1358,Z4967,Z7844,Z1358⟩,⟨Z2070,Z5716,Z2070,Z2070⟩,⟨Z2846,(R Z6670 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z783 16),Z4138,Z7493,(R u16 Z783 16)⟩,⟨(R u93 Z1492 93),Z5088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6060,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,Z6796,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,Z6956,(R u1 Z89 1)⟩,⟨(R u29 Z1056 29),Z4408,Z7638,(R u29 Z1056 29)⟩,⟨(R Z1791 u39 39),(R Z5254 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2551 113),Z6352,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3649,Z7147,(R u8 Z354 8)⟩,⟨(R u8 Z1221 8),Z4691,Z7746,(R u8 Z1221 8)⟩,⟨Z1963,Z5522,Z1963,Z1963⟩,⟨Z2771,Z6524,Z2771,Z2771⟩⟩,⟨⟨(R Z561 u79 79),Z3877,Z7311,(R Z561 u79 79)⟩,⟨Z1395,Z4990,Z1395,Z1395⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5864,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2872,(R Z6710 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4184,Z7512,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),Z5115,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6094,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6819,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7012,(R u65 Z127 65)⟩,⟨Z1117,Z4466,Z7661,Z1117⟩,⟨Z1834,(R Z5279 u79 79),Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z6400 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3737,Z7183,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u29 Z1261 29),Z4909,(R Z7775 u64 64),(R u29 Z1261 29)⟩,⟨(R u103 Z2011 103),Z5583,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2787,Z6564,Z2787,Z2787⟩⟩,⟨⟨Z593,Z4062,Z7345,Z593⟩,⟨(R u60 Z1423 60),Z5015,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2220 108),Z5984,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2891,Z6736,Z2891,Z2891⟩⟩,⟨⟨(R u84 Z923 84),(R Z4214 u79 79),Z7537,(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),Z5147,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6140,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3196,Z6843,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3263,Z6872,(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),Z4315,Z7576,(R u84 Z1017 84)⟩,⟨(R Z1653 u80 80),(R Z5211 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2506 113),Z6200,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3563,Z7086,Z247⟩,⟨Z1158,Z4535,(R Z7696 u64 64),Z1158⟩,⟨(R u108 Z1861 108),Z5430,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2651 u20 20),Z6452,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u106 Z492 106),Z3817,Z7248,(R u106 Z492 106)⟩,⟨Z1336,(R Z4936 u79 79),Z7813,Z1336⟩,⟨(R u8 Z2046 8),Z5666,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2823 103),Z6616,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z718 u80 80),Z4114,(R Z7376 u64 64),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5058 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),(R Z6028 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2991 106),Z6766,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3316 u124 124),Z6911,(R u65 Z62 65)⟩,⟨(R u84 Z1033 84),Z4362,(R Z7611 u64 64),(R u84 Z1033 84)⟩,⟨Z1725,(R Z5235 u79 79),Z1725,Z1725⟩,⟨(R u49 Z2523 49),Z6260,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3615,Z7120,(R Z296 u72 72)⟩,⟨Z1198,Z4587,Z7730,Z1198⟩,⟨Z1945,Z5476,Z1945,Z1945⟩,⟨Z2738,Z6486,Z2738,Z2738⟩⟩,⟨⟨Z531,Z3859,Z7280,Z531⟩,⟨Z1369,Z4974,(R Z7848 u64 64),Z1369⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5742,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2853,Z6678,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z787 16),Z4148,Z7499,(R u16 Z787 16)⟩,⟨(R u93 Z1496 93),Z5097,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6068,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3046 u124 124),Z6801,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3422,Z6974,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4426,(R Z7642 u64 64),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),(R Z5259 u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),Z6366,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3654,Z7158,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1231,Z4704,(R Z7758 u64 64),Z1231⟩,⟨Z1969,Z5531,Z1969,Z1969⟩,⟨Z2775,(R Z6532 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z565,Z3881,Z7318,Z565⟩,⟨Z1406,Z4997,Z1406,Z1406⟩,⟨(R u106 Z2180 106),Z5956,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2876,Z6715,Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4195 u79 79),Z7517,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5123,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6102,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6825,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z7028,Z141⟩,⟨Z1124,Z4474,Z7665,Z1124⟩,⟨Z1845,(R Z5284 u79 79),Z1845,Z1845⟩,⟨(R u113 Z2602 113),Z6410,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3762,Z7206,Z406⟩,⟨(R u93 Z1292 93),Z4915,(R Z7786 u64 64),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),Z5596,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2794,Z6572,Z2794,Z2794⟩⟩,⟨⟨(R u108 Z601 108),Z4070,(R Z7352 u64 64),(R u108 Z601 108)⟩,⟨(R Z1434 u20 20),Z5020,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u108 Z2225 108),Z5992,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2916,Z6743,Z2916,Z2916⟩⟩,⟨⟨Z936,(R Z4220 u79 79),Z7542,Z936⟩,⟨(R u29 Z1568 29),Z5153,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z6154,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3207,(R Z6847 u64 64),Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3233 u64 64),Z6853,(R u1 Z5 1)⟩,⟨(R Z960 u20 20),(R Z4236 u79 79),Z7553,(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),Z5163,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3505,(R Z7052 u64 64),(R u84 Z181 84)⟩,⟨Z1135,Z4498,Z7679,Z1135⟩,⟨Z1850,(R Z5303 u79 79),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6426,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,Z7228,(R u65 Z447 65)⟩,⟨Z1309,(R Z4922 u79 79),(R Z7795 u64 64),Z1309⟩,⟨(R u103 Z2024 103),Z5620,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2810 u39 39),Z6586,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4080,(R Z7361 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1445,Z5028,Z1445,Z1445⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6006,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z2942,Z6748,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3299,(R Z6877 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z1022 84),Z4326,Z7592,(R u84 Z1022 84)⟩,⟨(R Z1658 u80 80),(R Z5220 u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2511 113),Z6222,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3575,Z7093,(R u8 Z263 8)⟩,⟨Z1172,Z4547,Z7706,Z1172⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨(R u84 Z2673 84),Z6462,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u106 Z501 106),Z3824,Z7257,(R u106 Z501 106)⟩,⟨Z1348,Z4957,Z7834,Z1348⟩,⟨(R u103 Z2057 103),Z5693,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2832 103),(R Z6626 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4122 u79 79),(R Z7391 u64 64),(R u16 Z729 16)⟩,⟨(R u93 Z1485 93),(R Z5063 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6046,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3003 60),Z6773,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,Z6923,(R u65 Z67 65)⟩,⟨(R u84 Z1038 84),Z4375,(R Z7626 u64 64),(R u84 Z1038 84)⟩,⟨(R u106 Z1749 106),(R Z5243 u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2528 49),Z6280,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3632,(R Z7136 u64 64),(R u8 Z302 8)⟩,⟨Z1205,Z4608,Z7738,Z1205⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨Z2757,Z6500,Z2757,Z2757⟩⟩,⟨⟨Z542,Z3864,(R Z7286 u64 64),Z542⟩,⟨Z1382,Z4980,Z1382,Z1382⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5757,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z2864 u64 64),(R Z6688 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4167,Z7504,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1502 29),Z5105,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6081,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,Z6809,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,Z6984,(R u1 Z104 1)⟩,⟨Z1101,Z4446,Z7650,Z1101⟩,⟨Z1821,(R Z5267 u79 79),Z1821,Z1821⟩,⟨Z2575,Z6382,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z363 8),Z3677,(R Z7169 u64 64),(R u8 Z363 8)⟩,⟨(R u84 Z1240 84),Z4719,(R Z7767 u64 64),(R u84 Z1240 84)⟩,⟨Z1976,Z5550,Z1976,Z1976⟩,⟨Z2780,Z6546,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z571 16),Z3886,(R Z7331 u64 64),(R u16 Z571 16)⟩,⟨Z1411,Z5003,Z1411,Z1411⟩,⟨(R Z2210 u44 44),Z5966,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2883,Z6725,Z2883,Z2883⟩⟩,⟨⟨(R Z905 u20 20),(R Z4203 u79 79),Z7523,(R Z905 u20 20)⟩,⟨(R u93 Z1535 93),Z5137,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6122,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6831,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3242,Z6858,(R u65 Z21 65)⟩,⟨(R u84 Z969 84),(R Z4246 u79 79),(R Z7560 u64 64),(R u84 Z969 84)⟩,⟨(R u16 Z1623 16),Z5183,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u108 Z2467 108),Z6184,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z194,Z3530,Z7059,Z194⟩,⟨Z1143,Z4514,(R Z7684 u64 64),Z1143⟩,⟨Z1854,(R Z5312 u79 79),Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6434,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3795,Z7233,Z471⟩,⟨Z1321,(R Z4926 u79 79),Z7806,Z1321⟩,⟨(R u103 Z2028 103),Z5648,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2816 103),(R Z6598 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4099,Z7368,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1453 84),Z5046,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2275 108),Z6014,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u60 Z2959 60),Z6754,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3306,(R Z6883 u64 64),(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),Z4334,Z7600,(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5225 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6238,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3589,Z7098,Z283⟩,⟨Z1182,Z4556,Z7710,Z1182⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5452,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z6474,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3828,(R Z7264 u64 64),(R u106 Z505 106)⟩,⟨Z1355,Z4964,(R Z7841 u64 64),Z1355⟩,⟨(R u103 Z2062 103),Z5701,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2841,Z6660,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z780 16),Z4132,Z7490,(R u16 Z780 16)⟩,⟨(R u93 Z1489 93),(R Z5069 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6054,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3009 60),(R Z6778 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,Z6947,(R u65 Z71 65)⟩,⟨Z1042,Z4402,Z7633,Z1042⟩,⟨(R Z1786 u39 39),(R Z5249 u79 79),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2532 49),(R Z6290 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3642,Z7143,(R u103 Z342 103)⟩,⟨(R u8 Z1215 8),Z4679,Z7743,(R u8 Z1215 8)⟩,⟨Z1960,Z5516,Z1960,Z1960⟩,⟨Z2768,Z6514,Z2768,Z2768⟩⟩,⟨⟨Z558,Z3874,Z7308,Z558⟩,⟨Z1391,Z4986,Z1391,Z1391⟩,⟨(R u106 Z2172 106),Z5816,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2868,Z6704,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4174,Z7509,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1507 29),Z5111,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z6088,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3067 60),Z6815,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z7001,(R u65 Z118 65)⟩,⟨Z1111,Z4452,Z7655,Z1111⟩,⟨Z1828,(R Z5273 u79 79),Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6390,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3722,Z7179,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1254,Z4906,Z7772,Z1254⟩,⟨(R u103 Z2008 103),Z5579,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2784,Z6554,Z2784,Z2784⟩⟩,⟨⟨Z579,(R Z4054 u79 79),Z7341,Z579⟩,⟨Z1416,Z5010,Z1416,Z1416⟩,⟨(R Z2214 u44 44),Z5978,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2888,Z6732,Z2888,Z2888⟩⟩,⟨⟨(R u84 Z920 84),(R Z4211 u79 79),Z7534,(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),Z5143,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6134,Z2382,Z2382⟩,⟨(R Z3182 u64 64),Z6839,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3259,(R Z6862 u64 64),(R u65 Z25 65)⟩,⟨Z980,(R Z4251 u79 79),Z7570,Z980⟩,⟨Z1645,Z5189,Z1645,Z1645⟩,⟨(R Z2485 u80 80),Z6194,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,Z7083,(R u65 Z232 65)⟩,⟨Z1148,Z4520,Z7689,Z1148⟩,⟨(R u108 Z1858 108),Z5426,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u60 Z2639 60),(R Z6448 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z486,Z3811,Z7242,Z486⟩,⟨Z1329,(R Z4932 u79 79),Z7810,Z1329⟩,⟨(R u8 Z2043 8),Z5659,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2820,Z6610,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z682 16),Z4106,Z7373,(R u16 Z682 16)⟩,⟨(R u29 Z1469 29),Z5052,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6022,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u106 Z2982 106),Z6759,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3313 u124 124),Z6896,(R u1 Z43 1)⟩,⟨(R u84 Z1030 84),Z4350,Z7607,(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5231 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6248,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,Z3596,Z7114,Z293⟩,⟨Z1195,Z4576,Z7725,Z1195⟩,⟨Z1937,Z5469,Z1937,Z1937⟩,⟨Z2731,Z6482,Z2731,Z2731⟩⟩,⟨⟨Z519,Z3837,Z7270,Z519⟩,⟨Z1359,Z4968,(R Z7845 u64 64),Z1359⟩,⟨(R Z2082 u72 72),Z5720,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2847,(R Z6672 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z784 16),Z4142,Z7495,(R u16 Z784 16)⟩,⟨(R u93 Z1493 93),Z5089,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6062,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,Z6797,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3359,Z6963,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4414,Z7639,(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),(R Z5256 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2552 113),Z6354,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3651,Z7149,(R u16 (R u8 Z355 8) 16)⟩,⟨(R Z1223 u20 20),Z4694,(R Z7747 u64 64),(R Z1223 u20 20)⟩,⟨Z1966,Z5526,Z1966,Z1966⟩,⟨Z2772,Z6525,Z2772,Z2772⟩⟩,⟨⟨Z562,Z3878,Z7312,Z562⟩,⟨Z1396,Z4991,Z1396,Z1396⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5868,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z2873,(R Z6712 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4186,Z7513,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z5116,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6096,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6820,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,Z7013,(R u65 Z128 65)⟩,⟨Z1118,Z4467,Z7662,Z1118⟩,⟨Z1837,(R Z5280 u79 79),Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6402,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3738,(R Z7187 u64 64),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1281 93),Z4910,Z7782,(R u93 Z1281 93)⟩,⟨(R u103 Z2012 103),Z5587,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2789,(R Z6566 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z594,Z4063,Z7347,Z594⟩,⟨(R u60 Z1426 60),Z5016,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2221 108),Z5986,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2892,Z6738,Z2892,Z2892⟩⟩,⟨⟨(R u84 Z924 84),(R Z4215 u79 79),(R Z7538 u64 64),(R u84 Z924 84)⟩,⟨(R u29 Z1565 29),Z5148,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z6146,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3199,Z6844,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3292,(R Z6873 u64 64),(R u65 Z29 65)⟩,⟨(R u84 Z1018 84),Z4316,(R Z7577 u64 64),(R u84 Z1018 84)⟩,⟨Z1654,(R Z5212 u79 79),Z1654,Z1654⟩,⟨(R u113 Z2507 113),Z6202,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3564,Z7087,(R u8 Z249 8)⟩,⟨Z1161,Z4536,Z7697,Z1161⟩,⟨(R u108 Z1862 108),Z5433,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2661 84),Z6454,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z496,Z3818,Z7249,Z496⟩,⟨Z1341,Z4952,Z7815,Z1341⟩,⟨Z2047,Z5671,Z2047,Z2047⟩,⟨(R u103 Z2827 103),Z6618,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z719 u80 80),Z4115,Z7383,(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5059 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6030,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2992 106),Z6768,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z6912,(R u65 Z63 65)⟩,⟨(R u84 Z1034 84),Z4364,Z7618,(R u84 Z1034 84)⟩,⟨(R Z1733 u42 42),(R Z5236 u79 79),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2524 49),Z6262,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3616,Z7124,(R Z297 u72 72)⟩,⟨Z1199,Z4588,(R Z7731 u64 64),Z1199⟩,⟨Z1946,Z5477,Z1946,Z1946⟩,⟨Z2748,Z6488,Z2748,Z2748⟩⟩,⟨⟨Z533,Z3860,Z7281,Z533⟩,⟨Z1370,Z4975,Z7849,Z1370⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5743,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2856,Z6680,Z2856,Z2856⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4152,(R Z7500 u64 64),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1497 93),Z5098,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6070,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u124 124),Z6802,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,Z6977,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4427,Z7643,(R u93 Z1083 93)⟩,⟨(R u103 Z1810 103),(R Z5262 u79 79),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2556 113),Z6368,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3656,(R Z7162 u64 64),(R u8 Z359 8)⟩,⟨(R u84 Z1232 84),Z4706,Z7760,(R u84 Z1232 84)⟩,⟨Z1971,Z5532,Z1971,Z1971⟩,⟨Z2776,Z6534,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z566 16),Z3882,(R Z7319 u64 64),(R u16 Z566 16)⟩,⟨Z1407,Z4998,Z1407,Z1407⟩,⟨(R u106 Z2182 106),Z5958,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2877,Z6719,Z2877,Z2877⟩⟩,⟨⟨Z883,(R Z4196 u79 79),Z7518,Z883⟩,⟨(R u93 Z1531 93),Z5127,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6108,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6827,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3498,Z7029,(R u8 Z159 8)⟩,⟨Z1128,Z4476,(R Z7666 u64 64),Z1128⟩,⟨(R u108 Z1846 108),(R Z5298 u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2603 113),Z6412,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,Z7207,(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z4916,Z7788,(R u93 Z1293 93)⟩,⟨(R u103 Z2019 103),Z5597,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,Z6578,Z2796,Z2796⟩⟩,⟨⟨Z605,Z4071,Z7353,Z605⟩,⟨Z1440,Z5023,Z1440,Z1440⟩,⟨Z2229,Z5994,Z2229,Z2229⟩,⟨(R u113 Z2921 113),Z6744,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z953,(R Z4231 u79 79),Z7543,Z953⟩,⟨(R u29 Z1569 29),Z5156,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6156,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3208,Z6848,Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3234 u64 64),Z6854,(R u1 Z18 1)⟩,⟨Z962,(R Z4238 u79 79),(R Z7556 u64 64),Z962⟩,⟨(R u93 Z1592 93),Z5164,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,Z6170,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z183 84),Z3506,Z7054,(R u84 Z183 84)⟩,⟨Z1137,Z4506,Z7680,Z1137⟩,⟨Z1851,(R Z5305 u79 79),Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z6428,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3774,Z7229,Z455⟩,⟨Z1310,(R Z4923 u79 79),(R Z7796 u64 64),Z1310⟩,⟨(R u103 Z2025 103),Z5621,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2812 u39 39),Z6588,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4084,Z7362,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1447 84),Z5042,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6008,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z2946,Z6750,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3300,Z6878,Z35⟩,⟨(R u84 Z1023 84),Z4327,Z7593,(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5221 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6224,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3581,(R Z7094 u64 64),Z267⟩,⟨Z1178,Z4551,Z7707,Z1178⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5442,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2675 u124 124),Z6464,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z502,Z3825,Z7259,Z502⟩,⟨Z1349,Z4960,Z7835,Z1349⟩,⟨(R u103 Z2058 103),Z5694,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2833 103),(R Z6628 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z750,(R Z4123 u79 79),(R Z7394 u64 64),Z750⟩,⟨(R u93 Z1486 93),(R Z5064 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z6048,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3004 60),Z6774,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,Z6924,(R u65 Z68 65)⟩,⟨(R u84 Z1039 84),Z4378,(R Z7629 u64 64),(R u84 Z1039 84)⟩,⟨Z1751,(R Z5246 u79 79),Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6284,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3633,Z7137,(R u8 Z303 8)⟩,⟨(R u8 Z1209 8),Z4614,Z7739,(R u8 Z1209 8)⟩,⟨Z1954,Z5505,Z1954,Z1954⟩,⟨Z2762,Z6502,Z2762,Z2762⟩⟩,⟨⟨Z546,Z3866,(R Z7291 u64 64),Z546⟩,⟨Z1383,Z4981,Z1383,Z1383⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5807,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z2865 u64 64),Z6692,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u16 Z793 16),Z4170,Z7506,(R u16 Z793 16)⟩,⟨(R u29 Z1504 29),Z5106,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z6082,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3054 60),Z6810,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z6987,(R u65 Z115 65)⟩,⟨Z1102,Z4447,(R Z7651 u64 64),Z1102⟩,⟨Z1822,(R Z5268 u79 79),Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6384,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3716,(R Z7171 u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1242,Z4730,(R Z7768 u64 64),Z1242⟩,⟨(R u103 Z2004 103),Z5554,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2781,Z6548,Z2781,Z2781⟩⟩,⟨⟨Z573,Z4050,Z7332,Z573⟩,⟨Z1412,Z5006,Z1412,Z1412⟩,⟨(R Z2211 u44 44),Z5968,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2884,Z6726,Z2884,Z2884⟩⟩,⟨⟨(R Z906 u20 20),(R Z4206 u79 79),(R Z7530 u64 64),(R Z906 u20 20)⟩,⟨(R u93 Z1536 93),Z5138,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),Z6128,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,Z6833,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3245,Z6859,(R u65 Z22 65)⟩,⟨(R u84 Z970 84),(R Z4247 u79 79),(R Z7565 u64 64),(R u84 Z970 84)⟩,⟨(R Z1628 u64 64),Z5185,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u108 Z2472 108),Z6186,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3531,Z7060,(R u65 Z221 65)⟩,⟨Z1144,Z4515,Z7685,Z1144⟩,⟨(R u108 Z1855 108),Z5418,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2626,Z6436,Z2626,Z2626⟩⟩,⟨⟨(R Z481 u42 42),Z3799,Z7235,(R Z481 u42 42)⟩,⟨Z1322,(R Z4927 u79 79),(R Z7807 u64 64),Z1322⟩,⟨(R u103 Z2029 103),Z5653,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2817,(R Z6600 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4101,(R Z7369 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1456 84),Z5047,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2277 108),Z6016,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u60 Z2961 60),Z6755,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3310,Z6887,(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),Z4335,Z7601,(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5226 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6240,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3591,(R Z7106 u64 64),Z290⟩,⟨Z1184,Z4567,(R Z7711 u64 64),Z1184⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5459,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),Z6476,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z506,Z3829,Z7266,Z506⟩,⟨Z1356,Z4965,(R Z7842 u64 64),Z1356⟩,⟨(R u103 Z2064 103),Z5704,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2843,Z6664,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z781 16),Z4134,Z7491,(R u16 Z781 16)⟩,⟨(R u93 Z1490 93),(R Z5071 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6056,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6793,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z87,Z3351,Z6948,Z87⟩,⟨(R u29 Z1044 29),Z4406,Z7634,(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),(R Z5252 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),(R Z6292 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3644,(R Z7144 u64 64),(R u103 Z345 103)⟩,⟨Z1216,Z4686,Z7744,Z1216⟩,⟨Z1961,Z5520,Z1961,Z1961⟩,⟨Z2769,Z6516,Z2769,Z2769⟩⟩,⟨⟨(R Z559 u79 79),Z3875,Z7309,(R Z559 u79 79)⟩,⟨Z1393,Z4987,Z1393,Z1393⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5856,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2869,(R Z6706 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z800 16),Z4176,Z7510,(R u16 Z800 16)⟩,⟨(R u29 Z1508 29),Z5113,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z6090,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z6817 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,Z7010,(R u65 Z125 65)⟩,⟨Z1114,Z4454,Z7658,Z1114⟩,⟨Z1830,(R Z5275 u79 79),Z1830,Z1830⟩,⟨(R u49 Z2586 49),Z6392,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3724,Z7180,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u29 Z1255 29),Z4907,Z7773,(R u29 Z1255 29)⟩,⟨(R u103 Z2009 103),Z5580,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2785,Z6556,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z582 16),(R Z4055 u79 79),(R Z7342 u64 64),(R u16 Z582 16)⟩,⟨(R u60 Z1417 60),Z5011,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2217 108),Z5980,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2889,Z6734,Z2889,Z2889⟩⟩,⟨⟨(R u84 Z921 84),(R Z4212 u79 79),Z7535,(R u84 Z921 84)⟩,⟨(R u29 Z1556 29),Z5144,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6136,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,Z6840,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3260,Z6869,(R u65 Z26 65)⟩,⟨Z988,(R Z4252 u79 79),Z7573,Z988⟩,⟨Z1647,(R Z5208 u79 79),Z1647,Z1647⟩,⟨(R u49 Z2491 49),Z6196,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3545,Z7084,(R u65 Z233 65)⟩,⟨Z1154,Z4531,Z7691,Z1154⟩,⟨(R u108 Z1859 108),Z5427,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u60 Z2642 60),Z6450,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z488,Z3813,Z7243,Z488⟩,⟨Z1330,(R Z4933 u79 79),(R Z7811 u64 64),Z1330⟩,⟨Z2044,Z5661,Z2044,Z2044⟩,⟨(R u103 Z2821 103),Z6612,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z696,Z4107,Z7374,Z696⟩,⟨(R u29 Z1470 29),Z5053,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2286 108),Z6024,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u106 Z2989 106),Z6760,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3314,Z6901,(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),Z4354,Z7609,(R u84 Z1031 84)⟩,⟨Z1712,(R Z5233 u79 79),Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6252,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3613,Z7116,(R Z294 u72 72)⟩,⟨Z1196,Z4584,(R Z7726 u64 64),Z1196⟩,⟨Z1940,Z5472,Z1940,Z1940⟩,⟨Z2734,Z6484,Z2734,Z2734⟩⟩,⟨⟨Z522,Z3854,(R Z7271 u64 64),Z522⟩,⟨Z1360,Z4969,Z7846,Z1360⟩,⟨Z2083,Z5721,Z2083,Z2083⟩,⟨Z2850,Z6674,Z2850,Z2850⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4146,Z7497,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1494 93),Z5093,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6064,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,Z6798,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,Z6966,(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4418,Z7640,(R u93 Z1076 93)⟩,⟨(R u103 Z1798 103),(R Z5257 u79 79),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2553 113),Z6356,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3652,Z7150,(R u8 Z356 8)⟩,⟨(R u84 Z1228 84),Z4696,Z7754,(R u84 Z1228 84)⟩,⟨Z1967,Z5527,Z1967,Z1967⟩,⟨Z2773,Z6528,Z2773,Z2773⟩⟩,⟨⟨(R Z563 u79 79),Z3879,Z7314,(R Z563 u79 79)⟩,⟨Z1401,Z4992,Z1401,Z1401⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5871,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z2874,Z6713,Z2874,Z2874⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4187,Z7514,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z5118,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),(R Z6098 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6821,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R Z7015 u64 64),(R u65 Z129 65)⟩,⟨Z1119,Z4468,Z7663,Z1119⟩,⟨(R Z1839 u44 44),(R Z5281 u79 79),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2590 49),Z6404,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3756,Z7203,(R u8 Z372 8)⟩,⟨(R u93 Z1286 93),Z4911,Z7784,(R u93 Z1286 93)⟩,⟨(R u103 Z2013 103),Z5593,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2791,(R Z6568 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z599,Z4065,Z7348,Z599⟩,⟨(R u60 Z1429 60),Z5017,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2223 108),Z5988,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2893,Z6739,Z2893,Z2893⟩⟩,⟨⟨Z927,(R Z4216 u79 79),Z7540,Z927⟩,⟨(R u29 Z1566 29),Z5151,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z6148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3205,Z6845,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3293,Z6874,(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),Z4318,Z7580,(R u84 Z1019 84)⟩,⟨(R Z1655 u80 80),(R Z5213 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),Z6212,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3566,Z7089,(R u8 Z251 8)⟩,⟨Z1167,Z4538,Z7699,Z1167⟩,⟨Z1863,Z5434,Z1863,Z1863⟩,⟨(R u84 Z2664 84),Z6456,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z497,Z3820,Z7251,Z497⟩,⟨Z1343,Z4953,(R Z7816 u64 64),Z1343⟩,⟨(R u8 Z2048 8),Z5674,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2828,Z6620,Z2828,Z2828⟩⟩,⟨⟨(R Z720 u80 80),Z4116,Z7386,(R Z720 u80 80)⟩,⟨(R u29 Z1478 29),(R Z5060 u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2994 u124 124),Z6769,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R Z6916 u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z1035 84),Z4366,(R Z7622 u64 64),(R u84 Z1035 84)⟩,⟨Z1735,(R Z5237 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6264,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z298,Z3617,(R Z7127 u64 64),Z298⟩,⟨Z1200,Z4604,Z7733,Z1200⟩,⟨Z1947,Z5479,Z1947,Z1947⟩,⟨Z2749,(R Z6490 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z534,Z3861,(R Z7282 u64 64),Z534⟩,⟨Z1374,Z4977,(R Z7852 u64 64),Z1374⟩,⟨(R u109 Z2121 109),Z5745,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,Z6682,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z789 16),Z4154,Z7501,(R u16 Z789 16)⟩,⟨(R u93 Z1498 93),Z5101,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6072,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3048 u124 124),Z6803,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3439,Z6979,(R u1 Z101 1)⟩,⟨Z1091,Z4432,Z7644,Z1091⟩,⟨Z1815,(R Z5263 u79 79),Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6370,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3658,Z7164,(R u8 Z360 8)⟩,⟨(R u84 Z1234 84),Z4714,Z7761,(R u84 Z1234 84)⟩,⟨Z1972,Z5537,Z1972,Z1972⟩,⟨Z2777,Z6536,Z2777,Z2777⟩⟩,⟨⟨Z567,Z3883,Z7320,Z567⟩,⟨Z1408,Z5000,Z1408,Z1408⟩,⟨(R u106 Z2187 106),Z5960,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2878,Z6720,Z2878,Z2878⟩⟩,⟨⟨Z900,(R Z4198 u79 79),Z7520,Z900⟩,⟨(R u93 Z1532 93),Z5128,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6114,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6828 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3500,(R Z7030 u64 64),(R Z165 u20 20)⟩,⟨Z1131,Z4491,Z7673,Z1131⟩,⟨Z1847,(R Z5299 u79 79),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6416,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,Z7209,(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),Z4917,Z7789,(R u93 Z1299 93)⟩,⟨(R u103 Z2021 103),Z5603,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2805,Z6580,Z2805,Z2805⟩⟩,⟨⟨(R u108 Z606 108),Z4074,Z7354,(R u108 Z606 108)⟩,⟨(R u84 Z1441 84),Z5024,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2230,Z5996,Z2230,Z2230⟩,⟨(R u113 Z2928 113),Z6745,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4233 u79 79),Z7544,(R Z957 u20 20)⟩,⟨(R u93 Z1580 93),Z5159,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),Z6160,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3209,Z6850,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3235 u64 64),(R Z6855 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z967 84),(R Z4239 u79 79),Z7558,(R u84 Z967 84)⟩,⟨(R u93 Z1594 93),Z5178,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6172,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z187 84),Z3527,Z7056,(R u84 Z187 84)⟩,⟨Z1140,Z4510,(R Z7681 u64 64),Z1140⟩,⟨(R u108 Z1852 108),(R Z5306 u79 79),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2615 113),Z6430,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3793,Z7230,Z459⟩,⟨Z1311,(R Z4924 u79 79),Z7803,Z1311⟩,⟨(R u103 Z2026 103),Z5623,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2813 u39 39),Z6592,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4087,Z7364,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1450 84),Z5043,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6010,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u60 Z2947 60),Z6751,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3304,Z6879,(R u1 Z36 1)⟩,⟨(R u84 Z1024 84),Z4328,(R Z7596 u64 64),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5223 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6228,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3585,Z7095,Z281⟩,⟨Z1180,Z4552,Z7708,Z1180⟩,⟨(R u109 Z1905 109),Z5445,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z6470,Z2681,Z2681⟩⟩,⟨⟨(R u106 Z503 106),Z3826,Z7260,(R u106 Z503 106)⟩,⟨Z1353,Z4961,(R Z7836 u64 64),Z1353⟩,⟨(R u103 Z2059 103),Z5697,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2835,Z6654,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z778 16),(R Z4124 u79 79),(R Z7397 u64 64),(R u16 Z778 16)⟩,⟨(R u93 Z1487 93),(R Z5067 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z6050,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3005 60),Z6775,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,Z6930,(R u65 Z69 65)⟩,⟨(R u84 Z1040 84),Z4384,Z7630,(R u84 Z1040 84)⟩,⟨Z1761,(R Z5247 u79 79),Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6286,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3639,Z7139,(R u8 Z306 8)⟩,⟨Z1210,Z4615,(R Z7740 u64 64),Z1210⟩,⟨Z1956,Z5508,Z1956,Z1956⟩,⟨Z2763,Z6504,Z2763,Z2763⟩⟩,⟨⟨Z548,Z3868,(R Z7292 u64 64),Z548⟩,⟨Z1388,Z4982,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5809,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z2866 u64 64),Z6696,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4171,Z7507,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1505 29),Z5109,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z6084,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3056 60),Z6812,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R Z6991 u64 64),(R u65 Z116 65)⟩,⟨Z1107,Z4448,Z7652,Z1107⟩,⟨Z1824,(R Z5271 u79 79),Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z6386,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3718,Z7176,(R u8 Z365 8)⟩,⟨(R u84 Z1245 84),Z4731,Z7770,(R u84 Z1245 84)⟩,⟨(R u103 Z2006 103),Z5555,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2782,Z6550,Z2782,Z2782⟩⟩,⟨⟨(R u16 Z576 16),Z4051,Z7335,(R u16 Z576 16)⟩,⟨Z1413,Z5007,Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z5974,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2885,(R Z6730 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R Z907 u20 20),(R Z4207 u79 79),Z7531,(R Z907 u20 20)⟩,⟨Z1553,Z5139,Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6130,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3180 u64 64),Z6834,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3246,Z6860,(R u65 Z23 65)⟩,⟨(R u84 Z972 84),(R Z4248 u79 79),(R Z7566 u64 64),(R u84 Z972 84)⟩,⟨Z1639,Z5186,Z1639,Z1639⟩,⟨(R u108 Z2473 108),Z6188,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,Z7066,(R u65 Z226 65)⟩,⟨Z1145,Z4518,(R Z7686 u64 64),Z1145⟩,⟨Z1856,Z5420,Z1856,Z1856⟩,⟨Z2628,Z6440,Z2628,Z2628⟩⟩,⟨⟨(R Z483 u42 42),Z3800,(R Z7237 u64 64),(R Z483 u42 42)⟩,⟨Z1323,(R Z4928 u79 79),Z7808,Z1323⟩,⟨Z2030,Z5657,Z2030,Z2030⟩,⟨Z2818,Z6606,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4103,Z7371,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u124 124),Z5049,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6018,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u106 Z2978 106),Z6756,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3311 u124 124),Z6889,(R u1 Z41 1)⟩,⟨(R u84 Z1028 84),Z4336,(R Z7604 u64 64),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5229 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6244,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,Z3594,Z7107,Z291⟩,⟨Z1191,Z4568,(R Z7722 u64 64),Z1191⟩,⟨Z1924,Z5460,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6478,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3830,Z7267,Z512⟩,⟨Z1357,Z4966,Z7843,Z1357⟩,⟨Z2068,Z5712,Z2068,Z2068⟩,⟨Z2844,Z6668,Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4136,Z7492,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1491 93),(R Z5072 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6058,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,Z6794,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z6951,Z88⟩,⟨(R u29 Z1051 29),Z4407,Z7635,(R u29 Z1051 29)⟩,⟨Z1789,(R Z5253 u79 79),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z6350,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3647,Z7146,(R (R Z347 u72 72) u79 79)⟩,⟨(R u8 Z1217 8),Z4687,Z7745,(R u8 Z1217 8)⟩,⟨Z1962,Z5521,Z1962,Z1962⟩,⟨Z2770,Z6520,Z2770,Z2770⟩⟩,⟨⟨(R Z560 u79 79),Z3876,Z7310,(R Z560 u79 79)⟩,⟨Z1394,Z4989,Z1394,Z1394⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5859,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2871,(R Z6708 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4182,(R Z7511 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),Z5114,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z6092,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6818,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7011,(R u65 Z126 65)⟩,⟨Z1116,Z4462,(R Z7659 u64 64),Z1116⟩,⟨Z1831,(R Z5276 u79 79),Z1831,Z1831⟩,⟨(R u49 Z2587 49),Z6396,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3735,Z7182,(R u8 Z369 8)⟩,⟨(R u29 Z1260 29),Z4908,Z7774,(R u29 Z1260 29)⟩,⟨(R u103 Z2010 103),Z5582,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2786,Z6560,Z2786,Z2786⟩⟩,⟨⟨(R Z589 u44 44),(R Z4056 u79 79),Z7344,(R Z589 u44 44)⟩,⟨(R u60 Z1420 60),Z5012,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2218 108),Z5982,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2890,Z6735,Z2890,Z2890⟩⟩,⟨⟨(R u84 Z922 84),(R Z4213 u79 79),Z7536,(R u84 Z922 84)⟩,⟨(R u29 Z1557 29),Z5146,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6138,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3195,Z6842,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3261,Z6871,(R u65 Z27 65)⟩,⟨(R u84 Z1016 84),Z4314,Z7575,(R u84 Z1016 84)⟩,⟨Z1650,(R Z5210 u79 79),Z1650,Z1650⟩,⟨(R u49 Z2505 49),Z6198,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3547,Z7085,Z244⟩,⟨Z1155,Z4534,Z7692,Z1155⟩,⟨Z1860,Z5429,Z1860,Z1860⟩,⟨(R u60 Z2645 60),Z6451,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z491,Z3816,(R Z7247 u64 64),Z491⟩,⟨Z1333,(R Z4935 u79 79),Z7812,Z1333⟩,⟨(R u8 Z2045 8),Z5662,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2822,Z6614,Z2822,Z2822⟩⟩,⟨⟨Z714,Z4108,Z7375,Z714⟩,⟨(R u29 Z1473 29),Z5056,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z6026 u64 64),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z2990,(R Z6763 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3315 u124 124),Z6905,(R u1 Z45 1)⟩,⟨(R u84 Z1032 84),Z4356,Z7610,(R u84 Z1032 84)⟩,⟨Z1724,(R Z5234 u79 79),Z1724,Z1724⟩,⟨Z2522,Z6256,Z2522,Z2522⟩⟩,⟨⟨(R Z295 u72 72),Z3614,(R Z7117 u64 64),(R Z295 u72 72)⟩,⟨Z1197,Z4586,(R Z7729 u64 64),Z1197⟩,⟨Z1943,Z5475,Z1943,Z1943⟩,⟨Z2737,Z6485,Z2737,Z2737⟩⟩,⟨⟨Z525,Z3858,Z7278,Z525⟩,⟨Z1368,Z4973,(R Z7847 u64 64),Z1368⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5738,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2852,Z6676,Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4147,Z7498,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1495 93),Z5096,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6066,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,Z6800,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,Z6971,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4422,Z7641,(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),(R Z5258 u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),Z6362,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3653,(R Z7151 u64 64),(R u8 Z357 8)⟩,⟨Z1229,Z4702,Z7757,Z1229⟩,⟨Z1968,Z5528,Z1968,Z1968⟩,⟨Z2774,(R Z6530 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R Z564 u79 79),Z3880,Z7316,(R Z564 u79 79)⟩,⟨Z1404,Z4996,Z1404,Z1404⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5954,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2875,Z6714,Z2875,Z2875⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4194 u79 79),Z7516,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z5122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6100 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6824,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z7027,(R u65 Z130 65)⟩,⟨Z1121,Z4472,Z7664,Z1121⟩,⟨(R Z1842 u44 44),(R Z5283 u79 79),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2591 49),Z6408,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3758,Z7204,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u93 Z1287 93),Z4912,Z7785,(R u93 Z1287 93)⟩,⟨(R u103 Z2015 103),Z5594,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2792,Z6570,Z2792,Z2792⟩⟩,⟨⟨(R u108 Z600 108),Z4066,Z7351,(R u108 Z600 108)⟩,⟨(R u60 Z1432 60),Z5019,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 Z2224 108),Z5990,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u49 Z2895 49),Z6740,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z934,(R Z4219 u79 79),Z7541,Z934⟩,⟨(R u29 Z1567 29),Z5152,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z6150,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3206,Z6846,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3294,Z6875,(R u65 Z31 65)⟩,⟨(R u84 Z1020 84),Z4319,(R Z7587 u64 64),(R u84 Z1020 84)⟩,⟨(R Z1656 u80 80),(R Z5217 u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2509 113),Z6214,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3572,Z7091,(R u8 Z261 8)⟩,⟨Z1169,Z4539,Z7700,Z1169⟩,⟨(R u108 Z1864 108),Z5438,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2667 84),Z6458,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u106 Z498 106),Z3821,Z7252,(R u106 Z498 106)⟩,⟨Z1345,Z4955,(R Z7817 u64 64),Z1345⟩,⟨(R u8 Z2049 8),Z5675,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2829 103),Z6622,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z721 u80 80),Z4118,(R Z7387 u64 64),(R Z721 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5061 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),Z6036,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z6770,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z6920,(R u65 Z65 65)⟩,⟨(R u84 Z1036 84),Z4370,Z7624,(R u84 Z1036 84)⟩,⟨(R Z1736 u42 42),(R Z5241 u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2526 49),Z6272,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3619,Z7128,(R Z299 u72 72)⟩,⟨Z1201,Z4606,Z7735,Z1201⟩,⟨Z1948,Z5480,Z1948,Z1948⟩,⟨Z2750,(R Z6492 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z536,Z3862,Z7284,Z536⟩,⟨Z1375,Z4978,Z1375,Z1375⟩,⟨(R u109 Z2122 109),Z5746,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2861 u64 64),Z6684,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z790 16),Z4155,Z7502,(R u16 Z790 16)⟩,⟨(R u93 Z1499 93),Z5102,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6078,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3049 u124 124),(R Z6805 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3451,Z6980,(R u1 Z102 1)⟩,⟨Z1095,Z4434,Z7646,Z1095⟩,⟨Z1818,(R Z5264 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z6372,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3672,Z7165,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1236,Z4716,(R Z7762 u64 64),Z1236⟩,⟨Z1974,Z5538,Z1974,Z1974⟩,⟨Z2778,Z6538,Z2778,Z2778⟩⟩,⟨⟨Z568,Z3884,Z7323,Z568⟩,⟨Z1409,Z5001,Z1409,Z1409⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨Z2880,Z6722,Z2880,Z2880⟩⟩,⟨⟨Z901,(R Z4199 u79 79),(R Z7521 u64 64),Z901⟩,⟨(R u93 Z1533 93),Z5132,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6118,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6829,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3501,Z7039,(R u84 Z175 84)⟩,⟨Z1133,Z4492,Z7676,Z1133⟩,⟨Z1848,(R Z5301 u79 79),Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z6418,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3767,(R Z7214 u64 64),(R u65 Z440 65)⟩,⟨Z1304,Z4919,(R Z7790 u64 64),Z1304⟩,⟨(R u103 Z2022 103),Z5604,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2808 u39 39),Z6582,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u108 Z607 108),Z4078,Z7356,(R u108 Z607 108)⟩,⟨Z1442,Z5025,Z1442,Z1442⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6746,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4234 u79 79),(R Z7545 u64 64),(R Z958 u20 20)⟩,⟨(R u93 Z1581 93),Z5160,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6164,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3211,Z6851,Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40608 ok40608)
