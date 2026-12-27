import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s33708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056315) (lf 8560262142076933308496) (lf 57349)) (node (lf 103914386137229) (lf 6420178589958019465240) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 8265105215404137693238) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 1130533262801600592) (lf 15101305045) (lf 15101305045))) (node (node (lf 10268778631) (lf 3473693) (lf 10268778631) (lf 10268778631)) (node (lf 11208532105) (lf 6420241642551826022428) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231119024) (lf 1130493675550572552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 6789194527430081380360) (lf 7852630117) (lf 7852630117))) (node (node (lf 11879440521) (lf 3490135) (lf 11879440521) (lf 11879440521)) (node (lf 97318524477583) (lf 6715425577628246376478) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1130534357884059662) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 7969930269934786052116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985504407) (lf 954852741401444376) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 7822230230848925761582) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 1130538757407031332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818463007429755056) (lf 9445669804630327558180) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1335443) (lf 9445881521099197104318) (lf 9076861052532334362712) (lf 1335443)) (node (lf 4362330141) (lf 6715398552731947221016) (lf 4362330141) (lf 4362330141)) (node (lf 4362575925) (lf 9371900858127027437632) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 1153040262265569368) (lf 17114603743) (lf 17114603743))) (node (node (lf 11476787339) (lf 3309863) (lf 11476787339) (lf 11476787339)) (node (lf 15637815433) (lf 9371729701549977747484) (lf 15637815433) (lf 15637815433)) (node (lf 5436416009) (lf 1071941932593037320) (lf 5436416009) (lf 5436416009)) (node (lf 7047274535) (lf 8707836055084459556872) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 105563719991326) (lf 62126769446959) (lf 62126769446959)) (node (lf 1974481) (lf 972862741596012564) (lf 1974481) (lf 1974481)) (node (lf 140203907735727) (lf 7969786155846221561878) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7896026205551489900678) (lf 864785697394393132) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 105564793733166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 1130534359494672422) (lf 123709622509781) (lf 123709622509781)) (node (lf 134706483601589) (lf 8560226090190170095654) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 100065759117336) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 131954818023496) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474265) (lf 1108015258624950299) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13758603405) (lf 3408183) (lf 13758603405) (lf 13758603405)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 828747552983023628) (lf 1679563) (lf 1679563)) (node (lf 1621357445551800420) (lf 9445705820233207054348) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339626131) (lf 3408241) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 7822203208151649861676) (lf 16174686381) (lf 16174686381)) (node (lf 16309182611) (lf 1130504671606538262) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 9076734915458884042774) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759285257) (lf 12080930868) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 7379517383576880857140) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622395033) (lf 1130531061630828592) (lf 123709622395033) (lf 123709622395033)) (node (lf 17114783975) (lf 8560226095687728234544) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208351879) (lf 3260681) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 8855392002071987912728) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 139652339056726) (lf 17114325167) (lf 17114325167)) (node (lf 13060808272824844976162) (lf 8707502788712033533960) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 11745222795) (lf 3408193) (lf 11745222795) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 8855401011470265925660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472298815690) (lf 738675560569667598) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 9002947934765865107470) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 1130500274499485732) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 6789194542823244169252) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 828746454143238280) (lf 17046986878) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 131953475846196) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 1044936279022436408) (lf 1827019) (lf 1827019)) (node (lf 17248985321) (lf 7969930289725995352120) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 90119) (lf 2056427) (lf 9445705857616602398800) (lf 90119)) (node (lf 990895282651873428) (lf 7895918115857467949080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564851) (lf 131953610063926) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 1130537660848177232) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187370117) (lf 3211553) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637815463) (lf 7822194192156302082076) (lf 15637815463) (lf 15637815463)) (node (lf 1459212463857270788) (lf 1130500272620437512) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7852564517) (lf 9445525674049088651272) (lf 7852564517) (lf 7852564517))) (node (node (lf 14026907785) (lf 3342681) (lf 14026907785) (lf 14026907785)) (node (lf 131403384971407) (lf 7084369466302363254814) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192777) (lf 1153059502846640142) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 8707836061681529323540) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 774708756574732316) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 7527091332868290822190) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 1130500274633703462) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896691) (lf 9076861023945032040484) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 70927023743041) (lf 8781713156148537688168) (lf 1409359877)) (node (lf 6510092319) (lf 8264925054926368129048) (lf 6510092319) (lf 6510092319)) (node (lf 4094074909) (lf 9371909865326282195008) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1130533264412213352) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217674763) (lf 3457325) (lf 42334217674763) (lf 42334217674763)) (node (lf 1044931881714614408) (lf 8264952078723155656732) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333810761) (lf 1107970729612066824) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 9076861008551869251592) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 3260777) (lf 14161207443) (lf 14161207443)) (node (lf 1369155863667154990) (lf 7896161313535881281566) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16174948557) (lf 1062934734143586324) (lf 16174948557) (lf 16174948557)) (node (lf 16040943791) (lf 9076590800270807924758) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 819750800632234030) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 109962840309806) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 1130538757541249062) (lf 123709622509769) (lf 123709622509769)) (node (lf 1103514964915290292) (lf 9445705834526858215462) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 8265006119719660945432) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 123158993305676) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942040) (lf 1153051255569743899) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112711552835717) (lf 3178809) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416781) (lf 7527172387765978988572) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663115) (lf 1130522263121756172) (lf 1663115) (lf 1663115)) (node (lf 1621357445551784008) (lf 7674584203072756809742) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 99516339658901) (lf 3277173) (lf 99516339658901) (lf 99516339658901)) (node (lf 1581233) (lf 7527082324569524437036) (lf 1581233) (lf 1581233)) (node (lf 5704933397) (lf 1044920335768289302) (lf 5704933397) (lf 5704933397)) (node (lf 62129722695761) (lf 9445705825730765193238) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972893705) (lf 900825489529700416) (lf 5972893705) (lf 5972893705)) (node (lf 11511056563710617616408) (lf 9371765743541136310324) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778315) (lf 1071953478740197424) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 8707836077074692112432) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 30239724199943) (lf 117657945423896) (lf 30239724199943) (lf 30239724199943)) (node (lf 35738222010417) (lf 137999849668635) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 6493929528659879837704) (lf 1925351) (lf 1925351))) (node (node (lf 1171591) (lf 3178821) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 131951865233436) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 792718756098211854) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941613) (lf 9076770939857856561166) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (node (lf 29140480991253) (lf 8855337969871575646252) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856315822102) (lf 1130517866685792292) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 141303419363505) (lf 8781442902787499622436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 972878684850651272) (lf 6641530511643681980440) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416622745) (lf 7896071254737473241142) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 1130533261190987832) (lf 2056403) (lf 2056403)) (node (lf 16443580601) (lf 9445669815625443835960) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1138821) (lf 115457138711704186634616894) (lf 8781713142954398154832) (lf 1138821)) (node (lf 4228112399) (lf 6715389545532692463640) (lf 4228112399) (lf 4228112399)) (node (lf 1466539) (lf 7822338327135587500096) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130531064315183192) (lf 6510338135) (lf 6510338135))) (node (node (lf 1646729) (lf 3227941) (lf 1646729) (lf 1646729)) (node (lf 12416589989) (lf 94568469331996) (lf 12416589989) (lf 12416589989)) (node (lf 1761481) (lf 1130517864806744072) (lf 1761481) (lf 1761481)) (node (lf 15638241445) (lf 8707691939896383438856) (lf 15638241445) (lf 15638241445))) (node (node (lf 114358739894408) (lf 3375457) (lf 114358739894408) (lf 114358739894408)) (node (lf 8781505959783715651750) (lf 8855256897381701435422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206733) (lf 747682760227078164) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143666995246) (lf 7674584207470803320854) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985488007) (lf 10940022812) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796967) (lf 8855256906177794457646) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332425) (lf 972868789379727398) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880243) (lf 8707655927592038826022) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 106501) (lf 17249067233) (lf 9445804952201567518828) (lf 106501)) (node (lf 6510092313) (lf 7084360455804573614104) (lf 6510092313) (lf 6510092313)) (node (lf 12953559197) (lf 139650862661696) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1130537662458789992) (lf 1843297) (lf 1843297))) (node (node (lf 9887797121270128132100) (lf 3457327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1400875) (lf 7822239228152575868956) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 698136016963354636) (lf 14564335817) (lf 14564335817)) (node (lf 16577847527) (lf 6493992581253686394892) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 8855401012569777553438) (lf 11879702701) (lf 11879702701)) (node (lf 16175079633) (lf 1130538756333289492) (lf 16175079633) (lf 16175079633)) (node (lf 17114718383) (lf 8707691947592964833302) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410071) (lf 1008901984982138926) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 8855392014166615818286) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 828759098861748272) (lf 14564384921) (lf 14564384921)) (node (lf 13798732086116386390102) (lf 9445831935316424818726) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927598900822020) (lf 7527172385566955733016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 117661971955796) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1130537662861443182) (lf 843877) (lf 843877))) (node (node (lf 25840603750411) (lf 3359035) (lf 25840603750411) (lf 25840603750411)) (node (lf 90673421238059478307651596) (lf 109961632350236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 1071941932861472780) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908965) (lf 7969741115451901263886) (lf 1908965) (lf 1908965))) (node (node (lf 117110136316053) (lf 3228023) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 1071941933532561430) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084153393) (lf 9445777883324803252246) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101715094462613) (lf 918844286085726280) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007691) (lf 1107982275759226928) (lf 1007691) (lf 1007691)) (node (lf 16577896665) (lf 8707908134668730171440) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 9740205143286557491204) (lf 3424531) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 139648178307096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8657575993) (lf 1130480481410842632) (lf 8657575993) (lf 8657575993)) (node (lf 1925283) (lf 9445408580458776805384) (lf 1925283) (lf 1925283))) (node (node (lf 10671480971) (lf 3342661) (lf 10671480971) (lf 10671480971)) (node (lf 61026184060943) (lf 7895981169550786134046) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730767) (lf 1130517865209397262) (lf 16040730767) (lf 16040730767)) (node (lf 13429734148749317144620) (lf 9445831922122285285390) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 84022336846697872777953286) (lf 734172511369134104) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64325255864341) (lf 112161729380396) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967054551) (lf 1130531060825522212) (lf 14967054551) (lf 14967054551)) (node (lf 141303419347153) (lf 7674674287159932289060) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 221203) (lf 7526974227183351070744) (lf 221203) (lf 221203)) (node (lf 1581241) (lf 7896107283534492270646) (lf 1581241) (lf 1581241)) (node (lf 9224371956932425629850) (lf 1130538758749208632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248755897) (lf 8707908139066776682552) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 1204359) (lf 141304358887615) (lf 8707908156658962727000) (lf 1204359)) (node (lf 999903581552459926) (lf 8264916047727113371672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056363) (lf 7896161332227578953792) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1071975468972752984) (lf 6376054815) (lf 6376054815))) (node (node (lf 2885804043) (lf 3162407) (lf 2885804043) (lf 2885804043)) (node (lf 15637880997) (lf 7822203199355556839452) (lf 15637880997) (lf 15637880997)) (node (lf 126458200129670) (lf 1130531058946473992) (lf 126458200129670) (lf 126458200129670)) (node (lf 1099008067021611172) (lf 8560226073697495678984) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 114361021595784) (lf 3514795) (lf 114361021595784) (lf 114361021595784)) (node (lf 8781505959233624260750) (lf 7822284265248361283614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948553) (lf 828747553519894548) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 7969741119849947774998) (lf 16175194347) (lf 16175194347))) (node (node (lf 6715326495144419672198) (lf 864780749256523806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508503) (lf 7822284274044454305838) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438565912) (lf 1062940781927301158) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1675403390463279156) (lf 7969822193439333613606) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 9463472261) (lf 17248952545) (lf 9463472261) (lf 9463472261)) (node (lf 1297089473536032792) (lf 7379517368183718068248) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 864795044384964764) (lf 116561655005256) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8657838169) (lf 1130534364192292972) (lf 8657838169) (lf 8657838169))) (node (node (lf 10537246853) (lf 3309873) (lf 10537246853) (lf 10537246853)) (node (lf 15772000427) (lf 7379562406379015110684) (lf 15772000427) (lf 15772000427)) (node (lf 14564270217) (lf 1130493675819008012) (lf 14564270217) (lf 14564270217)) (node (lf 16577781927) (lf 7969930265536739541004) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 9371954882630858309662) (lf 12953460911) (lf 12953460911)) (node (lf 16309199059) (lf 747682760361295894) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 8560226081394077073430) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48932092846103) (lf 819754099167117364) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 123156980039726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 1130517867491098672) (lf 14564368585) (lf 14564368585)) (node (lf 13798732086115580952630) (lf 9002839867066505691184) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 10134560903) (lf 3424519) (lf 10134560903) (lf 10134560903)) (node (lf 12148056197) (lf 8855337958876459368472) (lf 12148056197) (lf 12148056197)) (node (lf 12819292335) (lf 139652204838996) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 1153059509289091182) (lf 876647) (lf 876647))) (node (node (lf 1215997189164187654) (lf 3506491) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 130304007577741) (lf 112160655638556) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 1153006726154289164) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908937) (lf 8707691943194918322190) (lf 1908937) (lf 1908937))) (node (node (lf 6641530511650192507012) (lf 3342711) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 7527136367765052981292) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1153059503383511062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225898279995991999184944) (lf 6494001601647080685604) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 119309428007063) (lf 14362632278) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719513) (lf 112162266251316) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 936849887965347896) (lf 1810635) (lf 1810635)) (node (lf 17249001657) (lf 9445795912016963928112) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1188989885655097348) (lf 3293463) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12282290311) (lf 7526983236581629083676) (lf 12282290311) (lf 12282290311)) (node (lf 869299194305118384) (lf 1130484879457419272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 9445471630853560107016) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745353871) (lf 3293521) (lf 11745353871) (lf 11745353871)) (node (lf 91276186993368266130636814) (lf 7895990176750040891422) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1826959) (lf 1130531059349127182) (lf 1826959) (lf 1826959)) (node (lf 132507057823917) (lf 7969741118750436147220) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87421443301523) (lf 810737553325326360) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 123156845821996) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 1071946881670430756) (lf 14430134423) (lf 14430134423)) (node (lf 141303419117745) (lf 8707800041680603316260) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269899) (lf 8855139800492854706200) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 112162400469046) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1130522267685158992) (lf 6510321693) (lf 6510321693)) (node (lf 1153056760913395896) (lf 9445795916415010439224) (lf 1153056760913395896) (lf 1153056760913395896)))))) (node (node (node (node (node (lf 90117) (lf 1040507) (lf 8707836094666878156880) (lf 90117)) (node (lf 121506572181645) (lf 6715326495137909162008) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548459) (lf 8855401025763917086774) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 1071971070926241872) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268778629) (lf 3490077) (lf 10268778629) (lf 10268778629)) (node (lf 15637733541) (lf 6715389547731715719196) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620096901296) (lf 747682759421771784) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 893029) (lf 7674638242969750470664) (lf 893029) (lf 893029))) (node (node (lf 14026924169) (lf 3211609) (lf 14026924169) (lf 14026924169)) (node (lf 131403519221927) (lf 7084360459103108497438) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395977) (lf 1098963530759962638) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218401956012) (lf 8560226080294565445652) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118208171548823) (lf 1008895936929988632) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1153011674963247140) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 8560262117887677497380) (lf 1990771) (lf 1990771)))) (node (node (node (lf 729663413244969092) (lf 9408965512754617893054) (lf 9445795934007196483672) (lf 729663413244969092)) (node (lf 6509813789) (lf 7084333434206809341976) (lf 6509813789) (lf 6509813789)) (node (lf 4362575917) (lf 8265105220901695832128) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 1153059507812696152) (lf 15101321375) (lf 15101321375))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637880969) (lf 6715425576528734748700) (lf 15637880969) (lf 15637880969)) (node (lf 7047159881) (lf 1130534357481406472) (lf 7047159881) (lf 7047159881)) (node (lf 7986864231) (lf 9445705818034183798792) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 109961766567966) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432137) (lf 1130522263658627092) (lf 14027432137) (lf 14027432137)) (node (lf 16175194287) (lf 8560081966206000955414) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026205551422750854) (lf 918828892922937388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 9371810776238875213870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764553) (lf 1098969578946330662) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443547861) (lf 8781587019075087368230) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 7379562404179991855128) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 139651399532616) (lf 8523358271) (lf 8523358271)) (node (lf 141302345441489) (lf 1108015261108060268) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758734477) (lf 3424567) (lf 13758734477) (lf 13758734477)) (node (lf 59926403964965) (lf 8855301932278463594524) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 1130504670935449612) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 9076861010750892507148) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670547) (lf 3457393) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 8264925065921484406828) (lf 12953460909) (lf 12953460909)) (node (lf 1089988771796639890) (lf 936833944711200790) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 70926084202545) (lf 9445669796933746163734) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 48929945329673) (lf 864791194952532022) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 7822239241346715402292) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272217) (lf 1062946279485440048) (lf 15101272217) (lf 15101272217)) (node (lf 17114783959) (lf 8707800048277673082928) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1171591) (lf 3293449) (lf 1171591) (lf 1171591)) (node (lf 125905692565637) (lf 116558433779736) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 131956428636256) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 9445372551661757775880) (lf 1892581) (lf 1892581))) (node (node (lf 1171595) (lf 3473729) (lf 1171595) (lf 1171595)) (node (lf 8707709976289488486540) (lf 117658213859356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990906280989769868) (lf 1130493675953225742) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906726059) (lf 9076734911060837531662) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8929043885775664726162) (lf 9371810775139363586092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 828752501791981604) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 7674638258362913259556) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972861642219094152) (lf 5829873772398985314328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526453) (lf 139650057355316) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 1130531062167699512) (lf 2056415) (lf 2056415)) (node (lf 17248985305) (lf 8560226100085774745656) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 155659) (lf 2089087) (lf 8707908152260916215888) (lf 155659)) (node (lf 990895282651873420) (lf 8264852997332330070040) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564843) (lf 139650191573046) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1130538760359821392) (lf 14832738461) (lf 14832738461))) (node (node (lf 13490004101) (lf 3244321) (lf 13490004101) (lf 13490004101)) (node (lf 12416508041) (lf 7895981168451274506268) (lf 12416508041) (lf 12416508041)) (node (lf 1459221259950292996) (lf 828747552714588168) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 827429) (lf 7674674271766769500168) (lf 827429) (lf 827429))) (node (node (lf 14027202701) (lf 3359067) (lf 14027202701) (lf 14027202701)) (node (lf 131404458746023) (lf 7379517371482252951582) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513262256791060552) (lf 698140415546802196) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826572574823) (lf 8707908119275567382548) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100615985488019) (lf 783715955829489692) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 7822239238048180518958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 1130504672680280102) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662547) (lf 6789194543922755797030) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 70927023611969) (lf 9076861061328427384936) (lf 2483101701)) (node (lf 4362313753) (lf 95667712540696) (lf 4362313753) (lf 4362313753)) (node (lf 4094009373) (lf 123158187999296) (lf 4094009373) (lf 4094009373)) (node (lf 2089183) (lf 1071984265065775208) (lf 2089183) (lf 2089183))) (node (node (lf 42334217674757) (lf 3506477) (lf 42334217674757) (lf 42334217674757)) (node (lf 1044936279761125512) (lf 98966515908636) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933703852041) (lf 1130538755527983112) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 9445795890026731372552) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155863667154988) (lf 8855392005370522796062) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 132506252353737) (lf 1130533258775068692) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 9445525681745670045718) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301653) (lf 864786796906020910) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 8855355985369596788782) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 1153012774474874918) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 9076861025044543668262) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 55528894341157) (lf 8855301930079440338968) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 131955086458956) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 1153051255569866860) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112711552966797) (lf 3211577) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403915789) (lf 7822320292945868685340) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1044920335097200652) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 7969732108252646506510) (lf 1908967) (lf 1908967))) (node (node (lf 117108525703317) (lf 3309941) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174817457) (lf 7822230229749414133804) (lf 16174817457) (lf 16174817457)) (node (lf 7852466261) (lf 1130531059885998102) (lf 7852466261) (lf 7852466261)) (node (lf 62129722695729) (lf 8707908120375079010326) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5973155865) (lf 1008911880586788928) (lf 5973155865) (lf 5973155865)) (node (lf 1405154423445291032) (lf 7527136372163099492404) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1007711) (lf 1130534360165761072) (lf 1007711) (lf 1007711)) (node (lf 9372058511608756486326) (lf 9002983982254581809200) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 123155503644696) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575929) (lf 96767426125872) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 7674521149379438624776) (lf 1990887) (lf 1990887))) (node (node (lf 11745353871) (lf 3195205) (lf 11745353871) (lf 11745353871)) (node (lf 61026184060971) (lf 139648446742556) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472298815628) (lf 1130500273023090702) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129722712109) (lf 9445705821332718682126) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 47832447000599) (lf 3473791) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286629) (lf 109962706092076) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248672278) (lf 972867689868099620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507191877809) (lf 9002803831672416895012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 6715317487938654404632) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 8265006136212335362102) (lf 1515701) (lf 1515701)) (node (lf 1728667) (lf 1071957876786708536) (lf 1728667) (lf 1728667)) (node (lf 16443449529) (lf 8560262128882793775160) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 1204357) (lf 115457138711704186097745982) (lf 9076861048134287851600) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 7084324427007554584600) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 7896125303430559924288) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 1062968269717995608) (lf 8523620447) (lf 8523620447))) (node (node (lf 13490135177) (lf 3260709) (lf 13490135177) (lf 13490135177)) (node (lf 11879620745) (lf 9371720694350722990108) (lf 11879620745) (lf 11879620745)) (node (lf 15503909065) (lf 972862740790706184) (lf 15503909065) (lf 15503909065)) (node (lf 16443613413) (lf 8781478916191355863048) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489046913160) (lf 3408225) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 8781442908838841073806) (lf 100066161770526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948557) (lf 1130494775867523092) (lf 16174948557) (lf 16174948557)) (node (lf 13503584177088541573166) (lf 9445471638550141501462) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 118208171532423) (lf 774708756708950046) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508531) (lf 100067235512366) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287332377) (lf 1130522264866586662) (lf 53332287332377) (lf 53332287332377)) (node (lf 9224480056519836713138) (lf 9076590809066900946982) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483200005) (lf 17249067201) (lf 9076897092324469669996) (lf 2483200005)) (node (lf 1297071879068287000) (lf 8264952076524132401176) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12685058221) (lf 7822338331533634011208) (lf 12685058221) (lf 12685058221)) (node (lf 6510338129) (lf 1130538761970434152) (lf 6510338129) (lf 6510338129))) (node (node (lf 10537246859) (lf 3178801) (lf 10537246859) (lf 10537246859)) (node (lf 3154485291) (lf 8264961085922410414108) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 698139315498287116) (lf 15638077641) (lf 15638077641)) (node (lf 1958119) (lf 7674584201973245181964) (lf 1958119) (lf 1958119))) (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 117658348077086) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1153059503249293332) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 8781478923887937257494) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972893719) (lf 1080959579020197934) (lf 5972893719) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 116559910174766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 828759096714264624) (lf 123709622493385) (lf 123709622493385)) (node (lf 13798732086116386390070) (lf 7674674293757002055728) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (node (lf 12148121765) (lf 7822320290746845429784) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 8855446078252865290324) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 1108016360619688046) (lf 876645) (lf 876645))) (node (node (lf 25840603750407) (lf 3391803) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318390243469) (lf 7822338307344378200092) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241787981) (lf 1098963530625744908) (lf 6241787981) (lf 6241787981)) (node (lf 16175145161) (lf 7674638246268285353998) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 1130534358420930582) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129454063665) (lf 9076861016248450646038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119307280507029) (lf 1080973872671359048) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974297) (lf 8855301945472603127860) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 1130538758212337712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896633) (lf 8781695110963702595632) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1188989884648439812) (lf 3162391) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 10847144912192639614982) (lf 6346391615862070296604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8657575985) (lf 698136016694919176) (lf 8657575985) (lf 8657575985)) (node (lf 1990819) (lf 6493992579054663139336) (lf 1990819) (lf 1990819))) (node (node (lf 11745222795) (lf 3490125) (lf 11745222795) (lf 11745222795)) (node (lf 25841409253391) (lf 8264916051025648255006) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958091) (lf 972862741193359374) (lf 1958091) (lf 1958091)) (node (lf 110016382146554406048989228) (lf 6493992585651732906004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517438318590189256710) (lf 734173610880778264) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 116559775957036) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577667287) (lf 1062939682415673380) (lf 16577667287) (lf 16577667287)) (node (lf 141303419347121) (lf 9445561718239270469668) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1286299) (lf 7822122132363240767512) (lf 1286299) (lf 1286299)) (node (lf 12953526425) (lf 8855337975369133785142) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 1153022670079524920) (lf 1810525) (lf 1810525)) (node (lf 15638143161) (lf 8781695115361749106744) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 1335431) (lf 9445881521099734106334) (lf 9445777919608686968920) (lf 1335431)) (node (lf 999903581552459918) (lf 8855211858086892765208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056347) (lf 8265096213702441074752) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 1130534362850115672) (lf 8523603999) (lf 8523603999))) (node (node (lf 9597722763) (lf 3211559) (lf 9597722763) (lf 9597722763)) (node (lf 15637717129) (lf 7895990175650529263644) (lf 15637717129) (lf 15637717129)) (node (lf 1646665) (lf 1062934733338279944) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8707800026287440527368) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3539297) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 7896071241543333707806) (lf 1450033) (lf 1450033)) (node (lf 1712329) (lf 1130504671472320532) (lf 1712329) (lf 1712329)) (node (lf 140203907735783) (lf 8560036930209727168534) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7895918115861830975622) (lf 1008895937332641822) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633258023) (lf 7896071250339426730030) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691760790363645214744) (lf 1062940779779817510) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13724904574675183108148) (lf 8707691956389057855526) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10000343173) (lf 17248952513) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 7896026202248525037592) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 117661166649416) (lf 1564735) (lf 1564735)) (node (lf 8657838161) (lf 1099008061853302892) (lf 8657838161) (lf 8657838161))) (node (node (lf 11610988677) (lf 3195187) (lf 11610988677) (lf 11610988677)) (node (lf 11745452171) (lf 7527136358968959959068) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 747682759690207244) (lf 15638012041) (lf 15638012041)) (node (lf 1892519) (lf 8560226075896518934540) (lf 1892519) (lf 1892519))) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686383) (lf 131951999451166) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 8707800033984021921814) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677893641) (lf 864790095440904244) (lf 1677893641) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 131953073193006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307448473) (lf 972874286937866288) (lf 119311307448473) (lf 119311307448473)) (node (lf 17114783987) (lf 9076626843361478115376) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 11208302727) (lf 11208302727)) (node (lf 15369412773) (lf 109961363914776) (lf 15369412773) (lf 15369412773)) (node (lf 12819292319) (lf 123159664394326) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 1130538762775740532) (lf 942183) (lf 942183))) (node (node (lf 1215997190170861578) (lf 3522875) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 130303739076749) (lf 7896161312436369653788) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315496973) (lf 1153059502712422412) (lf 7315496973) (lf 7315496973)) (node (lf 1925227) (lf 9445561706144642564110) (lf 1925227) (lf 1925227))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308936883) (lf 7822284272944942678060) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070630109332) (lf 747687708499165220) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111225898279995991998988336) (lf 7674593222366639472676) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 119307280490633) (lf 15033172003) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 9371900851529957670964) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 1130517868027969592) (lf 2056413) (lf 2056413)) (node (lf 16577798361) (lf 9445804919216218685488) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 10268778631) (lf 3326231) (lf 10268778631) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 8264852999531353325596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595545776) (lf 698140414741495816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 7674593206973476683784) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722761) (lf 3342673) (lf 9597722761) (lf 9597722761)) (node (lf 91277957943850287122169894) (lf 8264925058224903012382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1958031) (lf 1062934733740933134) (lf 1958031) (lf 1958031)) (node (lf 132507057627309) (lf 7674638249566820237332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615582834835) (lf 819744752580083736) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 131952938975276) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577716439) (lf 1130534359360454692) (lf 16577716439) (lf 16577716439)) (node (lf 9445818464107210014928) (lf 8781587017975575740452) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1286173) (lf 85772107743256) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 9371864823832450269238) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1044949473161969744) (lf 6241820749) (lf 6241820749)) (node (lf 1108019664322756792) (lf 9076870042139403075640) (lf 1108019664322756792) (lf 1108019664322756792)))))) (node (node (node (node (node (lf 155653) (lf 2089211) (lf 8781623070961850581072) (lf 155653)) (node (lf 846763051944411276) (lf 7084261376612771282968) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 117659958689846) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 1130534362313244752) (lf 15101304989) (lf 15101304989))) (node (node (lf 1122437) (lf 3359007) (lf 1122437) (lf 1122437)) (node (lf 12416589991) (lf 7084324429206577840156) (lf 12416589991) (lf 12416589991)) (node (lf 5704884297) (lf 1130494775062216712) (lf 5704884297) (lf 5704884297)) (node (lf 7315693605) (lf 7969786148149640167432) (lf 7315693605) (lf 7315693605))) (node (node (lf 14027202703) (lf 3277145) (lf 14027202703) (lf 14027202703)) (node (lf 131404458762415) (lf 8855247890182446678046) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 1107970730014720014) (lf 62127843418185) (lf 62127843418185)) (node (lf 1067481769849749676) (lf 9076734914359372414996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834823) (lf 10939990040) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 7084369475098456277038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 1153059504323035172) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 8707836070477622345764) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1089541) (lf 2105473) (lf 9445804941206451241048) (lf 1089541)) (node (lf 4362330137) (lf 7379481339386699038744) (lf 4362330137) (lf 4362330137)) (node (lf 4362575901) (lf 8855401031261475225664) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 1062977065811017832) (lf 1827031) (lf 1827031))) (node (node (lf 1155085) (lf 3375405) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 7084360458003596869660) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5973286921) (lf 1098963530357309448) (lf 5973286921) (lf 5973286921)) (node (lf 7449927719) (lf 8707908112678497615880) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430828) (lf 7822338308443889827870) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 132506252353741) (lf 1044920335634071572) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 8707655918795945803798) (lf 17114718443) (lf 17114718443))) (node (node (lf 1253401) (lf 1080958479508570156) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 7822320302841473335342) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384981) (lf 1130537658029604902) (lf 14564384981) (lf 14564384981)) (node (lf 16443547829) (lf 8560262118987189125158) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 738671712145571973) (lf 3195139) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1400995) (lf 7822284261949826400280) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 116561923440716) (lf 4228309039) (lf 4228309039)) (node (lf 9445746397716005191888) (lf 1108015258960576620) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 95118293049477) (lf 3473719) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 105563585773596) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 936833944040112140) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760200) (lf 9445408583757311688718) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 8855220876281263800364) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 1130517865746268182) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 8560262110191096102934) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48932092846101) (lf 900819991971561526) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 8264961099116549947444) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 1062946277337956400) (lf 14564270233) (lf 14564270233)) (node (lf 17114783927) (lf 8781587024572645507120) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 8265105198911463276568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588483047582) (lf 139653010145376) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 6789068426640514777096) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3522881) (lf 10671480967) (lf 10671480967)) (node (lf 8707709974640019669132) (lf 9371909845535072895004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 747682759824424974) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943787) (lf 8560262105793049591822) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 7527172396562072010796) (lf 1482805) (lf 1482805)) (node (lf 12617996333166656897046) (lf 1130504672546062372) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 132507192107185) (lf 7969786163542802956324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972878684850667668) (lf 6346382606463792283672) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 7527136373262611120182) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 1062950677531951160) (lf 1826971) (lf 1826971)) (node (lf 17248985273) (lf 8707800052675719594040) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 9518673074317735018500) (lf 70927023792239) (lf 8781695128555888640080) (lf 9518673074317735018500)) (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 7822320312737077985344) (lf 1564827) (lf 1564827)) (node (lf 1008927826794610844) (lf 1153059507275825232) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1253513) (lf 3178789) (lf 1253513) (lf 1253513)) (node (lf 15637880999) (lf 8264916049926136627228) (lf 15637880999) (lf 15637880999)) (node (lf 1459221260487163908) (lf 1130504670667014152) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15906709733) (lf 7969822176946659196936) (lf 15906709733) (lf 15906709733))) (node (node (lf 14027202697) (lf 3490139) (lf 14027202697) (lf 14027202697)) (node (lf 131403384938639) (lf 7527091324072197799966) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884082760) (lf 738675560972320788) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574767) (lf 9076861015148939018260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532435) (lf 864780749122306076) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 7896026214343152943150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 936839992360697894) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443662515) (lf 7674638259462424887334) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 73733) (lf 70926084087873) (lf 9445795942803289505896) (lf 73733)) (node (lf 6509797401) (lf 9371729699350954491928) (lf 6509797401) (lf 6509797401)) (node (lf 12953559221) (lf 131954281152576) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 1130534363923857512) (lf 1826975) (lf 1826975))) (node (node (lf 42334217805837) (lf 3359023) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936280432230536) (lf 7084369465202851627036) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874249) (lf 1153006725885853704) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 9445831918823750402056) (lf 1908967) (lf 1908967))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 116558836432926) (lf 11879702701) (lf 11879702701)) (node (lf 15101206729) (lf 1071941933398343700) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 7674674279463350894614) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48929945346069) (lf 900815593925050414) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418967) (lf 112161863598126) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509721) (lf 1153059504457252902) (lf 123709622509721) (lf 123709622509721)) (node (lf 69826975162423) (lf 9445795906519405789222) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927599370608674) (lf 105563317338136) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341871) (lf 139651667968076) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564909264) (lf 1153059509154873452) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7527046286980775231620) (lf 3277113) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90671650296583557193433100) (lf 7896107269240841109532) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448843) (lf 1130531059214909452) (lf 5436448843) (lf 5436448843)) (node (lf 16175145189) (lf 9445471634152094990350) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516071190661) (lf 3342709) (lf 99516071190661) (lf 99516071190661)) (node (lf 1974449) (lf 8855247897879028072492) (lf 1974449) (lf 1974449)) (node (lf 5973385237) (lf 1062934734277804054) (lf 5973385237) (lf 5973385237)) (node (lf 62129722499121) (lf 8781695096670051434518) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 48932092846089) (lf 1080969474624847936) (lf 48932092846089) (lf 48932092846089)) (node (lf 1405158271937331224) (lf 7822284277342989189172) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778267) (lf 1098975076504469552) (lf 778267) (lf 778267)) (node (lf 17249001717) (lf 9076770958549554233392) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 40133852209159) (lf 3244303) (lf 40133852209159) (lf 40133852209159)) (node (lf 10846928735012479320070) (lf 131951596797976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 129752774959212) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 8559964864919107715080) (lf 1892515) (lf 1892515))) (node (node (lf 1302671) (lf 3227973) (lf 1302671) (lf 1302671)) (node (lf 26941189316623) (lf 7084324430306089467934) (lf 26941189316623) (lf 26941189316623)) (node (lf 1958097) (lf 1130504671069667342) (lf 1958097) (lf 1958097)) (node (lf 62129722466349) (lf 9076861011850404134926) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650327059) (lf 3506559) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638464533) (lf 7822338316140471222316) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384979) (lf 1130522264732368932) (lf 14564384979) (lf 14564384979)) (node (lf 141303419347177) (lf 9076590807967389319204) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 237595) (lf 7084252369413516525592) (lf 237595) (lf 237595)) (node (lf 12416622745) (lf 8855301946572114755638) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 1130534360702631992) (lf 2056395) (lf 2056395)) (node (lf 17248887001) (lf 8707836081472738623544) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 9445795929609149972560) (lf 1335429)) (node (lf 855771350710796430) (lf 7379472332187444281368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056371) (lf 112163071557696) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1062968267570511960) (lf 6510338079) (lf 6510338079))) (node (node (lf 1138699) (lf 3309861) (lf 1138699) (lf 1138699)) (node (lf 15637815461) (lf 6715398554930970476572) (lf 15637815461) (lf 15637815461)) (node (lf 1892567) (lf 1130522262853320712) (lf 1892567) (lf 1892567)) (node (lf 15906676901) (lf 9445561702846107680776) (lf 15906676901) (lf 15906676901))) (node (node (lf 114361021612172) (lf 3473761) (lf 114361021612172) (lf 114361021612172)) (node (lf 8781505959783715651726) (lf 7379562407478526738462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712333) (lf 792718756500865044) (lf 1712333) (lf 1712333)) (node (lf 13503584177088541540398) (lf 6494001593950499291158) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 118209782210711) (lf 783715955963707422) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772698647) (lf 7379562416274619760686) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972287513) (lf 1044926383417786406) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007157) (lf 9445525690541763067942) (lf 2007157) (lf 2007157)))) (node (node (node (lf 172037) (lf 141304358904001) (lf 9445840980998586548332) (lf 172037)) (node (lf 1297089471254331416) (lf 8855247886883911794712) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12685058205) (lf 8855355999663247949896) (lf 12685058205) (lf 12685058205)) (node (lf 70925010280529) (lf 1153059508886437992) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11610988683) (lf 3211569) (lf 11610988683) (lf 11610988683)) (node (lf 11745468587) (lf 100066027552796) (lf 11745468587) (lf 11745468587)) (node (lf 14027399305) (lf 698140415009931276) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 7969741114352389636108) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450159) (lf 9371909846634584522782) (lf 1450159) (lf 1450159)) (node (lf 5704933395) (lf 738675561106538518) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 9445561710542689075222) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301641) (lf 11678277678) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 9371900848231422787630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1130504673351368752) (lf 15101272277) (lf 15101272277)) (node (lf 13798732086116386258998) (lf 7969822198936891752496) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 9666265043505212620807) (lf 3514795) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 11611185285) (lf 7896107267041817853976) (lf 11611185285) (lf 11611185285)) (node (lf 12953575583) (lf 123159530176596) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 1130538762373087342) (lf 942181) (lf 942181))) (node (node (lf 9961448981879698046982) (lf 3440955) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304007577765) (lf 7896125283639350624284) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529805) (lf 1107970729880502284) (lf 7315529805) (lf 7315529805)) (node (lf 1974505) (lf 7674674275065304383502) (lf 1974505) (lf 1974505))) (node (node (lf 117108525670533) (lf 3277175) (lf 117108525670533) (lf 117108525670533)) (node (lf 92487031301390908245950482) (lf 8855256905078282829868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269854716114) (lf 1130537656955863062) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926083956785) (lf 9445795897723312766998) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101715094462601) (lf 13691543628) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 105565196386356) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 1153018272033013808) (lf 1827037) (lf 1827037)) (node (lf 17249001705) (lf 8781713125362212110384) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 9740205143286557491204) (lf 3211543) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 7084261378811794538524) (lf 12282355879) (lf 12282355879)) (node (lf 96718788228421268288241712) (lf 1130481580922486792) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1089999768121016482) (lf 7674584199774221926408) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 10671480967) (lf 3211601) (lf 10671480967) (lf 10671480967)) (node (lf 34637770711055) (lf 94568603549726) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663119) (lf 1130522263255973902) (lf 1663119) (lf 1663119)) (node (lf 132507057873101) (lf 7674584206371291693076) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84023517546404981246148614) (lf 774708756306296856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93089501971846011145191444) (lf 117659287601196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384919) (lf 1062939680268189732) (lf 14564384919) (lf 14564384919)) (node (lf 132507057660081) (lf 7969930278730879074340) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302683) (lf 7895909108658213191704) (lf 1302683) (lf 1302683)) (node (lf 1515673) (lf 109963377180726) (lf 1515673) (lf 1515673)) (node (lf 6510321749) (lf 1153059505665212472) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760913527000) (lf 8781713129760258621496) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 1204363) (lf 9445881521099734106302) (lf 8781713147352444665944) (lf 1204363)) (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 8855392024062220468288) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 1130537661385048152) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3227943) (lf 11476770955) (lf 11476770955)) (node (lf 12416589961) (lf 8855220867485170778140) (lf 12416589961) (lf 12416589961)) (node (lf 5973352521) (lf 1062924287105400840) (lf 5973352521) (lf 5973352521)) (node (lf 7449944167) (lf 9445669789237164769288) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3162467) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 8265006123018195828766) (lf 35737416622125) (lf 35737416622125)) (node (lf 16175079633) (lf 936833944576983060) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 9445480645749396258838) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551489900690) (lf 10940039198) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 8265006131814288850990) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438467608) (lf 1130533259983028262) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443662549) (lf 9445561719338782097446) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074084997) (lf 17248821441) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 8264961083723387158552) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 8855446071655795523656) (lf 4362592311) (lf 4362592311)) (node (lf 106390194929471084095537232) (lf 1099008059705819244) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 13758472325) (lf 3391797) (lf 13758472325) (lf 13758472325)) (node (lf 15772016811) (lf 7822284264148849655836) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 1130494775330652172) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 8560262104693537964044) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 3342703) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 139648580960286) (lf 12953460909) (lf 12953460909)) (node (lf 16309215443) (lf 792718756635082774) (lf 16309215443) (lf 16309215443)) (node (lf 70926084202601) (lf 8781587010278994346006) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3825410069) (lf 900818892459933748) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 139649654702126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 1130522265537675312) (lf 14564368537) (lf 14564368537)) (node (lf 16577880279) (lf 9445561724836340236336) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 7822338305145354944536) (lf 15369281669) (lf 15369281669)) (node (lf 17114325175) (lf 9371954913417183887446) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 1153059509691744372) (lf 942187) (lf 942187))) (node (node (lf 1215997190170861574) (lf 3350935) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 6936768500368374268044) (lf 116558702215196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 698140415144149006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 7969930266636251168782) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 1130494776941264932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111225898279995991730552880) (lf 7969741127546529169444) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 119309428007061) (lf 15033720928) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639129) (lf 117659824472116) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 972878684984377400) (lf 1810587) (lf 1810587)) (node (lf 16577798329) (lf 9445831940813982957616) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1122439) (lf 3375389) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 8855148809891132719132) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231151800) (lf 1130485978969063432) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 860261) (lf 8707610875103090622472) (lf 860261) (lf 860261))) (node (node (lf 11879440525) (lf 3359063) (lf 11879440525) (lf 11879440525)) (node (lf 91277957943850287122169870) (lf 8855220868584682405918) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845455) (lf 1130533258372415502) (lf 16040845455) (lf 16040845455)) (node (lf 1080994218402152652) (lf 7969822183543728963604) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118207768879251) (lf 864780748853870616) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 9372026947921477763116) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038103) (lf 1098968479434702884) (lf 14967038103) (lf 14967038103)) (node (lf 8892402629997261095088) (lf 9002947946860493013028) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1946329101) (lf 9371648634557661675544) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558540946620442) (lf 116560447045686) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 1130531063778312272) (lf 6241820701) (lf 6241820701)) (node (lf 1153056760108089528) (lf 9445804923614265196600) (lf 1153056760108089528) (lf 1153056760108089528)))))) (node (node (node (node (node (lf 286725) (lf 2056435) (lf 9076770976141740277840) (lf 286725)) (node (lf 990878240020267148) (lf 7379409281792660979736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056381) (lf 123157516910646) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 1098992668690514000) (lf 14832804045) (lf 14832804045))) (node (node (lf 10268778629) (lf 3490079) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 7527046286976412385308) (lf 11879637129) (lf 11879637129)) (node (lf 1459221260487196744) (lf 792718755695558664) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 958565) (lf 8707655911099364409352) (lf 958565) (lf 958565))) (node (node (lf 11879424137) (lf 3293529) (lf 11879424137) (lf 11879424137)) (node (lf 131403384971431) (lf 98966650126366) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192781) (lf 1130538755930636302) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994217999302828) (lf 8560262109091584475156) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118207768879239) (lf 734173611149213724) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 7379517380278345973806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 792724804284579878) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896947) (lf 9445705833427346587684) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 872488965) (lf 70927023743073) (lf 9445831962804215513176) (lf 872488965)) (node (lf 6509813785) (lf 7822203197156533583896) (lf 6509813785) (lf 6509813785)) (node (lf 4094074925) (lf 117660629778496) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1062977063663534184) (lf 17114587351) (lf 17114587351))) (node (node (lf 24740957888523) (lf 3391789) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936280432230564) (lf 7822230220953321111580) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047028745) (lf 1130537656016338952) (lf 7047028745) (lf 7047028745)) (node (lf 7986798631) (lf 9003074032256896827400) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 1369155862660497452) (lf 112160789856286) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15101206733) (lf 1130531059751780372) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485231) (lf 9002803823975835500566) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677910037) (lf 11544059948) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 8855337970971087274030) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764505) (lf 1107976778201088038) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443416757) (lf 8707836071577133973542) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 7896071238244798824472) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 117661435084876) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 1130538762238869612) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112710479093893) (lf 3506487) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926672416805) (lf 9371810766343270563868) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925323) (lf 972862741059141644) (lf 1925323) (lf 1925323)) (node (lf 1621357445551800392) (lf 6493992582353198022670) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 86321931657349) (lf 3195253) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686381) (lf 95669054717996) (lf 16174686381) (lf 16174686381)) (node (lf 5973385299) (lf 1130522263792844822) (lf 5973385299) (lf 5973385299)) (node (lf 70926084186217) (lf 8707836062781040951318) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3825410057) (lf 12215148598) (lf 3825410057) (lf 3825410057)) (node (lf 35737953542169) (lf 8855256909476329340980) (lf 35737953542169) (lf 35737953542169)) (node (lf 8265118743802991411352) (lf 1130533260654116912) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16577650871) (lf 8560262124484747264048) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 8855401009271242670104) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 139654083887216) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 7969660047360073564168) (lf 1876131) (lf 1876131))) (node (node (lf 11745222791) (lf 3547567) (lf 11745222791) (lf 11745222791)) (node (lf 8707709976289488437388) (lf 123155772080156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 1130494775464869902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 9002983963562884136974) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650343447) (lf 3408255) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579237) (lf 7822320301741961707564) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 936838892849070116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363537) (lf 8560081973902582349860) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 972878684850667656) (lf 6420169582758764707864) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526453) (lf 7822284278442500816950) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1062950675384467512) (lf 1728715) (lf 1728715)) (node (lf 16443580633) (lf 8781587028970692018232) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1106053) (lf 115457138711704186634747966) (lf 9076843033735778336848) (lf 1106053)) (node (lf 2080563215) (lf 6420241640352802766872) (lf 2080563215) (lf 2080563215)) (node (lf 2056383) (lf 109964048269376) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1044953871208480856) (lf 1826911) (lf 1826911))) (node (node (lf 13490135177) (lf 3195173) (lf 13490135177) (lf 13490135177)) (node (lf 15637733513) (lf 8855211860285916020764) (lf 15637733513) (lf 15637733513)) (node (lf 1459221260487196676) (lf 936833943771676680) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16443580645) (lf 8560117987306438590472) (lf 16443580645) (lf 16443580645))) (node (node (lf 96766553849992) (lf 3318163) (lf 96766553849992) (lf 96766553849992)) (node (lf 7010555477762724118670) (lf 8264961087021922041886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513271053890756680) (lf 1130493676355878932) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503584177088541573222) (lf 6493992586751244533782) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 118209782145171) (lf 1008895937198424092) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 8264961095818015064110) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 1130517866820010022) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880275) (lf 7969786164642314584102) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483134469) (lf 17249067249) (lf 9076870070726705397868) (lf 2483134469)) (node (lf 6510092317) (lf 6715425574329711493144) (lf 6510092317) (lf 6510092317)) (node (lf 12953559213) (lf 9372026958916594040896) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 1099005862830047336) (lf 17114587295) (lf 17114587295))) (node (node (lf 9887652997285959254020) (lf 3408175) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1044936280432214152) (lf 7527091322972686172188) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333745161) (lf 1153059502443986952) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 6493929530858903093260) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465171) (lf 3195245) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 8265105202209998159902) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948553) (lf 1130537656821645332) (lf 16174948553) (lf 16174948553)) (node (lf 16040911023) (lf 8560117995003019984918) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910025) (lf 918829992434565166) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 7896161322331974303790) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 828759092217905179) (lf 14564384969) (lf 14564384969)) (node (lf 69826975031351) (lf 9076870032243798425638) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 10773348923200854310916) (lf 9371810764144247308312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341855) (lf 8265105231896812109908) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214430691536) (lf 1099009161364930670) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1171471) (lf 3309881) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 8855337961075482624028) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 1062934733606715404) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145189) (lf 7674593210272011567118) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235077) (lf 3162487) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174817457) (lf 98967589650476) (lf 16174817457) (lf 16174817457)) (node (lf 7852433429) (lf 1130533258909286422) (lf 7852433429) (lf 7852433429)) (node (lf 70926084153425) (lf 9076843001849941131286) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 84122774184073) (lf 12886237248) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 7896071253637961613364) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 679963) (lf 1130537658700693552) (lf 679963) (lf 679963)) (node (lf 16577896681) (lf 9445705840024416354352) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1188963496369373188) (lf 3293455) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912193109418018) (lf 9372026936926361485336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 70922862534705) (lf 698134917183275016) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990891) (lf 8781325793804024987656) (lf 1990891) (lf 1990891))) (node (node (lf 1433743) (lf 3293509) (lf 1433743) (lf 1433743)) (node (lf 61026184060967) (lf 7527046288075924013086) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712271) (lf 936833944174329870) (lf 1712271) (lf 1712271)) (node (lf 13429734148749317144652) (lf 9445795893325266255886) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 47832447049751) (lf 3539327) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864357) (lf 8855355984270085161004) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 1044925283906158628) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856721) (lf 9445525689442251440164) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 253979) (lf 7379400274593406222360) (lf 253979) (lf 253979)) (node (lf 12953526425) (lf 105565330604086) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 1130537659237564472) (lf 1663131) (lf 1663131)) (node (lf 17248886969) (lf 9445705844422462865464) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1138823) (lf 141304358953199) (lf 9445831958406169002064) (lf 1138823)) (node (lf 999886538786652302) (lf 7527046284777389129752) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1400987) (lf 9371864829330008408128) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 1130533263338471512) (lf 8523604055) (lf 8523604055))) (node (node (lf 1006739467) (lf 3326245) (lf 1006739467) (lf 1006739467)) (node (lf 12416491657) (lf 7527055294175667142684) (lf 12416491657) (lf 12416491657)) (node (lf 1761415) (lf 1044920334828765192) (lf 1761415) (lf 1761415)) (node (lf 16443547813) (lf 7969930263337716285448) (lf 16443547813) (lf 16443547813))) (node (node (lf 114361021612168) (lf 3490145) (lf 114361021612168) (lf 114361021612168)) (node (lf 8781505959783715618958) (lf 7527136360068471586846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206729) (lf 1130500273425743892) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735787) (lf 7674593214670058078230) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782145159) (lf 819744752982736926) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508519) (lf 7527136368864564609070) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287234073) (lf 1130531060959739942) (lf 53332287234073) (lf 53332287234073)) (node (lf 1675403390463279188) (lf 7674674288259443916838) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 303109) (lf 141304358772929) (lf 303109) (lf 303109)) (node (lf 1297089473536049176) (lf 98966247473176) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12684992669) (lf 112163608428616) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 1071986464089030764) (lf 6510288977) (lf 6510288977))) (node (node (lf 13758472331) (lf 3244337) (lf 13758472331) (lf 13758472331)) (node (lf 11611234443) (lf 9371765730346996776988) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 738675560435449868) (lf 15638143177) (lf 15638143177)) (node (lf 2023655) (lf 9445561705045130936332) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 123155906297886) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 1130493676490096662) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 7969930271034297679894) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48929945346057) (lf 1144009973803499566) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 117659421818926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493337) (lf 936845489918836784) (lf 123709622493337) (lf 123709622493337)) (node (lf 13798700558169410289718) (lf 8707691961886615994416) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 15369347237) (lf 8265042148516679974936) (lf 15369347237) (lf 15369347237)) (node (lf 17114341567) (lf 131955623329876) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 1153052356893474926) (lf 827427) (lf 827427))) (node (node (lf 1215988393071165446) (lf 3473723) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 130304812916909) (lf 8855355975473992138780) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448781) (lf 1130538755796418572) (lf 5436448781) (lf 5436448781)) (node (lf 16175145161) (lf 7969822180245194080270) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136348821) (lf 3309943) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573217428) (lf 1130538756467507222) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 111225898279995991999184976) (lf 9445831926520331796502) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 119307280507017) (lf 1008922875703066708) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526455) (lf 7822338320538517733428) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 1153059505128341552) (lf 1810643) (lf 1810643)) (node (lf 17249001689) (lf 9076861030542101807152) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1188989885655097350) (lf 3277079) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11745419399) (lf 7379409283991684235292) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 698139315229851656) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3244369) (lf 11745222791) (lf 11745222791)) (node (lf 61026049777679) (lf 6715398556030482104350) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 1044920335231418382) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823949) (lf 7674593213570546450452) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 84023517546408279848181766) (lf 783715955561054232) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 9371909854331165917228) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1130533259848810532) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419314353) (lf 8560226089090658467876) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269907) (lf 8264843990133075312664) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 8855355989767643299894) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 972891879123910736) (lf 6510321741) (lf 6510321741)) (node (lf 1153056760913526968) (lf 9076861034940148318264) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 1335435) (lf 9445881521099733975230) (lf 9003074076237361938520) (lf 1335435)) (node (lf 2080612377) (lf 6641611576436974796824) (lf 2080612377) (lf 2080612377)) (node (lf 1548349) (lf 116561118134336) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1130538760896692312) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3260711) (lf 13624254603) (lf 13624254603)) (node (lf 15637881009) (lf 95667980976156) (lf 15637881009) (lf 15637881009)) (node (lf 7047094345) (lf 1130533257969762312) (lf 7047094345) (lf 7047094345)) (node (lf 7986815079) (lf 8560262102494514708488) (lf 7986815079) (lf 7986815079))) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695688749) (lf 8855301933377975222302) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843409) (lf 1130517865612050452) (lf 1843409) (lf 1843409)) (node (lf 17114734831) (lf 6789194535126662774806) (lf 17114734831) (lf 17114734831))) (node (node (lf 7896026202252887867526) (lf 783720904101576748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 8855301942174068244526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210304249880) (lf 1071947981182058534) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443662517) (lf 7969930279830390702118) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10000375941) (lf 1157564758318907584) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 8855256894083166552088) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 123158724870216) (lf 4362592303) (lf 4362592303)) (node (lf 123709890961617) (lf 1130537662727225452) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11611119757) (lf 3359031) (lf 11611119757) (lf 11611119757)) (node (lf 8633859947400709554314) (lf 7896071240443822080028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874766045320) (lf 792718755963994124) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13282160193960349040712) (lf 8707836057283482812428) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108257235091) (lf 3375473) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450157) (lf 7527055302971760164908) (lf 1450157) (lf 1450157)) (node (lf 14430134419) (lf 1130500273559961622) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 9002947939163911618582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972893717) (lf 954862087988478004) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 7084369478396991160372) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 1044931880975925296) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 7969930285327948841008) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 10134610055) (lf 10134610055)) (node (lf 99517413499013) (lf 112160387203096) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 131955757547606) (lf 12819226783) (lf 12819226783)) (node (lf 942115) (lf 1153059509825962102) (lf 942115) (lf 942115))) (node (node (lf 10671480971) (lf 3375425) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488486564) (lf 9371900838335818137628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1130485979371716622) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 8781587005880947834894) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308953267) (lf 8265006130714777223212) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854716052) (lf 792723704772952100) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507192107241) (lf 9445480653445977653284) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007049) (lf 16107462768) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515703) (lf 123157382692916) (lf 1515703) (lf 1515703)) (node (lf 1827027) (lf 1130522266074546232) (lf 1827027) (lf 1827027)) (node (lf 16577667257) (lf 9445840948013237714992) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 13490004103) (lf 3391773) (lf 13490004103) (lf 13490004103)) (node (lf 12416508069) (lf 86871887822876) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151792) (lf 738675560167014408) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 9445480638052814864392) (lf 7047258149) (lf 7047258149))) (node (node (lf 14026924173) (lf 3424599) (lf 14026924173) (lf 14026924173)) (node (lf 97318524510375) (lf 95668115193886) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978771065159822) (lf 1071941932995690510) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1080994218402152620) (lf 8560117993903508357140) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 87421443301511) (lf 900809545872900120) (lf 87421443301511) (lf 87421443301511)) (node (lf 103915996881045) (lf 139649520484396) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577650839) (lf 1130537657895387172) (lf 16577650839) (lf 16577650839)) (node (lf 9445818464106941382832) (lf 9076734923155465437220) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85837127663780156267462668) (lf 6346391613663047041048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 9371900852629469298742) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1062963871671484496) (lf 6241755165) (lf 6241755165)) (node (lf 1153055660596461752) (lf 9445831945212029468728) (lf 1153055660596461752) (lf 1153055660596461752)))))))
set_option maxRecDepth 524288 in
private def p33708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed28cbc02d22f5464e35684b7093215d42b98f111efe012c8c8886510c6216c46e890f12ba2564450887323263d6c11e86a7073a09ca8c9c6ad096e12642b98f7f0aea3c448c98399232b0a347b85193a3261fcc7b851938d5a12dc24c85751e22012c2b98f7f0ac206d40bb91930f6e1a8c7bd84fb041e3b228c9c7850fce3df28c8c02d00e5441611e81b5072a441403b518f85da09c28c6c4630c5e08628c5c92b0d8945868b088a2a3130e541b89187a1be45428c2c37d02bd460e48788a0a30319bc399517f8cf21b128bec2ef04e145ee34391798a9612328bbc28f050e3ddc7b18741219a11b487e8328a2e7069435e867d0946438c492892b12be243c475886322e6073c77a803522eb153424651739cea0abc016807506020124764517180b6090c08d811d00463bd40ed815b040645be0718114a2db0a2c8b5c1b11ee145a6025800582ea001403a51678d3e1e143db85610ac63dd403486bb0932126c8af84b9125639d4487804b005a218c8b2c1af00e9458e1ce9150a2c3237449686c0a2bf126c8aec67d0d89456e495915980ea455e4878862a2ab1adc1ddc05d09310ee61dc8409077505ce027820f02e5454e02780970019439611d90e4a2a308f489f514f81da06728a6c23d072e09cc87b86c6a29722748a4c95310d9451e33591458aea12628a1c013001e06628a0c23d04e2440c03a513f8d42014c139438d8a3e439a1c4c38d08020e2289ec6010c3a191a89dc1830c52160289cc51d218f187c325508f8c561c7c40d494588c2423a0d0c42108462d3a0cec1a100320672383c7c5218d1c0e09081588a5714ac2df88390c9916ce30085b30c8d199638386650e0522a64a288a8a26f0acc17e5135880a0ffc311821aa26703c4011513188b6117c13d512f88b20eca896c121033544ae33186650e6544a641e864ca24f3f8c7f387371fc9413e17e8803209d445e46e892c914f445c453424f847600bc165824ea24b04840af51238c4a17c2890c1210136008a7e1cfc31f8a1cdc7e0511792c2259a0a1c143222d447e35c827aa23b180c87348e785160c42327c3f10901193632785d50c99236e4b783fd11ce236a88dc3a3223325a4461c95b1185445e304903aa22b117c848420b83e6082a889c6230c8d14e629c8792928f257c4a35111848a0adc011510f872e09ca886c01b0ce9442e18288190e654426449894992762522883c2430d6a19d2882c2732207414442d456f825215bc2a1510180e6223e44790ff92be217287ec927116f254c45b50fb8d8643e613890f7a0a2248a47cc90f11f143d64ae88b29a5f37bc1b68d2e8f1f19d4403878f0be143ce21f8474a1e317742f784e2957308ec1274a77957229dc11289eea1df06ec0d78d0a8f17201c3c550ed8cfa127c24550eb90d22242874c4c109c5439e30f86468f171e2c2f850e586da19fc0198250a1c719f425186c4a1c308f4029839504e2437e1e590dd9132257446450db8242056a86cc62f08c62082829c45b20a5435e30384e2a1ab115c40287bb1066207a10cc1f50431434e2fa85910c79120e6158c63105231920b1c4c7101218ac392882108161b9a0aec15d0026058a240c48307fe1202423c00d108e2112868c8050f76207c2ef8792a0db4114488432f865e41b2867c461104543363a090cb8d3a1b1a864c67f049d431e22e881ca18b0edc2c083570a6e0582425c5730931210e46488cd1086212c4a7892921871edc32a86c4a14f000485350c18f4e1fea85fc4b3217b1ab424c50bb86ae0ed285cd0ab119542de090819e9047201441150b592762332859d0af0d89252e491893592ba24d2426c84d129542c66808cff0be142be8558924a15b243c47750ab92be223a854c5610b35225e2ba84b10931213e4278896814707e405150a78cfa1b14852d0730919428e49d8904a143180c260851109c5427e12a8022a13b13bc84dc4ed06294266402827b0d6a1ae44115097848609ea84ac121033105560aa81430045053e09f814f0045424e2778db68413182410450918c5a07d407c821aa10307cc840508f900a18ac3988820a11b090c35d827aa11710c423f486992a621a2844c5c5207124c64a98930a10f257c475508580021a0c379848b1262254c47648fd92ca23f2841c87f122524064b088a691ff2464480485190a223fa840c60b0862082a83fc8ef121e225283ec6d9097d41ee475895f1205032e30580caa0f3060c0f3481d900a207283bc0010cfa41d624586c520e723ac4af8924a0e31b7c37f506f866641aa4b1c75b1287258c4b2893e90a7214c4a1506d885e11e2835c3ef08f141a61f29040a0cf0914123841ca0cb0ad41715059887a416243fc96110fd418e129843305b941862118b6a917b23844b088bca0bf14cc2b3505d886a052481d505b8416081c21a815ea0b30d4c1d1505787ba079a82ac15103d1414e0fa8181043141464ae889891cb25bc23a885790ae239248ec843123a1982827d04f102502061ee8081030a079a827c96b1163251445848ad92ca22b2826c1210045412e0fa821aa0930964155488592ca2212823c96d110f2464443504592ca258a821c3e3208310b423c503f88660b7a81ec6611246257448e40cb83e6032c21b820a90ab2154441420983e6052c104503b83e6082281cc09303d140de37384170be1) (ReplayFast.packedGroup 6 0x1449691ee80f347a40028e75000612bc18d86bd055201a48f88f11074e47b446e8865233e3bd401481c300f147ce01481c300e947b68f68004a3e3001425781b700ee219446e91ed925a47b47bf869f23df1b14363867b0ea23df43f28f80a3db24b400287d30fb23df47c0867b0ea21b228f5d0cd125224ec466919ca3d3001435e831b055d000e0018f74a3cf1aec3598f5b1ef645f611e917ca3571a848c7409f813e17c285bcf7d0f631f8c7c040039cea001418d86bd05520abc3f887df0fd60f7c1fa8f811efe3df43a8869f0cf61e14360892312562574487886b129e218c03486bb211a0ba485b849b093215842ba87b10f6e3c44406804b1ef613ec76480dd01b2059c001806ea16f01a40028f7f0d3e19ec7c087510d8224ac487886300ee42dc2ba91aaa16f24944af88eb000a19ec016848d0a9e3bd48f1804b216e3c428f2cef5005206ec03a51e3805a4776495890f10c601ca8edc69f22bd46a636f86fca22f219488b86c2a333445c43250cf8e62433a7bbc74b0d8516663dc8074800b3ddc2cc91dd1eee16643f98f75094a00128a2c11d035a05d286ed10300dd2f0e451866111ba248248fc067228913e627c85f08f2f019c2bf84988b331e5c7ad85991efe1a9c7b88f770d5a001424d91a900ba12648cc8561047a247c3f08f7d0f0a1edc4aa893b113e437248fc7971eb616647bf86a71ee23ddc3568005093646a402e8499233208f47c0891f178609cc13780511d9213ec7bd919b8202466a48fc91f1eea072c7b850dd84e609bc0288ec909f63dec17791da97873dc43cb8f5b1eee1ab4002849b2352017424c91991132257446483cd08de476a484c6070ab1166648f8f75000a126c7bb87cf1efa152c7b886ad2352017424c857f1e2206e43cb8f5b00a61f547c091990ac208f42cc86a51ef613ec76482a11ec60bb4237826d21ba0f3231ccf7d1ee23bd41c4855b06e22f0a2ccc1b900a608f413988a311ba242431c8598923f3dc43cb8f5b1eee1ab4002849b2352017424c91990ac2212c8a28f7f1e221a9c02987e7123e3df28f0c9551276227c88751a98f2e3d6c7b880051eee39d48f180671e220e540da91e51efe4784026910f1132257446483cd0fda46a28f2ce751eee00143ed91e0a3c739d43cb8f5b1ee23ddc3568005093612642b0919923c63df48e58f7f109647828f1cf77000a39d43f391e1894a3dd28e5c04d23951e5e7bb828f0f2e3dd400284a51ce946de23783cc8f2f3ddc7b887ed0f2e0a3c73a47979eee01a44258f7f228a3c441cc8f8100963ddc034802d236e0a247b1846f00de1e5c1e648cf921e233a8c1c89d12a621b48c151df83820dc486f492f92be24ba8eec2a31ce9476e1508f62a3b31a1c2a7879aa1bf0e5c86f910ea3af03648eac95d10d524e64a98938a36b0b2434184db2369474e87a8326a38308f48e051d191322574464919ca39f1c4445188dd12794736310864aa307083c06e51058592136c05848d188da0ca245cc96511a20ff23cbc8cd12762182002cf771172011c034806700ba3d6c7888e750f2e1fcc3ee87e91eea3dfc7be81b7073a1a9c2b187850f6e25544ac893b11ba218443d80048f2f019c02e80691eb639d47b880471e2206d48c191050d4e3dfc3e78f7d0cb619443cb8f74a3931b4433a479780ba1e5c73a5183805a1f6c03a8f7f10c6460c887518f847a463a8b7c20f02ed289634686df0ebe1c0245cc8b91cea3ddc1518f710d5a12ec24c828f05423d6c8cc91cd228a15fc7ba8f7f0d4e02348e481210076072c4bf8a2522de008a8e4c57f1efe3dc42b08ef5038a47228e6c28f1eb63dc42b08f1100a6157c0468a3903723dd43ed87e71efe3df48e5c6a7123f443c3c287b7123e228a2afc7c70771156e2ad85d70abd47262a680350b36240c483895f121e23ac4ab848d0caa1eda8e3c42f05b947160e58f74a387182410351c184e20ca487ad0f5113128967b88f6308da3d6c52180fb1d920bb4512845308f2100c18751bf88a20ecc200847890e7257443946578cae19448dec39504e546ee26084fea21f08f48875199872e0e548cc8f7ea37300b403a51b7836a073478891451ee946d636e86f28e1f203438751a7823a05d28cac03f2099451635684b722894646336802290971aac25b884aa2f3257c475917a91733ddc8bc86570ca246dc7bf88b91eb646447b887e923694646026839704e642a644c895d10b6464245cd195236e46e47ba81cd00ee219443188dd121e24244ac88cf11723dfc85482891ec542a635782430caa19448d3838f04f61b641748499215215847be859d0f621f847c0846f104e0ca28dcc7e7236946de3e791b58d0e3df28d9c7bb0ce946c63158822923f23744ac48ef92be247c3304797805a152c8bd8797109b213447751af92ba253a8d6c1bb1de946ae0d78f10a327007406651799eee464c7ba91ab1ee21fa47be828d1eb601348c8885d12be23ac0169178a15312642a590a8a357464c7ba81cd00ee219446e89090d5a1b6424c85610b3616742a58f7d0fc218e47c051a7a34e0f328d4c4711f01469e144846d1ec5469611e804d221f1a9c88751a38dbe1c0203bc077000201e28d0c02d0919467e0e890b6a33b11b41e6519b85de3d8a8ccc57f1e2143fe27d81168f7343fc4754201840205823dac7b90cb6)) (q (ReplayFast.packedGroup 6 0x1435081770006073c180d0f71de905de788893d1ee206c449e8f71000621dc788800502ee013c76482871ec613ec7bd869d0e820c041d58f7523ca23647bf86c1124624a44ae893b129e23347c043ab927a3dc47888177000621dc0278ec9050e3d8c27d8f7b06020eaa2a8c0e300450eae00284a310850c06788817710ee000c02d804f1d920e3c173c0ef211905de49e8f71000642dc7ba88d91efe3c441cc88770d76016c2bd849b0932158417382871ec60c04764820f08da05dc1e688cf10f10c0643b8003127a15ec24d805b216e3dd41438f63007600147b888d91efe3c441cc869f0d7612642b691e50c4a15846b38d6909ea13ec2f88f7b0aa245c43a0830085cf001449e8f71000642dc7ba88d91efe3c441cc869f10ee1aec02d857b093612642b6913f0ac2090c6b38ef5023a00d40ba887510f6257c46e884512b21edc3da865f0f0a00347be809505ce3b248a98eb30072008c1d5812b041e0d7450142e7800623647bf84fb1ef620343d842e185c2100c17351458bb213fa180c3010d8144fe43b86bb0006016c49e857b0936126485b85b11ee942de49e857b0946001249ec003051621da180c30102e921de7888f5b127a21da4abc48d22f615148c28f7c927b014c00286a1047a255c7b190b71d9213ec7bd874105de09c445188dd125a24f438890c38ca61b0285bc00500a61a8411e82ed230609c24abc29d000521de7888f5b00a600142bd887709463dd243bcf111eb63dc41ca800522a222644ae88c900a615ec24d800311b20ee48b583cd10ee076c77a8471231242da43bcf5b1ee2001400186bd054e21dc0808ec890ef0e54002800300a6454444f893b10ee01744ab8f7b0d6612642b0916e92af0e5417b8335144115ee8b38f751e2200147b8857b1eb6241e11e86a1072a47cc89f457b8af602340014843a3d600122bdc0051ee2459c7ba8f110372000c2bd869f0ac60e64421915f079623741b2887b228a05d477a811b0076057c2a2859b120a241c49d890f1252255c861457b9ee21aec8b38f751e2206e4001805d1efe46f424c857b0f8e423417480ef23d245dc7bd51fb812e03628f4cec91e22359c185821d041e281a8dec091000501e601a8078a2cf3c448b3800311b23dfc8f28005237a45b634f874722c5459e002800311b23dfc34f91e51e223dc473a8f5b23d2000c25c805d0d7612642b088d91efe0e64002869f23ca1b14421892312ba253c7c0d1671efa000c46c8f7f07321f8c7c0846f22da0f3246cc4b90ae64552441c88307fa246446c51f586ca057a8ded1bd1eb547b6107809701ad47a61438f62a3cb19f400250f9847a433417790f8a1f708f4177874121f546f61458002a2b71b7c33a50f7806a438c83980789ceb443c3a3d0f70d890eae121913104290c06439892284f7036404b8eb2800739d400284a71cea000c7ad804d000a000c7ad86a10e8e3dd473a80050392456a001d1bd000501e633e917480070eac2b087471eea000c7b18e75000a3dc40e68079008e013402580491eb63c4476482430d7615fc1808f7f04f60e3c8f7915e80f33dc43a38f751cea073400283ab00f215fc8f44079800a1af403c8069055501e61d580050e8e3dd47b88e751e2201e47bf91e50d6e07340018f6323da1a743508f7b1eb60c0c3e3827aa3db456c00251e5800a1af48d6c24305550eae3a38f7500063d8c73a800523ca46b41d58f7f0d3e47b40338285233e3d6c1c7823d009a09cc8f9c8a311ba24b487151eda3ca000c7b18e75050a3d6c02680051cea1d1c7ba8ef503860eac8f4cf7f0d3e456a1d5d1ad23ca0eac8f48ef500ce467a8f4d1e50e8e3dd40018f631cea00143e982851efa3d6c33d86a1009a1b148cc91f2a35b001478891ad1eb61a8473a87471eea012c0db915b805a456c8714863921e218c03b51e5800a1af48d682aa80f3158c03c51ad800a1af43a380690d7612fc24c474780063d8c73a80050e8e15842b985751efe3c4403c8f71235a457c46e886510f647928d6c39d235947960d7916880f30e640da915f11ba01e28afc69f23d11d1e0018f631cea1d1c8af804d235b0a147ad515f8e8e39d400291f51e2247b48af8f7f0d3e46b48f251f7847a0bdc13851ad80ce00148cf838f074e3d6c11e91f704e5457e8f691f51e22019c3a38e75075646b48af51ed800a21948f688dd1eb624b48fcc6a122b947de45188dd125a1b1433d87eb1ef947d673a91f5035e457a8fac747000a218c48788a123da3d6c8b187df1efd47b63a391bd80060a147b147479cea3dc43a381c700ee39d28afd1b91ce91d1e0018f631cea0014432874711ba011c026804b009224b47ad8f111d921aec1808499223e46f23a3c0031ec60014432886311ba243c49688a10e8e019c8f68f7f0d3e443c8af8f5b23e31aec24c51ed800a1adc3cb915f0d3a1a847bd91ed1eb5476e11e82728e8f218c48788a110ca237449680051e223de47ad80690d761d1c24c91bda3b63dfa7bcc23d0d4246f23a3c6b710ca237449680031ec60014034849922be194434e86c91ef61cd4181908d0f8a1f5c3998f810dbe1d1c7bc51ed8606447a8d6d19f2359447e03282430762447a8f4c92d12b2430a03cc86510f645a2001d1e91cea000c03c91f11e2215fc0e480051efe1a7c25791ed23df23744328076a3db) (ReplayFast.packedGroup 6 0x3aca87bc7530d8d437e343848c94af295c82d8a069edb3d942b18f6c9d93083c76480dca1b30bb44ab50cf841e280a864c7ed090142de22d8214a14b0d6409550998a9a3dea848c5e10c8d423e26b80311d66142c846c87111d91b2649186c78d921944363505b8c46085a82cc05d217940de26280a29f0318b410b4f7f89ae122a7bed0731ee13dee7b8867d006a42927bbc05123553dd635082709ee319f43614f638d6612627adc73f05ee2e9a788c05105da3bd6138914b01b93b268a5826c9d67135c8764e758ffe1e243fe4d698cf61b226b3c121127527de36887db0fce1d1c33a496588b20ed24b0c0b30045257e311904a92bb181421a820a92b720c43264959812e0bdc4abc0d9229609c24aad0e70c3e45124a9c83b0901253e3168463209524f65248a0b044227da49dc19b033e116c316904a925b1f8424049218dba473a48cd0bd054d245e0688846921f1a848a6490d809a4502485c1f320b5241635090fa91ef19e47bb48f38d4243e2475c6a11ce9237602690de91af090c84c48d5901240da469c0492355233e1cb91ca919b01348ef48bf8e7646d245dc04d231d195e029865691471da4885489984764322126c23b0499094611d825083ff07b40ff489787824162109c1ef042509b611e826c84e308f4138426f847a09ba407c803101d205640188149023200c40848139006204a03cc4a300f1216648c88589117246448b487b923223ca432c8dd10c921be487886e823f256c08f405592b60152421c9611085174e4b285d290f3259445f487592762552438c95311ed21ae4a9888a86ab257c1aa486792be219a420c95d1081198649086608ba7242c2e94859921a174a1fec8d507f9212646b83fc9087234c1fe435591760d5208fc871023d015642c8054801b2124006484190820032410c1f32385207e30291129037168489e47b180ce451a29cc8070a71093e342824e8f2f2014847432f88a60cba3c9c067112d04ae0fb812a8e8f201c3c942bf848a0afa373c805103518e6402881e8afb2014410420583e60812103c1f3040d099612082648af720243734363848e0d8a10bc1f5042d08760fa821c842b07d410a45518c56433a1d5c6b70f2d0c0640290d884f701a4846421b8d4221b20bbc41108160ed2002c1790045000e10d8003000a0a2c7b88177097247120bbc00302ee0a2c7b886bb0436016424c857523890016002800304f619f425c8f7509363d6c350821b034a43dc8718ef5124a257c47583011ee20eac000857b04e50c0600184b91eea072c10d427b9eb609ec7b880050d4208f410d81a5000605dc02c83011eea47942ba84990f62453c359829d071e3dec4218f6286030014350821b034a000c18084fb1ef6128c87190f7124a3bd44af88eb053a0eac7b1800121f10c0600286a104360694001817700b23b24028886a84f73d6c001817700b2001435e83bf0c72455424c8f7f0d663dec8f2827b10e9086e10d800302ee0164002830104861aec24c87970aea3dfc7ba869f0afa128c87b8ef5007604842a8457d800a086c0bb83010d761e5c7bf869f0006016424c85751eea1584121857d0946438c87b8929050e3bd449d803b02422414011859b0a8a436c05981148afb00140bb86bb0f2e3dfc34f800300b212642ba8f75051606248b9908c860300147ad86a102ee359c0018d69060215d42bc857d1eea18e47b881d510f23b2427a85f1094643dc1f58ef5007604843a3487980a2000c0bb81d5000a1a8402c886b90f20e3c25190e321ee248c14e8ef512ba3d8c84a886b05da083406e4879a3ca001443bc4a304e518e60bb857f1efe15d47ba80051eb6000c35e83bf0c72014443ac8451d9121b625190f6908b04041534639800a479435084a31ce90c060028f5b0d4208f410d800302ee016424c86b31ef60c047ba91e503ae18e47b887b1053a453c7b1838f10870bbc3a0916104dd1ec6001817700b212643598f7b000a1a84764829d00a23d8c3a0916123cd18e6001817723ca086c02c84990d663dec8aa8f7f000a3d6c350823d072e09ec76487b123ca000c00288a311ba24b436087410c7109ee00286a100a20bdc88788a3113a23744a9892d10da1b043a0827b1ec50c060028f5b09460c0213dc27b00051ed61ef819c8603086c001817700b212643598f7b22aa3dfc00286a106023b2402890f91ec60a747b891e51ce90c0610d800302ee016424c86b31ef645547bf80050d4208f48f283011ee20e5c362892312ba22643d8d19b04dd18e60808f62860307541ef914e8437000c0bb80591ace0c047ad82430d7618e401d8121039e008c248912d226218b4078821a8e8f1c0c32fc60902bd18e600184b91eea0c047ad86bb0cbe001424d8ef50a9a01e4475895f1206166c2b090f71eea3bd42a681770006001434f869d1efe3dec145911f07621cc431c87890f9509ee083827a875705dc09080030076001433e89568603126c00184b91eea0eac00286a10cbe19f40bb80591ace35a4248830100760484896819f08b609cc02890a71d92151407890db02be008c21a906684e71a8411e874704e50c0624d800309723dd400286a10601197e2bd8f5b02ee000c1c7809300b2423435d82430922067489890908af7000c25c8f750936124400286a1071e000c0bb80590756067c09083008757))) (q (q (ReplayFast.packedGroup 6 0x48b642e908724571a2c7bf5229a0661fa47fb5227898615ea912c357076d42e685c83caa443046c754804d05123eaa90fc1c92041486e14f8ff7243640bc1448fab0d4a046c754804d052a3e2490f922104e20bdc911c4ef1dd9488608d8ea90056437290fc11b1d52404c250902f05123eac08d8ea9052a3e240159217243b03f4776521b8236071c75452198fd240ca90bc6a5009a485617b8073220609c2909c4a52041483e08d8ea90352070c8ffcf53123e40828ebd1d710b5472e08d8ea9051a247c7fb81cd2041423e0d78f5290ef070c3f990208237423c08d8ff70212404c151902b10ee3f5c8ff828b1f561a8433e80fb1dda3ddc8288923093e1b0a847d08f1d8542be438850ca11f046c7fb88771fae0a5c151828b1f1240ac7d5867f058a4844446889120a222dc7bb8eed09de404c3a991cb064d3b261078b0894af45cc24541d580a2423a08dc1d510ee3f5c08d8fab215e40ac52b86a5205e247c27d8f531dda014c1ca82ed1d91295e9078a56a42300bc1628ab8a41f483c3458f88a41f42bc14d902a94af42bc815811b1f56483c7a991fd113642ac52b90af2056075401b825106de1f9c819520fa15e40ac48f81d4a40b00d41b68250a3fb014c1ca91daa15f21dc7eb811b1f56075435091ff0cfa1b0449190511eee42bc776805309f63d4c81781d70aea0bbc137838f229d42be3508f7704e2472c776508f812e436208dc1d509720a047c4908f06da3c3401d81d503b642bc1b790330aa6057c0908f530236016c43b8fd7051e40ac8ff91f10ac247f4809849f0d8e2494491908710e63acc76180fb1dda06c40b9508f851e423c81550af83aa42bc90292098fce40aa902c365211f423c1408f88a3e711b41e7508f8cfa21dc7eb803704a242ac8ff89250d8e1b0424f869d211d42be1b2805b077e075443b8fd720660a047c483890d12076c147902b23e647fc8f8857523fa404c01b849f04a242bc36351fd9ea63e2443b8fd7021213bc76182e11dda3e0416281b1041e27fa8f9c4b903a943f619390fd0d8d448e2ea858094b305f409541d583aa3e2481088771fae0a0414b829b1f563fdc81591ff14b212a480981031dda11b49004a5990ee3f5c04881d51f120a6c81591ff20420a5c7fb82811f560234363892320a23ddc776810309f61df40e58a5894af0a6c7c44a15a3e6463a35fd0ab0d7d222649586c6879314dc891400d812e0b14017804f047604740fe800c83ab02340ea42378bbe191a0eac1d51ea640841e49013036608da1e4c1d51ea600dc3458249204221dc7eb81091d860b8416281b315722234448809123aa21a445b91fd142908de810849d03aa3d4c43b823701f63bb410786370122295a11bc50104923f5c76182e109ca0b1426b8a1683ab408443b8fd700b202149028ec301f604247769013093a18dc9048ff708da072c0ea88891196481c11b81fb041a483478681cf0791483601b868b22ea0db4905c8f1109e09421e4c703212a0d941c783c883ab00dc3459087215645d424682511e1a15141b281d5224948268109013093a48241458faaa41321dc7eb86c9054640aa903c46d039608e2902c8771fae021401b868b20420b1455c888d112222548ea8869116e42b48fe9175091a122c786854509ae073c86d901303f6040c05780971dd947f681088771fae12748fe90131dda025c27680af205e0bc4192822101b507560e781d51fee0db478652038a8a057a900c05105da1a848e051ff8ea61d04847d08f2025472e17791ca835711b40d551e78d162ae483f848ca16710bc23c8f5b88160b8a006c0af10d2003243bc87723cd2c2e7c08b0a90ef0a747fb8f5b10ee3c34150829320563e2435090e50cfe42ca7adcf5b20260404776805110ee3c34150902b0d420a741498ff71f124394446905104e20bdc847c4ed205d3d6e150849f205521de08682a1202640ac24f805d10ee408425c829d1fee0a1c7d582a120560434809834d066a04047768f5b205e3d8c2ba8f53036247fa43bc8771ea6073c84751e5851240aa847c1011dda043408390131d8618dc84782a1050e0a74149834920563eac7fb8f890952014435081cb0cfe00bc8f28a4304e624941e090ab04a1423e809849b0976423c815487782023bb402782a1050e0a74149902b1f563fdc7c483950cfe21da8ffc165050e0a7404680911f560ee47fb8395147147f624e84ef202547d60a491eb886a47a6305903aa3cf0a1c7d551e585263e248efc67f0d89472e27d902ea38b00dc24682510a8a47d28ded0130e7e3dc2275c3a7237a09ea272c4e50bb213aa8b3c03522cd470e18686b5212d46f613a80f903393df67be8eb2835706e41e64171823a06ac0b843d987b211e204ec6e3013946d63a9873f1ed146ae15e867481bb41cc36340db81ba002406d46bf924a1afa8cdc2f10e21462634691a8a30b19a437e409d813a0afa8c1c4cb0cc945de75984d7211945ce83986bea2e3115423f516f8f4e15528b6c55502bd45ae26a90eca11b423428651678a9a12228afc45d08394556201820aa2a7014c7bc514d86fa15528a5c67d22d9451e30f85b2a28318042ab450f8c6e143a364cf770ea641443644a3b83720e642b18a3aa27f18bc825513d8cf21d2436151318c061382885c67d04e543ee0a2812aa1f319ec3624eb38062) (ReplayFast.packedGroup 6 0x46dc1c79097212a067c185862920950c1e8de8283205501c68de902b02363aa4776804900e240cc3c6811b1d5200b48ff885d21561c2c8474071834a46f48158eed0e9e3f5c3f48ff705063e248e5811b1d5200b477680490e9e3f5c0d291bd20564794038885d21560a0c7c4868b24220c1c761423383f6083c2368232860f46f481583070d16423a183c36502363aa40168eed009206948de902b23ca01c442f886b10ba42ac843848d0916151426591ed204245d4786803f05063e2455c82c1060e464c0b051eda37a48228f2c11b1d5212943f39020a33b046c754802d0a8a154c909848c860f1d3c7eb91bd20560c1c7a981a51dda07ec107823308da1e361468ff6860f06948de902b02363aa4776874f1fae036c35a80491c8e390c032828d1fee467484b828305d20c2c1838f89005601bc42e885f210e42ac45b870b2066472c1b2836d1e1a074c090902108da0c9412582c51d8612942468545040210743c68362a397046c754802b009201bc42e90ab0e1640cc43090b50fc240d423783cea33b0e3c08d8ea90e9e3f5c8de902b034a3bb4024802d00de218485a828d1fee06948ce4201807e08028dec0db09da432c08d8ea91dda01243a78fd7005a01cc8ab892b21ee404a865c0db0236432c75451958cfe48428b2c45120d122268ab8888a22f19fc88b42bf8dca0afa3a7d1e501b63bb408d8ea90e9e432c08d8ea9009209f47c4802b00e51d3e3a7827d1f111d3e06d811b1d521d3c865c4ad205f13b480948638e6a1b1a3a7c11b1d5200ac42e90ab050a3fdc385903300d2036c276901322ae24ac43187e30d8e1d3c81a486381b613b48ab892b0d7a046c7549021039a1b1c43184bf1ec5218e06d84ed20262184851885d210e15842ce850721d91c5633f869d0e821afc90844eb804e012403940db8e2a40bc06d902b0d3a13ac8ab892b22b913ae4318f530e2a13ac761902f01b640ac34e811b1d52432c0268fab00ee4594809873f1ef9459635d811b1d521e4c90f50cb8e2a046c75484eb1d86009c03948638e2a046c75484eb1d86009c02591650e2a40bc06d902b0d3a455c49591bd22ae24ac06d902b205e432c3a088631fad432e38a902f01b6432c815486390c63e2408d8ea900961c542758ec3205e13bc776921504fa3eaa431c11b1d52012c38a84eb1d8640bc06d902b0cfe462c4319012a317009c34e873f222f445c039486382363aa4025871509d63b0c013807310b6475427791ed1dd91c5608d8ea901b6129c81545718ae215b42f844eb81b640ac08d8ea9094e40bc06d902b0d3a046c75491951f1219fc2758715009a3eac8c582851fae1d0436188631255462e08d80db232a0abc08d8ea90e2a012490e471589d6036c81591951f1219fc38a902f0d3a046c754918b00e913ae06d902b232a3e2433f902f0d3a13ac8e5918ba2ae462a275c1a502363aa4025804d00923d4c7d58eed0392071c8108ff70aea13aa8e5c715023601cc75451958e2a046c75491cb1dda012403991cb1dda40bc06d902b0d3a216c8ab9195126a24ac7eb87410d86194c8cd51cba3963c3481780db20561a7408d8ea901fe404c39f81bb241e01da8e5c04104821c5481780db20561a7408d8ea923963bb404d8063004604847a9804b00e6455c49580ff2379472e38a922123963f5a910c11b1d52012481780db20561a743a0921b80e6483e8ab892b1ee1472e08d8ea900921c54039919582363aa402480db205640bc42d905104fa3eac17b8f74a2fb06a403a4715823600b475444f98d1645d206dc0db02363aa4277901309f20004025804d1ea63eac48f91cb204212ac03b885d210e42ac84784ef2026046c754891f204212ac121806324561c547618f0d0136465227cd02f24363f5c08d8ea909f23c34014920f00de216c82888bb1f5621748558715211f0a0c7c4471582363aa4014868b04a248141b9922889f3036c277901302363aa438a802d09f11c5608d84a11d5113e690d8fd7205e036c27790130e8a018c08d8ea900e6216c42f9051116e21c445d8fab04861c54761809b007e13e401181211ea51c5626b850c89f30594817921b1fae22ec7d5824301b613bc809874500c61ab404d803f0e2a425c0118283024a0d7414684f9076e0ffc20582df0a1a132c06644f99c8e390c10184f589ea13e245dc6a522f91c5690d8fd7205e036c27790130e8a0ba4194846d08e63fdc3f7903481b7486c7eb902f02363aa477680db1fee1c548288713051a3eaa38ac0db1fee1c5408d8ea90092216c039806f02363aa42529021123e423a38ac11b1d5200ac14c8f8881b7046c754802d02363aa490d8fd7205e0bc402491ff10ba216c8559051126a1c4c7d580db0cb21d0c14190351f121f8438590328e271a9445d470b86de48c206dd21b1fae40bc7228e4105e2046c754804923fe217442d885f116e475406d80d9013223443a190512156186c227870b1022463c4b38fab05063e24345825106d60d9c42146598e26196438a51ff82363aa403781cd036a47fa90dd02f2442486c76182891f561a94911922f12b23bb2917c11b1d5213bc2509012a44740bc1448fab02363aa490d8ec3244248bc8099215244548d626592338d16122a90ac6a5004e4852917c295245e3e22918c68904a148be08d8ea924363b0c013922100e6)) (q (ReplayFast.packedGroup 6 0x30fc111919d15a248bc37480bf216548be2178209090230fc23c8451081620941978735186e30e405f85070bee42cc16e87570c7a1a5435e85830b0a1bf461d808d0cd2079c1568187212d4676111919ca45305241c3522384a60e12910c3f3140d47fe50391ff1076310290fcc3f04462b4290ec4950ce9486641d921387e61202907c51f0c99482628f90c6a40f281c41e91ff87e60d0c24051ed8b5a439a8f2c151070d472e30085b70719470e0308022a37b1c344b14a07940e296a8dbc83b08fd464e445863c940f069410f8227140e464a8cec0cb15a1464e61f91931f562b428c9c60515a1437e1f38480962b115c53bc83308fd258e4b18812940f10bc21b8a77162a08ac1108a06962b290c10f8b14a19f188c82950cb91620bea85cc45107b611f2815c45f2055416620882dea09b102c16f415782ae40ea820c33908a611fa81ac453062940ce3d788108bf7109c2fd80ad205f04e40ff502b81d6257a810c3ef20270d242404ff781d60c527ebc8ff12d93eae05f820a9f130b747bcc2b90df93d4e22883d120813c362278213102205943d583b69ddb09d41874ec38c0a082a754c68b2421391e0e7912c9c8b12ec82c4e418e160dbc85c4b0b809201ba48bc1c1240a1e3644780768b3300dc385907f22f5080e01f816103e6080c2f840db80be4132038c0db09f601c22a3c65104e1048e0918362864b0b04192436b80c2470a185c67f0056217442d90ab20a222641288f75084e0acc17a4307805644048ca4305839a01da17ac6a1009a3dd48ed8353088a0bf4458884885e71a8433f87530d8508e601681cd0b3245ea100c54f21bd05c68ab892b02371a843624071922e046c7548eed009200b40399157125601c40b8915d205505c608d8ea91dda012448b802d00e605c442e9087040101c60b8891702363aa47768049005a01cc42e908700e23eac350902b0403046c754802d0fe61fa4810917b206505c648b811b1d523bb4024802d00e6216c828885d2156421c0b8812d00e23eac11e8e411c8e390c7228ff704720c141c783b9076a0d748ed826d061605941a883570ca21a8417982f5091a40ac0338545123e057c81082010086151c7618f89012e09441b5902e860b08e418283072396412c31691ca860f05c418281a503a6408448b811b1d523bb4024802d00e6217c435885d210e45ec81990cb02e204848ce8f0d0f1a2184851830700ce404c31b82350b3a08342b081a294071a84871430b82e2245c08d8ea91dda0124016807310ba421c0e9902122f640cc865919d1e1a048411c8e471c86019c8c98201807e08040b0906712c10c167fb891702363aa47768049005a01cc42d905100e23eac7a983951ef240ac1828ff700e23eac7a9839502363aa40da82391dda085486742399fee046c7548eed00e23eac11c81c716160c2c7a98395041e3e04501430b8472046c7548ff7038e2c2c0b88121122e3bb4024802d00e621848518067033e15842ba830b20412c2e08d8ea91fee071c11c89171dda0124016807310c2428c42d905102e201c47d5838f0772116c8ed81210d4240ac033891f033640842b0830b8616167211ccff7122e046c7548eed009200b4039885b20a201c47d582391ea60ee41ca8f7920560c1610781e7096e2c2a11cc1a5236e3fdc48b811b1d523bb4024802d00e6217c435885d210e05c40388fab0242074c810917b2066432c786919d06161e3411c823508e2083481a8305071e442c3f0902a8f1b05c40fd91bd02c10c1606d8239240e11c47eb9035060a1e328e5c171238b048403381989e1b432c48b811b1d523bb4024802d00e62174855817106ca3c328dec11b1d5200b448b8eed009201cc42e9087091642ac0b88043007e3e2476180ad157146de08d8349060e045a8c9c30702210c2e31b830aa197245c08d8ea91dda0124016807310b641440388fab0ca21a2c33e918f1f1240ac14a8fd6a05f0ff408f88469e1b09441c08f88922f036c08d8ea9094240ba1e7c67f00561a84024885d10b642ac828889904a2234c7ba91db06a6109c17982f5046722e445282d082e301c47d5811b1d523bb40248f0d005208cc7fb81c100de21740b890871ea60f3c32886a12056247c8108877805212948ba43cf80e23eac08d8ea904663fdc78680291dda01240e0806f10b641448c78fd710ee40ac42e90ab052a3e243859033079e1f84238903490ef08cc7fb811b1d523c340148eed00920704037915712561d3a3c6c81908c905c642d887320a2217411e8395023a09b448b81708e9f129c8ae43cf90c242d408d8ea903820db41e7430ba0260c1e27680da84673c34119902b060e3f5c0388fab0d42046c75480291dda0124865807322ae24ac362867f05223e22183c0711f56046c75480291dda012406d8f771142455c03780730352070c2568f532042404c35987928467046c754887702363aa414c8f8900523bb402492190d120dcc037888f04a101c68de902b0f1a01c48de902b02363aa4776874f1fae01241838f89005647fc42e885f210e42ac435870b20660c2c7a981b523960d941b6868b1e1a4674119815c8617046c75481c70615423e34591c486170c1c7c48eed01b61ad43a78fd7237a40ac8e5836d1e1a0484032811b1d5200ac02491ff10ba42ac385903310c242d403887e1206a) (q (ReplayFast.packedGroup 6 0xcaa26cc02509b201cc03b804b039a1e0a26cd2cf004a17bc2ee849b11aa2c2c0378ce1009634d427791f10312139c00184d9142d23560e681b50f0735ac48f8d348de7009463f82af1ade0e9c69a804b0de6129c03946f38cf21cec36e885d10be24bc45b86f32596136467084ef00051bc63678405082e0b8c96b8933167e1b74967873b0d0a093c44889310de11b3e96c8405082e0b8c96b8933167e4b3c2ee85e50bde17ac46a8025196e31bc3428ab9111a41443678cbb009a22ea367c6dd0e7632dc34280251572224449886f32156249444a9157111a08ec00a840508264b9466586af051a330496e92e7123a1e0c33a868f0d9e334c1c2836f16994b9e3518cd5109613bc6638cb1039a2c2a972c69d094e1b0a96cc08525ad4b2e1788326967f4b3c6bc868519a2093c448889510d242b459f51cf83e6473a59fccd1004a17bc0f985dd03ea13a426d8b3f150e2bbc245848f2596328401d80871a5a04d450b52cb8bde17942ee85eb094202c470180d109de42c2499d2d7080a105c17185ef03e6177402184e91266334469684db0592473e0fe8a86926717742f784e925ae101420b82e3008600f401282591266473a87ac2ef0d4a013419390f504e124ce16481f309b61a0c45f8b3f150e2d2449982ef215a122c24781391a2231dc14184a71a49473e39d86dd007a00946378683239e32ec1418ccb094e1a7496588f7198a2494843916aa39f0bbc352804d239e09c296bd2e325b2101420b82e303ee10340fc92e725da4b9496b8310a5cb4b3c0fb81f925a24bac9728e3705de4b5c6cc52eba5a207dc0fc8cd105de4b5c65d52cfa5d64b3c66752ed8bde177427452eb858a0b246b952e9a5d20bc41768d9ea5d317bc2f285dd0bd6339417790b0a5cf101420b82e30bde17746e192e7197d4b66202841705c617bc2ee92d91b8632fc97192e789d2357c16592e4a5c707dc0fc92daa5b307dc0fc92d925b7090401152d9881a101420b82e325b213ec18792db0bde177497182c909d24b9626d92dea5c732ec6588cb705da0b1c96852e1a20601ca96fc1f703f2268c01152dd89aa136c66252db83ee07e40118405082e0b8c1208d73199e0b142f785dd09d2268c26b84ed1bfd4b660fb81f925af090c01146bf8d7e226296ac89925a742ac49286c0a5a307dc0fc899f00454b3e1638cb6a59b07e40fb869d0486008c965c025007a010c6378cb3094e1b0c49591572596070413f8cc0a5972c2c2778cb0a59309d41ee82aca58f1bd437b8674a58b1a4c2aa52c38c521f1c0ca8580a5830914121830ea57f06340c980228b4714dc2d18556a57b0e0495152bb85760c5295cc45b0c52065410c52b78c22184c61452b588b6060410a52938c52060c10b52318c52060c10c51a388b6064410a45a78b4e4a4a289c51323751d8e3b191a2865f48c4591832f044a296a959c435014a3b0a197c32f181d4ac619a8116a55f16ac1c652458c3a16ac3235047889e411a918c32f16464914918525b811a0d3492d5231a462303a956c7c508ba4aae3158638a533108c18e9298a40f100c1ff8277240d4aa6046834d02314a9e28a90e8a54b1a4c37f866f0f514a8e34b8264a543118418bc7c30c4e18e2189c31708160c4a94fc14b104149fe21a927ea53b20bc3e18796a5371f0c2a8529985660b4294bc1ff252b0294088528d8e424a32949c14b0aad4a464129208a51f1a44132528d88c215f2922c32f164649143029256a51703041035287866a03fc18a5245a48a303a936c5c323fd0cbe936832f250d4a26229831092a70fbc4a9528787de31044a9c34b12a541be229906ea4c70fcc9315285863e0acc37680ad05a149ee3869279889e186c409521f8dda30da197d26d16460cbc93c927b243e0fcc218928117514a0e26480a2a503114c19c8478a4f74674419927aa4ff0524102527ba43e4204621844b0c3649ec5b5527d8a0e258a93dcc3f186e209c3768507237949e693685c3107a483a834c45320d146063359180a4ef114423c52758c0a0e32939c2b3046549c61d38065212946f618f91bca39b10b423e5119a2322052823d047042520de41b91cca4db2c8c8ce883d24d949be45c88a5059d49b652d8227187d49ae3029208a4d30f9c23e519d87e2404a424c44703de0ff442488c31162467228ec51d24cf170c32645c989ba172431e526588060ffc20082750622205c1da5263886211f2840c0c1210141a619c9068a4c30acc18f82d0a4bf1304270525d8a42045a92dc3f50daa0aba92cc08d07d207a292bc5c30719493630288310c42493291cc4c9247149562218810a23b149c88e43d988a20f62929c0ef061d437e41d90de865f0cbc59152519fae159a927c3d708f1493628f864aa497149c3018646a47b02ec91e5249856a0cc4077873108c20c52923c825241d49161108ad0a48703bc4aa524184a60e0a91fc70d102548f605a8022a47720c4907523981c6028a91bc33f04a60a92918c229187d48be13c83b2865f0cbc1148c3f065e08845038ad0865f0cbc6075221a23220428ffc83923fd1566061811882a305442ac4a07886e281a903c0e7061d47fe298864c940f18147d5432f885e281c1a1832f08ae41aa8cec39f041e0be2197cc43140e481c8ff922106860cbc5d48481104a186c227870d102625ac4b688531116) (ReplayFast.packedGroup 6 0x127c0fe909319d2021c0f981f50f0634f40d3820f13c51e0e0fb81f50f0512f62478dbf0d0a19f40128dbb197e17bc0f985dd169600f401d84bd1abe34546db84e31d66135c478884f04a243946d881df14a204cc0458ac894a3022c5284b4b891e36fc34280251b7632fc6438b4b17b601ca660c69f0d892f6e8ab892b10ba421c33e8eb31b6e1b1434e84ed1b912d2e0fb81f5009a012c6c38d3d0d761e4c2ba81a3076236dc6e884d70d3e41da342c1f903ee36ec0118b4b0cd232fc1218d870f2613b42778d3d1b9233a40298684897b07d425e832e969700342478dbf03f207dc01186670ce2101420b824105ba090c6c386a11b6e32fc2f785dd09c6127c7be87350e01123e0fb81f9091e2d2c0114b6d839a01d25a5c00d0482101420b82dd0ce21a3436a86fe967f0e5c4dc46db933608844e5466983ee07e48c846618cd21c12247c025001a1a3420b84050cc236ec36d875f0dbe2cfc643803d00760b746af8d150e021a2c2a684cb091e23c442782a3240a36c259fc6db001a1a3436f875f0cc213b40358dbb197e36dc8788b4b167d1b6e3308dbb197e021464384a50db636dc26b8b4b1a2a070c43491669697129401281f50086357c91588f110ca01dc03981a5039a06dc0268db11a7a49c46c346db8cc236ec0428c87094a00940068417080a1dbc36d804305ba357c3458b4b10ba421c8c1848a969736ec486c1c900ed1b6e3308dbb010a321c2528dc9004a345402281c300ee217484388770ca20a0c6c3890d05ee13bc67446618d5a009400a800d082617ac5a580431abe08ec345891d1b921f9c3ed87f313ee37346e88db10db61e14351870b109e19825b3c04b00e52d2e006891d12b12cfe02282550e0125666e48d15080a179420685dd082617ac3f387ed0fb61fcc6e6855d1baa15f46e88db1070e153c406837117b5247600a84130bd61e3636f89f68d0b1a944ac42c98e6e1b02127c78d049d00360068cbf1b864b5c2f785dd0d06136c27482c90596357c01e8043190e34543428dbb094a070c43b8869a3de23c2342c03d190e0094342848b11e221940218d15007a321c0fb81f500ee06940d48d3d0f0715d40cd4685882e103420984a7094236fc6db84ed1096247c2778299050642746e48dd1077a33a46d88d8705ee0e5c5c442c98bba17bc274800d197e370c26d8405082e0b8c5b8406d83ea0cba006c2c9080a105c17192d700da326c01e803b1a524b3c2ee85ef09d2333c00684ed1bfe135c8e7400d85924b5c0368c9b007a35cc9678ccf1c6e3aa43428891116e0034712849f0e8237fc965832b89de33ea006c2c925ae01b464d803d1ae6101420b82e3199e3aa44488869004a4b3c01d8d291c6e1a1420685dd0bd639143c18dff09de427467d800d05e20cac2ab8485168100362ba800d1a991e0e2ee85ef09d2135c48e468583ea1c5471284bb065d01b61648405082e0b8c96b8ccf004a01b46b980430f0638942538b3f09f638dc3a0869d1efa1a1259fc2c9080a105c17192d7004a333c0368d7300861e0c71284a719f613ac42e9157210e24ac7598dff219a2b2e2768e368f0734a43c184a1094a37fc70986ad09da13bc3c98e3719f6353404b82f10092475c49847839a521e0c42e9087040238ec3f38d2903e617742f58e130aae459c2a684d71bfe12cc5b380ad15951e0e3c186f39262384c48f8d4c80db2cfc7548895215a455c44691d500da13ac91586f280db12840368dff09da13bc71b8cfb1693025c17880d8967f3aa444a915700ee2c2c25086f29263012c0d4806e8f07070c03b8b0b09561bce67d868589de37fa195c09701610b26202841705c64b5c19587830d0a0b24379491d83e62a1c01d803d080a104c04382a3142e0e0c0998b488d0b00942f785dd18de00f401d84e9259e32dc48e8ccb0d0a13b496e87e7196617742f58cc70aae15345b64685996632dc20285dd082617ac669838b0aba1a1248ec899112a42b48b584ed19891e0e195878325ae00942768cc50e9a4b7434184a111ab423424548b589b6129c24547838592101420b82e30de7136c2f785dd09d22dc2378c48b0d9f1ee403946858a9e0dcc5a5432b86564b5c34282e9004a1b3c39d86f318de00f49678cb70d060c9c55c90ab11691b3e0428ca08d0b105c206832b062a0ba496b80250d9e4b3c37886851572224445b83270e761d3445f46cf882e10341958311062a4b5c02182e9004a235448e873b12621b3c3c14933874e450a498c73b00e6217442f9087116e0c9c1648cb30d0621dc100848b198e334c96e92cd0fce332a48ec2e919a20b241418e2b0e96129c87e48d58012235448e807710ba217c8438867116e24c48828cd09263012c39d8931064e0b24659868310ee1aec2458cc70f264b7248ec04b03ee07d40d2891d1262066c025893104fe24cc2ba81c1039a3482498c73b0dba24c465a49338e761b7466089318592136c842491d9a5a070413f8dea91ab1e0c37984a1117f13bc7014783894213bc66246f38e761b3e16486ce8de34b3c65b8d790e761b3e19388b5125e22fa26cc1f703ea06940e081a91ac634d41d3819886574b5c202841705c624cc9678b3f0e764b643788c7f065643d46ad432b92664b6437886cf18fe101420b82e325ae2cfc39d92cf0d76425c379828d1ac6136442f88b708da))))) (q (q (q (ReplayFast.packedGroup 6 0x14427f80d910de22847038d5b1eee35ba86ec04521b307dc0fc909f810a008a846c417080a264c16e8989011600342f785e50bba32ec65884ff09c6423451286c9199542362f785dd09c6289424f8ccaa10b003436f8405082e264c16e868d1c0d395e3388704932701140fb81f91325262602281f703f226244c9c241007a008a4c4ccc5008a022c20b81f7080a07e416e8003058a0214046802303e607d44c98989043e25d2727c68d1c9d394e3a2850c9c9f1b7c703c75f0dfd12263dc848882eb12840ba4df3894a12846fb4deb85ba19926a8c7c7076d34d669081cd1a31334e20684131096247c1db4cb78e8a1d5470c87ed1cad01160228118996712846c64b81809a437445d4b498942380a182c0771262070c69c891f1b2105d6754907f245501160ba808b09da0c146658e2b192e01145c08d95009a22ec44e914916912e0671581f703f2090c01180431ade3aa444691d516932d242778cf6969301245a44045811605d41828c9709da13bc6658cf7012e38ac17880491a4a009c0fb81f9170236541218023008a09fc06c8de12292070442f8b0a9703025c02486a521b105660fb81f300860de40ee8158860b07e40fb8405082e2e0418282dc98df11b42398df29757014486c4b81801a1dbc28a8664816343ac0584b69991610142068cad08f61d0c2378b9e968b0dc45c04acf80864af2182c241213d05d618284ed121a05d2182c175060a2436253849f191d0c160ba84a70609218e2908a9c860b0c140458c6f194231fc3a0869d0cfe4b4c8ca430582ea022c20b840d094e31bc650874109de31cc18a82f103f207dc120802303e6148454e8255168a02b428a8baa83fb21740374175959e34d404581fd060a218c48681f903ee09040118043082e1034277909d16d2216c8ab905110e624ac61a84b1219a33fc02488d31b3e1aec8f887930ac2047667f8d2d1aa2234c08e81a91b3e05d41c79096986b433470c4c338092012c679879319b92da6013807709d601cc0d28cf300961e0c66e4acf89da0c12486ccc7159e00b433e808b0e8230ca431c3050116218c3a0890d159f13b4668490d860a34d40fe808b03ea24345b44863860a218c0458d3503fa32cc5678b69a10a35aa567c405082e0b740f984b1159e2da40568515186932ce6638cb70cfe00ac619c4ed19a21a74361919919a50c160458d3503fa00346198cc7198a1d4c6598cb70cfe00ac669915712561b0c34e830519a130ce2f785dd1866138c006869510c646a42f785dd1866138c0458d3510c607f435e8deb0ea6381c25f84d71869381e04581fd1a6a30cc6f587531c9d37ae6fb8e030e82393a619c08b1a6a07f46198e07210930ce04580030ea630cc8468d789867000c0fe8d6b1a6a37ac564c85d210e3aca431cd35001a022c0fe852110c61af42f781f703e617742f581f91ca637dc8428d6b0482008c27184bf00863acc26b85571a4223c45648c33026a47ba842c3070e2a012470c84fb19e5394e006808b03fa34d429088630e6a381c72990851af2000c846c69d1ef94216290800d011634d40fe88631ca61cd4727c027210a2494495908722ae393c7598077126206943c18d42a10b43348bb8e029ca71cd44448dea9c9f07dc0fc82410046010c7598d1c9bd7009c03b84eb00e6069402587831bd5381e8ca83070e2a2254024804b22ae01dc0d287831aa237ae27d8cdc90c71cd46638cb3196e00ac66991571256218a669c07700e606940258dea996707dc0fc82410d2a008c01280431966334c03b8931034a37ae3c18cb499a721748ab9087125608048668f7119a6334434f86a10dbe335465d8789220d37560dd80769a6b07f4649811903ea2436258832e891f146c19743a989da0c1627d811283fb022c006830510ba455c843892b0d8e07f48714305921a0c146378c8b091e1a6c34f86a11952320c1d4909704fe0ba463f82c5232a43f444a90ad03f9123e018867d03ee07cc362886d124a31dc84390ab091a45ec7548545194a31fc1be804302c10c1633e81f703e6123c362886d124a24ac84390ab22ae0c146378c7700623aa4246917b18fe1514652804307020582247c69d1baa21744928d35060a1b1c3a9848e9bab1a840fb81f9210e42ac03c81fd0d8e24ac8ab830518de320c63b8ea9048631fc02180229a6b0c1465041fd8d421a7c34e867d0e6a1d4c3a881fd1942123e2768c8e83fb00b48cb848b099607f472784ed1c0d07f634981fd2352394a0fec6930f121f3472b8dab035b1b7c883408b801a32fc2478dbf03fa06b46d8808b190e009c25781cd00ee21748ab9087125619f48bd8a0321c633046e68d870d361a746e886930f12090c8ad8dc88117123c0d6808b17b7090412182a68117022c2478dbf03fa128c036408b83ee07e404580229697146c08c41ad87ea07f42478dbf03ee07d40d6819b03ea128c25ec491065d06b60fe8d3d097a160c0fb85dd0bd607e43428d150aae15340d6898100451a160fb81f30bba17ac0ad914d02b112f669e81fd091e36fc3428d8709461a8433e86c5124a24ac8439157097a321c0db80768d0b0a2c6df80251a7a160c2f285eb190e12bc0db86850b0247c4528c51b097d1a1603b885d210e45ec3e98dcc897b00ec03c8d1483fb123c6df86851b7632fc25e81fd094e321a0fec03b1a2a) (ReplayFast.packedGroup 6 0x33dc4798ce489d713ac42d915720a224ac13588d30e2638aa135cd95219a367a0acc4a704d600b46658d491b2a338404b84a502b109ae2538cf6842301ac0228069055a018c0338047159208441358cf7095a33ba135c06b121a332c6a48d9519c237ec0138097095605664208e0f10b605644988d248423018c0338069008e08446658d4919ee3654670826a8423011c034806700c608442f785e50e0213fa108ccef1a8633146c684eb004e025c17682108e03006c00686df0d2a1acc33a806300ce01a402387530e02339466e8cb10d42009c039885b22ae414449591630d86341433d87891a051c06033806909d6217442d908720a23ddc7598cba89d701dc2758700959301140318ce91b7e32fc6db84ad159213aa4abcd8d05da33ba426c84d23b11c060d78cb48de7083c6a44633831207922a4c54d1a29134e07d810100890e2e271866486d3056c1c5432b83ee07e4380430b83ee07e433880228133072403a400d801a026428d8dfe860f126c039426b804e13ac04b82119082216a006c1f5065e003400782111936129c01684a51c4a384c0ba80671b3235341358d730fe61f9c6f28e3b036a0e54720426b801a019c6a6800f02ea36640318cfb008e0a546e1823b0fe6379211dc2ed036a0e54585910304d9084602e800d84d600341088e25013237fc0fa810d047509ae1088e25013237fc0fa81090477326c253832e842302646ff823b013237fc108802d061634a41358d730d160c1c6cc828d1bca0704902889522ae2c2c195430784220c1c1858d2904d635cc6e180991bfe01341b484d311d2414445d8aca89a71a2c01688770de50da6345802d10ba421c855887704a2384c1b987e71c750c2e18380991bfe105c0fb840503f200fc18592db05bd0c2e0f981f90a2a0332183c099021637fa108c0991bfe333c00684ef09da33ec71b80970422326c024828912ae366211dcc9b04230a84084804482eb07dc0fc824300d2008a04cc3071ae61a2c01b85010bba17bc270830b19f608ec0ba8ccf18da07ac0f981f919b2326c250804900e6335442e885f0582421c855886b019a48cc2468251007e134c26684271a5215241b48137027204c44238099022e0c6c11982d10422229411a86330ba5336620b840503e607e401c810705be033266ac68b006e440455c430b82ea333c18580fd1b850c2e1838175199e14042f78417080a07cc2ee81f906360b7c18584e101990c2e1838d7302ea333c07d8c9b03ea00fc69484a10d1606ec197807710ba455c843892b10ee384c25b8e2509f6433471b430782ea333c0fb81f9048201040118047060e33546cc8175199e010428085ef03e617740fc805d00c6019c64d8cfb1a9a138401680cd05a6370c17686c900e6389442d905104e209b435383951c861f746f24307861601741834cd580d20c1a4d7c1b500ed0c1e0ba8ccf04d701049714175814a09ac67d8175135e0c1c6cc806104fa00324d7c9af0617128464d430782ea09ac67d80a5060e3894031829500190c1e4d78c9b004e0134564807282eb26bc64d802704d631b40f58d7302ea3894256867f19aa3664026918b00e60c1c1854cd5935e326c0ba8e25095a09ac67d80a500c200341428de5038e2b2403b41759ae626bc64d8027094205d49158dc311e20a244328d9919a3013403949af84d633ec05289ae9723127c7be426b84d62e4225dc03d05c909ae1358c9b09ae126c25d84b91c4a384c75988ed10e218dc2854b918a0217bc2ee80a509ce09ac64d84d700ba00340fb81f9213e2744150849f1c4909ae052826b172201a40224b9184d6009c250827d09d648b46b9426b894213ac8818097009236645c88d4d004e13ac42e885b22ae421c420892b05da370c13591511c4a48ac14a8d7284d70e54135839d1bca01c43ee8e250522477c6b94b919b32009c0248cd109d6217442d908719aa41448ed838f172133563288f7e99a312b42558e25123e384a5c8c1f703ea019c25e81a292af0bdc3528956908308f48ea905104da03540b68840936f12b43509116935f015c080800c9327243490d49899b6e380c45d8d8c92ef25f410f899891c722a4471478d9906321c20b840d19420c4417791c1172211bc3b68cac8ec70bbc8e988ba8d53006c20985eb0d521e32045c0450116018c639408b819e043a022c0450122022a053c0370d1625dc754408b814e1454022808503ee07e404587018cce008a045c1f703f2008c0068045014e022c20b840503e617942068241048619c416e87010ec61dbc3b8857d0622040c97492d1135a26dc4c589af015a332c6688cd90946203466388d919a9029e02280a7048643624bbd07f0915029e0228417081a2624053831103ee07cc0fc81f5010a008c4ca898b011a087c4bb40a789f6029a4c4c0a713262624045908d210a022c02289891326101420b82dd1c0e17bc2ee90eb05de43746ad50eb8bde17746bc90dd858a138c26b808525bd423627d8e07211a356c1778d78a11b42346ca8d9f093e1c52846c2ef1c56127c3a986a11ef9381e65d82ef19a1029e202841713260b744c4808b001a423405392e91c9e21bc6709195112a42b47594ce199ee0bb46ca486f9ab60bb467040a7811642342068417061e10144c982dd001a17bc0f985e521ba199c338899f13160b140538d5b19c2)) (q (ReplayFast.packedGroup 6 0x12946dd41c385e6070c0318ce9023a05d46c3804d00f200343548dc904220bdc44e914905ea47ec65f42f582ea01ac0f981f9094236dc26f80cd0fe60b6c15242f38386018c08e81751b0e013403c800d05e636ec3548dc921520842179c1c300ce34f40db840d023a05d420b8063061e006c6c3804d00f21ab4006868d0bca00b403a885d10b6421c828917b042237346e486df0ebe1ccc33a87890fc218e20e1c11d02ea361c0268079001a07dc0f981f9008a008c185802d0482357c34582f505e60c146dd83cf038634f40db807510ba421c8559233157211be26587128387090403582a51b7636dc2f285dd0bd6070c0e885570a92191c31b89d6838736ec0fb85dd03ea066c34285a31a2a15240e18980879f01e408e800d008a0c2c17a806c860b361c20684131096247c25b8dd1077a34f41ce89c485eb1a342508db70ede137c37e411d80f2003c022803f023a0c1425084a505ea25646dd4305801e011401f811d1a2a01046af802500f20f3c1468db1241a0c146dd804b123e34f21e7c11d001e01140208d5f0d1600fc68a802500f207d46c3804d00e621741979087096e21dc6dd4305879e07048ac889484d708bc11489e283d7088c4f641d9801e0764022411d801e011401f802500f201ac00686ad023a099c0d481eb123e12dc48e806d169243bc5c041eb809a010401f8025001a37cc0f58d0d00e6335442e885b0582421c82892331176132c5128d2c83d737cc0268041004a0034039885d10b6421c82888bb03d621dc2458d6b1c32132c66a82c1144907ae020800d0d1635e40ecc68d0dbe1d7c37e80c90dfd047603c811d03b212cc03641d980f2003c0228041023a07640f58025060a0a3426c81c300ee217484390ab04d613e46b1426b801e011401f804104d617ac2ee8557004a0f3c2a682011afa1f8420285e5081a177423d86451b0611bc31a8c1a89b335ac6ee868b122d0f3e3459204860b01e40078045023a076401f81eb1a420c141468d18860b003c0228041007e34343458d1d004a01e400681cd00ee217442f9087215621c49198ab909960b045128d2d0e8a143a135cd1d000637649068df683d712dc03641d9823a01e40078045008200fc01281f51a22356c345830510ba421c8ba8d91096e0cba0d4c00f008a01040fb85e50bd607d485f82a507ea1f741ef87f30332160208ec079001e0114020806b094a04746c881598fe60a9208ec4a500f2003c24d90bd008a010401f8025082e10142068413023a13b4277909d04f60a343e3838319a60edc6798d6b1a4238646ee818905e20db40e08a1e823b12846f98d1d0006247c3f9868b1a863764498888f240901e603c84a700f2056400684eb00d607cc0fc84a11bf6137c08e8175108104762528e0f094237ec016849b082e1034007803f09da349471584ef19ee0c54024811d00de2e0442d8d9510e61aec8f8827b0f2615841c791a71a9104760d281a90f06352203cc11d00f236546df804d005a01cc42d9051117638ac276806b21fd047603c815903ea05d401f80411a4a35bc3458917023a37840258d49126606940ec80771c1e21748438876823b01e40ac8175008235bc345803f1a4a00b4039891710ba3784843820122ea38bc3f58e0e80f300b40f58159001a07cc0fc8079023a003c0238063079e137c27680cd05820b6c0398cd51abe21bc13543cf9b6e0f3c6c6411d80f207ac08e84ed1b1a013417a84ed09f60f3e67792e111a5047603c867d03d60564035811d1b0e36dc02682f300820aa2179c00d09be07dc0f981f90046033412082c119aa357a08ec11d25d20bcc024807304d7216c8ab905112563dd413542f399ca0bcc0268904823b01ac06782f301fe1a743a08d8d009a264a03cc15902ea010401f867d03d60f3c03c8d151a3a43342768d2c80f305d40ac803f008219f41e781eb00d6375442e885b210e42ac8288873091a01e408e84fb09da045a17ac4ed1b6d04760348175008219f417a803f00d6105c0f9840d117e0c5413d82af07ba0e9c08e8d5f1b6e36ec12884b1027227ba08ec6bb09b201a48668c351c060474258856123e122fe06782f3219a424a26cc049186633ba179c5ef0bca17742f588bf216107ae0ac802d11e600fc02081eb05e61d4c33e86c7079f003c0fa89251256421c8559157091a01cc03b804b034a0bd468589330f0634d217ac4d9026e0942179c8f30cfa05640208d5f005a00fc68a89171b62140403581f5065e06ec25f807710ba421c10087eb1b9907ae0ac88f3007e003c01681eb00e601dc026804b034a344469c8783038636420f5c15911e6010401f8015005a02948ab892b15920bcc02681ea85e7455c495885d210e00346c3826b1a221d4c36f86b304023dc46d1869f0d26369c3c4867483d719fc42e90ab04a2226421391571256216c82881eb05e626dc7ba8c6b0e7e0acc1e782f49593357c6ad867d0ea61a8436148f3805a05d447984cb15922b2c039885d210e43b2565c1f703f2011c02680230482356a564c17500d6092415448f382ea0564035800d03e607e4420c0cd05b60aa2389c2c101991c063b0873282b30114035806902b20aa2275c4a71b7d084635288bb04e20bdc6744159808a018c0348067008e01ac156821109da05646e48d8719d236fc65f84a7242905660ac84eb19fe) (q (ReplayFast.packedGroup 6 0x204c40785cd07370e6c45c45a3886a08222a4c0ed0221151e1a1847e8a1f18b427cc0ed209513ae2c2905e89b3116477644d388861c341908962891f18bc231863882a31e9c0a8446f8e3e0c02209d04b065d0ca618883150136470a185c43320b2488a182c72b0f821b9a179c40b07fe0d0437d82e28423130428884e683f31f0c37341d98c16082a0e1c7250ce906a63e091b282b3118c31783010c721c6c8d9411d80820b6c13240ff8cfa45cc8cb408ba10e42ac84740798c0e13041e4406d80b204840e7819e80af0dcc1284045872a09ca012c04500ae045c02b8417081a426c02b802500f20114006806d01fe1dbc14184ed051a022c6398c8719420bc45b48c8b192610142ee84130bd605d401f87e118ee155c1c18ca50a9a2d1207fc06d00f201140128c93190e022c64b84ed19421d0434e8175007e31dc251909880db01e4022800d004a324c036805718e6320c0288c830116137c64384ed1942047407f8c96823b19f4251890481ff1a343b781a906161bf2036c079008a022c00684df00ae00946498c87082e07cc20681f9001e011c06682c105b631fc03684a30226325c446817520a2320c18788bb05e63282036c1f5091d015e031802500f20114649808b001a17942ee81f501fe323c323849d065e12fc02b817505060a3401f8c7f1916483463b405783ea324c24e832f0c6e07dc0f981f90dae01b4011898f1336087c1108057130501b66498c87011617742f5803f03b231dc2ab8ca10a9a1d1462940578482272c1f782a4808b011402b84d2808b0034012806d00fa08442f781f70bca17740fc80450212191c0ba802309fe04742068417061e127c24e8e0f1b7633cc6c8875f05da26c428489b2823b103420b830f03e607d408e89b1132a088c4c5406d812201b2097c68b03850096012805d097208440ba81f903ee008c022800d021219a424c8575081a04bc185832b0bde105c2f280fb061e13fc1828cf70de60562182c75f1c9e05ce06186fc82b300340f985dd03ea261c0468973045a08ac4cd8999241220dc380412f808a03ec09781f5093e0cba097c40d082e0c3c0fa811d1a8633bc1078994804b01e4097849b096e325c33e817302ea0094045803f18ee010463f8159194a321c1828ca1219a249485590e50fd6322a182c12f096243fa0b9c4b7192e19f464384b1191e1d4c24d8c830d421b247b88c731246414427d806319061a8424d8c8703ee07d4650890505de014c137849118f60e3c0d1412f80f2321c045800d03ee07cc206841303f204bc64b891f18f605cc63f824100820a0c16d8299019a008c6418e4f19160ecc26f804719420e5464787450d4a1e320b9c079025e325c48f800d190e160c206841302e6323c182806309f6212c6508cb701de0ca43f983cf876e09ea194cca90d4631ec0f9840d082607d464183bd00a60bbc1ce91c115ee088454a430580f200340978c9702e6321c04585ef0bca31cc1828e4f09fd0c1648f8c7b009e003401b868b058202ec55c8175111a320c828918f11761a9c6508ca90d52212a0b9c91f18f6321c0458405081a104c0fa876f09de137c3f38c730fda1fcc3329223194a083c23f8c8b18de0dbc581412f80da01e4045800d190e07cc0fc890d09be03fc639812f02ea033464182c105b63ddc63f889b006e42ac44c412f80f2022c006806d121a03fc639867d190e105c0f9840d001e009401f804109da31dc63f8ca1062a1d041788863060a0944099812f079e48041948c8311661aec8f888730f2615840b98c7a879f07d42398221195a1dc457e430583ea22344489051116e3ddc1948c8308da08ac110827b19160f7450042f580820aba108c00f007201120e1c037042105661008373241504764ab8db6822700dc3458ab880f301e4022806300d6043a03cc11d02ea044c03c804d009232cc2778ce480f3044c08e817500f201ac0fb81f9038613bc0318df3004609040ac41c38226003408e817500f21ab420b85e5081a0c3c0e186df0ebe13b417987331be61fb44258638838717bc2f284ff0226003408e817500f2070c03581f303f2137c06682c105b60a943f987ef094a364470c87631c321d0c710411380f207d408984b3065d044e08981c3023a01e40fb81f902ea136401182f508de05d40fc81f700460904182802d00e6216c82888bb09f60f3a237c24100d607cc2f285dd03ea01340258d8d1a72247c6c88647039218dc4c1898f13360a9411083ef13950bd608e817505ea01340248ce485eb04740ba81c303f207dc26c802304820c2c0898079001a0bd43af8241023a05d40e1802d00e6217442d908720a20c1423784cb2466122c437854688df01e4006868d0df90c160f981f91ab60c142378cd489b3044c03c800d023a05d40e1841703e610340fc804700c60c3c17992e905ea0b6c06684cb005a01cc42e885b210e414449a848b1312136432887e104e236ac6cf86530eaa1c4226cc02d0916194434382711b450bce00d86ad0d1a0bca17ac3cf05ea42a44c443cf83e607e46bc802b19aa01cc160885d019a421c91a42f583e607e43a282f5058203342658305117642bc44e43059ab600ac367923285eb1d8c66a8d5a82270114035806302250bce36f875f0e6619d42f2840d082617ac3dd86390fc21d1a108c48b20fe2ae20e1c2f30386) (ReplayFast.packedGroup 6 0x29d60668118940b08a4135c223158907ae13581eb04d628141168a7484d708c413541eb844e07aa717c4db16c938ae212842315213896402835722bd38862fb8b269c3317dc60a4995886a07cc83389950839384e5cb84851731076606081d89c1f089c4be43a1887a0e82703c5f70bea3112701c521017e04624acc5d70255005e00b89589bff18243c443a9867e02341d44dfb81da4a4a67fc019001e058230cc61902de084a3cec79d19fd229e93088a7116537ce04692b09bcb10fc30d882910060c8c21082b31166259c4b789011b2a215c167836708e9378622d850e9bbb03b44a74dd987fe18e20a7c5bd029e07a26eacaf3043e286227cc62d08aa13e2505c3531b2927be50589ee8b4f18242d34dd18c12082a6e6c3df04ea05dc26c4dc98d2e1ea26e1c6d90755049e093841c99df10c422b847c941733bc5054c7387d631ca6dfc0c5075b051c1024127875a049a1b1c265008607a2093c12706c51e461f48259010e0a921b1c79106c503de07b83129b6f10a46db4dbb87ea079a6dbc5fd205d36c634987a8818f182c0a380c6861305ec18448e591ca1b5a6d5c7a723c9369e0b78d0a9b470f8c8e64cdd889233726cfc04305b9031e06382069b33445459b4bc3847a2f0c1374d499a922f7a65ac0f5196a008a3c7c6b70f1d365615984271085364621891708c9f0d2c3274c8386a60f0c6414d8d8cc61a546654d87a0e21b7c69a447d87e211f26c1cc4916f21bb46314d7d87be0ed26bcc3f50daa0ab25b4c45d16d135ce1e183a2867b10bc19e8b1486bf0d7c1da4d6f8baa45122a0c5410e8d35ae2248cdd0f5e05ac88d4d63889244641d240f988be03e49604d5b88a2493a66ec61719b935361ef842f067a49da6a4c3c1180d350e12a8087055d34f62d887c70ff934e62e287549a230f1c615435187f60d4468840c984aa03241704d358cc61cca696c45520d534a60b58d0a9a4b0d741db4c5d8c32317263fc45d18fd348622883d708f52d16356867485fb2d1417e4d1d8db20ab268cc34b1076193a379c45d0f8a20cc955430986ba1bca050c309014134561eb84809a230ed413382fa9a1b0fec1b382cc9a1711243d7911b0dad34163ce853885ff0bfc0bb47a38f461ffa681c537227533fe3d1867499f71784271472d808200fc1c142cf88460b3a393c7270e5933de1c38043070933ce2e284be99df05ac0b38b2e99d31a4c37f42bb85764a0a672c24504860c42670c6950dfd33763d788148e5f1ca4397867492c7411493c42bf900e258a050c0a1057d336629f85f0898f13fc263921c832b116c0ca4cd387061a5c1c34ccf80ce067a0c8c45b0321332e15382af00b6425a26ec87b09b93326412846e92af20944ab4cc78d2a41c2662c25b0da20aaa2f2c44d115a179257ec45715f932fe226870d05f932ee22a904a8bd7316c2f58c06996f18b482947818daa1e0259cc44b089a2ce257ec83515f932d60bf8f8099671ad439947bd8a7a1ef43cf89d699630d5c1d94cada08a1b5a654c9670dad15f63158305038615f2652c377083932861ab87c50769326e2d881e684c309841854c9789361b12649c03b071106460c8922e991f1f142474c8b8c2e22ca643c58920bd06563e38195076d320e0b383a28a331c7c28c47078e3e1c1a317c82f15f90186317846300c131fe3e4882298f710942118a8c98ef18943aa46b18d621f2a635c5c518d531ce3d2825b071131be2de81e882b30c0438b8158857b0af42bd4afd8e3e2bf2289c62b0a2531b613a83b498d71b643ff4c538f3e218a61ac24713291a160c18684986717cc82e4c0190120ae420e4b81886609843d283848bcb179417d4b6d88120ffc1c3400582fe00125b4c8250f8a4aaa5a4c2b3059d2d1623180cf227d1c1e41787068b0f161c82f40f581ea44ca57ec62b0af922a638491b0910322a44404af78c5e414a565c60d0be12b260a0815300452a562a78f7a882310cc208837705b9235e88f81e680c3235c030913e94cb104420184171311282e532816f1415289620884030709287e333841108060aec1c383850086285609e802293df28f46008169161d275e1ad8746909b213401a49b786b61e7c868457b898e15ea4cac3590045264e3d287f69313419c8d5841c930310fc21e8b8e92c70d6c20e4959803a067a396c72d0ce9255e3e2879692671f142a84157886a055a498c25b055d1c6638c871d0ce9247621a903a8a3314643bf491784a60aba486c62509fd241622691bc91e71a8450a44d39052134a07fc4af01fd08ee026823a91a701345b646c9893e1b2245fc051242922e6251910a9167113491f454788aa151a275c61109d521be33d8cc080af1a2402b45a78a6e169a431c43524512106219922286ab00dc8f341f180a2463a08fc1f1023d08fe11f83548e03186c38046d788921b5a354c61f0d510c1631583048423180c1084837806e48ca3c1c0670f051f0619a9206840312948cb4035806a08023c6c0591c8d1e2621b8faa82af18240ab471185e21b74388476f88620822342c62d0d09047634a811c8eab01a48f8471388aa48c2324c6230b6e1922380c44f10211bce13a912e8daf185c81946cf8c42117431c46a98982144427f468588be03e410e4669817e49fa329c0c1253d18d63e283b68bdf332466385f08bd7065485b45e5a08a)))) (q (q (ReplayFast.packedGroup 6 0x23a414088cb12911a064048807048219d434b80351c61121e340854b09aa121a4a4c29b0502365c1498809083217b420d85e3081e176c2f48241129238cc3c788d90cee1a5434b8e110aaa38a4718854b22f6121c01884d5199a37f407d84b5061e33e41768ba492930a6c1408293052e365c6f18809100e103c20a82410f561a9c1cb83b5092619d433b86950d2e38a471880350f0a349c4a48e2d16162e3617684fb19f12c2e6cb83970d4e017420c840f04de227c43a87b70ac23d8c03684fb012612e46a5830f144206e4708494985de1b745e144939b2e0e5c20c840f0d660c4471682ef170e124c04984b9171a28847088563038a352c0368d26919720244038241119619d434d915c91971a5434b88c90d4236746d2874b1ad1232647b90f91c7d224e1638ab8909b20ac92a47dd8862081232bc54b0d0e1e6a23fc37110990d16217834508fd0f360468f7c87970864197423b805a1a0c2464089809e1f3c3ed87d5093608ec044829b05420a3c7d88fa91ebe3e5401b836f0e160eac4498f1d216a06e48f940898936013c3ee87db0faa0f2c60680891d450f2e3ea87db04760f2c1448fa9094a39fa1e5c7d50f9e013c11d87db19ca13bc1e588c91d5a3a2473c803706de195c38543cb805a12946e190271f522c2c141885d1f0e42ac385423b89360eac3ea87db0f9e013c3ee88cb0476129424d894907960a6c14a8ce5181a39c474484ef072a014c73182ed04da227c85a83cd08da3a224a4c7d50fb61f3c02788cb0476129413390171eae3ab4277839503720a847228ef11ba23f721e5c7d50fb61f3c02788cb0476152c34384a51c8200dc1b7870b079622344498f431ce241444a484ef05421e6c7628f2b0cb607c2720c7d50fb61f3c02788cb0476099c78980031cf20e540dc84ef054239147668f6f1ba313b43e382ed06260234510423b84ce126c81390091ba23a8c0168089075613bc7a48dc3072a08ec72082951f0d374614d82a11f0e3f3c01b83ab0e1622348288f49072a014c720826d09de0bb46e848cb89361404672829b05420a3c1d588cb093a409c7c38fcf1e9200dc1ca80530e16223482888bb04da409417684fb1dd5232e24e8fa891930a6c1418e7e879706e41e54657912642d48f943cb872a0f2c46488cb20a2195a465c8cb1192251c8288e429ba33bac0dc8ec4847712940168fa91f9e08ec7a44dc3894a3baa672cce51d46127474e4ce5894a1284804435581821392027c7d50fba1f6c7f787cf1ffe0d5474a820111e22194016804f00e6012c6e18f3486ab1f543ee835505423ef21aac7d50fba013c3e78fff0fb63fbc67286d11d6e3fe414d8f73006e45ec47488f120a2213c36c86d5051e0d547ce82c120e23ff445d80530756374275bc7d50fba3adc3ea87cf0fba1f6c7f78ce5009e0d541638eb785363dca027c7dd0f9e1f547ff86870fb63fbc24d84a5093a3a547f484ef07563b6c79a84ed009e3ff41508fbd05360a3c7b98f9d1176226c855921102123ada6e8cf571e6a37447894e438f36196c8fe4dd1806e1c2a694d10904a133962a58ffe994320ac6334c6b886237422efc5df0c8930362528e9503720eac7384089836a0eac7a440118022003c044814e94eb170c8944a4386a634a228bc51721cd27de191847491b70f0423a481d88c22072324c8030566236c4594619889e084a2a3c3d5194115061fa8c6a882f10947214405888e1862184c3dd0611015e3008648806700cc02b42bb885e151a079c0f305750d861b08540857b1ca415e4025882e0094374840505c5265630d8f0c8653339419449178d9627da37bc6f7181a164c52146f78b2e164452246f588922e1204ec3eb01390ebe0768116813b02741a3891684c31a3c130409d813a1da429090fe85eb15d485f409d869a148408b80e301d203bc08c8a7505ea10d405c80c11efe30d43d287e10efa12fc04e866114b2437438284990046202429f812b055a417c1d7899485eb148408b80e3023229d483f876d05ea033437a86f7097e41aa86eca5915923bb274fc49f1d3d29d6290925d01d2038c86e876d1eea0ab415782590d7630d401187e30fae15047bf92c714e9437629087ed0ef9391e11889729c1f08a47074e4388562d82628ce431c8d30ee6288c3b0b0a30e2628c58b0b22314212fc14d04be0e0a86cc6b70f9542162e290848f4304f43d04b358c2618543088b34a1a3178c2f684fea17f019c24c50b78d7619d2858cbb30b0a2eda857cb3321531614596509f921a12624a5c94b0d81179e2f385d90aa9426e20483ff070942660a481e8824b04940ad50938482424a754c36b055914ee29d8ea88a730d6c29c49178daa245a849c24505bd423e2fb85f5182142361d587faa10b16c424c507f8daa1df2835ce37055a1aec3aa87bd0ce9417e156877d0cc2425a82cc6e900491e8629f87a0a0671a3c3488384874b112491083a4a05f40bc522858d183140be2c98585148d3eae7d58a630b1a31427d5c5930b0a29a2569c5f90bee17d45694f7f886a30d41c3838504822b227bec34d022d3dd612091ac9c6f090471b4eed8e5a033205ec0bd00453aa61ac90fa9caf181c8744a598cce395a3d0c35914b1198633186608a731e8429c4e479332088c4c64e43845208bc4c34e3b8bf217d456e4a15807e285271bc2430549) (ReplayFast.packedGroup 6 0x12c0da86b70f1e1f2c34b85731b4a171c6c9880110b9011602680450d6e38cc6ab9153036a234645088cba2ae171e25391b8808b01344048807100a090433a86770d2e171c46580450f9615cc4684045808a355a468c6a1009a01143628d551a8e200449248cb8b8e201c4028d4b1c6638c40da87cb005a01d42b9885d1c22200684382008b8f201c40284a71c661f2c25285731c210e4e2b987ca859319e4164426980aa0ab4365824100aa0ab43488809100e19d206ac397073a3502049c3951aad015640485ed0836178c2ed824105020a4c14b80550126035413488d90f1e1a542cd84ed09de0e4c6768db51b16377c02888f28b37128c24f8df88727128c6c98dbd1a8e386c70b86a122a61d04177892085d711e441f426985020a5c06a809300aa126c14985e30bd2017417585811ec6105420783b3080e178c23c821904d213bc2518d931b7a377c70f8d4719ea11b41cb8ec884d3101c20784790832103c188841507660e4c2548d931b7a377c70f82691c350bae06a809300aa0a5c149828105d6127c1c9cd451b72363c6ed9153072a06c48e842eb80ba1054207829701aa015424d8293053600f420c85ed080e17a4120808d0206042423c80a3004604ac1c982ea892707ac49e846988d2089410f8ac088d32c741158a7a8727101c149840f052e11e414d8809100e201412084950a3e148433a883f0d2e1fda175c8050a3e14842e3883f0aa61fda06ac05509360a5c140840f082a01641d583b505d6075c2ba8bc31ec6067406a90d085d7015424d83ab01260a5c14982810536202440382410ff61a5c33a869b0d66128c6de8e1b0e820baa134c39705de09a2175cd931b7a377c70f8e1b072e0bbc33e916104dd03562f1840f0206412a049c293053637041408d97052e03540498d971bc6352c1ca8415081e0ecc20c839309f60c4417543939b2e378c6a58395082a103c1d9841908d1035614d82811b2e0a5c6f1805509360a4c20c840f082a0eac71983b5072e03541c98469861e0bae6e08de3080e103c175439381aa0a6c1408d97052e378c02a849b075638cc1cb8415081e0ed41498dc10832101c27d831105d711e4134c46d17090356149829b1b820a046cb809385de024a02ac29705260a0414d840f082a23a482880551bc6365c6e080d51a9609a446c84b91c660ed424982f484d3015414d88e920a20a5c6f182811b2e0a4c6e080d51a96201c402826919f20bb402881f104da443c34d838f08d238ca134c29b05020a4c14b80551b8223a48288de31b2e202420c85ed0836178c20785db048213ec1888e2d09de1a94177826f04d20e5c3c78e3284d338b47088dc10bb617a434a86971c5238c42aa854b0e761df45d840d580a60e5445d826d01272e34716405591d2414414b829305022c2c4658925210e015404986a11eee0354134805323fa22ec1c942699a82337c6a382691aae20242f6841b0bc6176c120878f0d2a1a5c6a78d55090e13bc6a240d59eee1a8406a8d4119be23646ab8269872e09bc17784fb1aa5035635091fd22c623646f8409380aa0a0469d82971b16105420783b3052623a458588cb1252428c8d785e30bd2035435b8da904d2364c2c08563073228ec0498bf084d3178c20784b907950356134805d1012201c12086750d2e369406a8da907321e143db85610ac6126425c8d9281ab201c40287cb11b20352134c809100e2014120869b0d3e19d46d486970f9623646d280d58ac2364c2a581b90b3501561408293052e23a458588cb124a421c02a869b0d420baa02ac28105260a5c4748b0b20a2201c402805501aa3ddc8ed838f04d212d635b84698afe1f2a134c8e920a222ec14b8269072733b427d8dec84d323a482888bb221e341c27d8e5481ab0a0414b8055052623a458588cb124a421c8ea803d081e10541208269076a0bac3598da10e820354689886d1ef6364c2a284b90aea075c5e185c70a3e434206ac6b31b42016403681cf212a4afc106809501be339c17880d485d710542078281052e09a41da803d1012201c2ed85e9048219d434b825b1b4a00d4689806d039e04842ba916c84d320242f6841b0bc6176c12088d907561e3c6c984b50d2a1a5c6c78d9d090e369202ac05501220eaa02ac40f05020a5c0b2829311d22c2c035840710022e1c46880cf09f6249c13484451b1631a46d480551b4202441c982eb07fa11a423c8c0e924f103c20c831101222ea2468cb8705020a4c14b88e91616232c49388b720a22e944688f771a0e0e5c67648d18bc6103c6c588d11b1e12d420948d18ea623425d2c26918192e1e20a840f05020a5c1da829311d22c2c82888090832201c1208ba5061e2e1c6068f7705de340435986750d2a13b483b8cfd09aa33c2606c809100e090467382f11b421acc33a869509da41dc6ce84d51b1d2e1e0488b86974b0a6c1408297082a103c1da8bc31012201c12087fb0d2e19d424a808d229d2c2e828840f082a36246da86a122a634fc8fc8925210e2c2c1da8dd3221e01446758ba5178715d40eb914e974b36f4000803d10da429c8bd8d170a8a373c1c081cf22492c2e8288db523f2249484391531a7e20242f6841b0bc6176c12088d91b7a0eac3c784b50d2a1a5c6dc8dc7090e373a474c29305020a6c49188e91b8247e46c449499b961cfc6dc48e99246)) (q (ReplayFast.packedGroup 6 0x1ecc40688ca83830a6402a8c99009a0a446e08809100e0904016807310ba216c8439051117638b435986750cee1a542458e2909aa13b46fe405f9c661f7c708404580520f7c1f583f50532365c02a8c9905223704016804500be334402a8c99009a2024403824110ba216c8439051117638b435986750d0219dc12e8d2723420484901405f894212946fe8e110aea1e4c667866300260992022c05500520a4414c8c99005a365c0268dc11012201c12082c104ae19d43598e2d117622848ab876319a21d0c2528e350fe23842014c055081e1054014804504e623a445a82ad1b2e017c1da805f1c660e5c40485ed100e176c402824103820d0412b82d505a60cb433a8e2909d2333435984db171238b45fd870d17ed070601680671c6646944509157009a201c2a08d270382233413680751c62004c12c825d094a1ea470885bd0b4a067a2a0c121159e1fec2ba81d3199d09b60e088cd11ba38c41b292a284770704693405f847600b42ae805f0fa23844469885d210e09b471486830a8221dc5678d2684db202416a8705159e132c8b38d2680bf1574016823b101217b420385db082a09041368e2905aa23cc3b287050eea38b427192170082047467c838700be44822aec49b075509b67188687005a08ec203840f082a15042ae838704da080470881d30fae38d46d181c708e22932136c04d04d915763748e310bda176c2f4826500860104693855d199a13a41b8854f09b62f5a2a0c02d009a0b4c66684db091609b64788865038e01d211dc0550cc61a5434b825d04b638a4718804d1012201c40283ab0afe126c3e5838f0476476c136865b0d4a0ba423f8e2d1a4e1ccc3b58769024212fc2a085b902bd08ee016889b1142421c8ab8035047601d46938545124f069489248b5848222d2490c7010c36411a474c27300aa090464c88b58d2221ce4048807168909ce022802900aa1af41568273190a1a8433e88730002014463a88b50d822484468c4fb194522d63508925210e015445a86b31946248446884ef1921234602a8b9101fa31c245ac809100e090433a869509de327c8b58c9090e701543508807100a21cc4919051221e476c655838f096921ce02a80670cfa1a845018c950aea21cc65588eb0d82126c4908f63194521ce64b83aa84e7015435e82ad0cfa129c1399087124a1b1c362811b0e6a1a744798da11b3a13b43a48d8e84e700a402288b511a2129c33e91a10a8a09cc8ab892b0d8a046c32d8da511d211fc68942738052011445a88d1094e249c43982731b4a00d46894273894e19f44038805009a09cc2e3838f04d215dc86c49278cfa129c8d085450052011445a88d111d201340e385c691d3048402188090bda106c2f185db048236946d4820107561e3c6c985c504b6057a468c4a70cfa103c20a87ab0d3e0ed436289251246421c82891a51b4a019c10080351b26344c2ba812103a6067a45ac4a70cfa201c34b88b50d3e1b1449289231256421c8289157234246942a287a90702344c0e08076916b1a5c253867d101217b4403841b0bc6176c12086750f1e1a6c36289251256421c8ab91a110e615141c087a890e736a4698804d0382171a134c1cd0382348a022c809100e09040228de30d222d12022cd8b048200a402a8c8d009a01146f886a70d7a129c15682690d6637b44398f710e6a1cdc4798de890e7129c3a7c02d0cf301348ee42698cfa1a9c02a8c8d005a013411e8809100e201412086750d2a1a5c6f48def0e9e1e14492892311de421c82886dd22d609c46f68ddb05d21dac3994045901217b4403841b0bc6176c40283ab0afe1adc3c7849b0f9619dc368838f04e6378a014c055100e103c4028415076609a414a8045191a362c6f18d41009a1a840148df1094e457449591570b8e1adc0db87cb0ae6377a014c055008a32346c5804d1a8209a414a8de322c622848289157124619e4253886f1bde2b3c68d802922f919e61348295008a378c6c58d4122c6226c8438055191a0b541698de91986009c33c88b4808b09a414a804511d221cc6cb8d4b009a46940da88a122ae00b403748cb89da38b2439c269008a23a420a840f0766232c49388f311a2367433c873710e5234649388f30d3e23a402691a5114241448ab8923059223446a7492791d21cd449384a70d8d249e491892b20a2455c8d28d3b121f012c468c1b50b8d232e022869f04d223a43d58295082a103c1d988cb11a20d044878d3b1b42012c0da876b0ed21d946c78d9d095a19e436187f712562b3c8ab8d13005201d2487c8cb009a129c48748d1919623cc43986791a9e23446ce4873894e1a7c3608873009a23aa439c92b22ae248c4398d3b073206d45f99169147e158c2e28d9291971a7c39a88f3124e367469d8679009606d425386c5119624aa493c73511e61a7c026910f20a2248c4688d4f094e45fa479c80911e523460da804d11a2443a474c29500aa32646428c7d11d2249c49086b31945249e8b1905112461a8433e86c09243202439a8737193e23ce16a8ce091d3458c82889230d4201544048807048219f48a586c1093e324433a8695193e1cdc400c4ed194501161348295082a103c1d98055100e20140228c99190a31f465586a122a61adc82887cb124615cc8718c94808b20242f688070836178c2ed8805048201146cb8d3b1b52) (q (ReplayFast.packedGroup 6 0x2326111822713c922ee15a88b588be3fda444c50908fe22ca43bc629072521a631086e690cb176c2f1864a87a30f4485d484d8c2622ca1a2c4550689200605f82dc8feb0ccc32d4649889a19223dcd087106d1e6636a877e8eeb10c41ec476b8dda24123b2c0071ada152c6bf4763800e000c1638db88d031064340474f9072192a3a1c82523391bc61f283ce8ddf19f401b8a56872703ac1c946979062192a343c34907de196a340c00705bd19e604781168cb710c423c465981d6253a328c4570ca1195e41990208ca320cc931463588c60c5a2bbc34f21bd157628a81188a8f182c945454186ae117431a450d88ba151a25ac08f2131121e309884c88ff41b431e43cf869e1202164c69d05910ec619a80ef1b990e4e22f904a86f7187c2f842998f0a0a621bcceb900060b147df4291895a19f4016848b0f720a42169c227044627e2137c39705de09ba14cc689006e34a432b4291809212b40394075809601d213fc0ed065d01d601581b500e9029e26b80a684e7420c31e42698c02191a12ec6df1a6a1bf211dc03709190706323883e82371a843a981c081e3121c8438925227903768bd907321c50156718854b187101164048805060632ca01ac50f065d00a640388050d6e0e4a003c419081e105402a8029050609f413f800709361aec3aa8045193212842528dfd006a3842022c49b0eaa1aec20c840f082a129c251849f192a324401ad09d05ea15cc1e74007848200a41368695008a001c13f827d050600d46e08db51b8e36e4078873709da372a01ac241005209b412d825d0d2e1a5403486bb008a001c13f828300aa00d406e82690476046a134c029050609fc0038045048209b434a869700aa1aec034825d04b600d406e802d0bc6103c7188d4b009601cc42e90870402384425883ca823703c46a0804b23c643342768dec81e309cc36340dd9bfa376c7008d450e9622244d7403581ba37f47048e0101e21d2c68f86c720e600d206ec5db0bd21e4c2aa811b01ba08ee3a5874109da38e208dc02d1bc638c4708811b10d245ea06ec02d047637bc6ef80dd22f508ee08d81dd911201da08dc1a5224a09a2022c2410052011434b826c808b001c014827f04fa0a0c02a824102360774136867704ba011411d87490d86249484382908477352c01684d500961bc2022c0690a0203c414c80450476378c6f78d1b0e922a5211dc2d30e9a0de447d88f910ca24ac03b88f704750b4e6e98dcf05a6345a1bcc4d50a190b4e3c2847e8533140414c40f18242008c0788299897e4232078c5e3081e15d40e9912d01e2412a148c02d22d509ce4959157038e01da0eec1dd0236001c014827f04fa0a4434a825d04b637a46e38e3f11922494495908722ae09cc01a89af00ee151469589271a9d0a46014824104db202440390b683bb00a41418809100e090471486bb0521046e003802904fa0a0c404880704821a6c08d81dd052238a20eec029050609f413f80070d36090408d81dd1012201c34f826d05231a5433a426d9bd201c471f86c7124a24ac8439157040226bc70b80451a9d0776014827d101217b420d85e30bb609040ee87530d3e374c6e386950f1d0776014827d0506201c6e08e290e8a1a540d68e2c8237046c3a687491b81046e328802d09aa2352003c02904fe09f41418055101217b440385db048232646468c890d7601a433a86770d2a1a5c64f8ca70e961b1c4928923125e251c49a80070236328c2768c9109c213543778407081e19743cc8c4b210a46dc52f83c71829046e6448c99193e1d2c2f685db0e121a7436e811b19221df427081ab89aa312a08dc4ef233631d2003cc8d194e32243a586c7125242d4492908700d21aec64a848722f63244003803118e213b4651869d1922322438486dd11de1e14655811b212e447c1c781ab18f9046e20c840f250d01162bb804480a7132c7294045900e201435c83b10f9500a602a8029052201140298d89190a129c016811b1b261fac6d287df1b5221bc492892b210e455c13980350a8a344c021837903ba057c0908b671a75046e25388090bda106c2f185db0482046c6d4878f0d2a1a5c6ce8da50e960374100411b894e19f401688070d3e330443689251a26421c1bc827322f615146e48da480a709b402a80290522322402282d3124641447bb8c7509f6015402286a104da00a41488c8905a6248c8288f7718ea0dec1c78807100a328c45d805318fa046c25a8caa823709b402a8ca30cb200a41488c8905a6248c82888bb000201142ae854105321eac08d87f48cb30154014829104da3224169892320a222ec00085410aba325449290870fca45ec653455d8a8209b402a80290522322402282d3124641447bb8c7500c61a841bd838f124a421c3f587df194e32ac8b18c7d0aea467c01a8c788a8309b402a80290522322402282d3124641447bb8c75126a126c27d8ca30e820bbc45d805318fa0eac65584a3192a1fc4657880d0cb10dee13782ef11a10b5664884a919290b4e02a8029052209b464480450d4219f436286c1093e1d044008c9084e719f425391a084db011425380450e9e47e208dc67d100e0dec34b87a90a8a1234839811a838319e4361404580520a646cb8055008a352c0e08c99009a12842528dfd1c221fc43ef87eb1c6a38cc718839d0d4e1e148ed889f10ea) (ReplayFast.packedGroup 6 0x17a434992c500a9046e6fe80531c22001c6b880a7199a0c6c40488050ec2361c3328ce9099638c4137854b19320aa4244830d009233e2029c40f0bc60f2c19780071ae220140978e2d0236014c26587b911e904be3b083931b0d014e029811b8cc20bd201ac0f10636013c0038809006a000c01b812f1c0a1a743a0832702361bbc26587050d26382406e847a864f1d040038003006e0b0444c8891215622dc49290cd094e32441458d8f05de0c9a097c007000620243b082791922129c09782c10cca33a42658e09106e421c492886f0fb2382a097c4a70ec2001c0018037101204bc44c84cb112a1bf485686931c12080423dc7f11bf109e61378007083217b420385db09c637aa137c419081e09e407d826e877b03ec8684035893e103c01a438b807e036a1bec3df212d0b2e18d829f800e0aa213cc809100a1acc399426f85160c3a08dc7f10b3503c62ed85ed09c20c6c045804f000e046c34182790d3209bc14f874b01e2000c3b1803725a903c614f8007093e08ec6bf80f10fe235b214fc00708320c6c20382df1012201c6b88dfd058e13543a68b6f13461df4148c6b30ce909be2ed85ed09c2001c20c831b080e0b7c40488070d3619d41378d711bfa0b1c26a89a284df090c34f86a104de363c26a89d084f31f94027426f893e166c3ef8e0a84771d2c3418037058e1afa08dce011c52127c3f28e29000e202440386991c7e046c34d86a10cea090c6ce411b800e35dc01b80dd0fe2385a045c7ef009f178c207837d009e01ce2778412809f013c13c8e34809f08ec6578e0d04de375c1be80071b0a1a2c01b808b1c46013c72f869f02361d4c7b88dad12561d548ab857500e6012c6ac426f9c1a0df41658cdb047632bc1be80071b0a1a2c01b804f1cbe09bc142829f1b5a38d4353838b09960a4452b8d090e7e13ec72c438b809e397c13782851b5a0a7c71a837d0116388c61b84d51c9a0b6433082f522963562165ce0d000e36142f685db014a135c165812f05820d341c5423b86fa09bc11d8e35077a383423d829d1bad11ee0038d850bc6103c0538cdb083703ec20943bd84de001c6c284ed02120a7472c8cdb0e2a375a1bec2791c6a129c24f8caf1c1a013c72f869f09de34241378109021a0a2c66d8dd703aa36b213cc08b1c461fcc137423b854609ba045c04f1cbe178c20784150bd2160c0458d590b02158c3aa8dad077a0e745f884a3094a38d47228cae8117013c72f826f011638d411d84a5054632ba11dc067009e397c0458e350d5a202440386d104f219d2045c0071b0a1a2c01b826f100e1a7c25180dd10da438c72e8d33124a0df409081d1210e022c11d803f0a8a36c41654279804209bc14f8dd707ea0f7c36a83f10332274c4e480f9064226b2027c26f077e09e40278e3484f309bc3ef8e2309460eac35b426f84f2106c003826f055509e620d827904de001c13d8335055d106e20d847b0ff21a3c439847b1cbe09bc6578df50836388c13c82431b5a0e5c25289c488f737d40038d851012201c20384150d561b443e780890cea39741c2836f1379106e4748df5000e36141378caf0056202420a85e90fce3974385888d20a246946d68243122d09e613c841b0eaa1aec20784151aa20eac17a87fc84f3106c121826d0d7609e46fa80071b0a09bc657802b081e10543478e5d0e16225485682011c46212c17a83b68837103c20a83b507560eca13cc40f082a106c13c8067076509e613c841b80d2011c00d8df5101217b420d85e30bb636b423d8e5f00ce00a43c78d591c461b441ca88b91c6911ee0338df5000e36141378caf005636b4023910f1142455c6ac81b500dd09be02e8df5081e1054137847b0aa613a43ed828f0769154e0038d8506de1f9c72e44e988f609bc0038df5080e10543f383850fb6397c40484150bd20a3c48b8b3f1b5911ee13788d91c6a09bc6fa84e9080e103c23d84151cbe1fdc44f8553076e1aec17a45538d3e001c6c28dd70832201c20388f71a6600ec0ed855311e60d943d4815f0d26048472682df1ab20b1c1cc8b51078e2842479c0071b0a00dc33f8dd70832103c479825091ef001c6c2867f1bae106420790e511e742ac492827b0d8242743a98e0c913f001c27482a684df09bc6d688f30ffa090c44f826c91e709bc6d688f3011209bc6d688f31c46128c71a48f3881e178c1e5824304da0eac3fe889f8d1e1fe235bc5e3081e0f2a137c4e904de35646fa8395081e105413383b31012201c44f86b711e6022436889c50ce923ce13388f1800e0a9a44fc267000e178c2f48581123109be1338df509d2375c203840f08f61054137889f10ea0eac72f83b50d4e0e5c3fe8809100e42f435685610f6e1e1472e868f0cea11b44e1426f8756397c353826f03e2396427d8d0889d304346fa80071b0a103c20a84e9054238d433f88f11cbe1a7c362892320a20a1c6d683b511d6458c0288d590ffa2f0c68448f191e20a1c6d648f1800e361433f86a10d8a248c828915307563562474c7db1cbd13a670682a1093e38d2165ce4d000e361420c85ed080e176c66d82e509d20b2c71748d587fe40ea468c5370b42155205ec0b70179233605c8960919740bc46541ad8d2a06b2244c02d091201ca26dc8cd09b6135475c48cda006135c75f48cb9836308c2c48a4891932324539822d13fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37e410c8b13041e015208dc86d1a3502662f1840f09460f2a039c0071aba1a846b28d6d0bc6103c2ed8805082a241c69b804b10da343a01ac02b0066013c00385e3081e176c4028415006a35946b68d5d00e601bc02589071a6d01ce0038d651aba35b40398d3703720e548c340738d7a423201ac03300561af484680348097073c0254035806600ac20785e30796166c27684a3081e10541d98007080e0e144028ddf1b26351c0458e1b0d4206c41ca90e117921c345e3402b806a01cc150802a8117377c1b78e1c80d72f645a786ed17c100ae01a804f00e600cc015828900d61f84653406b990a001c6408c8d1012201c203840f082a1e541b7838500d61f54655406b8f560e5c1da89b900d500ae01a804f0fda00d403980330512001c0158d6d094a046c6bf80071aba013411c8d64805700d4039804f00660a24015808b02361f5410e80991c3e37c40e08da8813300ac3ea821d082a103c1da8007080e0e1404c8ddf1b260dbc1cb8bc0813302640e681d506de237210ecdef1c3a369472d88d3220646920eac5991b4902660158def1b1601348bc885d01310706385888f11a5046e01a87e1009d022e01a8073009e00cc35687e10512202440387d50da2443485e85610116129470e8e1f119e364a039c03500e6201c01988091c6e01aa045cddf094a3232039c0350066013c0038407082a01cc3f0838480e7013c01980350fda1f543f080730bd2176c2aa811b03820754045846d1bbd07562368dee8117152c4df808a8383001c6b08dbd1b9e0a646e9411b881e101c23c89bb01171b4443940738fda0d943f0806f0076176c2f487d500e6073c090916c80e7178c2f485811c8901be003806f1aca35fc1b88d0e80df34bc1b783731a3501ae36591c8806b00cc01a8047000e0a9c0468dc11bc611b4207840708f2001c6b884190bc6176c03581090206333416e820b20960b145428a13043e2bb2035cdc11bc611b4207840708f2001c6b884190bda176c6fe806b01f6333416e84e3058a135c5ac406b9bfa378c2f1840f082a33e4209904b093a1d5470885730aea38cc1db8d4b07323b22023c007055d00d60038033009e00d415585e3081e011c1e58c99100a12842528dfd1c221de43218349107d011e1218c9900ca1d5413685751c2212946f18e11039a001c6b885e3081e48342cc8d271c6204843498e29049e333401f80230136104a01ac033009e00d402382870bc6103c2ed8805082a012e0868101069a0d24825883f248a191c0ce87d70769011e6a580331bc617b42f1840f0bb6105414383b31b2e0e540868101020e37f467c821d199a138c10784d7161900d6019810d1bfa001c6b88de3080e178c20785db082a00d40e781d70706349c708864706da18dc1d58e33050e365c1da8397178900d620785e307960864019810d1a9637f40038d711bc6101c2078415093a384446c81db1c660edc1c18d2707320db4580820f020233e2019c033006a022c027804b19320a7401a808b0066013c0258c9909de33e42768e2d008e365c0848dc10d4a0754666404b800e35c4015804b1b821fc470887d91c6607242768e2d0d460a146cb804d00de216c828827105ee041467c404b8636011c003806b06360aa201ac11b00e600cc045804f009600d2097c8c91baa2a32025c4ed000e1f643f8867d059604240f8812f19ae36a40258d80825f13b40f8867d000e1a7c3608925038242ac0978d5c83e31d042518e1a838319f44928923215641447bb8007038248442778ce2838317b42f185db0bd2128c2f7412fa32a32f208dc073063600cc023c419081e427402340ff8bc6103c20940738066013c03987f1006a128c6de4073809e00cc3f88035094e0a74029405589de33d2029c4a3192900d62f1840f00e500ce029804f011600d402a80330bda178c13f84fe80a7013c045803500a637043f88dfd1c2212ac14e8c9880bf127c2538c9080a7013c01a80530fe20a7402f40f19b2a2382029c0f11b7100ce0298dc11b7200cc078c4a9023500ce0298dc1000e358433f8d890d42178c20787e50fb21b146e78dd3124a248c85590510066458c68b8d3f0242074414f805907be066427d904a80a7178c2ed880508ee1da4029405f85aa12b42578df880ab00d4045804f00aa017c3b4804480bf178c2078dc11b7213ec02f841280ab00d404580f100aa25246e0405581e21cd402a804e81e3013c0458035050a372c6e0869d1b7203c4121826d051632240038d610cfe00dc52b84d51b8e1a4c6e780ff02371fc46de40f1850a37046dc805f895a0a2c64440558bc6176c402847700a71fc40e0404ba32a1a84969404780d21aec1be40358116001c01a8d711bfa014c16080551932128466a80470092012c0268cf91a96365c1d382e680ab106418d8407000e0b741608d710d1600dc1458d971572223482885e3081e03ec67c841303e21274353805e80a7022c01a8dfd000e35c4078831b009e17b420385e3081e176c40280530942127464c8e1103be015408d90d1025e0bd410c80fb199a138c10582c509ae2bbc543821f142d04be2f685db0cc203ec271411b8ec2361a02ac419081e015418a876104f1015620c840f09f6239a029c08b006a001c6b88dfd01e2013c4048053023638b402a8705099620dc47688711ca501560458e110bb6) (ReplayFast.packedGroup 6 0xb7e7dd80931e510b661f881f885af00d422a899d006a115c4f0803508a626d416b880303de00d4228843b1382269c50589c685af259c30d826d05ae261411389dc85af484c90c88251166277a16ac8830bf50b2e30d8648858f0f8c5ed429f8532269a01ac3f1134e00d423c429993be1bb44ea4035883e10b4218848113822f6c36a899113be07b44128243048e20f441987d513ba27846be8613138e0d4c32489b5006a088c4ce429181d60c3a143c245048e10bc849905908390a1662886db131d09fe13f8231045a263213fc98f0456272a018c603006109b6127815e837706ec0df81c9039639920ddc1bb1d1a06f473341bb838e06ec77e424f907a46720afc24f002a0084136827f0c0a273c11292750b6a057c81d83ff0a1e267213fc26d04f3273c115899084e3181428b426f8fca1f847ba421b84362782136c24f130909563388667019610dc37e909284a3090c1238964849f170c00a8021071a1804302816104770fd4053423987ea023471b421d8c3a492a10dc82913bd070e3d781c283f31b545ed41f18312157a0eec1dd07860f044be41dd92f20f144dd41d5802a00841238241070a0e0c3d3815a806b00d407c41c386a635ca0e0c08704aa0a92019c6230065035641887c30b560354276864c835b03b47c041718c421a5a08dc31d21e5044e2298333208500c630f803081ff0fc43fa40dd856a0c3c83281ad05b9035631386e6814f02340f4409b8e56070a04cc70b0f0a22348d787b681270e641ca8f9281173ca41cb8f1480e7176c03940758c564352039c6fd0dfe0b64874406f85ae419a02fc67d009a05c42e3405581360e2a029d04b009f0ffc105404b8f8a1b3a023c6df0521011641c8798806f14cc30885648067180c018c5270c9500ae31381f88053013c019802b006200dc02280290d7a001c155810d054d00a635e80070bda178c207841500520eac17a83b50d6613fc5e182aa80531f8c2078415076600a435e804b1b1636a46c78d3b095a0e640238c848097103c20a83b300521af402f804701aa024c6f84047811a001c20a8407070a178c20782190766176c023806f054e041c1a4820b092616d40ae4047945e2c04153822506922efa022c03700561af401980070bc6103c2098845055500de02780330062101c2078805082a1aec3aa82f50ae60edc13d80370e460c0c2d582ea806f10543aa8573081e1aec17a83b704f6106420788050b5600d40778314806b0ccc19b883e8063014c01a8243005600cc0278007006235b46ef826d006e217449280450756351c03a8c95050e36f48668e1b09da43dc6fc4045800e35b433f8cc11c3d00de0038d6d006e19fc84390ab106e044c128808b0d26385c163916b0dda36f46fc8779188100c60298035005600cc0038047008a358401887410ea635ec27680028063001c6b0824304da178c20786c7124a248c8438935009600b40188c81083632e2025c0070cee12343b286931aee45ac00184ed09de35ec671869d0e2101160038d65048609b41438c81039a00b40ee80070e6a01146bd869d0e6e03746bb86931afd011e01a824304da014c0158033009e011c143804b00aa1cd40228677006e16640398113112a42ac8ab892521c6330434e8ca31caa243c1d58d5280e71cd433b82c100e61a4c3328e5109961a7483a40738bda176c07f84ef09c2487c71c873f1c01015662080690eaa1aec19b90970bd24b0c197404b8cee00dc02580550ee61de43b48de91bb637b426a869d14ad015601b8c4100971cd40228ded0d3a1cdc06e8de90d2637ba023c03500a600ac019804f1012201402a8db5008e012c03987350e8232cc6f640739b6a01cc0538ded01321c5466140a79b6a001c20c85ed080e176c3b387611bb637a416f84e1058e13545b240999bda0ef434e8771047637a2039c809100a32cc5d38ded05e21c5467680fb1985012e6da8419080e103c2ed8805213a376c0538cc3077a1c8c02540478d7a011a02ac02b0d7a00cc00382af005600d4121826d0cee1d5435d80530d7a00cc0278073006e015412890ab124a438c363869d02361e9404c411b9b9e39443a984ed1c1101560158053006600d4121826d0d7a1d5435d804f0bc6103c1b280550133483434988090bc617a43e6879d0b02026408d803b2249046e6958d171a621a7c11d40998bd244ec19740738bc6103c3ca80558ff60eac1e54053806a00ac01984a30b3613b402a80530cf6001c6b68e1b094e00dc34e8c950e160a1c8558dbd124a07c436040558946377a029c4a3094e014c12180071ada387433f859b04da13b401b84ef0d26386c67a8e170d3a1cdc36e8073126e42ac449805480e7466c02ac2871b7900d601586bd0066001c1558035069a00ac35e803311e100d601586bd0066001c01a82a6809711e4873883e806b00ac019804f0bc6103c2ed8805082a00d40398055009602643e6811b1b52344c34f886c8237176c20a8805081e178c02a804b00e60264350811b082a103c2ed88050bc6015402587cd076a01cc04c821b0382128c5fa41c1872e1f346984099882a20142ed840f0bc6012c6ef8d931a464394446905101320e5c3e68e1e8133364c35091db00a2040467a405580e620242f1840f082a0ecc04c8ddf1b26351c1ca91531136421c855803702260b046748e1722d6)) (q (ReplayFast.packedGroup 6 0x1cc03780351bba18c400a82d7003d024e226904e80e701bc08389dd0c0a00d400a8243048e090413680b1086a0e1415382a503f20b1c0cc87e700e6444a037c06f0a3e041c0ee806f0c0a05c2037c093020e00d4037421b8e3e1dfa049c015047101ce084809280df01cc03740938cce19c400a82550dfe086c2938ec3053e0ffc0498fd883bb041c0ee801504aa00d410d801f803e273a0eec107006a00540fc83f5139e2674112898483ab18148f64035802a00d416c8254820f005408381dd047207520eec015061e00d20b9c6012411041e00a82430482077401a810708aa0a1c21782bb0bc60e6c0b98cbb0eda03ec15441dd84f2273a083c015048a09048e3803480e701cc4cd806f1c1e08944c140f9886a076200dc2b3197d00561a6801b020e0d24412821b01f219349358014820f006c28f834901f310744ee402f812e00ba00dc01b020e0d241a686710cce0cfc19a86ff004200c428a866d0ce603e41428dfb196e03b46ee87cb0849057e060860b0c5a03b402941078692273c1a6801b020e057c935827e82bf19c4336866704860914120820d01da44546ee850f0e660ffc37e815f053e02fc172415f9f5a3bbc81880510d4a0bdc77a41078692006c1a686710cda199c121810701da3774287845f0e660cfc37f829f064e3eb477782f72061041e1a48106804314541aa401b8692273c1a68021003609fa086c65f0409006e1a6801b021a20c4123824102be10d41f5826f07090086338866d01da44546ee883f0e660082086c34d020e03b44e78251129e20fa083c9cf04a20a12039ce0f1c8d01be4cc8e0f1395006e1a686710cce006c37e834903ba006c0838101021a0d34338866d0cce01cc8748d6f0dfe228c037401b820e04342728349003607760fa81f308ed006e19f8349069a0a7c20d83ff0a1e11dc1ff866d003610d40af862b0122077441187c309310776046829d021a090c1238817076a07747f2850f0486091c40b8091053a0a8404683b5065e077424f8ff08837041c080810d0ce219b4223820b1ade228c20d4447869204041a686710cda111c83388a308ee253c010883e88ef02340ea4447881e00a4287808f03a91096338866d0c5a123c39991ba84ff267411489dc804306b400d802104fe0c0c2ba893a883b273c41689de85af0b5c4ee441b8bb6177483344198e3e144a0afc15f107d105631185250e9d0b5e16b89ce81ef09dc07b44138da21e8a027c217042a17540274407894201da0cfc013001e067a1fcc33f0ab100960fb923d00490f8e4158a4c87a304b40ff4015802a09b201bc585006d03fe22980fe87970f0c52142f18c020bc21a5c82710990b661a582d883e30f840f843bd88a20f421d9c60111a10e9e1ea8540873b186c30c436988160da2025c83100950e6e20386808733001c6b0435187f20d421cac8030bc90e4e0f78de487231894263438b8d1a36321bec3f71a1905462de815084c31a34130437387da36aa1b8c44719050db61f08d3c86d310645324159905e056219bc4c10a2a2432199c45710660c5a193c98b135608bc12889b0862b0ffc287430f885e0b640b9430d886e200210dc21b139d05ce3388667048a090416e8173212502c61f5826c805f00bc0588ab884ff19b400d83031bf6170424c41d584fe07544c3822512e109fe4bb898c81f303e413f897c850f0a1c01a42998b52145a13cc25113ba08bc4c84251932208ac4c2899104422674233815f07da09442d6861d048248c40c192932136079c13c87cd0b02175c277911284f3040c32641d5845608844b94015906218842e180151bb2075200ac015004209042e185b502b609e20eac1d5002a008412382410b6a1fac1b442798fbe1f441c4425184a226441108ddd13390946233825104f22612049c243048a0c6c049425184a20a644c8430381da0b0e28f895485330a64110899c853327844ec86170cda19cc86787cb138e1ebc86789c713c210940f686710cda090c936902b0472277c4da8733067e20a438689a70c920e447d7425188ce057c4c886710cda19cc12883ed044227644f0899d219e40ac93687cb138e26d439989df0f5e1c347fd4251932208ac4c2424d8c460862019c0ed1275007e11c801f006a00cc0af80f883331f843f28bda81f309fc4b8822f130500ce00f83eb17b61b5436c80f90ce2199c0ea86ff083e0ffc1b28243002a008412080330fc21f541c490bb02b60c0c2a281991f723edc23a8daf1ec23e2c6d98fbb0d12237c3c2879b129a213c12689c705860e6a019c1d507fe00d4121801b00423ef40cc8cb121761f1c04487db033625fc187803304fd06664e383c5130903e60ea83ff006a090c1228093a4a6024a00fc035002a006c010801f061a0fac21a8bdb1efe076436a87e10fce1f3c187809304a203e40cc8a5908da3fe47f78f35053206cc4ba430f94b23f3c7de8fd903960a644ba4303887a10fc18180f913510c3601a815f130a08c44ee42c783ea0b1a181c441087a265a178c61d0b421912175c2f705e23e32173c61310250b7e40182b30e1a179216bc82b13c10b1e402846320cd07760ee89b913860f1c4bd40938126267c4d583231365024e04989a106422692049c31d063e273201ac247048200d41ff82d707ce0e1449682c681170b7c049808b1e3d024e1ce80931f15) (ReplayFast.packedGroup 6 0x1d3a0a1c43118d6050c128478f844e166a3b8caeb104e2ba23b3c40118d9156608a8117007203321cdc39b06661562393c6ed0db7141c2e488ab24c115661cd84f90db6156452f46db8ab2089c5934559873613e42ac8a2b0ab216661138afe8ab3166453885990e4e15642cc87710a0e0d2c386896b10a61ae450e87710a0e16643b38727073637fc36d851b068602fc3bcc09102311dc63938a6d0b330e6c27c85990ed917262fb888b10f617223b6c2271679166611387270b32184c11387670bee1db4283834b0e1a25ac4b6885311161ae431e859315ea37fc596476d844e1c9c59d476787361d963b184f90ec11d8e27c874e89d30d3c2744761941a1d7611189fa8e9f089c3a5c22d14fd1d1e5de882717751cee3768ae88e6f099c1de4733889a200c505472f8686356a393cd1907351c6e08e877c8e330d246ad46f78e121e62175c6f705d63b4c1778ece8d1301f408b466d8d1219b238ac6ed14391c463768af48e1f0d2482146f79f8a3e8c1768ede87370e6c37b823114bd181e4168c4a884b181c21243ad80260eb2130c3eb04c10e6e265839a808f460402346758e9a19d2003c37f000d1c2e1fa90888a7f0d0429f401b863e006a20ac6030829070e22481c2890718942414395905e0e52271c42d09c509e615a8278838705ac0e146ff8d461c3a1cdc6f70736140c118849114b51bde60a839b0922140c60746f5a472090a377c5f90bee2a5a373c18d03260942367c31d14350b5615982d4826b04d45e646b98dda1ae21cdc39b046208a4506839b046228ac367839b04623774076850f035a027c1ff840b031a064c1289283040a055401d81110a3614842b18a710db7184c5318a5b14da154c86946cf873608c411789fa8d8f055410c411b8846046a1cdc39b0c1329342f4c22716410e6e5268ddd257218c4076850f035a0ffc205843b031a064c1cd8609013e094470c9239040a055401d81110a36148437b883f1862184c31e8911208a204c384857504f63bac7d485e905ee384a304c63914990e6e0d68193031a143c20583ff01da18e4128862524720e6a04fc6090c52027c05c805287370554102803b069a043a027c6290736013c05c80b301ea055410b404f8c520e6c35f804f02aa03d42f146c580e60b8a16ac42b03da0d4c16a46bf886a054c10246b9863e1d6a35bc227162d178e825840b0bc6014a355c7bd0f4a01ba023d12b008d017e253805e85bb444416e469787de0ab234ac1b51e6d1a4e3138c7e8aaf00ec2ab468f946a089c58246898d2619ca341c66323091a0601f8d9e8cef3f0c33a900b0e82404233ac73b0e964032339cf8905c119c6370890c8cdb094c51290628ccf17dc52f465fa38a17b2322c2e30d2a0b72321c491005118e61168ac48c6f164462146258c4a20b465046259862209c61645378a6e16948b74621a286436a1b6c6d506d9186641786348ae313cc2b845ef83ee33621eac2e305c2010c8884197832e063c011419587aa06522f6c5d7224517a67608eeb1f523a8c45f90248bcf1f8c3f88386800f001c65245e58886113437a40a38326055488880a284c7098c17045e38bb2028a29ec53d0e8d16860c385a08bc317d42fb8b248b6f0cbc28490d282a314dc30381508b53140c86945a182fa008a2cdcb3d0b33209c59d457d82fa04ec0f2457385ba0b843468f788ac729c42acc82714d91556309834b0a1241b48694553a0da0d2a2a2d1151735150635c87ca8a7f1b541fa8d42853b1c3414e42698b6e09a2292c4371b7d144e3868092818b051c06287dc89d320ec6c844e388ae20cc93444e1815a4a62263c43114ed12b64199212895711441eb865a833318ac31c87bb033112a641e803089131b4c85e43ad84a20eb223dc7bd18e6026a223c25324b5104e223806e80eb01d4209819888ef18b407685152375115619a92c8888f14f44eb44258a46179c2714315862a082220ec1490f4249fc128818700f6078a01ac0352526051c09d80f4813f18a429b860903e6085c825805302aa103c04f441b8566024a01ac18324624a4c01a840907fe039481d895904a10f7e12892828633115c41a8318873714fc0c6814121490e5638d802a87230a1404681e0850b05ec0c28250809f03d402740b1865a116c30482152096062c2f08251050a02c2196c0e5234502c60588820864f01747b14319869e422a187c52722250c2e2da826885ff0ffc76142e5a4c20b661ca88a485af023c0c1913b0fb2079a0cac35703290b1e31186050c950aee09681e88553023c08842718b7e09c214fc27507be11646e682ff06310a763ae894324f1018e03190bc850f426c658428584a24554051427f8276094213cc32d09b109863658253207e098418582b90f3e01ba137c42313ed09b621b820a84ab20c44344025895a01da00ac0150049015600a8054808f0054023409b802a026a128c015119902f600a80bc81b7005406d4011802a0042123c01510e5053e00a814e848b005450a4243802a2b22120c0151969001600a80048473005439741f9802a1c9a0eec015072106a600a8718833300542be40f5802a03d20acc01502b105c600a81a882ab005495f4107802a4b1a058c01502a901ce00a923c80df005433a4023802a008a01ac205040e0ffc2ea8218803f1fa47b54015802a09140838241061a))) (q (q (ReplayFast.packedGroup 6 0x16ac3258193835a03b40338f631add055653580a30a62064c3118155107247fc32581ad01da37846b7871d0aea0bd400b868e82ab1814311850f035a03b46f083ff00a640ec05c80b302420554667419390721e62051ca4d14d60b943ef825d014506364af913520b6102c0c9818d0d89028e3118ddd035a147c6f080a314de05941858a3f0d6e299c53086170f5e1b5c299896910a215aa12ec2e514d61f7c6ee825d14d640ac515425d940e1f7c311851f1bc20c2c52080a30d6e143c1ff84091bc206b453883f714d1028e287840b07fe147c07681ad205649140c9818d0bb235bc03980a304ba12ec08843f782ca158464587af033e25a44b790db1186215c44b859307ee11ac6854593864243cc2c98a368fbf29341d8ca0707611c56500822113cd0ec6506822113f50b9653583b114da297c526902b143a28ac38a842306460acc6ee8a710e1a37842878a4107fe1f7c35b82e48fbf02940568ec313f51f463e892608d1f12e40cf80cd02210ec652f8a6b0d1e1f7c5368a4d0cca28345158715044227ec302851f071a482492287d700e20ec43c747df8d1e29b45268665141a29c4515822113f618149488715141a20c402592a1033a2904534816f1ea91e9e0858fd88d1f297c3d38a6d149a2874506868f0e2a0884211861b072627ec45392b3146d1b3e3ef86cf14951f7e190831f14251f6e37683928fa3238c08d47cb815a229a3d3ca71106229343ccca0d044249ac4fd46c7833a3caa314c6290d8d1a2607486888f2b058c0b8478f94821ebc534420b886a24740a0825104151de61e089ea8ec740042528e98827327b4522813914611d3e2d5864c8d7f099c1d046b794e21a3e53688291499181e3038c148b9f173c6ee82068c731afc07a45e984621ada103c1c3189a184c10381c307361e64118822d044e17a46098b17157637845f286d7079605ac3d78969179621440ab8c87182117a627c85cf844e070c59345698dae05ac2b44207840e070c6264207840e159c0e1882b044e209460a8b27069e3642103c231040d16364b48851190d159e0e1822d15b1070e11881c2898f20b462f4243a22a2ef20e1c5670486070c26386311bba120a2b3c4f904871d3c12185e9098e14664128cee88fb10c423e4345a55a2c4a19dc4312081090e0e1878f098d070e2638825038611bc26381c30676090c18c8825044e055c58c834509d3121419743458da60d3428c424383860cec18c84c707361a3c4ab819d0486089c5818b09078618ec2c688250a421e5c79687df1e6d0cee0e18afd03d5090e0b581691611070e1cd86390ec613a40e187791862309c0ab8c1f17de05ac3d784eb10a225a466e870901da14840d68d6f002e24740338242856305ac3d78c8683871de41a286390ec613a4263839b256e1e546138bd51862109c2c6880317de05ac1e181c306a611243d788c1118e230c6b588ff0e12159c2e7873307fa2e84158833a8ef337843b146398e9e13e431c433b867622d21a2c4c7104a1d8c1a2822d158a37fc60f8779090a303a3bcc347017e1de23b1c4c70e861e8a263c231098d15161908a8e898f131c27c8762898f089c2638b21073615143d3874f044e2bf43328af50862089c59d86ed106642e40ce8b1302d63d523d3c22716651db6419919c898f131c3b1c2270a8a1cbe6ee8b20898f151426387628d7310bc58a44c788ae0d0c26345e5885e0d0c4198d208b270efc9204545846215122b4c7af24a115162a28c3109f21db22a2c5e5040e17dc1cd86130ad21cbc2c987a70a0e15142c6863d122241141a586d70f9515162a285070c2617dc318834b0e1a25ac4b6885311161ae431e8b5d1bfe232a3d3cc09184a1b5c3d783cb02d625a45e9885102ae321c60e45938c2617dc2c985070d1e1634113863d161232b4488472f8ad237842f4468f844e2c6a2c9c227163d15a62f28207044e15a427c86130bee0e6c34785070b26163431e8911208a1e9a2c9c39b0d1e164c07f8af88b27141c30985f706961c344b5896d10a6222c35c863d15e2164c6ff8b288d1f302459886d70f5e0f2c0b589690d1e21440ab84eb165515a611385e5040e0e6c27c872f0862184c2fb8b3b0a0e1f442c6863d122241141a5856915fd1f4628384310c262bc437689050ad22be23d3c6d7162512ae1a484aa8e5f10c439745e58e9e179427c8c308bcb17942c686110e9e081c2fb84f9045a2b0c283863d1222411436b87a68f9744545c245e587361d8c1168abe8ad30ce46ad42079a32081c61842158e1235ba103c7cb073634641038c270b1a4adc07685211bc2445428781ad0bca0ffc0b282152076048466742159ade1c24409896910a22fbc3d785688163116c82582150baa02c23e5cd190bd1081e1cd8d19256e08b4563822d157e16340f58de1035a2ab40b286d70f5e25a4428856881630cb4058818b04a2242c087803b040d1ee66f08bee80ff03a403f47a79bc22ab23ccc827189518d6412863509051e563cc8b7e8ebb1bb4616439b873644543ae472386761c8a3bcc52f0ef11d763ae879514191d761148795149a0e6c3ca80ff0eb901fe03f81168f3320ac5b047238e461e623d1c2270f351e5611887948c8b10dc05f833120ca1bf421b82b5017e19123cac2270f291e7607080e700451e6e590882b16791e56590839b01fe) (ReplayFast.packedGroup 6 0x108401a831b166e07bc0638c65059649ec1c9861b0e1a024c4b386e9019e240428a802105c9031e19f803508ba1f141108ae70182182c32980c7076e07642a3817b030a100420181d3004635f42629037051204143fd92a509cd130e19f8593222a164c01a815f08420bf418d8bb921e6237c456904511c22de42c9834d18c62b9c0f68ddd18ca006c3998c8b019e17aa167c2cf166d109626184e519d210921dbc3e1076e10040ec42fd97be0d34241882506360cfc19a8593231a0c042478c8f02ca1c243d5898116f22ee460382b3112e231445882fc8b2700d459b822115ce0ec6305827c806b0d245ef83350b260d34241883f006a0cfc29a8d831c9639246888483006a19646328c6318562ee42218de107610b2e6328c63166e0b2c5dc467f8d1e19fa093c013001e068a050c0a1024d164e6ee8593106646742c9468f893a128c3b145938b26196401a467f9d3e3a5a33cc5950b1e313a32ccc2b044a2cda307d2390045164e2c987770a6a1b343ca87968b27148429a871f105e1dea29ac33f069a1992158c2b11fae3372189c0ef04720c4a269c18509a513860bd844089a705ec03944d186420bea122c08f1695085e1a183d881eb4a4c3d080f4825700142eb85d50432085c20480e501ea091409544cf81060012158c617056112ee29083cc88e70d343c0447181c24aea15dc2bb03fd11b623681c7036239ba236ce93035e3cca1b8c70112d2230c1b84441811a415a15ec3e105790ff6215928487f70c7c93943f78a2a046434480bc853f03bc14f43dd8d9601ba1ead0cb12d50df630d8c5c85cb119c106849304420c8c554837d011a4a5213ec0c1254d095e21187d083cb0c2404181e4846b14841d7423381be023409e81e083fb0d34098c08d1af100d66248c2b0262366401a8c62809b02340fe40358262028c01a833f011a079459b403582620134405883f0906028c3328d83011a3aac01a82331c562b9c5dc8b79015a095c4538c070c1e414a01acd83014607ec11a886b10be01dc2828b37177200d4269861718b504c602680a304fa318c09882cf086e149405f820505ca04ec3ce4131901620fc3328d83026109f602680a318c609f416780bf086e081409d8525011a0ea619f810f056e0e9e074802284fb202c41f84830cca360c1108ae707ea3fe4235861b04fa2ee41c98b7884fb2ee45bc8bdf04fa229a1bac51b022d0dbe30d844d02de1ebc66e8d6312d60fec86543678a3619e2186c4cf09a2134a184c50f035a102c0bc817f000a01cc91c427988862392119c23304f10a161f0828503cd0b661a983c11b4d0af60c48c9a84af1c34190882904ad09e64148c7b15f62bcc53d8b0f06421c3412b42339bc220a463d844315f62bcc53d83210e1a1bb415980ad0466229c4528617115a2cbc17d826703e1095e15982d904671bb427041fd867e07960d680ed02f205fc039810e809b013461541c18da2095c157416d81fa042c6b740e78b7a4a7c0a5828503c9018604683f518dd0136051804d00c231943748ddd166e0b3c046833f086e02fc102810f027603a41ea406180c2319206dc33104ea0c2413c83dd01cd01860308c62815316f481c4061a4920cfc054882507ea2ee407b806106422cdc956838b180e1bf436f88250056316c0b783f503320ffc167808d067e19a429280bf17be043c10282b70782036c78f40a981520fd459b8061867e253c8c68af700c2039406f8179038102a60b680a906422ee2054c221067e02a4573845d0f8a1e2405f85d50752208a0b6c33f17720c841fa816d180e0e2c37e82b9059e10dc33480bf061a08145ef8249025a10841e0835306ea22f4879416d811a0cfc22e87c5059e1e2405f85d5021e04642788822809b31940268c6281ef11cc0b640ab81ee3f62026c04d01562512098c33507ea04c47ec816d88e23eda098c32316f103de2368ff88157013432c8b3716f2028c02680ab064603da08fc07b004503de6c18665066a0fd47db822102620f041fa8335011a118407787310aa20af408f811705ca4a1c07b87cd02e2287c55441319566047e1fa8335011a03bc398855105ca03dc3eb827f03d102a61fa8fb715ce301c1e080a8815724cc026cbb90146377459b804d059e02a65ef85a307da31542428c3f00bf023c2e29098809b017c60383c116f2108c1908981014619946c182cf03de0d4c15989db011a0fd47488de704660ff442480a5015602a4026929f03fa315429a816d0262047a167c22115cd09f6052927e80bf4ab40518af700be034e1108b3680bf360c33280a300be2b9c5ef927f050a0e9a02fc0a315ee2cdc05188250f8a0f841fb8bb9014620943e2807108ba0c8402f88a907c22de4190844103de1084159827d115e250489b82fb06a21d6c3ac80d324de141433f88ea84fb1084480884306ce0b3a02fc0a3011a32746e2836f1aea0a5413e8e2700be366a1b7cc9d06de38f43f187e114a2385471384af187d0fde6f38bb9088207bc210845d064243cc46f88e1115a2de46ca88a906a10ec6210832121e623845bc8a0b180d039e07380e103830704011407f8a3601fa172c08d066a043a0fec84703f904f609e814d00450aa628d82a8856f0adc91c424f907a1d3a051c0a3049e29aa0aac0671ec5028e5268a6b014614c40aa83b10c46097641c852b23fe)) (q (ReplayFast.packedGroup 6 0x33c43f812d252d0bee88a812a841f089c11482fb041e293202fc3ed00bd083e23b905d0baa055c17d80f9041e08a460f8c1507220fb420e8489184e16e42758c2d07a6159613d81fc89d714cc30a85070c7a244447e856488ef281417dc4e3041f08a4113820f149a0bec0ab820f0452307c17d820f08ee10741c8822917de18dc6134477845230c217dca05041f0d9421683e705f6083c1f381570c2a08341b2814912a647d483483912112131403c832f0b1611dc4448c090c6e315a23bcc59090a3132107c42d06ca0f9c10782fba50215da107c9530446060c56e836520d2131403c82230c86459418d8aeb0ca60acc5748365098a112c03c861511661c344b4896b01262144458820f05f611dc275465989ca2b62329c2231521190e1118ab504462bac31bc16f072518b66198e3a8b73309c0b78bee8b4b244482285a396262cf436b8b3287a720bc946439187a60e422cdcbfd0dae316215fc2bf183d137e2d290c088bf303c4158c4287c72bac4158ac4857f20ac62c42b587c629c212cc2591925051608b84df021d03ae0a2802281bb03ac22f81f506620ad421988bb01860afc06e457780f2150c09585b90aee168c111859b13f615840ab8fab0b72166c27185630c5a18dc84086110cce18f42838a6c8c6f138c2b18911208a18dc6458a6c8c6f138c538462da102297a2dcc59b0b4616de1148a4c8b4728342cdc227096a166c2719081040d166e11882270c6211fc0e18b168a8b04ac506452f8db20aba247c48f1499027659d882d164101e603c852f02562ccc113822314d22b8c1f290210e1e1024431808d0fc6426203cc52f0a8604ac03c809d09960e6c1f2842d0b36085c2a2459b89960e6c1f280b90b36088c57484cb07360f9405c859b04460ccc54884cb073602e4111877108961394575454584f615122cdc42d09960e6c1f2859b068611e4204845706e618b22cdc33315ea166c21d870e8b37166c59d82d389ca2cf204ec4cb12a60e6a03cc52f013a0b4c03c454981d2038c2a442d384460b4c56c83e501710b4e3d085b882a318dc62c40b98f42052493f80b3017209442d0807b03c101e604e852f0a8604ac03c8577044e0ccc2b140798aee089c1cd9081044605444f98079081a1c3a0a8c22707364204111833313fa0b4c93d896d1116185424885b6813b14bc2a1812b0b462c9c1f287a1085a027419981510c5b12442aa832e8b730d242dc45558b362cec59e85551659047e041811e813b1bc41a7847908160274041807b004602f491c45eb80aa079a2d1c52f02560e6c84084b58e962832244c5a30b0612d461d441984522c9a083c82f0a52106438f8797060a03a43dd8489020d178e13381fc8b933aa43bf4107820e1dea2dcc08d07ed164e2fc8a7e8a5f14bc0958b330452309a2a4c083004514be095852f0a9208a42c98599845e29fa2c9c41d07351526114822f01f229fa297c12b164214bc1cd8223083a2b12297c12b1642088c297454397061316262812b0a86138c1f68bbd15fe088c54f91f502921dbc3ee85770cd210741c88bad216202945dd8747168e2edc5c986ed0a0e1b5c2e4896c8a8b023491b439182920e4493f44c38e2e1aaa20ec5b108390f3e1f284c3079d150e57f822917411316515812b0b3111fe07c849286030c8c507425f95020c8c54e42418c22209c120847f0dad090628383b7172d04ae120812b09f22e82095c4f90255021e2e2808720f904ae095824117a904ae6ee8241060213e409583ed01ea10942a18ac7185230bc12f83b7098a060c60b842b015a1bb461085850c4a1b6a2a1c42501ea4adc1f68233025607d4318818301da18b428781ad04be0edc20483ff081e05e42a485450a02133c39680cd099213fc8c085431595152621286248a8b423c22685450a9225b4445863d0b0a307460884e516b515261a586d717d915162268c25182613945ae453b889a2b0c5428abb09cf209c272c31f09cd0c0612084e509f214ec52783e30a760c04527453b840e14be07c8ac489cb090411684f91499131627c8b6288ef1eac39b40798c8601e21d2c70908ed028621c80a0848313141d2822f155605fe076862d0a1e06b41ff817902fe09441d685e30481133e287840b035a152491c84ce898b37741d284e50989139e309870d0dda49f2272c22f074a057c55544c5840e28da094c53b028a04a448444c3811a0272119d2b507a606041968232874b37741d2448f905a29b2231c31d0a89097e219850f0612102412f43a5846208bc1d2882b15d604ac53843a5845e118c0958aeb045e0e9423143b79bf60eda1d2c12b01ea060c5718add196e06b41d28ab4876f03b431681ad02f205fc1db4463846229c41178231060327ec027815714c629a46f081ad14821e3c0b28300884b03b425d418387da16f4046905481eb16c407a412ba0ba49fc05c80b3025503d607a814d01ea060c04181e2876f145405e91bb05523d8a1d2c16507271ebc180c6d71fae13aa050c1f5100a118c180848f129e02848c643638c3605bc3d783a485fb0fbc34b82a50da21fb41b142e58a421c8a165c52f19e50a261b4831083a72b3c3fd418583d22b3c3ff40218692008461540c782f6349201ac5b9084a435a010cbdf05fa0d3426183c1180e378419f8b79066a2ee415983c714d60f0460383bf18c6) (q (ReplayFast.packedGroup 6 0x18dc56e425f84462aaa121c0f10cae090c07883f3006e01e412f8b232112171404781e702f605845938523010d097e01b80f1048601e422483392426023413a82fc848703c401b807904862c8c32b8e3b16762cd428483ce84870fcc84485c5011e33fc0f3814b8242068a078c0f116c2090c078814b00c2307a0a5c0370296097c2428476829703c461682430296169c0788c1f006e0d142c884bc868b03c4121814b0b4e0d1460f414b84860e84030c14b00c10e860788c2701e2307c0788585185a0d1601b80f104be1d7422a86650a0e121419782798b8a146c801425f81e2115460a40f1845203c2128c165041103c601b80f115e904c60c4905681e308a409880f10b6208260468dba81e301e401b813104862c1c0be818704a24a7c59680f109222c8a0f1c08d03c503c61048131006e05940c4825f0b52172c2e6861304f22c4c59e843d06a64a7494d8b3b15fe03c4137427987822c4a12fc0371222246c43c8857162610f41a983c104de0e7c2f18b3a8413115401b8418826308a401b8b33048604c410483ff04be18bc01b8b3b048604c40a58079006e097c308827908aa388428383a10b161c2c1974131845200dc599825f04f2115401b85e107fa42a401b80790262140c23b4131905e184431e8b071222246c43c8857068a20bc211835307820a7c08d831b15fe1c8440e81310f561afa1fec25f006e42a422a82790c2200dc2f0807908560e86211863d160e2cec48a891b06461bb442988570eb61c2414f83fd16250a7e21e88da84f311541fd425f848600dc03c8229053e11740738423167a2ccc58385a3162625a41a983c104f21ebc461831b04be0e82073c3e101cd117614f822908aa00dc59a80790a42117401b8b27165a16a423bc32f0597023c165445d9222411459e844305ce1c2415d429f8452090c01b84550c620a7c0a58821107e199423b8b26853f08a401b8b3508aa2cb414f80370bc200dc215863d0b0a2cca14fc9110b4a411459d8b3d0886121c1a582e70f562bfc384829e88ab0ec412144498aaa2bfa083d29d020d0aee1a682bb25511116046845485971b4c165441d8b162cca1fec45d0f8a46c21fdc037164d0e8e01b8af4862b109c39380a5055213a217dc5fb11020ff2174c22914fd090e121803704d60f9215dd25b0daa1c6a121c03704521662120c3530782342a01bcddd006e16f40c0824116ae0edc1208243057600dc2de8181045e44545fc8b93089a1394604895317dd0aee01b85bd062a060455a4243848200dc2de818118150906120824308fe08bc01b83151bf62a2a121c3b70482090c30982fb089200dc2de82bb03da08bc88a82e90e66259c40887ab1a061072174cdfb176d0aee1208037062a37ec57142438482090c6fd8b76848700dc12082bb05d2090c1d1895318610ba601b8241045e0aee18a8dfb15c9090601b831504822a4411784f916c1090615d86d712ce200c01b831504820ba40958353088a109c6ca82d303da0fec4a98ac487f700dc18a8241088a0ba4095835305761b5c4b388031b2a07b421382d3076e13e429d42bb96fe00dc18a824105760e8c4a9822f18610e8e174812b084e0d4c22283b7045e13e42fc81ed182e30bc05686ed0a0e0ff41fd88ab0ba2137215dc31515d5090688a8b47222a0edc3778a9f045e09044a98ba08483090c36b82fb045e109c88a835312d2230c4b3887f0f5e112401b85bd076e06b427c8165172e09041d180ad011e0efc15d448987e60234810834911ae0bf223fcb750e262d82231c42104f109065d18b9f172a162c120403782fe00da20ecc2707270b54623425f84ce04c201bcddd006e0e4c117825f09f237ec60c425f872608bc01b841d09f207b403c8bcd222a37845cc8be704be32a220ec4f918410e4e01b8adf1bf62b6c1c984f915790e4e03c8aa71512109c88a8de115322ac4169c31d04f30f0413c4037876e2b4c01b822f09f20b4a16acbb716ea11344a984e518bd0b4e03c82d30726200c20e91150a1e37ec6f0843b18262d745cd82d517d110760958685179d0e4e1698dfb18510b4e0f686110b0a14cc618880305f637840d6816507262f945a885fb10fa21fc2e98913099a18f201bc4f91bc244541db8ad3006e03b42878dfb08762b9456a8a8b1536139425d8ae0806f0bec308858501da06b40b28463006e237c488863d07262a0c280841d0a0e0f342138c0915860b4c54e446395262adc5638aa10782046c46f803791fa00da20ec427152e2aec55782d3863a0f0487941818302110212fcb5b0e662f9a107c46304bd060e31e90d30b0a2b3203cc0790bf217d42fb8183083a03e40c1820f0c62124c1b282d2883b173c4f8815714b9083e1b2847f0307060c3168079883a01e42e7820f141a10741b2847fa22a15da03cc365083a15dc03c8631222a11fa20ec36505f6083c20e815723ea017c1978b27090a2cb223bcb3b164210ac37683230f4e4052215cb3b0a0e2c9a20ec20f00f20f962cc8b2087a703bc08743cf8b4a18f203cc36500f20b4e08985768127173c506407986ca0bec03c91f5041e0d9457a8b2720d20e4426283cf16262cec22284e305a501e61b282fb09c60f94107836520d2254c0c184c500f22bd459d8a7f167a155430882b3063e10ac22684e511661c341978093164e259c844808f0a46) (ReplayFast.packedGroup 6 0x37fc0e08a710112038430a82631916141c4b680932325056603f822302b10aee68c817a84c728fc31b8a60838328b45108637144d06a600a8a4c82b300540ac417b802a02242db807e82b302244fd409387363eaa03fc0150112283427c8093222a377400a80890a8a02241cd81ad1bc2059403f4093802a024a0a7ca13045e279203fca4114e229341208a68802b01fc0088343002a031e1f985c506ce031c1224015802a088c008807f068610bc256895320de34b4197844900fe00441a1842f095a34b40468b3d0b7a01fc4a98011068610bc696807520de0fcc00a85f903ce053c0c3817b167503963d0802280ff0054111807e818b04f4844407f80220cfc00881e500fe2c8205dc43306e501fe1178014806b0c2405d84ce802b004401a8347002a02347014005868e05644a7918d01ca037c37c8179000a01cc1314015806a0044318852100ea0d1c046844703fa14fc1fa81c10d120fe41e682bb002a008c0a784fd03520dac27b860d0f7e1e2c1b04035802200d41a1842f018a2ba401a8011085e0d0c03f80c5811a02fc10280c5056f043c109c13b00ea0e9a03fc2d5002200d421783431a5a12b415b8a7f0c2a0fcc23c843b0a0e17dc575834b12da221c44580750c7a160c046820904760594090821300fe033c197810f0b1602ec2d08ae285ab00440468ad9057b14541fc42b7953e004401a842f20dd00d601a80110a4a02fc21b8205027602341d4801080ff091403f8072806b2b1401a82e8853f0c84231429d887e134213cc6170ad1085e2478a6a840f108414f41f187e642220e9c5970cf1070e28f83ae830710c4940413f885e085a078c61506f9038633380a2816b0d942bb40a9834a081a044c1a50b9d021e26581c280eb02d415b404d834a159a01bc5c505ad00d60268011806e004401a822315e900d600880f1010e1dbc548401180ea088c04380f112a602242dd808f07e6079c054813f006a004403a876f15d2038432b8aea81c3113c32c80e1153d00d6291803500ce02f2044c0f112a603c432b80750446021c078808d07de408403c834905fa16f41048065029e08ec0c183ff080201d43b78ad103a60abc35e86d10d960224682806f03e22ba43b7850915d62a7c18f829c83a70eac0e9407581e2254c03a425fa55201541e641f18e5211c2070c3390f3a0dd2041c5151cad01d604180f108ae01d40434083806e2cec07880870ede00dc2c9807901c240841a483ef011a0bf42de82090476122403281d304be0abc19786cb212e020c59e817b883a05ea0e9c28303a503860f883ff010e03c419c83ef011a1f040a780e1257613b46f9424385062b3c2bf87fa83e303c403c8183a0de40841a4808d0e3207c20bdc17b15fd01d61f988330b7a01d2043c08716e6060c0438b7b010e090c30a827901e20fcc218928121020af45b8850705aa16445b5861501e20fcc218928121022dc428382d50b0a12445ba42d58bea18f42a98b46857b021c13c80f10ca22dfa13cc0870ca6090e04383a28307254c078408781e2254c04341518bd607a2063c08f0bd640e2043c08718ae00dc07881830ca2021c1f9908108624a04063824318b1021e0c180f107e605440478431250201e404382bd04f60b52043c087030603c484081510b0a10c41f99281072603c4328827885ab40841a482fc84f312446304151810e00dc16a8c57006e03c40c18651010e420421883f325020b5406381510487113c62284e51765060e0c1827904462b720c1c087048603c401b807907e60b54047818321110b562c8832e84f300dc596803701e2090c04385911646023c1f9908900f2060e0c1817d02c2010c12fc3490a5d090e121808704462b742c28ae28487021c01b90ae810f03c4043824300f212ac8108349011a07c613d82fc818f2c9c59e861304bd021e04380f100f2020c2d890210692023417e8209047605f40b0803f021e03bc13d40838b620fcc15e81890f8e07c42288633011e020c0638c77218909ce18f82de83070fcc64d417b8c262224197408781e2254c078817b0ca2021c078817b04e6319c62f8c570c6e12ac604408784e6185404385f70a0e18f4488904501e205ec121818309560b5413c859a85ab03c416a8c6084f303c403c80370c2a090c28385f70c7a1a1c21d90210692023417e826709562444456827905660c7c17c80cf062909e65c98637177909ce0bd808701e200dc3288b350486097a0c1c17b01e2194403c8037010e2c1c0bd80f10486060c2a14243886241ba0c1c07908962f842728be282f701e407880870996199401b824302f6060c37983a08307088c56e82230e762ba41a283f3044617dc2838aeb04f2060a0bdc17b0c222cca0bdca7f0bee132c215817b1659097e2658b3d08562cec3b58afe8487097c583417b84e617ea043c0f112a603c4043908102f6311c07890811c0e3114078865101e2420401b82430eea0c6c19c8c4d0c2a312c5d682b31112144c19780cf011e171428d82850221090e078908117f218dc626417b81e2021c84083fa810f03c44a980f100f2090c1d0865704460fcc71d8ad915d62ba456e818321121714047852303ce05ec04381608307113c228861515a214244448183153e244419c9281110a41142008403132a0b9c067870920690e860788657068b088c5718ab515d6))))) (q (q (q (ReplayFast.packedGroup 6 0x14615852d0b8219344128137185a04cc08d896d24f649e406f8ba0826f00142958c2a826b307c1d88485182904ce00285171855046e0028c2b0a5a046c526821f158a18142df90e68237001408d8c1f0a6630ac29688ff10aa221c30b808f0b8204cc1ce80cf022204d45f787af0ad504d6052828507c22b140f381e90bfa134c096841703fd04ce2b0816520ae16e208dc005185614b48a34107900e202403740ff87fe3d6a06dc0051771034e0028c628107030c2ae40578022001402b82cf1bba0014041873500ae00842418bdf15ce034c0028c5b18ca185c2108735076e079488a8c491b062de43e58bb88107001402b8c63000a015c57385210442020c59b406b8a4208ec12f820880af170c91d801581b6170c07f801500d6041c5f18b3d030240ac0958c0b177a31341e082fb015a1bb462c8257104a015a083c0db044203fa035d26d18cd005606d80ff0b86041c414806b04422f745998181205604ac6028bb7188e0f04056801480d720a421185c324da185c110861f0a3e44741c682690be601ac09983231052118c09a818117f22ff417d8b9280d70b04583811b00d640ac05688a71705046e88e8bd8820f49b462f84230b8649b4110920f104a2cec5f08181205630241698bba81ff2bac57185c3023603fc0838a7e8237147c9368aab15d204cc2e1911d153e1f6c56c4107830240ac08340db81b6046c1108b75006a2cca099c0ef1be5046e08d8b7f01b6046c01a82211679046e08d80db0b8604cc31181ad0a1e147c267838d032605e420782690bae1764101870a8267170c88e813304422bd2099c5c30266170c1108b0723960e342f98135964e20a430b880303da2bfc5968c8b0a66259c4b6885910fe0c346db41338662147c077895506ce045c03d8f62823749b408d8133006a2df2099c5c324da04cc92380350b8606049368b5504a20902099c0351699046e06d926d04422cea06dc0db023600d4545411b8b86060408d80fe8257180c187411ba056041c01a8a92820f2aac4148ab5053e2a7a07fd26d15d1036e5718a7f24da2aac07f8a9115d22bac41482d901b62ad207fd26d0b862aac5488ae915d62a7c414832108c62ad430f851f071a09a42eb85d90bb608ec046833f09c2080c08c40e18e12147c92140df81de085201ac51f006903760028b368193001463240b5800a2de2050c67f094e12843b14093800a30fa044c0051a91021e1f6835b18a501fe0d48c1480f330b45b086ed182901860028bde802b1bb412b4011985600160028015045e08a411880a100fe0044221808913c6018446f9045074a0b9a030c015045e022411880a10452278c04389f510ee279c03c89e9257203744f5800500fe119c08d8207029e0c8403089f8811300141d8807e8023028400a82310021021e00280150462119c049808880c314a406186fb068e0bcc08a80c901be18a200ac0150142018427c8015045a0284526406183f6018200ac005010e2b1400a8764810f021c002801500fe057c3044079800a005403c80b481bb0f1c3bc40a1800a0052008c01114e1027636e903c8023377404e8231002202260028015011102766ee8005002a1824008c33d09f220cc0084087800a021a008c45708fa00140088060810f420403f405980b2066a002c743010e0284412863109060014070831707fe18d404e81d904460372043c0a10c6200140708635013a2814050800501c2021c2d886310906209418b840b07ea082411d857d030e051c13f860e81c3131c61340a1814203fc07082b5045a0f8a07fc0e101420ad43d180ff0142057c1cd40a1904a03fc1b68521104a0d341fa86d5011a028207fc00501c2309c4158c6081c33324070800504524a7459940e1800a4a7461340058e860012030c0e10ec10016002806101ba18c424182231bba027206ecac5105a2ba2002c743000902a609c804d026902862e483cc800b001403083e3014208b415a40a1800a01841f1842504461e6a041c0ed07990136099813715790016002804d041a01840f5404d820e01840028825009a11bc5064005800a08a4030826b000b20944a2882500c2001403083e4800b04ac00283650141018605480c10106018407f80a92102123c318848301ba02d42b0882502b2089c04e4159a31a323c2a3819f224902a603080ff02b202a42b1415981fe018428c80878c0e021c247406181fe209403090210c4901861d8865100c203fc0ac817f045202720acc0ff0382171460f85850a36084c05f84370a4a056415442138c0e19945b0875d0c76400a0e0c0ff1bba027411480ff181e181c0d4c485183d0566109820481ff03fc0ac81a921020ad40af87a28353056407f80a91a320ad20acc0ff02b2254c114817f0f3505661d882cb02b105ee0478cf282b301844a980ff182a117c24282be81ff041c18c81591bba03fc506822902b2377418c80ff1499056606e8b690ac90376412894501b903fe04385e881bb209419d82e50c49024e00a8093025628dc03cc07f01ba01e2049cddd00fe057c27c81a9002a119c1178de1035a059404940e1844e12d2049c9ed13fa09044f54089949a08a4506407f82f61db400a839b011229a40bd815901fe00540448a5f0576022400a809314e201fc0448015089e28ac50e84e714d9024e0ac82bb02f601fc04480151a9a) (ReplayFast.packedGroup 6 0x8ac5688531058d08d6298804483fb175c2ef41f980fe124a0b7c44d07aa2052035c16f029d01a60fc811b01a607f403486bb210a01aa0fcc2ab03f203740d280d304a20a7c06f834d02f208d40308521029e0d4c00883c501da253c06486f71ad508d607c82b1012208d2158c1eb02ae05642428092853f07e404f80dc84a30aac0fc80dd053e20940bc8011034a027c0a7816b07961ebc128806102b2055c06f42ab83f213e406e41f981a607e4327828883f307e4144c225006907e641d80d282e311840fc828881cb023415686ad0c560a9412d87911a3a05c427f80e301d2039403141718e4a026c0b887bd217e022a148c2290cca02aa0bbc43503e60d5c71287c90d2605dc35a86e50d5602ec1c240a787de029a0b2c339032a0592083c1071311065641e8d1482cb0f5c13a81950f56114c19c8d5b090246fc201882524ca059426c82910192033c49080dc85533f4439c8fd2832b0f6c22c87672501064630184c106f5061e112818580fe0372054c6a523ed0136054804d1549057e30083c880031a9c00040f584b24122058c3c5078e061a04fc04f1bf601fc27c800501a6148406f80ed035a1b9c08a404f89f2013c6fd80de80ff445414f80ed09f205fc06d80f500221cd440588290e1a20fc7ed9181016206146fd84f900221cd407a817f1052202c41f80db0e1a3f6c8c080ed0162061406f80ed013e057c248815903d6121403f418582f2202c0a786b10f5e3f7a058c0f509f24ad405880de81eb0a7c39a84f9101620fc008844310520cfc05a8423000a0c6c19a83eb01b606440bc82df11be09bc1e2811b00ae023c07a85c50db239d43fe81850a820aaa0c8c33501b61c3400283eb09f20044414833f016a0c6c0ca845b06ae08cc0a781910c2e106c06f80cf20961754105429f9bba0322136d12704da3fd43a48ff284db449c136873f1fe109b639c912684d73cb474581b71fc109a6286883e80ff04ac03f4215842a29e41158b16846f175c11b4223865e141403cc0790456087c58f4215844a087c55d41d383a6024a103c5d9212103de2f691ec81c3180c67d924a815703dc055406d80da0384190821483af081c18f822282ff004419080da81bf00440ec822b023501b618f832301bd015e095873504d613e46f08ddd00ea06b41db817f1bf6120c41f82290cca015c0eb902324b201b42528eaa83af075c75584a7123e40b2095cddd1886024c131870d1bc206b40b2862304d209b451c80a30c06149c09592450616160c52a8a5319ba1ebc30b853324a109b614f826d188620a404982631bc210fc1909061055211d446f8bf505be2daa154c26d1bc20f145fa429f8126281c568822b04db13e460742699bf6024c2e1851f04d109ae2e1851f1bf609a60c9838c84c713e4131902b04d209ac6ee829f176a289c5cc8baf04da37845c5426d9052110c1e286d712de215c115826f04da2a6214fc62304ff147c185426d940e2d02135c2692056147c40d8bb284d3098c134826b04da028c13cc6030a4e4912136c035205609b41158a9e806f147c01b864c84db09a41358605255d09ae8158bb684d3377401a8263205628ac2c4853320562ef44148279205637845c942638a3e37ec12f819324ad097e28f85c1011e41f2128c6170b1a4952120c4c10a22187c02384fe83cb180c92f41698e222c9a09fca8f0e762b5a078c16902d62c4205dc25b082501d619f820503ca01d404cc0dd002208840ec407581320d0c21783f508f2102c03a85b1041208ec34085a0813313e406e813f02f20d0c21783f508f2115c07880c7040a13e404c80c90482053c1a18481104a1c044b6888712d221444b3887f085e11e4204816f080a0cbc067858703b207ac0ac85ff011a02ec2de810f00c207a4052842907a109063d7814e840b149404680bf086e0adc10242318cea19dc3a287532051026604682bc8043203435180210f66197432a894b0dfd0086351895110ea24e449490c30dfd00061cb878501321edc00091e0800b001401040a3800a028a117c00508d108b600289ee845300146c14227800a2ce2111c005143108560028b428427001457d4207800a28a20f6c0050a1507ae0028c4883b3001457341c1800a16720d4c0050b3d067e0028b8e830f00145e24181800a2faa0bcc005180d05660028c54829f001462d4137800a28ca09ac00517a104ce0028a3c82370014535410d800a2d4a070c00516bd037e0028b9c80ff001461e4019801e0064086826c80f32b0c1128a7c806f15d40d64035800a30ac01b80350b56309a01ac005185601e459086230ac200dc2c180350b8616d45268c1f0a66147c0c98de11bba192c5f78c31104a09e203cc005006e30ac2e18a4d00f2001401b8c2b006a303c2da8134806f0014615851f000a30ac30f8647000a00d46078c2b0c06180403f40358922001461585bf184e00dc3978005006a293461581330c0a01e610f8ac4806f001409b8c2d185614b461880371642046c4b6864d104a322c93c80e1174100de0028035149a04dc6168c2b0a5a188c81585b31742307c38682b10f7100d60028137185a30ac29685c1026619342eb86030c0a209456280df164240ac5d08037184e133c01a8ddd014a2d8420b80791862185c45340df81be124461340df800a30ac2e0852d0c9a037c4188c3081bf)) (q (ReplayFast.packedGroup 6 0x80483d8176804b027c258809f020a12e41578109013e12e4739802d020a3d9c33e8003036a2494495908722ae3acc87681a91d62132c0ef81a50049077e04f84b91ce6077c78780551de61fac2a78f6a83bf06bc05141b5821204147b3867d0006027c27d91b51ed21a741024109813e12e408b409f813e16c404f81051ece024c73981df0eaa0a9a06cc7550771027e0828f67013e024c739409f836a3d8404f828b1eb1027e0f684ed1ed213bc76382f700a2027c0f681091d6213bc7638097113a452406c41ed820a07b47b341b5820a3d9c0da81ed8272000a0dac51501460efc08281b11e1e1e4c35d82a6831721c40f6410b89da3da2082c10b020a247c78784b70fe639cc1cc8d5f1ec20a940da87550b5a15b40c880a2821704142d58e44820b1fb47b786d50569014e00286050c46042c082805282f700140bd8056830b1c341b7416d8a720e1c09289d680ff08844ff405f9676088457440058256119c02f800502da01fc0c5821882db04ac02f8005029303742338099044a0e4408d412b869200d202fc05f01730614034405f869208cc1058005067e0834131825b0256034c114803500be095c052809924fe0894051405f800a0d2401a820d077e05e41e2811b011a026493f905d029202e402f816d02aa0782131c33f01690966452904524f60322119c349000a096411991f50131096e19a80da846701fc119806884b3001408d825901f2037a12cc34f2102034c0ec807f046b087c06e421980d208cc06f420b869a0ad20c5c45b065a082c2ea82192096062c07e8638845f1a0c11840e39ec6038c1614073867e01ca102c49b0d8507b624d81ec8383126c0e041a9893612320c6c49b091505de24d81a880ef126c03b4093894e024a0b1c4a30125054e25080928273127c04941338b1e024a080c4af012503de2d680f681c3149c0704019886e0062026c04d027102a61a68234813f01440544037806e027a07ac75f2311003e00783ac81ab098c03f40b1867e0632027c49d0125004606a8010805702c40994011a536013c199809906660044015804f01ba03d40028205020103d6199801101ea013c0a0c0dd0203089408d40f58b62023405a80f5026205e207ac0db063a02341fa85b1005600141c780f50782018207acfb51d0209ec68e80bb894a024a027c07f0c32034a015c3eb0f8603d4313882307fe013c2048cd30706102c06a802b01761ef4199810123d61254037857b04a61992080c1f901a503d6027847a8057013c417802b062e0aec5b640bb809e16c492c404f89224a6c027409b82c609aa027c2cb01aa0ccc0278493057a03d406a82cb009e145404d87ed0f8605dc32f8789105e1994163409b817603d406a804f05960af441780d301260ccc249810100da19941148fd1094e3a1c084809a82030ccc06a82bd105e0b2c0278493086a02ec05f84111702094c33940bb81ea035402782cb057a0ccc28a80a30a6a042c117809b8f86137c06a804f0f7a05dc0a081531216197c3f181010e561c9404d80bb0d3104063138823092e102c37a40f581aa0b2c15e87bd06661f0c40282bf02022064395872501361aac3fd8259059e096c027869904f603d424b832b0ae214d43058492859f1f0c2ba922484b31f0c15f81010e561c9435587bd01360af426f82cb01761a6440c838b126248940bb825921b504063e182bf0596035415e87bd0c4e0ccc411869308120ffc08087e3213633dc027825b03ba125c0718f7f092504063de87fb0f4a0e040ee80a10202125466542bf81aa013c16582bd105e189c3e188050fc21fb415f88230d2610241ff840b081a426c32f88410a6e1ef481981dd19ee1b2c05d857b09ea19941d88124857f1ef415f42cb8f7a1f0c16582cf057e189c411849708120ffc09e903301c60772167c7a10b621ef43e187fb0f4a026c0ee854901410b2e06a80750b620af441787bd0c4e1f0c28a8665058e1fec3d2809b1046102c2bd849500dd0b1e3de86270f860afc411840907fe102c819857b07b90afe368809a857b1ef43e1802b062e10241ff809b2066264a15dc39509850ade2ca809282f714b40bd42b5810e034a158c4a9014505a60b48b3a85531b3c1804231846219dc15486770e7e1d247ea41bb80aa06ea155c4fb0efd085e042807d004506ae0f481bb014501ce03982dc82c7058c0e686948337054408c40a1814212fc04941998a0a024a0c3c74d0355058e74b81b91cd500ce00780130066066a043c0870e6a1d0c1fa8186826f06741168f22818b06741168f24810f085c03a8217026e1cd44128743090600d405a832305560ac418280c50cca058c0cc8087029231cc03741998e86039603f8098818b05e413d808d01ca03146628199056a026a062c51509820c14315802b09fe03a407180c509310ad63dd879f21360a543fb40e58a2a130407242b18e6a20943a192ad09050aae39a88250e86251424142178e6a1d0c0c3c187042d0a4611280dc830f061c01a41378e6a1d0c01a8137030e085a09bc735104a00143a1803500fe026403a83b1052101360d2804c826704cc1e08136853f121404941ef8c3607bc386927b0c920c7c4b588b106a104ae39a80688127024c27c832e8127303c197809302563102128c0310145024e049832f10721054128851d01450946049832f1072) (q (ReplayFast.packedGroup 6 0x2e404c4105817200d40a480b9013201a439a883f0172037401a8005044a03e408d86690cca08a41f480aa82071f74635912482030a941568043251d02f62888603218e2094260861f092e0a6408080bc81fb013c0b18fc081c70014290821a81af035c7da81c91d01035e0e381cb1d0902e61068de10171005e341801681ab0a841478310801b0a8c276800d09f613cc06a80391c8a035c07181b506aa44c492f80b70faa17b42d0819702ed038e276800d0c9a038c027901481af013c7f2400d89da13ec279829b01aa00e47228561001a385c7c2808d05460a3c7f68fa701ae447493a815f014607040d890db1e8d035e7f680d72046038e23982b481af1f5403887e10002407a06ac005022903360ec812f043e0c7c1094081800a040c27d8080815b001408c40818efa08c4069405f9fda02ec748401b9daa3b3c77080011dc5005e1ff904c802b072c7e4400b9e7606bc74d4005869200d4002801b00162ccc1128014800b020400291ff010200141c6833f015a1994040800524ea147c02f801500160d243008017092203340cc8214819b0054005834920060adc0e84017815a02040029275002d02b600280810439017e1a480350102001493a800b00bd025e04b815302723a3a04bce8b01263f8a040c5ab0009012e0a98f3880370d3400a801b06920a2200dc3490036012c040803500162c1c19f8b3b012e185c00a80050636110c0d08829078e11d446f851f24ea49ac82287f10fda322c4098aff0e1203bc354866504d9025e002800b249a2cf2040c00b14fd012e1a4803500360014040804b00160cfc0028b3b14fe2bd459e80f912ba108c414861702d20294453833515fd02061f58561002a0694005833f033a29fc58980f9078a05ac0b486651e61006e095822b002b001400d85c30216005400290a1002a0204002880b01fa025c19a8240812f001400a852703c9020626080050c3e149c01887730ed2084407e84fe8037001488e8015800a028c2e1801b002a0014051825f000a4964040813d011a025c0714015800a006c0258014812f16b40984057a016054c75240538272024c74d40158146006c00285c302560234002813124ea0052019c7ef0141006e05183f50036028c04680050b8600ca028c127028e0782019c00b03ce06ac033814a8037006c051402d805a3a840b18ea4805b024c05d90188037077c19f834d000a199404685ad0ac20cd40ea926704f6097c05082950faa1f8400d8071005a3a6c05d9002805b00b40a98e7d1cee0004753402d82a63a4200dc34d002f002c19f812b02d2088409f400b800a188c005853104b9002e00d8017001600141a4833f189617fc6f0803314da02342e1823b07ea00b420b812d16f602b40ff887d208a077c933895b104a317c63386d7181100ce00b822b0255006e0028ddd082a041200bc00b069a2ba4002860500a6207c06685c30b56019c28780ed1ace2352005cddd03be00140058271002d002e0ef800500661cd408280a31bc20354095820d067e0c6c00d864d103e20941158a91156a2bac1e2800a80370cfc39a80050a1e04140ef86650066028c1ff84091bc203b40d6812b0c4616ac0c9864b0fda1fc400d826d00ce0f141e38d672076179c1158aa2803700140ef86230b56064c39a850f081e0c2c0d6911503ea46042b784f30be1002e21182b30e1a200c21f826f11be238482288ad04e6240440788b300360a7435385cd00a208f48ed8843113622743c3914901ae002c04b823f04ae0b3412586eb11dd00ce0198056819b001482d824d01fa0bfa00bc735000a04146f080ed035a02442488111002e00ce36c817a802f0cfc01980170199077e28f8004827f04fc54886ed15b1074659681cd843e089455e41bb81f606ea0e0cf09037a3fb2012c0251f7e054c74241a9856a06a406941b780ea124a0d4c2290cca01b47ec40e58e0e0394069418d831216c4220418b81ba059c0bc4181a10202fc2b941778236076410f80b8824719bc0918c0082c30ac408d4105a22a03b408241358d9e0aa4511410b94e2042608d883104a1041628884c1048244c2080c0290bdd00ae0158181078604d206ccebb02c63ae204fc7550d2d01de3aa82ac8093236406c402d8b5a41e2003c00702c1009605d804f1d05007e082801f0a5e0414739802501763d9200fc1051ce6012478780251eca06dc00f8f67020200b433e80771eda07044819087031a132c1fa80a280ef007c7b380251eca041473980491e1e06dc080809f0fa63daa00fc0251eca041473980bb020a39cc0248f0f004a3d940db809f003d01260128f65020a39cc0e480251eca041473980bb00923d9c259800300ee3ac40848861214605dc2a68ef300aa045a084c0251eca041473980bb00923d9c2598407000501de05d84d700ee062c42f40498092132c0828e73004a3d94080810b005a19f487190730319012608280251eca1af4050810b21c621b44958ef322ae041473980251eca04247b081cd0b8e01242778ec682130414739802502123d92085c6bd020a0094050869d021504260e881c90145041604881050006147c082800309da01740d4849909de0cdc0848f67020a000c0128f650a420ad47b787ef1ec206d60e5808d014506a60128f650d5a058c7b34109804a058c7b24105804a013c7b2409f8a96) (ReplayFast.packedGroup 6 0x5405f8eaf03f60b040488c971cd22494495802710ce455c0578009060d005e1f5801504a600fc05f809907ce00147a980e3208600d401680150026094c00b8cca807f00d400a843301c6001433682e0806b005400280c320c6102c821806e805b044c01f8015804a00540b2800f034a00b40c18176805b0fc4012c025006900560128035001e02e400a823503b1005606d908103d6019400284311ab605e400280e3210208a415a866501a602d418f8fd9106610c46ad800f034a02e412c81671e4a450c00a80e301a60c7c159800f034a040c05282d1084e018200ac00501c6420411486650172003c0d284311ab603140ab83e702b23edc00a85af053d0096088800f823600941d883f5000a004c04682ad01c6034c01680750cca08c41148025001e02e402c844504ee01a4020846100a211c4011813b047615443eb894480b3003c07180d300da146c035402d80ea038c33282290e12003c00982b501a600140168fd9107e00441fa8fb7011a0abc15680590492021c280875b1282240401a80b501b611ac5a4402d81c6003c069802d00d90166007802d8e6201a2007c02501c600148408431014601d4114866507e6196c940840b001e04ec02c802d03b6017c035c013000a3f440498e8680b3009484080a3000a031a016c013005a01ec08f808107bd003e218800f0fba07c405980590b6216840f1405980260014046809e804b016408d806b000a12b4064800507b2107c03a816508a20f8407182b501a602e406e80b500be036c30d82b30e1a07bc3d5816f04ce009202cc0590236004c00283f5011a0ab4133807d013212b403a80e301a602e406e81790192053c02f818501b501f604c800500260fd404682ad04ce12b483480e3056a02e406e81790192053c030835306c5016608d8041802201a41f9800500ea16c4009808d014e08240128243055d00960098005011a1a5a009c02500b2058402c804100260a34038818304f501c6032821f03b1019605c80dc80b301a400986d900221d52020c01304ea016403280e301a601b4009828f004a001403881f9008206a2038c013051e0a3401280e3000a1fb441f80d702110196009828300fa01ac02cd19d0fda0164255801304ea0a3c146802501c6034c05c800501ae35340664059804a046a01fd24900d10096012818d00261b643aa402580261abc05c8005004a01643f687e10faa08ec10486d1024201940d1909708a641bc20084030a7a01c401f8239065101c600986af00b21fb41048065212e001414783d280b34084012c069004a2514009802504ee016405c87ed0412052c11d402580b2004c1468075051e1abc84b8065004a1fb40f3402581c6034c03682b5000a00947954059802201a2009c05900260a6c038833d013201f60718005086e02fc065857280e3004c14d805901c601c4034842f000a0604046817680e33534034405980e2467400982a300fa01642af8e4480b3004c046807d00e202140028059031e1f1c041879d1b99016603e80710026023407180d3017200143c6805903ee0d7404783ff08b206a48f481f8811f02e400982a3011a01f403886cb0da20a6c07183b501ce1f3c0828083020e0da421c80d50a8e393c055408381c6034c00281a9076207e203ec0710026023436582a30da2038c15a80d30172001403e8069101600440858089045a06740368f3508c205c44db802a80fb4674038c01300fa023436c82a301c600143f68071010642040c181430452199405180db001a056415b8fc91f4e0bbc80e40838026038c41f80111c8901c60ec8013011a038c06980b903f208d40b0406b81ca01a2012c0b901ba01ac0bc4013802600943f7919c80bf038c06980b5063e036a020c00501820102012c013006a0fd40474013804a01a400282a50026017c002801301c619940a286d90022018a012c005054a004c071848100e2331c67086e3251220cc0718665000a051466384810dd21af406987e10db21fb405b80830a0204640a8802503ae06ec23640b7800a038c33281452102034c05c851507ee046408e8151004a10b47a983590252075c3a283870c42026a041c0e3056a034c05c8757127e03744b180c880e30014152801300bf0b6c020c11909de043a009c005054a001402f8083000a0104864805f002601be07c80988083017c00980f90d22001428a8119022e010405b815101d230d406f8481085a410c3ea840b0fc21b2c0b6806f09f6489a009c05f0d220014132801307ed017e002812b0902038c07f82290faa1fb403881ab02021b641b28113077a017c096810d072e39f405d8fa6821b038c069810d063e067a096cf911d0e005446e412b81c603fc11480d30172001409587d50fda20fc0d5801102021b643658269217e1544104806d018904ae07f80e3015708a400280ab006903fe348800501fe353403a90b3017e05da07fc6cb01fe02e40db40ff800a10dc05f87890232043c07f82e30baa13c415c806f00d21eec4114127800a045a082c3890f1a0a1a073c7bf06bd038e68c86d500d220bc071408f81720502044c0b9000a08b436340879a720282034c0b9000a00d406e8105011e01a40448735010e089441f811b00ea02d419183f51f79023e04c8127076207ac0738159053e001404785c5050a0912093c11b006a044605c82908133)))) (q (q (ReplayFast.packedGroup 6 0xdc011800d013e006401d808d004a033c03083eb01c6013488a80b10456083a006c03b0046005c002829b1c8a158403d87e10faa1fbc0068fcd1f96007c0008fb4801b006401d8037019e02dc01580f5030e003203dc01300bd016e26d8c4a806f01ec00c803b0046004c02d8f01019e00da03dc0170026008c0028fbf05da006401d808d004a099c0679001018e1a8444e88b7017a3c445d5802b012a1564112832480b7004c046802500be1fbc0de8fe08077033c0534023819e004c0028117009e008c01d807b003202340128013000a3bec0e2805b1f6501ee0278023007601ec00c808d004a0adc0df8019011a009400b80131e0a391435380a5017a02cc0e68f1080f7004c03d403b8046013c00c808d004a004c0df802e8047013c00b80cf0026001401d803701fa017404583ab0242008c04a8163201e1a9c5d5408b811a004c067804f006e0064012816303663ce201bc03b003202340128013000a391403f808b017a1b440ad815d024a436c12381f70f7a03242c081dd01721f54130800d006e011a052c55b01a61f84066405b8026036a00bc0cf002e00e402780190026016c046802502c63e84722808b017a029477b803b0546436c7cb81b91e2d02960df802480b7013c05d8e7a8073013c00c8013014e023402d8025051e1d5403880bd007200bc01d828b006606e40ba803b02c637f479c857921b61c0c03780dc807307141458032805f058c7814017819e004c00280c51f3e045c14782810eaa0a2c00990010032023401280bd1bee37e401980cb1e6e15fc2bc900701921a7c01780390106436c00b402f8026000c0028fbf20021a2c06c8379232a00bc85584db124a001c36087510149032e00c808d03620092062c0cf0032004c09c80a7011a00940658fa5013e1d5414080bd1f060a2c7f580c51d7a00e404180430362436c7a240cb819e029c15180cf014e0064046802501960a3c7cc81b11e31032e06780a7017a004c00c8e4501160a6c0468025000a0a3c7c78f5d1f32031475a803921b606f477c40c58d160b1406540a78026049a04fc013000a04e406b404d82ba013404f40a5a03604e48044043808606f404fc1391e0d020600980808117022c04f4065814e069403280a500d701ac0c98058814b02ac018821501560382032c00509f203140ce404782d2087c09f40299cd604e4736400780da001a00bc1bd1e01001e009866501120014341806100e2005c003802900ea1a2424c4029835a01c402380a1011a038c0144047817e1f542c08098800f0184032868300e2005c332808905ea42fc00380a301c6445402380a481c70854070c29f03a1037e111821481bb17c42ab80d3099203aa065c4d7005d031e8008fbf1dba3ddc7cf40c38cc21c14370909e81731bf48d48670813300147228063022d02060378080811f0a240b4408b8fc2026203dc7d500bd01ce3a9874d2031010e09c8fea80673f8c0b18fe0800f01ec003808d0141001e045803500f6017c0368665018e023c01985dd010602fc065868d0faa1bf4061913b0dc605f40c4807300860b6c00380dd0b4101ce03d805f0faa030c0be8033039e02fc03f808b0106176c05c8073040602b2039c07b00be1f54061817d0066019c036808b006a19940a6843300e500ce046803281bb03cc23240db8fde017a019c07b03d200cc02f40d781fa3f1a06ac29f189500260f2800881a7450400440d184a20022054c0a9001103360fe80088197075400440c983220022063c95b001103160ca8008818703dc00440c181c2002205fc237001102f693a80088173081c00440b78586002205ac1c3001102ce1278008816302c400440af84aa0022055d26b0011029e0b98008814b0c0c004409f85e20022022c045001100c6018800881330ecc004408f94ea0022045d1ed001102265038008810f44e40044085871a0022041c81b00110206873800880ff1874004407d8b6a002203dc5ad001101d62d5800880e3187c004406f8c020022036c839001101ae311800880d31444004406590620022030c83d0011017e326800880b3192c00440518c820022020c63f001100fe3028008806b180c004402d8b860022012c02514d900ae88e8008804f017400490a101f63d8c35440258012028c301827d0012028c2938005005a046405e800902c2028c2938005005a04640618117019e070c01880ef005620940138025021229c43868a710c2e106c509807f152100b601684b9005100b600480a30a4e180c016861f254e130407d832709fd00b60518279001100ae0b089f5148e088450440298012447405140278e2a288a012c7350146030c09a4019a3fe002200bc27f001100562df80088027147c0044011801200a44128864801f431c004c0e3002a005c012842f0012114c0b2800f03e602fc84080110fb9003e038800e8013036c0128009002e005400781a501c60ad406980b9000a089c06e8061019249ec4b4896d1186221c10f8d4d03b205e40c580bf0fba0d4c1b883c3073a00641cf87ab0f5a034484a826717560fc4045401182461912004c015001217940124009802a001435c80152492004407180d302fe003c0d28017005602e40ce822d0026038c15a80d3000a022409b8f1f0fe21f943ec8f271e5219ec34f81f9000a3c8400a800f001237fc0e94009800a) (ReplayFast.packedGroup 5 0x3c0d3800902723bfa00cc3810039002602e8f6301463f9c7f48fe30e7a00240c9801e801f06c404b400d802600343eb800e801b003400a80750016005403a875500220ee400c800d000e00b405181ad003e001402e8f63045e0eea00fc0f11806059c598401980da021a008c0150026007c0088018803f005403a802d0026014403280a280330054038807d0f6215bc17a8663005a004c48f807502aa1e0c03384f50be2132400f802100da00640224021802a004c48f807502aa1ec417a875500fa198c00283130d060bac11880d51761007e00f80150026247c03a815505ea1d54002821701520a9c34180210462312c09084d502723c2a010c015005a004c48f82f500ea05543aa80a3052601143418231189606f426a8fb71f363b643648ff0803f005448f8075001500663bd83410185001e00380190037005403a80410131006600387ed00e2004c02c4007802a001c0098016800f004c00a807507761a6c02e8f63009223643aa801b000e3cb409c8f2e800f02bc00a807d000e008c00c81391e363d3c7a68397101a2ffc14f8bfa80333ce478b8f3d1e820e5c00c4007805a028c00a806d000e008400f8f4080473d0c09c8f50804300b4051801500da1f8c003801f1e723cfc78b8f3d1e7619f43c2823d013a0b2200fc1391e9606b4047808901bd007600282a68037018480940198e7a008200bc0290126012a004c05d0011002e00280768013004c0028e451ec61dfa001c0130006014c02b40038026000c74d804f1d420024730807500c5002606781268007002405d81532006247c0058002801b1fb4007400980d20022001c02d014500060098005002e017c05f8001022e02b404c808500fe00d43ea87ef0b0201540d54001803a004c02f8003002e003404c829b0fc21584765828f0faa1fbc7738ed11dd2000476b40038032004c02f801f004a04cc0278017001a1f843ea87ef00460a6c001801d0072006a011c0190026017c00f8025009e029c05681bb0135007e00b8013000a023405387ef03350076009805f01f6030400c808d004a020405e80ed00c2038a00bc017009e005c00c8013014202340128085007e01bc0e581bf006600bc1f5815c802f004c050800d0032001400b8fbf1dba400407d84fb00be030480280070e82016a00bc0130142003400c809f002e03ec02f80c10039005e09c8ee4801b004c02f8013019e001400b800d02290076003807300b5003601d800d011a00f414b8037003200940118085008600fc037803502b605741bb801d04a60dfc7764017819e005c35980b6802f004c00b8267001a001401d83bb017a00ac04182a7000e)) (q (ReplayFast.packedGroup 2 0x5403a802d000a045c05a8031015603a415584fb0012028c24c8683002e000c118804700f2353400f4009800e01d401687b4800f001c00487ed0061002600a80750016001c00a8075004d001e00a8075005a01f405187550022001c006804100a2006c00788d9077601243fb866b0cc61ea400c81b10146) (q (ReplayFast.packedGroup 1 0x4001c0070fe200b40688007002a004c3f8807500d600240028003002a01d403e802701c5002600387f1015500161f880068007004c00387f10fe6) (ReplayFast.packedGroup 0 0x10026000c83e80910003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33708 : (runProg 6 (evenMask 217) (s33708,get4 s33708 0) p33708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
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
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h34 h62 h72 h80 h84 h98 h99 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s33708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3105,Z7797,(R u1 Z3 1)⟩,⟨Z714,Z4923,Z714,Z714⟩,⟨(R u93 Z1485 93),Z5693,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6612,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3455,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1018 84),Z5088,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1657 u80 80),Z5976,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2527 49),Z6818,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3722,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1180,Z5235,Z1180,Z1180⟩,⟨Z2030,Z6156,Z2030,Z2030⟩,⟨Z2783,Z7265,Z2783,Z2783⟩⟩,⟨⟨Z544,Z4094,Z544,Z544⟩,⟨Z1353,Z5514,Z1353,Z1353⟩,⟨Z2238,Z6396,Z2238,Z2238⟩,⟨Z2892,Z7545,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3261,Z7825,(R u65 Z31 65)⟩,⟨(R u16 Z780 16),Z4967,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1501 29),Z5737,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z6650,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1034 84),Z5114,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u34 Z1831 34),Z6014,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2579 49),Z6864,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1210,(R (R Z5266 u62 62) u126 126),Z1210,Z1210⟩,⟨(R u103 (R u72 Z2066 72) 103),Z6206,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2822,Z7336,Z2822,Z2822⟩⟩,⟨⟨Z563,Z4326,Z563,Z563⟩,⟨Z1382,(R (R Z5540 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2269,Z6436,Z2269,Z2269⟩,⟨Z2982,Z7606,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5000 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5784 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2473,Z6681,Z2473,Z2473⟩⟩,⟨⟨(R u72 Z288 72),Z3574,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1095,Z5143,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6058,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7021,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z491,Z3827,Z491,Z491⟩,⟨(R u84 Z1240 84),Z5424,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2128 109),Z6252,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,Z7375,Z2847,Z2847⟩⟩,⟨⟨Z579,(R (R Z4462 u62 62) u126 126),Z579,Z579⟩,⟨Z1414,Z5588,Z1414,Z1414⟩,⟨Z2286,Z6472,Z2286,Z2286⟩,⟨(R u124 Z3030 124),Z7661,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3355,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,Z5038,Z927,Z927⟩,⟨(R u93 Z1594 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6743,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3615,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1144,Z5179,Z1144,Z1144⟩,⟨(R Z1971 u98 98),Z6114,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2713 113),Z7149,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,⟨(R u93 Z1299 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z6356,Z2189,Z2189⟩,⟨Z2868,Z7501,Z2868,Z2868⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4730 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5648 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2319 109),Z6510,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3089 124),Z7705,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3151 93) 109),Z7802,(R u1 Z8 1)⟩,⟨(R Z720 u80 80),Z4931,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5703 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z6620,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z182,Z3470,Z182,Z182⟩,⟨(R u84 Z1022 84),Z5095,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5984,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2531 49),Z6828,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3732,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1190,Z5247,Z1190,Z1190⟩,⟨Z2047,Z6168,Z2047,Z2047⟩,⟨Z2787,Z7273,Z2787,Z2787⟩⟩,⟨⟨Z548,Z4130,Z548,Z548⟩,⟨Z1357,Z5523,Z1357,Z1357⟩,⟨Z2246,Z6404,Z2246,Z2246⟩,⟨(R u113 Z2921 113),Z7559,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3273,Z7833,(R u1 Z37 1)⟩,⟨(R u16 Z787 16),Z4974,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1506 29),Z5742,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6656,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z257,Z3531,Z257,Z257⟩,⟨(R u84 Z1038 84),Z5122,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1835,Z6022,Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z6876,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3797,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5292,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u72 Z2072 72),Z6214,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u103 Z2829 103),Z7341,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z567,Z4374,Z567,Z567⟩,⟨Z1395,(R (R Z5549 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2273,Z6444,Z2273,Z2273⟩,⟨(R Z2997 u126 126),Z7617,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,Z5007,Z883,Z883⟩,⟨(R u29 Z1566 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2484 u80 80),Z6685,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z292,Z3581,Z292,Z292⟩,⟨Z1111,Z5148,Z1111,Z1111⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6076,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7087,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z497,Z3847,Z497,Z497⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5434,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u34 Z2145 34),Z6270,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2852,Z7382,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z583 16),Z4514,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1434 u20 20),Z5597,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2303 45),Z6478,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,Z7668,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3375,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z953,(R (R Z5045 u62 62) u126 126),Z953,Z953⟩,⟨Z1617,Z5902,Z1617,Z1617⟩,⟨(R u113 Z2511 113),Z6767,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3632,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1148,(R (R Z5188 u62 62) u126 126),Z1148,Z1148⟩,⟨(R Z1975 u98 98),Z6122,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2734,Z7156,Z2734,Z2734⟩⟩,⟨⟨Z519,Z3883,Z519,Z519⟩,⟨Z1315,Z5469,Z1315,Z1315⟩,⟨(R Z2214 u35 35),Z6372,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2875,Z7508,Z2875,Z2875⟩⟩,⟨⟨(R Z617 u80 80),Z4908,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u84 Z1453 84),Z5657,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2323 109),Z6516,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3093 124),Z7711,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3234,Z7808,(R u65 Z20 65)⟩,⟨(R u16 Z732 16),Z4954,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1493 93),Z5718,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6632,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3491,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u84 Z1026 84),(R (R Z5100 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6000,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2552 113),Z6834,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3758,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1196,Z5254,Z1196,Z1196⟩,⟨(R u103 Z2058 103),Z6182,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2810 u39 39),Z7312,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z555,(R (R Z4182 u62 62) u126 126),Z555,Z555⟩,⟨Z1362,Z5528,Z1362,Z1362⟩,⟨Z2253,Z6422,Z2253,Z2253⟩,⟨(R u113 Z2934 113),Z7573,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u124 Z3296 124),Z7845,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u16 Z796 16),Z4980,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1529 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6664,Z2435,Z2435⟩⟩,⟨⟨(R Z270 u8 8),Z3540,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1042,Z5131,Z1042,Z1042⟩,⟨(R u99 Z1849 99),Z6030,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 Z2612 113),Z6947,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z469,Z3813,Z469,Z469⟩,⟨(R u72 Z1230 72),Z5299,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u72 Z2076 72),Z6228,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u103 Z2833 103),Z7348,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4402,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1406,Z5568,Z1406,Z1406⟩,⟨(R u124 Z2278 124),Z6450,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3020 u60 60),Z7631,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z907 u20 20),Z5012,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6692,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z314,Z3589,Z314,Z314⟩,⟨Z1119,(R (R Z5155 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1934,Z6086,Z1934,Z1934⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7100,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z501,Z3853,Z501,Z501⟩,⟨Z1254,Z5443,Z1254,Z1254⟩,⟨Z2175,Z6278,Z2175,Z2175⟩,⟨Z2858,Z7387,Z2858,Z2858⟩⟩,⟨⟨Z594,Z4554,Z594,Z594⟩,⟨Z1440,Z5603,Z1440,Z1440⟩,⟨(R u45 Z2309 45),Z6486,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3081 124),Z7673,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3405,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z959 u20 20),(R (R Z5056 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1625 16),Z5956,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2517 113),Z6778,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3641,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1158,Z5216,Z1158,Z1158⟩,⟨(R u103 Z2013 103),Z6140,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2756 u62 62),Z7171,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z533,Z4050,Z533,Z533⟩,⟨Z1323,(R (R Z5479 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u99 Z2220 99),Z6380,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2880,Z7514,Z2880,Z2880⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4912,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5666,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2328 109),Z6528,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3097 124),Z7718,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3246,Z7818,(R u65 Z25 65)⟩,⟨(R Z773 u80 80),Z4961,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),Z5732,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6638,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3498,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1030 84),Z5108,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6008,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2574 u98 98),Z6857,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3763,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1200,Z5261,Z1200,Z1200⟩,⟨(R u103 Z2062 103),Z6190,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2816 103),Z7325,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z559,Z4210,Z559,Z559⟩,⟨Z1370,Z5535,Z1370,Z1370⟩,⟨(R Z2265 u60 60),Z6430,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7581,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3307 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4992,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1552 u126 126),(R (R Z5772 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u16 Z2454 16),Z6676,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u72 Z284 72),Z3550,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1077 93),Z5138,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1853 99),Z6048,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2616 113),Z7009,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,⟨(R u72 Z1235 72),Z5306,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2115 109),Z6242,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,Z7371,Z2843,Z2843⟩⟩,⟨⟨Z575,Z4422,Z575,Z575⟩,⟨Z1410,(R (R Z5579 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u124 Z2282 124),Z6464,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3024 u60 60),Z7640,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3343,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z923 84),Z5017,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1590 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),Z6700,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3595,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1137,(R (R Z5163 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1940,Z6098,Z1940,Z1940⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7123,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z506,Z3857,Z506,Z506⟩,⟨(R u93 Z1286 93),Z5455,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,Z6292,Z2185,Z2185⟩,⟨Z2862,Z7489,Z2862,Z2862⟩⟩,⟨⟨Z601,(R (R Z4686 u62 62) u126 126),Z601,Z601⟩,⟨Z1445,(R (R Z5623 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z6502,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3085 124),Z7681,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3428,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z970 84),Z5064,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1653 u80 80),Z5964,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),Z6805,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3694,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1169,Z5229,Z1169,Z1169⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6148,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2773,Z7220,Z2773,Z2773⟩⟩,⟨⟨Z539,Z4070,Z539,Z539⟩,⟨Z1347,(R (R Z5501 u62 62) u126 126),Z1347,Z1347⟩,⟨(R u99 Z2230 99),Z6386,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2886,Z7541,Z2886,Z2886⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4917,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5678 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6604,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3101 124),Z7726,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3121 29) 45),Z7798,(R u1 Z4 1)⟩,⟨Z715,Z4925,Z715,Z715⟩,⟨(R u93 Z1486 93),Z5694,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z6614,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3456,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u84 Z1019 84),Z5090,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1658 u80 80),Z5978,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6821,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3726,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1181,Z5236,Z1181,Z1181⟩,⟨Z2041,Z6158,Z2041,Z2041⟩,⟨(R Z2784 u126 126),Z7266,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z545,Z4102,Z545,Z545⟩,⟨Z1354,(R (R Z5519 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2242,Z6398,Z2242,Z2242⟩,⟨Z2893,Z7546,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3263,Z7826,(R (R u65 Z34 65) u97 97)⟩,⟨(R u16 Z781 16),Z4968,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1502 29),Z5738,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),Z6652,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z244,Z3506,Z244,Z244⟩,⟨(R u84 Z1035 84),Z5115,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u34 Z1832 34),Z6016,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2586 49),Z6868,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1216,(R (R Z5275 u62 62) u126 126),Z1216,Z1216⟩,⟨(R u72 Z2069 72),Z6208,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u103 Z2823 103),Z7337,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨Z1383,Z5541,Z1383,Z1383⟩,⟨Z2270,Z6438,Z2270,Z2270⟩,⟨(R u124 Z2986 124),Z7608,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5002,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5788 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2478,Z6682,Z2478,Z2478⟩⟩,⟨⟨(R u72 Z289 72),Z3575,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1102,Z5144,Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z6060,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2651 u20 20),Z7029,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z492,Z3829,Z492,Z492⟩,⟨(R u72 Z1241 72),Z5426,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2133 u97 97),Z6262,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2849,Z7376,Z2849,Z2849⟩⟩,⟨⟨Z580,Z4470,Z580,Z580⟩,⟨Z1416,Z5591,Z1416,Z1416⟩,⟨(R u124 Z2287 124),Z6474,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3031 124),Z7662,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3357,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z928,(R (R Z5040 u62 62) u126 126),Z928,Z928⟩,⟨(R u93 Z1595 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z6747,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3617,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1145,(R (R Z5181 u62 62) u126 126),Z1145,Z1145⟩,⟨(R Z1972 u98 98),Z6116,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2714 113),Z7150,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z511,Z3880,Z511,Z511⟩,⟨Z1304,Z5463,Z1304,Z1304⟩,⟨Z2199,Z6358,Z2199,Z2199⟩,⟨Z2869,Z7504,Z2869,Z2869⟩⟩,⟨⟨(R Z613 u80 80),Z4904,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u84 Z1450 84),(R (R Z5652 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2320 109),Z6512,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3090 124),Z7706,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3211,Z7803,(R u1 Z12 1)⟩,⟨(R Z721 u80 80),Z4932,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5707 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6624,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3471,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1023 84),Z5096,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5986,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6831,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R u72 Z395 72),Z3733,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1192,Z5248,Z1192,Z1192⟩,⟨(R (R Z2052 u8 8) u39 39),Z6170,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2792,Z7278,Z2792,Z2792⟩⟩,⟨⟨Z550,Z4134,Z550,Z550⟩,⟨Z1358,Z5525,Z1358,Z1358⟩,⟨Z2247,Z6408,Z2247,Z2247⟩,⟨(R u113 Z2927 113),Z7567,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3274,Z7835,(R u1 Z38 1)⟩,⟨(R u16 Z789 16),(R (R Z4977 u62 62) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1508 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6658,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z266,Z3533,Z266,Z266⟩,⟨(R u84 Z1039 84),(R (R Z5125 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1836,Z6024,Z1836,Z1836⟩,⟨(R u113 Z2603 113),Z6877,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,⟨(R (R Z1227 u8 8) u20 20),Z5294,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2073,Z6216,Z2073,Z2073⟩,⟨(R u103 Z2830 103),Z7342,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z568,Z4378,Z568,Z568⟩,⟨Z1396,Z5555,Z1396,Z1396⟩,⟨(R u124 Z2274 124),Z6446,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2999,Z7625,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3324,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z901,Z5008,Z901,Z901⟩,⟨(R u29 Z1567 29),(R (R Z5812 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),Z6687,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z293,Z3582,Z293,Z293⟩,⟨Z1114,Z5150,Z1114,Z1114⟩,⟨Z1924,Z6078,Z1924,Z1924⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7088,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z498,Z3848,Z498,Z498⟩,⟨(R u84 Z1245 84),Z5436,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u34 Z2150 34),Z6272,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2853,Z7383,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z584 16),Z4534,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5599,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2304 45),Z6480,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3051,Z7670,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨Z954,(R (R Z5049 u62 62) u126 126),Z954,Z954⟩,⟨(R u16 Z1618 16),Z5907,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2512 113),Z6771,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3633,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1152,(R (R Z5192 u62 62) u126 126),Z1152,Z1152⟩,⟨(R Z1976 u98 98),Z6124,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2738,Z7157,Z2738,Z2738⟩⟩,⟨⟨Z522,Z3884,Z522,Z522⟩,⟨Z1318,(R (R Z5471 u62 62) u126 126),Z1318,Z1318⟩,⟨(R Z2215 u35 35),Z6374,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2876,Z7509,Z2876,Z2876⟩⟩,⟨⟨Z618,Z4909,Z618,Z618⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5658,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2324 109),Z6518,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3094 124),Z7712,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3235,Z7810,(R u65 Z21 65)⟩,⟨Z750,Z4955,Z750,Z750⟩,⟨(R u93 Z1494 93),Z5719,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z6634,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3493,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1027 84),Z5101,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u99 Z1799 99),Z6002,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2553 113),Z6835,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z402 72),Z3759,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1197,(R (R Z5256 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u103 Z2059 103),Z6184,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2811 u39 39),Z7319,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z556,Z4194,Z556,Z556⟩,⟨Z1364,(R (R Z5530 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2255,Z6424,Z2255,Z2255⟩,⟨Z2942,Z7576,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3297 124),Z7846,(R u1 Z43 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4986,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1531 93),Z5754,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2444 16),Z6668,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u72 Z275 72),Z3545,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1044 29),Z5133,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1850 99),Z6034,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6951,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z471,Z3816,Z471,Z471⟩,⟨(R u84 Z1232 84),(R (R Z5301 u62 62) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2084 45),Z6232,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z7349,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z572 16),Z4406,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1407,(R (R Z5570 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2279,Z6451,Z2279,Z2279⟩,⟨(R Z3021 u60 60),Z7635,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3335,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z920 84),Z5014,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),Z5843,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z6694,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z317,Z3591,Z317,Z317⟩,⟨Z1133,Z5158,Z1133,Z1133⟩,⟨(R u34 Z1935 34),Z6090,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u124 Z2671 124),Z7110,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z502,Z3854,Z502,Z502⟩,⟨(R u29 Z1255 29),Z5449,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z6280,Z2178,Z2178⟩,⟨Z2859,Z7390,Z2859,Z2859⟩⟩,⟨⟨Z595,Z4574,Z595,Z595⟩,⟨Z1442,Z5604,Z1442,Z1442⟩,⟨(R u45 Z2312 45),Z6488,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3082 124),Z7674,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3422,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z960 u20 20),Z5058,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1626 16),Z5958,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2519 113),Z6794,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3677,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1160,Z5217,Z1160,Z1160⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6142,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2757,Z7203,Z2757,Z2757⟩⟩,⟨⟨Z534,Z4054,Z534,Z534⟩,⟨Z1327,(R (R Z5492 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u99 Z2223 99),Z6382,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2881,Z7521,Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4914,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1458 124),Z5668,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2329,Z6530,Z2329,Z2329⟩,⟨(R u124 Z3098 124),Z7719,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3258,Z7822,(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z4962,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),Z5733,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z6640,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1031 84),Z5109,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1818,Z6010,Z1818,Z1818⟩,⟨Z2575,Z6858,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3764,Z406,Z406⟩,⟨Z1201,Z5262,Z1201,Z1201⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6192,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨Z2818,Z7326,Z2818,Z2818⟩⟩,⟨⟨Z560,Z4234,Z560,Z560⟩,⟨Z1375,Z5536,Z1375,Z1375⟩,⟨(R Z2266 u60 60),Z6431,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z2970 u60 60),Z7583,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3308 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4996,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R (R Z5777 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u16 Z2455 16),Z6678,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u72 Z285 72),Z3555,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1082 93),Z5139,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1854 99),Z6050,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7010,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z486,Z3823,Z486,Z486⟩,⟨(R u72 Z1237 72),(R (R Z5308 u62 62) u126 126),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2116 109),Z6244,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,Z7372,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z576 16),Z4426,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,(R (R Z5582 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2283,Z6466,Z2283,Z2283⟩,⟨(R u124 Z3026 124),Z7641,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z924 84),(R (R Z5019 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1591 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),Z6704,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3596,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1140,Z5172,Z1140,Z1140⟩,⟨(R u34 Z1943 34),Z6100,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2681,Z7127,Z2681,Z2681⟩⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,⟨(R u93 Z1287 93),Z5457,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u98 98),Z6350,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2864,Z7493,Z2864,Z2864⟩⟩,⟨⟨Z606,(R (R Z4701 u62 62) u126 126),Z606,Z606⟩,⟨(R u124 Z1446 124),Z5637,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2316 109),Z6504,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3086 124),Z7684,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3430,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z988,Z5068,Z988,Z988⟩,⟨Z1654,Z5966,Z1654,Z1654⟩,⟨(R u49 Z2524 49),Z6810,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3696,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1170,Z5230,Z1170,Z1170⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6150,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2776,Z7230,Z2776,Z2776⟩⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,⟨Z1348,(R (R Z5504 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u99 Z2232 99),Z6388,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2887,Z7542,Z2887,Z2887⟩⟩,⟨⟨Z671,(R (R Z4919 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1477 29),Z5679,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6606,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3102 124),Z7728,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3147 93) 109),Z7799,(R u1 Z5 1)⟩,⟨(R Z718 u80 80),Z4926,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z6616,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3460,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u84 Z1020 84),Z5091,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u34 Z1723 34),Z5980,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 Z2529 49),Z6822,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3729,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1183,Z5243,Z1183,Z1183⟩,⟨Z2042,Z6162,Z2042,Z2042⟩,⟨(R Z2785 u126 126),Z7270,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z546,(R (R Z4114 u62 62) u126 126),Z546,Z546⟩,⟨Z1355,Z5521,Z1355,Z1355⟩,⟨Z2243,Z6400,Z2243,Z2243⟩,⟨(R u49 Z2895 49),Z7547,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z35,Z3264,Z7829,Z35⟩,⟨(R u16 Z783 16),Z4969,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1503 29),Z5739,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6654,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z247,Z3527,Z247,Z247⟩,⟨(R u84 Z1036 84),Z5116,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u34 Z1833 34),Z6018,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2588 49),Z6869,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5278,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2070,Z6210,Z2070,Z2070⟩,⟨(R u103 Z2827 103),Z7338,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z565,Z4354,Z565,Z565⟩,⟨Z1386,Z5544,Z1386,Z1386⟩,⟨(R u124 Z2271 124),Z6440,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2987 124),Z7612,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3319,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5005,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2482,Z6683,Z2482,Z2482⟩⟩,⟨⟨Z290,Z3577,Z290,Z290⟩,⟨Z1107,(R (R Z5146 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u109 Z1906 109),Z6070,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7067,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z495,Z3830,Z495,Z495⟩,⟨Z1242,Z5427,Z1242,Z1242⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨Z2850,Z7377,Z2850,Z2850⟩⟩,⟨⟨Z581,Z4474,Z581,Z581⟩,⟨Z1419,Z5593,Z1419,Z1419⟩,⟨(R u124 Z2288 124),Z6475,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u124 Z3032 124),Z7663,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,Z5042,Z934,Z934⟩,⟨Z1604,(R (R Z5868 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z6753,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3619,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1146,Z5182,Z1146,Z1146⟩,⟨(R Z1973 u98 98),Z6118,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2720 113),Z7152,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1307,Z5464,Z1307,Z1307⟩,⟨(R Z2211 u35 35),Z6360,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2870,Z7505,Z2870,Z2870⟩⟩,⟨⟨(R Z614 u80 80),Z4906,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,Z5654,Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z6514,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3091 124),Z7707,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3216,Z7804,(R (R u1 Z18 1) u33 33)⟩,⟨Z724,(R (R Z4935 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1491 93),Z5710,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2381 u126 126),Z6628,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3488,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u84 Z1024 84),Z5097,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5988,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2549 113),Z6832,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3739,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1193,Z5249,Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u39 39),Z6178,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2796,Z7285,Z2796,Z2796⟩⟩,⟨⟨Z551,Z4146,Z551,Z551⟩,⟨Z1359,Z5526,Z1359,Z1359⟩,⟨Z2249,Z6418,Z2249,Z2249⟩,⟨(R u113 Z2928 113),Z7570,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3284,Z7836,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u16 Z790 16),Z4978,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1527 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6660,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z267,Z3536,Z267,Z267⟩,⟨(R u84 Z1040 84),Z5127,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1837,Z6026,Z1837,Z1837⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6882,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z459,Z3800,Z459,Z459⟩,⟨(R u84 Z1228 84),(R (R Z5296 u62 62) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u72 Z2074 72),Z6218,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2831,Z7345,Z2831,Z2831⟩⟩,⟨⟨Z569,Z4382,Z569,Z569⟩,⟨Z1402,(R (R Z5557 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2275,Z6448,Z2275,Z2275⟩,⟨Z3017,Z7626,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z905 u20 20),(R (R Z5010 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2486 u80 80),Z6688,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z298,Z3585,Z298,Z298⟩,⟨Z1116,Z5151,Z1116,Z1116⟩,⟨(R u34 Z1925 34),Z6080,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u124 Z2665 124),Z7094,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z499,Z3849,Z499,Z499⟩,⟨(R u84 (R u72 Z1246 72) 84),Z5439,(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R u34 Z2151 34),Z6274,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2856,Z7384,Z2856,Z2856⟩⟩,⟨⟨Z585,Z4538,Z585,Z585⟩,⟨(R (R Z1438 u20 20) u60 60),Z5601,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2305 45),Z6482,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3079 124),Z7671,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z150,Z3385,Z150,Z150⟩,⟨(R Z957 u20 20),(R (R Z5052 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1623 16),Z5935,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2514 113),Z6773,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3635,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1154,Z5211,Z1154,Z1154⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6128,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2750,Z7165,Z2750,Z2750⟩⟩,⟨⟨Z524,Z3885,Z524,Z524⟩,⟨Z1321,Z5474,Z1321,Z1321⟩,⟨(R u99 Z2217 99),Z6376,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2877,Z7510,Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4910,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1455 124),Z5659,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2325 109),Z6520,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3095 124),Z7713,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,Z7811,(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z4956,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z6635,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z194,Z3495,Z194,Z194⟩,⟨(R u84 Z1028 84),Z5103,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6004,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2555 113),Z6838,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3761,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1198,Z5258,Z1198,Z1198⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6186,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R Z2812 u39 39),Z7320,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z557,Z4198,Z557,Z557⟩,⟨Z1368,Z5532,Z1368,Z1368⟩,⟨Z2257,Z6426,Z2257,Z2257⟩,⟨Z2946,Z7577,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3299,Z7848,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4987,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1532 93),Z5757,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2452,Z6672,Z2452,Z2452⟩⟩,⟨⟨(R u72 Z276 72),Z3546,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1070 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1851 99),Z6038,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2614 113),Z6964,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5302,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u45 Z2090 45),Z6238,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2840,Z7352,Z2840,Z2840⟩⟩,⟨⟨Z573,(R (R Z4414 u62 62) u126 126),Z573,Z573⟩,⟨Z1408,Z5571,Z1408,Z1408⟩,⟨(R u124 Z2280 124),Z6452,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3022 u60 60),Z7636,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3337,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u84 Z921 84),Z5015,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1582 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6696,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3593,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1134,Z5159,Z1134,Z1134⟩,⟨(R u34 Z1936 34),Z6094,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7120,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z503,Z3855,Z503,Z503⟩,⟨Z1278,Z5450,Z1278,Z1278⟩,⟨(R Z2183 u98 98),Z6284,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2860,Z7391,Z2860,Z2860⟩⟩,⟨⟨Z599,(R (R Z4614 u62 62) u126 126),Z599,Z599⟩,⟨(R u124 Z1443 124),(R (R Z5606 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2313 109),Z6490,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3083 124),Z7678,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3424,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z967 84),Z5062,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1628,Z5960,Z1628,Z1628⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6798,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3690,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1165,(R (R Z5220 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6144,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2763,Z7207,Z2763,Z2763⟩⟩,⟨⟨Z536,Z4062,Z536,Z536⟩,⟨Z1328,(R (R Z5497 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u99 Z2224 99),Z6383,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2882,Z7539,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4915,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5670 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2330 45),Z6532,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3099 124),Z7723,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3259,Z7823,(R u65 Z28 65)⟩,⟨Z776,(R (R Z4964 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1499 93),Z5734,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6644,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3501,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1032 84),Z5111,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u34 Z1829 34),Z6011,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2576 49),Z6862,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3765,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1203,Z5263,Z1203,Z1203⟩,⟨(R u103 Z2064 103),Z6202,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),Z7331,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z561,(R (R Z4246 u62 62) u126 126),Z561,Z561⟩,⟨Z1380,Z5537,Z1380,Z1380⟩,⟨(R Z2267 u60 60),Z6432,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z2975 124),Z7587,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3309 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4997,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5779,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2456,Z6679,Z2456,Z2456⟩⟩,⟨⟨(R u72 Z286 72),Z3564,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1083 93),Z5141,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,Z6052,Z1862,Z1862⟩,⟨Z2628,Z7016,Z2628,Z2628⟩⟩,⟨⟨Z488,Z3825,Z488,Z488⟩,⟨(R u84 Z1238 84),(R (R Z5312 u62 62) u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2121 109),Z6246,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2845,Z7373,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z577 16),Z4430,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1412,(R (R Z5586 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u124 Z2284 124),Z6468,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3028 124),Z7642,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3352,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z925 84),Z5022,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1592 93),Z5856,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2499 49),Z6708,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3613,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1142,(R (R Z5176 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1948,Z6106,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z7145,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z508,Z3866,Z508,Z508⟩,⟨(R u93 Z1292 93),Z5458,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2187 u98 98),Z6352,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2865,Z7494,Z2865,Z2865⟩⟩,⟨⟨Z607,(R (R Z4702 u62 62) u126 126),Z607,Z607⟩,⟨(R u84 Z1447 84),(R (R Z5641 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2317 109),Z6506,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3087 124),Z7686,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z3451,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u84 Z1016 84),Z5069,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1655 u80 80),Z5968,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6813,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3716,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1172,Z5231,Z1172,Z1172⟩,⟨(R u103 Z2023 103),Z6152,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2781 u126 126),Z7241,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z542,Z4078,Z542,Z542⟩,⟨Z1349,Z5505,Z1349,Z1349⟩,⟨(R u99 Z2233 99),Z6390,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2889,Z7543,Z2889,Z2889⟩⟩,⟨⟨(R u16 Z682 16),Z4920,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1483 29),(R (R Z5691 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),Z6608,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3103 124),Z7729,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u109 (R u93 Z3150 93) 109),Z7801,(R u1 Z6 1)⟩,⟨(R Z719 u80 80),Z4927,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5700 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z6618,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3465,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1021 84),Z5093,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5982,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6824,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R u72 Z391 72),Z3730,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1187,(R (R Z5245 u62 62) u126 126),Z1187,Z1187⟩,⟨Z2044,Z6164,Z2044,Z2044⟩,⟨(R Z2786 u126 126),Z7272,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,⟨Z1356,Z5522,Z1356,Z1356⟩,⟨Z2244,Z6402,Z2244,Z2244⟩,⟨(R u49 Z2908 49),Z7551,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3272,Z7831,(R u1 Z36 1)⟩,⟨(R u16 Z784 16),Z4972,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1505 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6655,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z255,Z3528,Z255,Z255⟩,⟨(R u84 Z1037 84),Z5120,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u34 Z1834 34),Z6020,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2590 49),Z6875,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5283 u62 62) u126 126),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u72 Z2071 72),Z6212,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2828,Z7340,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4362 u62 62) u126 126),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1394,Z5547,Z1394,Z1394⟩,⟨Z2272,Z6442,Z2272,Z2272⟩,⟨(R u124 Z2988 124),Z7613,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z5006,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2483 u80 80),Z6684,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z291,Z3578,Z291,Z291⟩,⟨Z1108,Z5147,Z1108,Z1108⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6074,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7083,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z496,Z3843,Z496,Z496⟩,⟨(R u72 Z1243 72),(R (R Z5429 u62 62) u126 126),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u34 Z2138 34),Z6268,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2851,Z7378,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4506 u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1425,Z5594,Z1425,Z1425⟩,⟨Z2290,Z6476,Z2290,Z2290⟩,⟨(R u124 Z3035 124),Z7667,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3373,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z936,Z5043,Z936,Z936⟩,⟨Z1606,(R (R Z5871 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6757,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3620,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1147,(R (R Z5185 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1974,Z6120,Z1974,Z1974⟩,⟨Z2731,Z7155,Z2731,Z2731⟩⟩,⟨⟨Z518,Z3882,Z518,Z518⟩,⟨Z1309,Z5466,Z1309,Z1309⟩,⟨Z2212,Z6370,Z2212,Z2212⟩,⟨Z2874,Z7506,Z2874,Z2874⟩⟩,⟨⟨(R Z616 u80 80),Z4907,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1452 124),Z5656,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z6515,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3092 124),Z7708,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3233,Z7806,(R u65 Z19 65)⟩,⟨(R u16 Z729 16),Z4952,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1492 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6630,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z185 72),Z3489,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u84 Z1025 84),Z5098,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5998,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2550 113),Z6833,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3756,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1195,Z5253,Z1195,Z1195⟩,⟨(R (R Z2055 u8 8) u39 39),Z6180,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2808 u39 39),Z7308,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z554,Z4170,Z554,Z554⟩,⟨Z1360,Z5527,Z1360,Z1360⟩,⟨Z2251,Z6420,Z2251,Z2251⟩,⟨(R u113 Z2933 113),Z7571,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3295 124),Z7844,(R u1 Z41 1)⟩,⟨(R u16 Z793 16),Z4979,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1528 93),Z5749,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),Z6662,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3538,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1041 84),Z5129,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1838,Z6028,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6920,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z465,Z3811,Z465,Z465⟩,⟨Z1229,Z5298,Z1229,Z1229⟩,⟨(R u72 Z2075 72),Z6224,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u103 Z2832 103),Z7347,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z570 16),Z4386,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1403,Z5566,Z1403,Z1403⟩,⟨(R u124 Z2276 124),Z6449,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3018,Z7628,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z906 u20 20),Z5011,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1569 29),Z5838,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2487 u80 80),Z6690,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z300,Z3586,Z300,Z300⟩,⟨Z1117,Z5153,Z1117,Z1117⟩,⟨Z1928,Z6082,Z1928,Z1928⟩,⟨(R u84 Z2667 84),Z7099,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z500,Z3850,Z500,Z500⟩,⟨(R u72 Z1247 72),(R (R Z5441 u62 62) u126 126),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u34 Z2156 34),Z6276,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2857,Z7386,Z2857,Z2857⟩⟩,⟨⟨Z593,(R (R Z4546 u62 62) u126 126),Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z5602,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2308 45),Z6484,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3080 124),Z7672,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3388,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z958 u20 20),Z5053,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1624,Z5954,Z1624,Z1624⟩,⟨(R u113 Z2515 113),Z6775,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3639,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1155,Z5213,Z1155,Z1155⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6138,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R Z2755 u62 62),Z7166,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z531,Z3886,Z531,Z531⟩,⟨Z1322,Z5477,Z1322,Z1322⟩,⟨Z2219,Z6378,Z2219,Z2219⟩,⟨Z2878,Z7511,Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4911,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1456 84),(R (R Z5661 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2326 109),Z6524,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3096 124),Z7717,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3242,Z7816,(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z4957,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z5724,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6636,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3496,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1029 84),Z5106,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6006,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2557 113),Z6856,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3762,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1199,Z5259,Z1199,Z1199⟩,⟨(R u103 Z2061 103),Z6188,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2815,Z7324,Z2815,Z2815⟩⟩,⟨⟨Z558,Z4206,Z558,Z558⟩,⟨Z1369,Z5533,Z1369,Z1369⟩,⟨Z2260,Z6428,Z2260,Z2260⟩,⟨(R (R Z2967 u60 60) u62 62),Z7580,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3300,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4989 u62 62) u126 126),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1534 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2453 16),Z6674,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u72 Z277 72),Z3547,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1076 93),Z5137,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1852 99),Z6046,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6991,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨(R u84 Z1234 84),(R (R Z5305 u62 62) u126 126),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z2110 109),Z6240,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z7370,Z2841,Z2841⟩⟩,⟨⟨Z574,Z4418,Z574,Z574⟩,⟨Z1409,(R (R Z5575 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2281,Z6462,Z2281,Z2281⟩,⟨(R Z3023 u60 60),Z7638,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3339,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z922 84),Z5016,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1583 93),(R (R Z5848 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),Z6698,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3594,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1136,Z5161,Z1136,Z1136⟩,⟨(R u34 Z1937 34),Z6096,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u84 Z2673 84),Z7121,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z504,Z3856,Z504,Z504⟩,⟨(R u93 Z1281 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u98 98),Z6288,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2861,Z7396,Z2861,Z2861⟩⟩,⟨⟨Z600,Z4654,Z600,Z600⟩,⟨(R u84 Z1444 84),Z5618,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),Z6492,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3084 124),Z7680,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3427,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z968 84),Z5063,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1650,Z5962,Z1650,Z1650⟩,⟨Z2522,Z6801,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z345 103),Z3691,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1167,Z5223,Z1167,Z1167⟩,⟨(R u103 Z2019 103),Z6146,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2772,Z7219,Z2772,Z2772⟩⟩,⟨⟨Z537,Z4066,Z537,Z537⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨Z2225,Z6384,Z2225,Z2225⟩,⟨Z2884,Z7540,Z2884,Z2884⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4916,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z5676,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z6602,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3100 124),Z7725,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3260,Z7824,(R u65 Z29 65)⟩,⟨(R u16 Z778 16),Z4966,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1500,(R (R Z5736 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6648,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3503,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1033 84),(R (R Z5113 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u34 Z1830 34),Z6012,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2577 49),Z6863,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z429,Z3767,Z429,Z429⟩,⟨Z1205,Z5264,Z1205,Z1205⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6204,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u103 Z2821 103),Z7332,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z562,Z4314,Z562,Z562⟩,⟨Z1381,Z5538,Z1381,Z1381⟩,⟨(R Z2268 u60 60),Z6434,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z2976 124),Z7605,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3314 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4998,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5781 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2472,Z6680,Z2472,Z2472⟩⟩,⟨⟨(R u72 Z287 72),Z3572,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1091,Z5142,Z1091,Z1091⟩,⟨(R Z1870 u98 98),Z6054,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2649 u60 60),Z7017,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z489,Z3826,Z489,Z489⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5422,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u109 Z2122 109),Z6248,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z7374,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z578 16),Z4442,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1413,Z5587,Z1413,Z1413⟩,⟨(R u124 Z2285 124),Z6470,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3029 124),Z7660,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z926,(R (R Z5027 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1593 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2503 49),Z6712,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3614,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1143,Z5177,Z1143,Z1143⟩,⟨Z1966,Z6108,Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z7148,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨(R u93 Z1293 93),Z5459,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u98 98),Z6354,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2867,Z7500,Z2867,Z2867⟩⟩,⟨⟨Z611,(R (R Z4714 u62 62) u126 126),Z611,Z611⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5645 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2318 109),Z6508,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3088 124),Z7687,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3452,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u84 Z1017 84),(R (R Z5071 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1656 u80 80),Z5974,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z6817,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3719,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1175,(R (R Z5233 u62 62) u126 126),Z1175,Z1175⟩,⟨(R u103 Z2027 103),Z6154,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2782 u126 126),Z7242,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z543,Z4082,Z543,Z543⟩,⟨Z1350,(R (R Z5508 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u99 Z2235 99),Z6392,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2891,Z7544,Z2891,Z2891⟩⟩,⟨⟨Z696,Z4922,Z696,Z696⟩,⟨(R u93 Z1484 93),Z5692,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6610,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3104 124),Z7731,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33708 ok33708)
