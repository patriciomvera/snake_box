import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s33573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 819754099167117364) (lf 1351843) (lf 1351843)) (node (lf 2056347) (lf 963865983540641822) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 891797948303196180) (lf 6510338135) (lf 6510338135))) (node (node (lf 110510650499207) (lf 3424567) (lf 110510650499207) (lf 110510650499207)) (node (lf 3020251147) (lf 783712106733486108) (lf 3020251147) (lf 3020251147)) (node (lf 14430052551) (lf 1080973873275011116) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 1130533259983028262) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059469) (lf 3342709) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030849709) (lf 6715317487938654404632) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159878) (lf 7822320312737077985344) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203907735783) (lf 1107999867945271376) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546408279848181766) (lf 1008895936929988632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424767508503) (lf 774704900767727644) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430036119) (lf 1071941932593037320) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 7674584207470803320854) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 918839888039215168) (lf 15369281669) (lf 15369281669)) (node (lf 12685058205) (lf 1144014369366392862) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450695248) (lf 1130494776001740822) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 11476770955) (lf 3293511) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 112159850332190) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512009) (lf 7896071250339426730030) (lf 13490512009) (lf 13490512009)) (node (lf 197919140266084) (lf 1044931880975925296) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 954846689523646488) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174948553) (lf 9371909865326282195008) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363561) (lf 1108015258624950299) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677910025) (lf 954848888547205148) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 1080958479038251036) (lf 1515577) (lf 1515577)) (node (lf 1745049) (lf 792718755963994124) (lf 1745049) (lf 1745049)) (node (lf 16577798329) (lf 9076861016248450646038) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1351813) (lf 3522845) (lf 1351813) (lf 1351813)) (node (lf 15503515783) (lf 131955086164035) (lf 15503515783) (lf 15503515783)) (node (lf 12819292335) (lf 1008918473160097822) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1153059503383511062) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3359063) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 864790094165835828) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 1080963978207084596) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 1130517868027969592) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840614172431630340) (lf 98965710725172) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 8264925054926368129048) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 1080987070099095636) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107209818288) (lf 8559955857719852957704) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 828746454143238280) (lf 109962102112286) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 7527136358968959959068) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 1107970729880502284) (lf 1810635) (lf 1810635)) (node (lf 1711438234930479164) (lf 9076861025044543668262) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 10134610055) (lf 10134610055)) (node (lf 15637815461) (lf 702645114417414168) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620096901296) (lf 7084360466799689891884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 1130537657895387172) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 3195235) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 963880281084444744) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 7822284278442500816950) (lf 15906611405) (lf 15906611405)) (node (lf 1080994218402152652) (lf 1130533262130511942) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7822122132367603810436) (lf 702645109250031640) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 8265006119719660945432) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416725) (lf 1130493675550572552) (lf 16443416725) (lf 16443416725)) (node (lf 16443662517) (lf 6789194529629104635916) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080563215) (lf 819749701120606252) (lf 2080563215) (lf 2080563215)) (node (lf 417835) (lf 1144046257217454108) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1130531059349127182) (lf 794717) (lf 794717)) (lf 8658083905)))) (node (node (node (node (lf 90119) (lf 3293443) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 918833285130903604) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 819754091852234782) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1044920335634071572) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731907717) (lf 3277113) (lf 9731907717) (lf 9731907717)) (node (lf 11745452171) (lf 900805697045331996) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 1080981569856520236) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1130537658029604902) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316510998665) (lf 3309943) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783057) (lf 7822122132363240767512) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978771065127054) (lf 9371846814931498893376) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203907735727) (lf 1130533264412213352) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118207768879239) (lf 1144003925751349272) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 864776894657314844) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101255893) (lf 1107970729612066824) (lf 15101255893) (lf 15101255893)) (node (lf 140204310421687) (lf 6789194535126662774806) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 963875879145439262) (lf 4362592303) (lf 4362592303)) (node (lf 17248821457) (lf 891797948437413910) (lf 17248821457) (lf 17248821457))) (node (node (lf 24740957888523) (lf 3375437) (lf 24740957888523) (lf 24740957888523)) (node (lf 95119232770189) (lf 16107307038) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 8265042160611307880494) (lf 14027399305) (lf 14027399305)) (node (lf 197919140249672) (lf 1071953478740197424) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 1143997876691779608) (lf 3557187603) (lf 3557187603)) (node (lf 16174948497) (lf 8265060189303468556360) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363505) (lf 1153059509154873452) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825410069) (lf 131952335355932) (lf 3825410069) (lf 3825410069)) (node (lf 35737953542169) (lf 7895990175650529263644) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008923978503880856) (lf 891797947766325260) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2007273) (lf 6789194542823244169252) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2617319431) (lf 3244321) (lf 2617319431) (lf 2617319431)) (node (lf 11879637157) (lf 131955623747668) (lf 11879637157) (lf 11879637157)) (node (lf 1581121) (lf 1008922871206674462) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 828752501791981604) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 3539287) (lf 112709673787525) (lf 112709673787525)) (node (lf 61027123601455) (lf 864791193677463606) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551710733) (lf 8265006135112823734324) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1130534360702631992) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 109962102702152) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 7379508360984463310872) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 9371954913417183887446) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 7674521149379438624776) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 117653516083230) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 1080969474154692636) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 698140415144149006) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 9076861030542101807152) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 13355901063) (lf 13355901063)) (node (lf 12416589961) (lf 810731505474502680) (lf 12416589961) (lf 12416589961)) (node (lf 13758963845) (lf 9371756731943835041836) (lf 13758963845) (lf 13758963845)) (node (lf 1941733) (lf 1153011674963247140) (lf 1941733) (lf 1941733))) (node (node (lf 1215997189164187654) (lf 3211625) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8781505959783715651726) (lf 131955086721100) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027415751) (lf 9371810780636921724982) (lf 14027415751) (lf 14027415751)) (node (lf 1067481769849749676) (lf 1130537660177088582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957885309060) (lf 774702703288090648) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 1080973871932833816) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1130500272620437512) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 8707691943194918322190) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6509813789) (lf 900814488306475052) (lf 6509813789) (lf 6509813789)) (node (lf 1548459) (lf 900814488306286622) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1130538755930636302) (lf 6241820701) (lf 6241820701)) (lf 17249067233)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608674) (lf 131953476263988) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 499765) (lf 1008905279020367902) (lf 499765) (lf 499765)) (node (lf 17114603743) (lf 1071941933398343700) (lf 17114603743) (lf 17114603743))) (node (node (lf 110511187435657) (lf 3522875) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 131951865495580) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 7527082325669036064814) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1153059504457252902) (lf 16577847527) (lf 16577847527))) (node (node (lf 792713258540826760) (lf 3219847) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879686289) (lf 9371648634557661675544) (lf 11879686289) (lf 11879686289)) (node (lf 1513262256791060552) (lf 1080976073640476736) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040943791) (lf 1130537662458789992) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870386017198226) (lf 774708756574732316) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802102669463) (lf 963856087935860764) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843415) (lf 698136016963354636) (lf 1843415) (lf 1843415)) (node (lf 17249001717) (lf 7674737329858134196246) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 1144019866924638272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309023) (lf 918844280247222302) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 1044920335768289302) (lf 942181) (lf 942181))) (node (node (lf 9887652997285959254020) (lf 3490125) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812884133) (lf 864785696119324716) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012041) (lf 9371864819434403758126) (lf 15638012041) (lf 15638012041)) (node (lf 16175145189) (lf 1107982275759226928) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190509587) (lf 83572547936280) (lf 46731190509587) (lf 46731190509587)) (node (lf 92487031301390908245950482) (lf 7084324427007554584600) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178546321) (lf 1080987069293789256) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 1153059509289091182) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84122774184073) (lf 94562496643102) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 7084360458003596869660) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 761883) (lf 1044920335097200652) (lf 761883) (lf 761883)) (node (lf 17248886969) (lf 8560226089090658467876) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 4764852231) (lf 4764852231)) (node (lf 12416589991) (lf 131955757965398) (lf 12416589991) (lf 12416589991)) (node (lf 8657575985) (lf 131955757334558) (lf 8657575985) (lf 8657575985)) (node (lf 1990819) (lf 936838892849070116) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3473755) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049777679) (lf 900825488254632000) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 8265042163909842763828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 1153022668266995739) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516339658901) (lf 117657408553027) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 7084369463003828371480) (lf 64324987297813) (lf 64324987297813)) (node (lf 1531287650685304852) (lf 1130480481410842632) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9224480056519836713138) (lf 7674584199774221926408) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946329101) (lf 16106676254) (lf 1946329101) (lf 1946329101)) (node (lf 12416622745) (lf 8265060165114212745244) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 1130494775464869902) (lf 2056403) (lf 2056403)) (node (lf 14093884494345342271550) (lf 9076861042636729712710) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 40133852209159) (lf 3244337) (lf 40133852209159) (lf 40133852209159)) (node (lf 828759099600830600) (lf 918817896531591192) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125358017413252) (lf 7379562415175108132908) (lf 125358017413252) (lf 125358017413252)) (node (lf 1876133) (lf 1130504672680280102) (lf 1876133) (lf 1876133))) (node (node (lf 96216999387271) (lf 3342697) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622125) (lf 131955757809750) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027382927) (lf 1080976072969388086) (lf 14027382927) (lf 14027382927)) (node (lf 69826438291503) (lf 1044949473161969744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47830836387863) (lf 819744752580083736) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 8265096191712208519192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617996332616565440534) (lf 891797947497889800) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13798732086116386390102) (lf 7674521155976508391444) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 4362313753) (lf 131952939393068) (lf 4362313753) (lf 4362313753)) (node (lf 1564843) (lf 1008900880973791262) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130485979774369812) (lf 15101305045) (lf 15101305045)) (lf 141304358772929)))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 1008906378532118582) (lf 11611185285) (lf 11611185285)) (node (lf 12953559221) (lf 918834384642424862) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1130538756333289492) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 98965710602270) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012103) (lf 7896026214343152943150) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 1130512369932877872) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248256136) (lf 3441021) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 132503030833297) (lf 819738698689265688) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432137) (lf 1080980471687053376) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 1071986464089030764) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1253401) (lf 819740898585133084) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 6641602571436743295004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761433) (lf 738675560435449868) (lf 1761433) (lf 1761433)) (node (lf 17249001705) (lf 8707800033984021921814) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 11074117765) (lf 11074117765)) (node (lf 11745419399) (lf 954875276826345539) (lf 11745419399) (lf 11745419399)) (node (lf 8523341855) (lf 131954817695774) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 1071941933532561430) (lf 942183) (lf 942183))) (node (node (lf 86321394720907) (lf 3375445) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707655931444491223180) (lf 864786795630952494) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175328511995280900106) (lf 1144046258425413678) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1974505) (lf 1153059505128341552) (lf 1974505) (lf 1974505))) (node (node (lf 46731190509573) (lf 9664225310) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388627) (lf 1080958478769815576) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1080981572004003916) (lf 5839167571) (lf 5839167571)) (node (lf 141303419117745) (lf 5534689829625983565832) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416393367) (lf 100066497314846) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 7896026204447548293148) (lf 12416639157) (lf 12416639157)) (node (lf 679963) (lf 1071941932861472780) (lf 679963) (lf 679963)) (node (lf 2089211) (lf 9076734923155465437220) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9597689991) (lf 9597689991)) (node (lf 15637880999) (lf 131956429054048) (lf 15637880999) (lf 15637880999)) (node (lf 9445602264933595545776) (lf 139654083887134) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 1062939682415673380) (lf 7852597349) (lf 7852597349))) (node (node (lf 7526974222789667537028) (lf 3408225) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957943849737030778894) (lf 1008911879311720512) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832771277) (lf 1080987067951611956) (lf 14832771277) (lf 14832771277)) (node (lf 132507057823949) (lf 1130517868967493702) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339626117) (lf 16107462800) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 7379562404179991855128) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916693) (lf 1130484879457419272) (lf 14295916693) (lf 14295916693)) (node (lf 7852564565) (lf 8560117987306438590472) (lf 7852564565) (lf 7852564565))) (node (node (lf 990878240020267148) (lf 783720904101576748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1515673) (lf 8265105201110486532124) (lf 1515673) (lf 1515673)) (node (lf 9224371956932425629850) (lf 1130512367651176462) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 9076870070726705397868) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1188989885655097350) (lf 3424565) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1044936280432230536) (lf 131951597060120) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736550504451858498) (lf 8265006130714777223212) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 1130517866820010022) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (node (lf 167130062790700) (lf 702645106767003672) (lf 167130062790700) (lf 167130062790700)) (node (lf 16040681615) (lf 1080987068085829686) (lf 16040681615) (lf 16040681615)) (node (lf 1648386740300070958) (lf 1071971070926241872) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 47830836371463) (lf 864774695835664408) (lf 47830836371463) (lf 47830836371463)) (node (lf 1499191) (lf 1080981568514342936) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 1044920334828765192) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 7674737328758622568468) (lf 16577880247) (lf 16577880247))) (node (node (lf 1297071879068287000) (lf 864786796906020910) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1466523) (lf 864786790262095902) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 1130494775867523092) (lf 14832803997) (lf 14832803997)) (lf 141303419248833))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 819754092724666420) (lf 1368227) (lf 1368227)) (node (lf 9224227824150015983770) (lf 1008901980485435422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 1130512368053829652) (lf 8523620447) (lf 8523620447))) (node (node (lf 10268778631) (lf 3506487) (lf 10268778631) (lf 10268778631)) (node (lf 11745468587) (lf 810733704497758236) (lf 11745468587) (lf 11745468587)) (node (lf 15503909063) (lf 8265060173910305767468) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1071947981182058534) (lf 7986798663) (lf 7986798663))) (node (node (lf 97316511015049) (lf 3162487) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460911) (lf 7084252369413516525592) (lf 12953460911) (lf 12953460911)) (node (lf 999913480043151502) (lf 7896107289032050409536) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194343) (lf 1130538760359821392) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615582834835) (lf 1008889885857701912) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 783712100156686364) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650839) (lf 1130534357481406472) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 7305658333195195957270) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 918839882200670272) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 900825483422728222) (lf 12684992669) (lf 12684992669)) (node (lf 15101321425) (lf 792718756635082774) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 116557896908830) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 8265006131814288850990) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760200) (lf 1130531061630828592) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 963853888912605208) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027399313) (lf 1080987068756918336) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074449) (lf 1108015261108060268) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410071) (lf 963856087936163868) (lf 3825410071) (lf 3825410071)) (node (lf 35737953558581) (lf 6715398554930970476572) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843401) (lf 1130500272888872972) (lf 1843401) (lf 1843401)) (node (lf 2023609) (lf 9445795897723312766998) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1105927) (lf 3359007) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 1144026463994478659) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 131955086163998) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3408215) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060971) (lf 918833289694380084) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663115) (lf 7379562419573154644020) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 1130531062167699512) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 100066498052150) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864371) (lf 1080959578281459736) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 9371954912317672259668) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464106941382832) (lf 6124994647185017716744) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269787) (lf 112161125400606) (lf 1269787) (lf 1269787)) (node (lf 1515703) (lf 7822284264148849655836) (lf 1515703) (lf 1515703)) (node (lf 2056413) (lf 1153006726154289164) (lf 2056413) (lf 2056413)) (node (lf 1711438234930348092) (lf 8707691961886615994416) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 11208351879) (lf 11208351879)) (node (lf 12416491657) (lf 83572547633176) (lf 12416491657) (lf 12416491657)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 1908965) (lf 1107975678689460260) (lf 1908965) (lf 1908965))) (node (node (lf 25840603750407) (lf 3309923) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010555477762724118670) (lf 1008916277358231624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832738445) (lf 7896071254737473241142) (lf 14832738445) (lf 14832738445)) (node (lf 1080994218402152620) (lf 1071965573368102982) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7822230220957885309074) (lf 89620398456856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 1080969473886257176) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482325) (lf 747682759421771784) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 9076861010750892507148) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 819749694678155308) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11584834534455200006170) (lf 783720896249823262) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 1062934733740933134) (lf 6510321693) (lf 6510321693)) (lf 70927023611969)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 954862082686738484) (lf 29140078338053) (lf 29140078338053)) (node (lf 532541) (lf 864790088797028382) (lf 532541) (lf 532541)) (node (lf 8523603999) (lf 1130531059751780372) (lf 8523603999) (lf 8523603999))) (node (node (lf 10268778629) (lf 3359035) (lf 10268778629) (lf 10268778629)) (node (lf 15772016811) (lf 954848892573876252) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 1080987067414741036) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1107976778201088038) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 3342711) (lf 114908697043081) (lf 114908697043081)) (node (lf 132504104607919) (lf 7895909108658213191704) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978770662473870) (lf 7822338327135587500096) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 1071984265065775208) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782161559) (lf 1143997876692082712) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 900805692213149724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430150857) (lf 1130538755527983112) (lf 14430150857) (lf 14430150857)) (node (lf 135805995245751) (lf 9445525681745670045718) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483134469) (lf 3293455) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199943) (lf 1008911876090257472) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592287) (lf 1008911876090232862) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 1130512368188047382) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932939) (lf 3391821) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915728511141) (lf 139647641436190) (lf 103915728511141) (lf 103915728511141)) (node (lf 1908937) (lf 1080973873409228846) (lf 1908937) (lf 1908937)) (node (lf 16175145191) (lf 1130534360165761072) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 7717953587) (lf 6420241640352802766872) (lf 7717953587) (lf 7717953587)) (node (lf 114912724066449) (lf 8265096218100487585864) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507191877809) (lf 1130537662861443182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31337759285257) (lf 131951864864796) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937331252) (lf 8264925057125391384604) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778333) (lf 1130512367516958732) (lf 778333) (lf 778333)) (node (lf 16443580601) (lf 7674638258362913259556) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 4764803079) (lf 4764803079)) (node (lf 12416508069) (lf 131955623100483) (lf 12416508069) (lf 12416508069)) (node (lf 4362543153) (lf 131955623100446) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 1130504672546062372) (lf 1892515) (lf 1892515))) (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 900819990696493110) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 1080969475765305396) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742765) (lf 1098979474550980664) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626131) (lf 109960827043907) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 7896017195049270280216) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531287651155091538) (lf 1144046261109768278) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16577896691) (lf 8559964864919107715080) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 123156241842206) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 9371810766343270563868) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 1130485979371716622) (lf 2056415) (lf 2056415)) (node (lf 70927023792239) (lf 9445795912016963928112) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 13356032135) (lf 13356032135)) (node (lf 15637881009) (lf 819738704729260056) (lf 15637881009) (lf 15637881009)) (node (lf 14295867525) (lf 7084369473998944649260) (lf 14295867525) (lf 14295867525)) (node (lf 15906676901) (lf 1153059504323035172) (lf 15906676901) (lf 15906676901))) (node (node (lf 1215997190170861574) (lf 3228009) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8781505959783715618958) (lf 1008922874427998292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730827) (lf 7896107283534492270646) (lf 16040730827) (lf 16040730827)) (node (lf 1080994217999302828) (lf 1130538759688732742) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1237015) (lf 783715955561054232) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 8265060162915189489688) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 828747552714588168) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 8707800029585975410702) (lf 2023543) (lf 2023543))) (node (node (lf 4362330137) (lf 918828892922937388) (lf 4362330137) (lf 4362330137)) (node (lf 1548443) (lf 918828887084204062) (lf 1548443) (lf 1548443)) (node (lf 761933) (lf 1153006726288506894) (lf 761933) (lf 761933)) (lf 17249067201)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 918834390481076278) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094009373) (lf 131953475354654) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 1130534358286712852) (lf 1827031) (lf 1827031))) (node (node (lf 13490069641) (lf 3350935) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 1144000076923781148) (lf 24741897609229) (lf 24741897609229)) (node (lf 1477224663142154248) (lf 1080962878292787246) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040911047) (lf 828759098861748272) (lf 16040911047) (lf 16040911047))) (node (node (lf 936828446616682632) (lf 3375485) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16174686381) (lf 774702701744472088) (lf 16174686381) (lf 16174686381)) (node (lf 184723389907016) (lf 9371864829330008408128) (lf 184723389907016) (lf 184723389907016)) (node (lf 17114718439) (lf 1108013062084804712) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026202252887867526) (lf 774704902311346204) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 1008892084880654364) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255833) (lf 698139315498287116) (lf 15101255833) (lf 15101255833)) (node (lf 16577896681) (lf 8560181045397803286550) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11074084997) (lf 3162391) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1008916274136809507) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341879) (lf 954873077803057182) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 1130531059885998102) (lf 827459) (lf 827459))) (node (node (lf 9887797112474035109892) (lf 3178833) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 130303739076749) (lf 918828891647868972) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1080981569990737966) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1130538758212337712) (lf 16175145189) (lf 16175145189))) (node (node (lf 29139004497941) (lf 89620667826204) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 7379472332187444281368) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353681) (lf 9371954905720602493000) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347121) (lf 1130538762775740532) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 101715094462613) (lf 95668450738206) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 8264952078723155656732) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 1130531059214909452) (lf 778323) (lf 778323)) (node (lf 2105529) (lf 8707800041680603316260) (lf 2105529) (lf 2105529)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 2617434119) (lf 2617434119)) (node (lf 11879637129) (lf 131955757334595) (lf 11879637129) (lf 11879637129)) (node (lf 96718788228421268288241712) (lf 1144031961552699422) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1089999768121016482) (lf 1130517866685792292) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 112710479093893) (lf 3490139) (lf 112710479093893) (lf 112710479093893)) (node (lf 91276186993368266130636814) (lf 918839886764146752) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285601153036) (lf 1080973873811882036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057873101) (lf 1153022670079524920) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108525703317) (lf 123154966773795) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 7379517368183718068248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 698136016694919176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 7305658325498614562824) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 139648916504606) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526425) (lf 1080976071224557596) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 792718756098211854) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 9076861048134287851600) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188963496369373188) (lf 3309873) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044936280432230564) (lf 954846693550620696) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125358554284164) (lf 7527136367765052981292) (lf 125358554284164) (lf 125358554284164)) (node (lf 1892455) (lf 891803996086911014) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3195245) (lf 9731956871) (lf 9731956871)) (node (lf 1369129474381430828) (lf 131956428898400) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040730767) (lf 1080980471015964726) (lf 16040730767) (lf 16040730767)) (node (lf 1648386740300103782) (lf 1130531063778312272) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 47832447000599) (lf 819738699561877528) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 1080980469002698776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 1130512367248523272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13798700558169410289718) (lf 7674584206371291693076) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6509797401) (lf 131952938606636) (lf 6509797401) (lf 6509797401)) (node (lf 1564827) (lf 131952938418206) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 738675560972320788) (lf 15101305037) (lf 15101305037)) (lf 17248952545)))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 131953610481718) (lf 15369347237) (lf 15369347237)) (node (lf 12953559213) (lf 954863182198259742) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 1153059503249293332) (lf 6510338129) (lf 6510338129))) (node (node (lf 5033271307) (lf 3162439) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416781) (lf 100065222246430) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512009) (lf 1080963977804431406) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 936845484885409819) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845489248239752) (lf 3473789) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953460881) (lf 864774695634059288) (lf 12953460881) (lf 12953460881)) (node (lf 15101206733) (lf 9371900858127027437632) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107241) (lf 1130534364192292972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910037) (lf 864780749122306076) (lf 1677910037) (lf 1677910037)) (node (lf 9076626847213796245654) (lf 7084324429206577840156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843413) (lf 1130493675819008012) (lf 1843413) (lf 1843413)) (node (lf 2105591) (lf 8781587010278994346006) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1155205) (lf 3391773) (lf 1155205) (lf 1155205)) (node (lf 15503581351) (lf 963882476215304259) (lf 15503581351) (lf 15503581351)) (node (lf 12953575607) (lf 1144024264971190302) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 1130534358420930582) (lf 843843) (lf 843843))) (node (node (lf 95117487743115) (lf 3391829) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 1008901983707070510) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679563) (lf 7084369478396991160372) (lf 1679563) (lf 1679563)) (node (lf 16175145161) (lf 891813891691561016) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801187861) (lf 94568939913260) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 6641611576436974796824) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 1080987069562224716) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107210014928) (lf 6789068426640514777096) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268876937) (lf 100060054863902) (lf 10268876937) (lf 10268876937)) (node (lf 12953526455) (lf 8264961085922410414108) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955020955674) (lf 1130534357749841932) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2056435) (lf 9445669804630327558180) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3260711) (lf 10134560903) (lf 10134560903)) (node (lf 15637733513) (lf 131956428505155) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231151800) (lf 6641611587432091074604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1130533259848810532) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 3490145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 131954281414720) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513101) (lf 1144046258828066868) (lf 15906513101) (lf 15906513101)) (node (lf 132507057823917) (lf 1044943975603830854) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525670533) (lf 139647641436195) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740181) (lf 7527136356769936703512) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810645) (lf 698140414741495816) (lf 1810645) (lf 1810645)) (node (lf 7852433461) (lf 8707691939896383438856) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282651873428) (lf 783720897659125804) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499763) (lf 1080981568782778396) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 936833944174329870) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 9076897092324469669996) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188989885655097348) (lf 3506485) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1044936280432214152) (lf 1143997877900525592) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12027736542807803314182) (lf 1080969475228434476) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 1044926383417786406) (lf 7047274535) (lf 7047274535))) (node (node (lf 783705509597364358) (lf 3342703) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702701) (lf 6346382606463792283672) (lf 11879702701) (lf 11879702701)) (node (lf 14966907023) (lf 9371954895824997842998) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735787) (lf 1130534362313244752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 918817891968114712) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508531) (lf 1080987066072563736) (lf 65424767508531) (lf 65424767508531)) (node (lf 14967038151) (lf 1130531058946473992) (lf 14967038151) (lf 14967038151)) (node (lf 17114783975) (lf 8560181044298291658772) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 918829986595848227) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 900815587817930782) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 792718756500865044) (lf 14832738461) (lf 14832738461)) (lf 1157564758318907584))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 864790088998453300) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 131953072652318) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 936833944576983060) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187370119) (lf 3178809) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 819740903752515612) (lf 11611234443) (lf 11611234443)) (node (lf 14430036103) (lf 1080976072298299436) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 1130534359494672422) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702673) (lf 7379400274593406222360) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074081079438) (lf 8265042170506912530496) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192058031) (lf 1153059507275825232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118207768879251) (lf 131952335323160) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 810733698323562524) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 1098963530357309448) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 7674593214670058078230) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 954868679756505152) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 918839882200645662) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 1130500273559961622) (lf 17248821471) (lf 17248821471))) (node (node (lf 7453250302387237781643) (lf 3375433) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 117657408552990) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712329) (lf 1080969475362652206) (lf 1712329) (lf 1712329)) (node (lf 1621353597059760200) (lf 1062946279485440048) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1008889885857398808) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 9371954901322555981888) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074417) (lf 1130538762238869612) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759301641) (lf 1008895937198424092) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 7084333436405832597532) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843353) (lf 828747552983023628) (lf 1843353) (lf 1843353)) (node (lf 17248985321) (lf 7674593222366639472676) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 963886874261880899) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 1144026463994478622) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 792723704772952100) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189316623) (lf 1008905282241953844) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 7527136372163099492404) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1062950677531951160) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657363) (lf 105564056191040) (lf 86321931657363) (lf 86321931657363)) (node (lf 29140480991253) (lf 6715425574329711493144) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 1144046260975550548) (lf 16309182611) (lf 16309182611)) (node (lf 9445818463007429755056) (lf 6789077433839769534472) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 237595) (lf 112155286855710) (lf 237595) (lf 237595)) (node (lf 12416639129) (lf 7896071240443822080028) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 1153059502712422412) (lf 1810587) (lf 1810587)) (node (lf 1711438234393477180) (lf 9002839867066505691184) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 13355835527) (lf 3440941) (lf 13355835527) (lf 13355835527)) (node (lf 15637880997) (lf 774702708455473176) (lf 15637880997) (lf 15637880997)) (node (lf 614467) (lf 8264952087519248678956) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1130538757407031332) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879698046982) (lf 3342691) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715651750) (lf 131954818285640) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480269) (lf 8265006136212335362102) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 1130534361642156102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230218758660702340) (lf 83567380250648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 9371810764144247308312) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832803989) (lf 1130494775062216712) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 7674521152677973508110) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080612377) (lf 864785697394393132) (lf 2080612377) (lf 2080612377)) (node (lf 1564861) (lf 810742494416699422) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1071941932995690510) (lf 6241820749) (lf 6241820749)) (lf 8657838145)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 963869282075697204) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074925) (lf 900818886352863262) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1062934734143586324) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187370117) (lf 3391803) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 963856091828633628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 1144046258291195948) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1130538757541249062) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559501) (lf 3449251) (lf 114910844559501) (lf 114910844559501)) (node (lf 132503030849681) (lf 8264843990133075312664) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 7896125303430559924288) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 1130534363923857512) (lf 17114718443) (lf 17114718443))) (node (node (lf 819738705199775878) (lf 89620666892316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104730988573316399126) (lf 918820090991067164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761493) (lf 1153006725885853704) (lf 1761493) (lf 1761493)) (node (lf 140204310192311) (lf 7305739397988488773654) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483200005) (lf 3326223) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 131954281570368) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523358271) (lf 131954280759326) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 936833944711200790) (lf 843877) (lf 843877))) (node (node (lf 24740957888517) (lf 3440973) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318390243469) (lf 783720902826508332) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646729) (lf 8265060175009817395246) (lf 1646729) (lf 1646729)) (node (lf 16175145191) (lf 1098975076504469552) (lf 16175145191) (lf 16175145191))) (node (node (lf 15944596496403) (lf 3539327) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691405331) (lf 6641602569237720039448) (lf 3691405331) (lf 3691405331)) (node (lf 123709085556881) (lf 1080980472223924296) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347177) (lf 1108016360619688046) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410057) (lf 1144000075715338268) (lf 3825410057) (lf 3825410057)) (node (lf 1405154423445291032) (lf 1080959578549895196) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761939) (lf 936833944040112140) (lf 761939) (lf 761939)) (node (lf 2007225) (lf 7674674287159932289060) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 1543626759) (lf 1543626759)) (node (lf 11208532105) (lf 1144030862041055299) (lf 11208532105) (lf 11208532105)) (node (lf 70922862534705) (lf 1144030862041055262) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990891) (lf 891802896575283236) (lf 1990891) (lf 1990891))) (node (node (lf 112710479126669) (lf 3391835) (lf 112710479126669) (lf 112710479126669)) (node (lf 25841409253391) (lf 1008906381753581622) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285802504266) (lf 9371810779537410097204) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315693613) (lf 1130537659237564472) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108525670547) (lf 112159850332227) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864357) (lf 8264952076524132401176) (lf 64325255864357) (lf 64325255864357)) (node (lf 1531274456545771540) (lf 1144046261780856928) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16443662547) (lf 8707538817509052563464) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 123151745310750) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 8265042150715703230492) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 738675560569667598) (lf 1826971) (lf 1826971)) (node (lf 14093889002893308837950) (lf 9076861034940148318264) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 7305658333200028598407) (lf 3178801) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637815433) (lf 864774701003046936) (lf 15637815433) (lf 15637815433)) (node (lf 125358554317000) (lf 7896026213243641315372) (lf 125358554317000) (lf 125358554317000)) (node (lf 2007269) (lf 792724804284579878) (lf 2007269) (lf 2007269))) (node (node (lf 96216999387275) (lf 3260777) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 131955623592020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966988999) (lf 8265042165009354391606) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 1153030366660919366) (lf 1957999) (lf 1957999))) (node (node (lf 17044108140563) (lf 810737553325326360) (lf 17044108140563) (lf 17044108140563)) (node (lf 6936804533563976614036) (lf 1080976070956122136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 1130504670667014152) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 9076861011850404134926) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6509813785) (lf 963864884029186092) (lf 6509813785) (lf 6509813785)) (node (lf 2056381) (lf 954857684640038942) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 1153059502846640142) (lf 6241755165) (lf 6241755165)) (lf 141304358904033)))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 918834384642531382) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 499757) (lf 864791188308672542) (lf 499757) (lf 499757)) (node (lf 17114587351) (lf 1098963531162615828) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490135177) (lf 3408193) (lf 13490135177) (lf 13490135177)) (node (lf 59926403964941) (lf 94567664025630) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399367) (lf 7084369475098456277038) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 1130504673351368752) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638247921714299016) (lf 3391869) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751766673) (lf 783709901133430808) (lf 106114751766673) (lf 106114751766673)) (node (lf 184724396580940) (lf 7896161332227578953792) (lf 184724396580940) (lf 184724396580940)) (node (lf 140203773452463) (lf 1130538761970434152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386017198214) (lf 783715955829489692) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 7010591510958326464662) (lf 131951864561692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761481) (lf 1130484879725854732) (lf 1761481) (lf 1761481)) (node (lf 2023669) (lf 9445624760937472376854) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1122437) (lf 3277079) (lf 1122437) (lf 1122437)) (node (lf 10847144912192639614982) (lf 1008916278633300040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4228243487) (lf 963880277192015902) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 1062934734277804054) (lf 827427) (lf 827427))) (node (node (lf 9887797121270128132100) (lf 3244369) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936768500368374268044) (lf 1008900884195442732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 1080987067548958766) (lf 7181279307) (lf 7181279307)) (node (lf 1908965) (lf 1153018270220419099) (lf 1908965) (lf 1908965))) (node (node (lf 46731190542357) (lf 85771571191836) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 7527046284777389129752) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 1144046260170244168) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057660081) (lf 1153059509691744372) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893333) (lf 98966985670686) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 1080962877084827676) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 1062934733606715404) (lf 778315) (lf 778315)) (node (lf 1908921) (lf 8781587017975575740452) (lf 1908921) (lf 1908921)))) (node (node (node (lf 4764917767) (lf 3162407) (lf 4764917767) (lf 4764917767)) (node (lf 15637815463) (lf 1144031961552699459) (lf 15637815463) (lf 15637815463)) (node (lf 141300197728441) (lf 131956428505118) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 1044925283906158628) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 91277957943850287122169894) (lf 954868683783176256) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432139) (lf 1080980470881746996) (lf 14027432139) (lf 14027432139)) (node (lf 132507057873069) (lf 1153059505665212472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190661) (lf 123156242235488) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 8264961083723387158552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287651155091476) (lf 1130481580922486792) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 7852679253) (lf 7305739390291907379208) (lf 7852679253) (lf 7852679253))) (node (node (lf 121506572181645) (lf 139646432993310) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581241) (lf 8265096193911231774748) (lf 1581241) (lf 1581241)) (node (lf 2056395) (lf 1130504671069667342) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106302) (lf 9445795929609149972560) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1188989884648439812) (lf 3277107) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044931881714614408) (lf 963853892805378072) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125358554316932) (lf 7822284272944942678060) (lf 125358554316932) (lf 125358554316932)) (node (lf 7449944167) (lf 1130512369261789222) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 167129056133164) (lf 1144037460319125600) (lf 167129056133164) (lf 167129056133164)) (node (lf 16040681671) (lf 8265105215404137693238) (lf 16040681671) (lf 16040681671)) (node (lf 1648378493627318318) (lf 1062963871671484496) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 30238650327059) (lf 864774695634100248) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 9371900836136794882072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 936833943771676680) (lf 14430134471) (lf 14430134471)) (node (lf 17114783987) (lf 7674674278363839266836) (lf 17114783987) (lf 17114783987))) (node (node (lf 6510092317) (lf 1144008874291871788) (lf 6510092317) (lf 6510092317)) (node (lf 2056383) (lf 810743593928343582) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989)) (lf 17248952513)))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 1144014369366499382) (lf 12148056197) (lf 12148056197)) (node (lf 12953559197) (lf 1008906378532012062) (lf 12953559197) (lf 12953559197)) (node (lf 8657838173) (lf 738675561106538518) (lf 8657838173) (lf 8657838173))) (node (node (lf 80396297311661228071944203) (lf 3227975) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 59926403915789) (lf 105562780467230) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399367) (lf 7379562416274619760686) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266164902) (lf 936845489918836784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 900803493189894168) (lf 16174817457) (lf 16174817457)) (node (lf 16174948557) (lf 8265105220901695832128) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363565) (lf 1099008061853302892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13745439023113) (lf 864776894858919964) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 7527046286976412385308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239449) (lf 747682759690207244) (lf 15101239449) (lf 15101239449)) (node (lf 17249001657) (lf 9445669796933746163734) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 1008918473160097859) (lf 12282290311) (lf 12282290311)) (node (lf 12953575599) (lf 954875276826345502) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 1130537656955863062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787531) (lf 3424597) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 131953073455150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 7896026217641687826484) (lf 15772262603) (lf 15772262603)) (node (lf 1908937) (lf 1130512370469748792) (lf 1908937) (lf 1908937))) (node (node (lf 83417800140907063963435012) (lf 94567664214060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16308920467) (lf 6715398552731947221016) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 1144046260438679628) (lf 16309199059) (lf 16309199059)) (node (lf 9445818464107210014896) (lf 7305577260705321746440) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416393365) (lf 105564055535646) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719513) (lf 1080963976596471836) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 1098963530625744908) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 9076861023945032040484) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3309863) (lf 11208302727) (lf 11208302727)) (node (lf 12416589989) (lf 1144037459110920259) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231151792) (lf 7084333445201925619756) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 1144019868133081152) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432077) (lf 7379562420672666271798) (lf 14027432077) (lf 14027432077)) (node (lf 132507057627309) (lf 1130531063107223622) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136348821) (lf 139647641436227) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 7822284261949826400280) (lf 99517816152213) (lf 99517816152213)) (node (lf 2007253) (lf 1130485978969063432) (lf 2007253) (lf 2007253)) (node (lf 13724904574675183108148) (lf 9076861008551869251592) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990895282651873420) (lf 810742501865848876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499739) (lf 1080987066340999196) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 1130517865209397262) (lf 6510321749) (lf 6510321749)) (node (lf 2105473) (lf 9445840980998586548332) (lf 2105473) (lf 2105473)))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 85771570888732) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 9371810775139363586092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 1130531060959739942) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 3482023) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783085) (lf 6420169582758764707864) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040648847) (lf 1144046258962284598) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 1098992668690514000) (lf 16175194347) (lf 16175194347))) (node (node (lf 84022336846697872777953286) (lf 954846689523949592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 9371954879332323426328) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 1062934733338279944) (lf 14967038103) (lf 14967038103)) (node (lf 17114783959) (lf 8560226080294565445652) (lf 17114783959) (lf 17114783959))) (node (node (lf 319523) (lf 918829986596020270) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 918829986595848222) (lf 1400987) (lf 1400987)) (node (lf 1008927826794610844) (lf 1130500273425743892) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162371))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 900818892459933748) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 1144009971319816222) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 1130517865612050452) (lf 8523604055) (lf 8523604055))) (node (node (lf 84122371432581) (lf 3211577) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 864776900026302492) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789254) (lf 1080980470344876076) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 6912794663) (lf 1098969578946330662) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559503) (lf 3277175) (lf 114910844559503) (lf 114910844559503)) (node (lf 16174686383) (lf 7526974227183351070744) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065159822) (lf 1080973874617188416) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114734831) (lf 1062977065811017832) (lf 17114734831) (lf 17114734831))) (node (node (lf 100615582834823) (lf 131951596429336) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 819740897712521244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1130537656016338952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 9445480645749396258838) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 963875879145463872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 954868679756480542) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 1130504671606538262) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 123154966773790) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077641) (lf 9371810776238875213870) (lf 15638077641) (lf 15638077641)) (node (lf 197919140266056) (lf 1130533260654116912) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 131951596126232) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 1144046259633373248) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363537) (lf 1153051255569743899) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677893641) (lf 1008892084880957468) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558553) (lf 7822203199355556839452) (lf 35737953558553) (lf 35737953558553)) (node (lf 1646745) (lf 891789696731144204) (lf 1646745) (lf 1646745)) (node (lf 2105589) (lf 9445480653445977653284) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1008922871206674499) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019871287656622) (lf 963886874261880862) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925351) (lf 1130500274499485732) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 3490135) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 131953476108340) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921869) (lf 7896071253637961613364) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 1130533261190987832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 105562780491840) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412517) (lf 7084360455804573614104) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771796639890) (lf 1080987070233313366) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1990771) (lf 7305586267904576503816) (lf 1990771) (lf 1990771))) (node (node (lf 253979) (lf 116553870237726) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 8265006121918684200988) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 698139315632504846) (lf 1827027) (lf 1827027)) (node (lf 1711431637323710524) (lf 9445561724836340236336) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 11208417415) (lf 11208417415)) (node (lf 15637717129) (lf 783709907710230552) (lf 15637717129) (lf 15637717129)) (node (lf 680003) (lf 1080962878158569516) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1153011673150554139) (lf 16443613413) (lf 16443613413))) (node (node (lf 1215988393071165446) (lf 3178857) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8781442908838841073806) (lf 1008918476381487180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1080969475899523126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218401956012) (lf 1098987171132375110) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7822230220957683957892) (lf 774708756306296856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 8265042148516679974936) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416725) (lf 792718755695558664) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 7674584203072756809742) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362330141) (lf 864785690951942188) (lf 4362330141) (lf 4362330141)) (node (lf 1548467) (lf 864785690750451742) (lf 1548467) (lf 1548467)) (node (lf 761941) (lf 1130534357884059662) (lf 761941) (lf 761941)) (lf 17249067249)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 1008905279020490804) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4094074909) (lf 918833285130780702) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 1130533258775068692) (lf 1843423) (lf 1843423))) (node (node (lf 10268844169) (lf 3473723) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 1008892088102420508) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 7084360467899201519662) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1153012772662198299) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559497) (lf 3187075) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460909) (lf 1080949682676662296) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 8265060184905422045248) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 1099005862830047336) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963853893275631750) (lf 85766403506204) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107859607) (lf 954848888546902044) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150809) (lf 1153059502443986952) (lf 14430150809) (lf 14430150809)) (node (lf 9372058511608756486326) (lf 7674674279463350894614) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 9463472261) (lf 3195157) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 131954280783936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309039) (lf 1144019866924613662) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 1130517865746268182) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 3457357) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 810742500590780460) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399305) (lf 1080976072432517166) (lf 14027399305) (lf 14027399305)) (node (lf 1908967) (lf 1130537658700693552) (lf 1908967) (lf 1908967))) (node (node (lf 29139004465171) (lf 89620399390744) (lf 29139004465171) (lf 29139004465171)) (node (lf 7717969971) (lf 6715389545532692463640) (lf 7717969971) (lf 7717969971)) (node (lf 132505178579089) (lf 8265105225299742343240) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 1130538762373087342) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330428896601853558792) (lf 94568939094046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405158271937331224) (lf 9371729701549977747484) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761931) (lf 1130517865075179532) (lf 761931) (lf 761931)) (node (lf 2105577) (lf 7674737337554715590692) (lf 2105577) (lf 2105577)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 2617368583) (lf 2617368583)) (node (lf 15637733541) (lf 1008923970718318659) (lf 15637733541) (lf 15637733541)) (node (lf 8657575993) (lf 1008923970718318622) (lf 8657575993) (lf 8657575993)) (node (lf 1925283) (lf 1130512369127571492) (lf 1925283) (lf 1925283))) (node (node (lf 112711552868493) (lf 3440987) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 131953610326070) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052440094493458444) (lf 7896107282434980642868) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7315497005) (lf 1130538758749208632) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321931657349) (lf 116557896908867) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 1080962876816392216) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 698134917183275016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 9445408580458776805384) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 16107462686) (lf 1286173) (lf 1286173)) (node (lf 1515701) (lf 1080973872201269276) (lf 1515701) (lf 1515701)) (node (lf 1728715) (lf 747682759824424974) (lf 1728715) (lf 1728715)) (node (lf 14093889002892771967038) (lf 9445795916415010439224) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 15637880969) (lf 900803498022076440) (lf 15637880969) (lf 15637880969)) (node (lf 116561924391044) (lf 1080963977670213676) (lf 116561924391044) (lf 116561924391044)) (node (lf 16443547813) (lf 1130500274633703462) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956875) (lf 3309929) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 1008923973939626070) (lf 1450033) (lf 1450033)) (node (lf 16040730823) (lf 1080973873946099766) (lf 16040730823) (lf 16040730823)) (node (lf 69826438324271) (lf 1153059506604736582) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 30238650343447) (lf 810731500307120152) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 9371864807339775852568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 891787497707888648) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975031351) (lf 6789077440436839301140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6510092319) (lf 1008900880973979692) (lf 6510092319) (lf 6510092319)) (node (lf 1564851) (lf 963864884028997662) (lf 1564851) (lf 1564851)) (node (lf 761885) (lf 698140415546802196) (lf 761885) (lf 761885)) (lf 141304358904001)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 954863182198366262) (lf 12148121765) (lf 12148121765)) (node (lf 499741) (lf 900819985864507422) (lf 499741) (lf 499741)) (node (lf 2089183) (lf 1130537656821645332) (lf 2089183) (lf 2089183))) (node (node (lf 7379382255801213173892) (lf 3522881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 95667175669790) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646791) (lf 7379517380278345973806) (lf 1646791) (lf 1646791)) (node (lf 16577781959) (lf 891809493645049904) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256140) (lf 3416479) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132504104607917) (lf 810731499300306968) (lf 132504104607917) (lf 132504104607917)) (node (lf 184724396580936) (lf 8265096213702441074752) (lf 184724396580936) (lf 184724396580936)) (node (lf 17114718383) (lf 1153059508886437992) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870385950048390) (lf 819744752848519196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1144000075715035164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430052505) (lf 698140415009931276) (lf 14430052505) (lf 14430052505)) (node (lf 16577896633) (lf 8560226081394077073430) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 10000375941) (lf 3326231) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 1008916274136809539) (lf 12282355879) (lf 12282355879)) (node (lf 8523341871) (lf 1008916274136809502) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 1130533258909286422) (lf 876647) (lf 876647))) (node (node (lf 9887797121271134789636) (lf 3293521) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8707709976289488486564) (lf 131952939237420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 9371954891426951331886) (lf 5167996939) (lf 5167996939)) (node (lf 16175145161) (lf 1153018272033013808) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801155093) (lf 10939924510) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 8264916047727113371672) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1080980472492359756) (lf 1728595) (lf 1728595)) (node (lf 141303419314353) (lf 1153059509825962102) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893321) (lf 98960543219742) (lf 10268893321) (lf 10268893321)) (node (lf 101717107974297) (lf 7084369465202851627036) (lf 101717107974297) (lf 101717107974297)) (node (lf 680011) (lf 1130533258238197772) (lf 680011) (lf 680011)) (node (lf 1153056760913526968) (lf 9002947946860493013028) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (node (lf 12416508041) (lf 131956428505123) (lf 12416508041) (lf 12416508041)) (node (lf 869299194305118384) (lf 1144037459110920222) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 1130531060825522212) (lf 7315726437) (lf 7315726437))) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169870) (lf 963875883037933632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980237) (lf 1080981570393391156) (lf 13758980237) (lf 13758980237)) (node (lf 130307900154029) (lf 936857584546742342) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136316053) (lf 123154966773827) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 1080963976328036376) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1745107) (lf 698139315229851656) (lf 1745107) (lf 1745107)) (node (lf 7852679221) (lf 7674674271766769500168) (lf 7852679221) (lf 7852679221))) (node (node (lf 846763051944411276) (lf 783720896249823267) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526425) (lf 1080980469271134236) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 891797947900542990) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 9076861061328427384936) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740205143286557491204) (lf 3375413) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 1008889889079164952) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630279) (lf 7896071249239915102252) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 936839992360697894) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222795) (lf 3162479) (lf 11745222795) (lf 11745222795)) (node (lf 167130062790702) (lf 139654084034686) (lf 167130062790702) (lf 167130062790702)) (node (lf 13624729743) (lf 1080981570527608886) (lf 13624729743) (lf 13624729743)) (node (lf 1648386740300103726) (lf 1130533262801600592) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 47830836371475) (lf 864780748853870616) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 8265105198911463276568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650899) (lf 1130517864806744072) (lf 16577650899) (lf 16577650899)) (node (lf 16577880279) (lf 8707691946493453205524) (lf 16577880279) (lf 16577880279))) (node (node (lf 6510092313) (lf 1144008871808360492) (lf 6510092313) (lf 6510092313)) (node (lf 1466539) (lf 819750793317302302) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 747682760227078164) (lf 14832804045) (lf 14832804045)) (lf 17248821441)))) (node (node (node (node (lf 729663413244969092) (lf 3522827) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15369412773) (lf 900825489529700416) (lf 15369412773) (lf 15369412773)) (node (lf 12685058221) (lf 131953609588766) (lf 12685058221) (lf 12685058221)) (node (lf 8657838161) (lf 747682760361295894) (lf 8657838161) (lf 8657838161))) (node (node (lf 9597722763) (lf 3260743) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 109960827043870) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012103) (lf 7527136368864564609070) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1130517867491098672) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 918817891967811608) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1080981571198697536) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107217) (lf 1130537662727225452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759301653) (lf 918820090991370268) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 8264916049926136627228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745097) (lf 1130494775330652172) (lf 1745097) (lf 1745097)) (node (lf 2023657) (lf 9445777883324803252246) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1220741) (lf 3490077) (lf 1220741) (lf 1220741)) (node (lf 15503646887) (lf 131955086876748) (lf 15503646887) (lf 15503646887)) (node (lf 17114341567) (lf 963882476215304222) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1130538756467507222) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3490133) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 819754097892048948) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 936849887965347896) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237074) (lf 95668451541038) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1482805) (lf 7084333434206809341976) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1080981572540874836) (lf 14295916691) (lf 14295916691)) (node (lf 8892402629997261095088) (lf 7674512142180183867400) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393353) (lf 105557613084702) (lf 12416393353) (lf 12416393353)) (node (lf 12953526455) (lf 7379562406379015110684) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 1130537656284774412) (lf 1810643) (lf 1810643)) (node (lf 8658002029) (lf 9445525690541763067942) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 13355786375) (lf 13355786375)) (node (lf 11879620745) (lf 139654084190334) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231119024) (lf 1080959579623637036) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564517) (lf 1098968479434702884) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 954873081829687368) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 7527136373262611120182) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 1062958374113345606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6641530511650192507012) (lf 734172511369134104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 7896071238244798824472) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745045) (lf 738675560167014408) (lf 1745045) (lf 1745045)) (node (lf 16443662549) (lf 7674584201973245181964) (lf 16443662549) (lf 16443662549))) (node (node (lf 8117414155484147122316) (lf 810742495423397932) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516147) (lf 9371954881531346681884) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1044920335231418382) (lf 6510321741) (lf 6510321741)) (lf 8658083937))) (node (node (node (lf 9731907719) (lf 3408183) (lf 9731907719) (lf 9731907719)) (node (lf 3154485291) (lf 774704907478728732) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 8265042159511796252716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 1062940781927301158) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015053) (lf 3277173) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 6641530511643681980440) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040845455) (lf 7527172407557188288576) (lf 16040845455) (lf 16040845455)) (node (lf 132507192090799) (lf 1130537660848177232) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546404981246148614) (lf 963853888912908312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 1144046256949018648) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650887) (lf 1130533257969762312) (lf 16577650887) (lf 16577650887)) (node (lf 17114783927) (lf 9076861015148939018260) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 131953073610798) (lf 417827) (lf 417827)) (node (lf 2056363) (lf 954858784151683102) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 1130504671472320532) (lf 1826911) (lf 1826911)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p33573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f47da84fd03c23d9a8b9c7490f523eda8b4c03f22d145c67dc8683215145be0fe8687046945ae010802522d545b603c8075033a00848b5cf730abe198c8b4c4ab08e543060fe81a506fa430403c5167858a08ca8b2c8a122aa08ca8b1c81d22c3224c45190caa2bf112c17b513ba276217a8aec37d069e41d488f515b801a19b48acc55d08e5455e2af8160a29f453c42f43698ac20da40b2437783fa068c1be817d06ee08d28aac8d510b915f632b86a48af315f42bc85d8a2a71a9484688e6a2a30b1c119514f9126228c864509d893642723a5c74b0cda194a8a6c25703463eb28a5c66d0aba427a8a4c04702fe001403b51478cee1d243b985690ada3ebc8a2c06b22871a6c8a0c497090d44fe0d08076a27b0e0c88f513b912623c43505139804e008c7af51378d0615b423e5135a222012c899c8ef00ee44c646a881a873b1a5c02f848687370e6c1f7839ca0f307ec83c512f80be1a4c2bd8486a23f07f488f512d83fa0dfc11a90ad0d4d44ae42c8829920a20a2894c649224f16042435125802200340c65123801a063a890c1fd046642fc03b511f8cf6014c11a511d83fa047c0cf837d046a446e0bf837790b623e441a437386ee0f9c1b951198a4a445e307862aa057185c38387d2832b11148154191832a005c0c850618efe4182375c4bb0a051b9e090815e8c831bac32086e6a22b0a8c889c91b10cf23f443351118cf21a92887c671044d44362ac85d8a217027c06b5077869a41da884c4410729441e090818e9fdf3fbc16b504ba0960ec2882c89311e1440e334901ea20342dc35450ff8cf643f602b90fb8d4a43e63ff88e6842707ec015829d042543de0908164a1eb05741b850f3813e03ea878c6130bb143be04f80daa1db0c9c84bc3e3212e244a870c14d21c143ae1018699048d43a62de85c10a01439e1ea845ea1cb24b4448c3e311322242871c3871103249c4868880a1c317e47f150b7a16e239a0eec1c903b9437e1ea845681b3027c06c50dd839a072406c50db8a7a1d4286cc205050a007a86bca6314c207a453b50a9809642a286ac37f0469434e0798118a1a3012c01390a8a19f204c3ffc7ff11364322866c0190ca5432e34390c988c611ea863c46300ae11f247fc8f911fd43161f583fd0569430e10186950ca5430611a90bf9fe2204a85ec1270af2151a85dc4ff0bb142e613182b4a16f1ffc44d847aa16b01d4426c84d12222052859c90510e142c635190af846642b67f888e6916f235445b50ab921e21b2459d08d116542a6231847b00ea226c4878812a14f12442458d72a14b3b341a58e16a147152c850c919117b243445e509f895a427601a8472a1372b6c54881e71551426632987bb0e9e176284bc923111542562148452a127102c3e0509188c611e2847c84b211b243c44d508b9a0e30e40f58b68a11307ec1095087977e2e2c0f58b04a10b016c04b4f6f834e06840d68f6ea107298c0f38a6ca10329d4535817b14c541fe031907a9bdf37bc6ad819b1aad37be0d381a11bdd41f620887c0a0f701ac281474d8f761d342ec50798696196c0168214a0ef07f4029837d046641d61d68855121e2212839c12102c11e363dc86150f1a1f5a838c4150d9e1f12836c61120d941be2ee8620a0db1ee43f8906b887e1f62230cd230fc235320b4c4c10f7a185c38687d907e21b1a0b1c163002205a222fc46107ca117a401c03f08dd20060058803100141a63dc87750fae171c3a8501785fa405a41cc90d1071419e22287daa0cb198c23650638cb6084a830c4430fa9417e2bf8486a0bb19d43534807910a22243ff8807120623b482dc7730c621a9282cc33b0805415e2fb84e6a0ab0ccc1cb5053807e0592443d03d110d414648788e6a09f0a3c19148c78392231a826c12103251f6e3dc87daa09723b4824c8f91111411e1008041003d138633484e108e941162fb85d8a0874104352482f922220ba47bc90f11ed37966f38de50bb1410681e88e8a07f19c40208470a07b2444426449d8b021274243503b824200f41b58164814b073405248c78bb20fb40ef4843918e210a81cc219003d40de00d8196a06b080c123503382420632818c28305f60ba2817c42303b540b60ad814d003d076e2fc81daa0470724811502b8f72185c38b87d8a053080c34d8246a04f107422e4825920a2092810c1c9204120c647c883091eb241447a48c192462302431c91710c5231e4918912918b2374463480d901a2312812c8c711ba220a811c5fb204310740ee483f8bf620fa3eac7b90fa9407e36086e2a02b0c0c80a501d90f2243448c501b85060b9280cc9211225405e20d8456a02b0f4c22b501387923f92808c205040e100a807c28305753fe62138ff89077245c41d500da006114a805c217083e0ad24a4c949003d40261938354a00f14e42b950058506107c2015003922a2252800c5470bb13ffe5c58b1d181a3ff621081511fc53fee0ee81d9084205927fcc327070d3fde2f787c29feb19b42394ff390963fc64878854912f24b422988119022225a46fc7ff11be18f27f7c7cf1fdb24a4435c8fd10d521a64918868922b245c48a4feb9246210a7f4c92b108b23744224921924624827f3c3c71fcb106422b483f8392035421181dc901f203c41f41db8392054c0ed4fe38392076a7f0c6c707fa17627efc4c10a01) (ReplayFast.packedGroup 6 0x3ebc8e88f510096473c45088d511de461c89c8074a39f3d4402591cea30f06044138fb70aba00ec8c351d1a3a23eba8e9cfb70cb244028bcc1b322f145960fe918105a2459223dc85f1126228c23d5187830219e4888857d0caa461c7d951d19ea2012c40e88931146473e0c091cd8cf2432282dc8f11216416a8e5c81d106e45228e4c03f003d471e07b801ea2a307f48a851b180d2121a8d7c79b1f7540062f98487002e12ec3079000a2e30604035915b1f4a45747db51418cf6333a413c65922211dc67a8818105de1a7c13a827b0f661e8c3d683c307b23eec7dc8fb70cee19643a486a111ce23bc48788d5104e226c481881b235e3ebc035869b20520b048a08489090e15a42c087710ee63e043e580471f6a13f47b380eb01d205bc0018072a28301ac34d81811f7219dc32c86a111de235440d8079228216048b851af830219dc231848f009611f489b85691f02019c0c9812123233dcc8bac025034e01da8b9c8ef11aa206c03a5105903a4414351511da20a20727d8c71720cd06067d887b50301435685f8072893f01a424f4b4b89f6176244fc0690b0a121a284c7bf1f750d8e029911c83033eb41b18fa50a123ec434681810912227c02f848722ea15a482f849f1f723e0434280530f5246bc7db489f86c63e947d685091f623d4444f80691f020df40d28b4b1f7201243728855121e22141d787af21a92d2e3cf8fb0913f3d441b18fa51f5a3ec4284868d03021224243856922ea2d2c7db889f20be3ee25a5c7a91f61227e02491b08ab311341d743639f623eb43d7836304b63d421b1cfb10a1201ac82f8fb9093e3e041c08fbb008e3ec4284806b0ab2464412a8fab089a01cc1b183ae8a133ec48b9850916963d4402e8fa500b63e041be8faf0d0e010c2318fb10f3e1ea47dc8fb70ada1d243b9889f120d2d2e2848043001a3ebc0c084891f621ed43cf87a90cc6222c2398fad1f723edc7b983730b4216340d5834f238a2d2c7d2856d00ce3e028e2c1ab069e41d2479c91111e514267d887b50a1145ae25d85d88a133eb47d78fb10f3e1ebc3d4916b1ea247141368faa8a0b14142e48508a38b3ec43d48fb70f5e3eec3cf8fb9238e47147d251c7889a1d24341805706fe1b9442f88551126243c48588850ee60eac1d785690ada0d3c0cc8f81220e3dca8e2c25b1f6145ae7db8fbb1f723eb47d8804b22d6222c7b981ab069e47147d59075238e3e9283ac37f20ea1b928e3c2551f6147160d5844d0762222447c881900e5227e47c889f08fd470e4878826a383012c0ce811f223546fe85582f4a37b45bc1bc8191097615e288dc3830ada446c8b7519983fa4662445c6631115240642f875d112624028c1c057230546e63f691b38c2218aa8b4c1e101d5222e2af91688f33248c44583e286c7222447c881883033ec40c083630f6a01ac7d281fd00be3d440348f8100863eb40d2837d0f3246ca8dbc855121e204c03c479980d2017c0358fa51ea23eb402180651ece3e040d290c10d0a3ee43c98fb70f323eec1be91b71f561a047da87250d1a006416091b90eea1a3438691bb8d6a194a8dcc7190d821efc7d951b783fa0b148d9c079217e08ba8d6c43f0fde11728b3c55f213d0d8e7d881810f6a0d8a667c1fd22cd0d8e7d7836300b601746678fa51f5a3e041be84b10f3e46b2667c05b1f02021466743639f5e3d447d6804306c6019c7d2916b035a458a1b1cfad08c6010c7c0879f0f523ee47db86830ada0e0489b874906c546ae1be916ea2c306ec01880968947015c8b0916e830306047a88fb1235609bc7d6868d0946121c12d8fa522ea127c8d951b5a25603a28d9c25b1f4a3eb42b48f8100a61e7c3d48fb91f6e46c634291af8dca1d243b9917b10bd46b61cd8b5383462d4a8d5c1811ea23ec41378faf1f5a1e7c7dc825b1f4a46a602b86e522c3458442f51a781da007a8d2cf731f5a3edc1b9834f1691333e7d6879f0f5216640dd8fb91f6e0dcc7b9856d069e333a8d1c1a91ee5460e8b786e506f2460c7dc51a1a192467e0748829113946762fc81d8a3372a24568841d03ad2c167d68fab08962d6422b8fe7083a2c1437381d11ee5466611982f7215742ac42a4833921e20ca8cbc37d0469461e2728474921300ec8c34363914224243b9435b86c60d6c20151958096458e8b18076a32712ec28346e583fa1b922acc559227145d61bf837d22ea3ee28c8c1a5093e3e028c7c6bf0da1463608f817e893f1a3424f45598d1a394c7288021004a3dcc331849908e211cc27184d7090e1564878449f893e449a8c5c64b003d45562318383226e45bc8aa88a0a313198401d8499230f1394238518589c6135c2ec51838b06064a82fc68b093e417a8c0c67f219145fe3ba8652a2fb18b4854517b9126242a470c91111c218f2484c8d5121145e60d38f72a2e306847c041819f6206048b850d5889e3eea826c1fd00921b9634290d480f71b04372407980f2000403d41b3836641328b8cfb11f5e45ac3cf9170a2ef1a1c85451758b0a3e028b6c28b08050606346849f090e16042bf8f811f72011c8b6881d1036204c44988d5121e242c42e883303023e940fe8685070608d20c0c68d093e121c2bf8fb90b023e040c0838104b23eb20c0c18122e71ed47d641818d1a127c24385811f02011c2bf8fb90ad206940c091730ee6)) (q (ReplayFast.packedGroup 6 0x12248b8906703fa091c0cc86791ca6394435088e711d6243c482885510e244f41198f81058a016c7b3809701fa3d7c22882f905363ecc334847308e2156c8de49098cd22422880c2471f5a440424491a3036600d47d681990abe11cc23786450cd2459c8bc5101a0ce3eb41238faf22b2468a833c24703663e94101805d20ce122412b8fad234606cc0cc8035012e157c239846f0cd241cc8bc5067a0ce3dcc0c08faf0cf2118c8a49100a2f3068c7c050679f4a419c8bc517ba0ce3e928bcc24703523eb28b8c1b3030219648a58fb6a16f224c42f489b83fa118c42a889b046a11f41bc85098ad2064a23dc09901cd091e23d8faf0366157c84f86691f66452c7db82471f5a1ecc2844247830219e485b84890abe200c0d9914b1f6e427c322863f0cd2091c7d281bb22ce3e048a4913b232d459e018805b20e6025a123d149036606ec018818100ba025c12b82531f5a3eac35088e711d623b4487890511f2240c438888920e63e048af82c1048e0de48a383af1f7211348d75073824241cc00f80cd0bf612fc2735159a29206cc0dd81810cf21a94473890f10aa465c7c0805b0242460a8a7c2531f5545260d9865522cd42be0fe905d058e42ba88dc2691f5542b625d84e6906f1d242b68383106d11ee0c08faf2252122423d90ad1f4a3dcc33c91491f02047c88d91d8a29306cc01a81bf00b6025c0d982691f5606048a58fb70cb200d40df81fd1ee61a7c72887b307aa3eec35088e7121e215411982c51ece03f47af845103a22d8c5818745233a13840ec50b183fa0b1c8585129a16e3eba893c679229d42de0c0867908c6474c8a581b2a15b11ec833c2570365412e30a90669ea319e487c447b9f5a3dcc0c081b308f6452c7db834f121606dc7c08f5122ba3e927a8c1811f5a3ebc33c81b30302452c7db865904a63eac2258f50a00323e447686a0906f05fc3b9917b106d242e7b98fad036606048a58fb7069e0dcc01a84890d3e39444858fa522ba3e04139805b012e04247af81d115fe46740ec85fb08dd242e0c08fad03663ebc8a58fb70cb219e41298fab12163ee43cd8fbb089a3d4682586a0921706cc0c082531f563eb48a5869f0ed61edc2258b470fea2d3a3b8c6e50c6342b4352447b836611ec7c081b70366452c25691a488f73eb47b98faf036618c47d2805d1f5e11ec0d98f731f5a18c47d28253095a3eb47d5844b234a2d643d3845e8c6306048aa915d1f721e547db447b9f5a06047d7867908c606cc31882531f4a11ec8cb4631836602540478fad03023ebc34f8fab04e6112c31887711ece078454f47718366023c87982e11f6a060433c8463216e4172318cf731ca23d7c0e8919a86ef12ec28041b39ea206040d98489091e3ebc1bb80430092011c7d28f8107231a6c89343779ea206040d9848f1f5e12243b88fab1ca639441bb8631037a157c01f880308e6190c31f866d1f6e242c2b4857f0b023ee47c0867722b21d243b98391120d242e80085a88c630ddc7a881810366123c7d784890ee23eac31881b90b0201a412884871f4a19cc485885f112623c43d68fb70cb21a82485c069090e07f43398235106b0de40c846319ea23dcc0128377030206cc2478faf0ee23eac7c0811f033a18c42b4857f1f7245640bf8835072323e442d911f072118c61bb81811ea206cc2478faf0f463ee4485806b0c61242e0c08f510366123c7d7837709121e8c7dc84870d3618c67d290d522790dde7a881810366123c7d784890c62157c01f84730c7e0ddc7c088858b0246c21bbcf51030206cc318855f091200fc239866d1f6e200c2478faf1f5a394c72881a506ee15a42bd857f0aea3ee433b83810e921dcc481890b121e224c442883709760eb40bf85d9067e04742fd816686ef3d447d681a5030206cc318855f091200fc239863f091e3ebc243806500d63d9c7d2867b232e2154487881303c201cc00283768c6306cc2448f510302123c7d78fad1ee606ac318858100d2121c894863f0d2e1a6c7dc8fa520ea471419f8fb7228b15743b446319f5a3d447b981ab036606042478faf1f02047c8a285690afe3ee433b838102fe20d441b88f9112623b448587730c621a828a2c1b3091206047a8848f1f5e3eb47b981ab1f0245c434f84870d3609da886c8d91177245c45d505b840609da40dc8d5103601e22b2c565221906ce3b88fab1ea206048c381b30ad215fc2c08fb91f0245147d6915920b6224c40e8837229145661c18390a29306848a451458702069482d88932395416e33b905a83671dc47d58f51228a06cc024839184a23e920d9d145230e3d440c091db1f0245641c88fb90cee4644034818103660de41c78fa503fa477411a4391a2b2461c8ed8f8100d245147a8839122f247428acd18723b63e0403491450372060440e881b23ae224c46a8fa511e221740fe867b046a0de40c980110d4a125c32a865922b23eda8eec85f112623c435286590f5a3eda8edcf5123b606848e851dba28a060440d88d510ba475c7d2913d23b31e8c7dc51d7a28a1dc41288faaa28b3eb48a28f51035a474603c8f50a28b461c7a89145008601248eb5145a30e206c46a885d228a01a48e88fb90dca475e24b8fa523ab1a6c24351d18d2e125c44f51cf83fa08d28a2c81b11aa21748c381811f02465c8a28fa4a32f07f433d9196a30f) (ReplayFast.packedGroup 6 0xe6c7d08fd71f7a233c32d8857207a2d4c2458fd3216e157c7ed846f069a13748efc21500563d8a5a9c37d16a5476e12a8fd6a38b09b47eb91db04a63f048ef848909363f448aa91c4a3c33fcc8cb51df84d23f341368fd700b2040c1298fc123b300d48ec51dd906221428edc67b23a1476604b8199036e06ec8a58fa11efe45747ed51d782a210842fd8fe2a3a713c47e851d184a63f028e5c4dd0a69471612f8fbd237b196c35251b189fa3f628cfc38f233e0e428d7c4890922245c7eb487f90fe0e1a8d5c68700ae0b1c80051a58dba1cfa170c2e123471a5481a519f846e06420bec11f033e05f28cec3bd08ad466e26286e0a3230a9443383e2a30f014458282cb233d460e199836c85170a2c3295147a28e43228c0c5cd0bae140a8bdc2cb0de945e62b38474a2e311dc28246c58d8a45be050828ca2d301348b448b38bf644a2288c889116614428b3c443080545962718474a2b3014c8cb515591ce454e8468888a29f1224353514d8d821d2a8a4c8ef0d4d414682886a6a28f22cc28951418cb21a9289bcff1239d44d62af847281d70784075502983ee30da075d02901d544b616282bea25310747f14ae186fa128a565cacb02f62b82890c203003d446e2878c42a21f0ce409450db8bf60762354d1c301cd1a9e354862d0d4d432e33490aca16f159c7fa50b19c9a393c2ec507580b6063a835c04f2281418e33d8232a0a322dc477502b8d26121a814d12b045d405e0288fb0a0033ebc4444ffb8cd211c20c0c67903013fe635a879f0f523fde3a886529f5b3eb45b44fe18172007a7dcc7f908bd3ede2fa842103b93ed62fa81d89f63222434382c51f5f228c85b8232830306048644fad96b23eae3fa845e9f4b195c3504f818c3e11827b9c60f0dd53d9e5b08b2503ce2c32491c7a508bd245e346848692230384400490f8cf644b2486c0492241241e2479134920b07247fd48fd8cf642c23b8c67b0ee123e633f916491cb012483a48e38f7a3f821b4c1bd06d12376022914091b701248e248d58092333a469c05722a923462319136919f015c8d548cd83f6418a108c1fb0421083e0fd820e842b07ec10a41d3838a074a44cc3a31ff1078e0e381e2845f07f4117447d88c611f2119c1fd046508c60fe823088ff118c23f409d91320272423c899108d210644c884090eb237443a48bf91ba236a458c8dd117d224e46e88b09017224c405482d912620b240ec893103912e646a84b89013235440448a191aa2282415c8d5105522be47e88ae90f3243443c481f922e207a402c917100922ae48b88aa911b248c446487d924621f2198c8f90661232e47c8906916b241445a4849920a2122411c91110451ff648787fc8c7b239431e48a791c618f22ddc8cf0b75223e46885ba911b232c2dd487591a616ea40fc8cd0b7512e645384b887c7223c1f14805911a0f8a198c8750661027640f809c8017201400547fd8ffa002a404c8090015202e405800a9ebf19343714e5183924672582c0512301242e02b916e9207080488748f18f76436a109c65d0425227e3dc902a9113015c865485f887a405a403c7b920d51276034849c8253072c09447518f761d42146c20505191f4e3dc87d28faf1ee43eb47d98f721f620ebc1c903ad07660e481d883bf07240ef42278402089a363c7bd0d8d1e3620b8ff688f3185c7d8439d8d2e227a1c9c4430f190e460359028857f07f48da8232848f137423841b387ee0fc41cb41819142235447786a6801f003c25681b2801f0e4c2b48391001e3ebc12380571f4a080c0288f6703660afc02d818122e20e7401a809701de007c09082571ee60e440078fad0352242a1cec67908c6454c23c4393857e003c7d7824700ae3e941c881b300b601447b38191071e3eb41c98253073a022407e8f5f220e3dcc0d4890b16090e760d982bf0722016c01a8096872306cc0db82be801f201c0d982bf00b60e4415f858103023e9433d81fd100e06cc15f805b090e1a4c7da9171036e003c7d6826903223eac1bc82c7227608c2007c1b3057e06dc8b8880700b6121c3498fb5073a3ee40c08fa50cf607f41bf88891ece217c11882c1058e3eac0818097001e03ea444c1810cf6013c89d86e48c6318bc37a42358cf607f43188234857f41447d681b311e23e040c082bf00aa01347d78f6704a63eac27e8fb50cea3edc8b8889b1f721a8447388ed121e23e448188891ca13ede7c082bf00aa3ebc478869b036601747db848720a23eb41c0857f1f713ede7c082bf00aa3ebc403c4a103650afe8288fad036623c402e8f810302091c403869b0912121c2b4917111363ee433b838122963edc3a487732002241a15cc2b907d20afa880c5c10a0d419e385873ea0a306cc12b88f19f0223c47d24fbb820603ea478c1b300a6091c0c0867b11363ee41c1911f10bf217c44988f122e21a840c04e53813203a2403cf811ca6201a7d9c0f5022d394e0d9824711363ee48b8818122f619dc318913c900f06040d9824711363ee433b91711f023eb43b88fa5229e06cc250805f0d36121c2b4889b1f720e040c0867722e21a9440388e7121e240c728d1471f6e06cc44d8fb907021e9c7dd844d229a0eba44dc4a10afe0e72438c5bd0b82140a42ac6791136414488842478366440488d91010f463ee43d98fbb036606047d79129006a))) (q (q (ReplayFast.packedGroup 6 0xbd25a5d1071f9201347ae888b1efe0094842807316961bda8a8c24f1f792d2e40b88b5102a40f42788fd300ca3c9479186630932245c27b8513098a419481f84b10a763ef401d85631ec63f6c32f885091ff13dc5a548218d02454237bd1071f923f640268f5d1eda1bdc7e688211fe2477c12c8fc090431bdc7e691e3009a3d748838fc9008a3f64409882100ea01cc47f8f630132479c7bf90851fa219fc12c912d1f81479e47f8f630912478c331803f04ca11c47de84c5052e02d247fc4af1fa201347ae849f11fd478e0268f5d004e09947de46f7809a3d7437b802522d1477e34088d48df30d348ef46f7a20e3f247ec82cb009a3d7402291e1102e42cc8af46378dee18dc37c51e1809a3d7403981ab22d3222c7bf5107a20e3d8c130826b1f7a3f340268f5d004645a44458f7f069606ac03987a9102a3f6c81e91df8cbe08528eecfdb0f563f328ecc67f23a7008c85444bd897a1b1a8d8c3330731221e44383aca2d301347ae804904aa3f020a0d1dd0281441e1358fcd220e3f6412a8fc10d0201347ae804904c23ef40139169236208cc1688f6d09e23f442579162a36301347ae802721a9465e8988072895f00ec25751699fb201347ae8fd304c209ac12a8fbd1f9a3f04013868122d212242468fd10076198c4458473093e3dfc2a48fa10356047c1a5875d028220c442d51699fb209547e08681009a3d7402482611f7a009c1358fcd220e01dc4098ff10eba3e848a9912f893e3f42827d04f041d441e02681ad1eb943fe340804905a201d485f8232a10b01347ae819d16a7127c7d048ff83423e82258c49908e112be0268f5d091212348f1404d896212bc7e8805f005e01347e681bf0942025c1378fd716a63f2412b8fc10cf623fc07e8f6d20d6452c7ed88591052215c81e804f058a098c7de912d22d2000c7d082150b020d448838f7e895f01347e684af0cf247ca257c04d1f9a47cc258802f009a3f345a98fc911fe421400a805d00b23f047b6906b10ae3fc481e88e70c723f4c257810b04c63ef426e846f01b6157c1478f7f005a2332842c4b1005e01347e681bf16a63f24256809704ae042c07e8fc11fa63db42459016896301347e682571f822d4c7e484b11f42014c1378fd70cf6098c7de8f6300560a5c466884b1fe2333c7b68233058e3f6481e88e911fe13f47e891e10c73122c35144b189623d8a2bcc8b50a2512c60268fcd16a63f24131826f04ae3ef47eb8fc10cb60a5c33d88511096213c81e8ff1216623a48358f6d09623f4c35182f509164762258c4af020a43fc8e940eb836e4212026cb531f9201347e086391fae12c434386811fa23f6424f84fd1f423db4029837d058a03aa258c579096121460158297211115e64288fbd0cbe15e2428c63904ce3f5a258c6391fae01347e084b11f421d7442b903d10a112c631c8fd716a63f240268fc1093e3f4402b84b11eda333c42b903d0c723f5c428d14b11163f6c7bf8267069e3ef40168214896318e47eb8b531f92452c44584b108963f6c7bf8851069e06a48f350ff80ae016c0db8b531f92025c0108033005e3ef47b182972112212c7f8908d12160de487f44b180b606dc31c8fd7096200d48a5888b012e3f6c7bf826701fa0d3c8ef8fbca1ff064441ac56908fd1d76029837d239d18e65a98fc9009a3f0433d86391fa223fc35088e71fe241ac3ae8f6d00a613f47d08fd9036e16041638835046123fe32c85788ebb19ec83582331eda0b1c8d84639809a3f0433d8057229612b47ed86590c72122c7e9875d2276465a3aec0570cf62d4c7e4810502163db47b18099225918e68a58fdb0cb2013487f8fc0809b12b41268fbd009a0d342bcd14b1fb5048e45e85ba809b096c7eb824d1f7a196c091805d1e4a3c8c0268f7f037615e42af90531fa2058c401812523aa17ec25d857b0bb101361268fbd04b63f5c8a58fdb006a196c0fd805d1e4a3c8c01690791096214481e88ff11d21a8431c863b0cea19e43ae8fd91fa21524897902b09fa11bc2ba85811eda13d47d0804d0bb2047c3fe84e323d1048e8a5833f00ba0e847ed824d1f7a0dcc32f84ad0af23f4434d91d50aea15ec2c08122a0834104353412380ba0dcc0dd80311fb63ef432f833f16a63f247928f230abe200c25d85d909c617ec7b1816100560a5c091821506de213c1f290b307320bd416090348af301747de8b531f92096c7eb84ad22c206ec0188f251e46157c23791ef09163f4c08581050a5a135426c8f6305723db42d48579052e3e840d181e1162547be33c911111d2239c81e908d23dd43c60c281288a7714ec87851f384de3f5a8f8c1d114fd47be10a8001219147b61a5907923d7221c1d851e981323d8a8f3d0490761479626e8fd2a3c73f4c3318246a3c313cc7e951d9858e46c47e8416d82da1ff28e8c41b08ae47161f882ba96a72d4c8e85197a3b2465c02d8fa096a72d4c7bf826d04d2097c7eb8fcd1f7a19ec32d907920e740f447486a096a747147b6803103762d4c7e8805f09424584087810904da094c134825f1ec63f5c7e08fcd1f7a013c32d802b216e157c7ed909f08de0d343229073042a47847d04b53a3a247147b68b53021e3f4c02881bb04da09a412f807f1fae3f347de848b0cb62b847d0812110a92d4e0dd803104a63f04256916104d2016c136825f1f9a) (ReplayFast.packedGroup 6 0x442c1a5916883f3073c0f0844b03f144ae12c8fcca21701347ae8027008a01cc40a903d0df23f6c40c90490f4a3f7422683b0a20b01347ae848f0a2e3f422adc8c30add13d62ad8fd1009a3d747b6804509e9414601d846ea087125c89a455b809a3d747b69043004e156a821c679009a3d747ecc48f2151156e7de824b1f9a01347ae80450c5e3ef402086710cf2123c2ad84c51fb211cc25291471fa53f660268f5d0aba157c7ed8f7f125b196401281ab120d156e0268f5d0dea157c7bf8025215113d60008f251e4601ac4968f6300763f6424b91d508de13d42ad853a9fb324b47b184c509ba3f4c28b90510a2524b649685178002013428b8f5c925b01347ae883180461bca40dc65b10a11bd6338804108e91bce27d80748c6b42cc17a462f8cf2123c01385638cb6049a276d1db00023db40268f5d09da158c2bdc491091e3f4c2bac4ef1fa1158e0268f5d008a09247de802700e913b6000804d1eba3db402284ed1fa213ec28bc49109de3f4a27dd131229113b6409908d009a3d7424791cc89d3196c33a904310a10756882817f8046011403a400182fe07547d0804d1eba0004021804900963f047e8811d8b02450a000c11d009a3d740008f6306d3008c03a41d5823a01347ae80011ec6008c023913f02ff04747ec817f03aa3f5a164c55d02830104239413d804619d4093d10500e904760bf8fd7024e3e8409e8fbd0cb6047209ec04d1eba12240bf8fd709223f4c2478fd11e4a3c8c338903f0082135426c84730aae13b42ec412780023d8c0bf8fd7009a3d742488fd3091e3f447ec849d0d3613c47e08f6d00920b4404c91b509ed04760008f63009a3d740118047023a0684039411d809a3d740bf8fd7091e3f442488fd3091200047b180231e4a3c8c40a8813207a3fc410a8127027a0504274811c828313642ad846d100619b47bf83511fb5049e0bf8fd71fb201ac0328126827b01347ae817f1fae123c7e884911fa612247ec91d509e2049e7e084f71ed904762bd85750bb100060bf8fd7009a3d7400084890922123c7e98fd1007613748f1903f08de195431f866d1f7a15242af849d1fb6009c7bf8fa106a2067408f809d82820852000cfd902fe3f5c33a804d1eba02747de865b00021a8c40d88ee800305fc7eb809d1f7a196c7ec8675023a4414000411d83320da47e8804d1eba011c0248fa11f8206b47e68581233d000600080d9809a01d47ae409d800201347ae809d1eda011403a809d1eda3f640bf8fd70cea204c898912b11ee23bc7e486a30c5e45ea04ec09d00720da47e8820100ca027c00f811d01b23dfc000804d1eba3c9479182c91f920ab4877910b039e17ec47f8903024e0cfc7d08047033a01dc09e883110310b260bf84f105de13ea0ead13111de417204ec03906d23f441008065013e007c06f80d91efe00040538fd902fe3f5c33a804d1eba3c94791810101fe3f4c7e481a700f244c447786a30caa19647ed809d008e3e8409388ff09c6158c23a409d9fb205fc7eb8675009a3d747bf81a700f244c447786a30c6a18cc3178817116a204c47b8815023a3c8440086f50a26145c37982c9058612dc30d861f0f9a027449640d98072080400083691fa23f640bf8fd70cea01347ae91651eda027c032801f02423e840238075226223bc06c86a30cb247747ed40d9809a3d7401c83691fa208048b28f6d00ca027c00f81211f42011c0008075102e22d409283691fa23c9479184f111fe3f4c0ea8513098a03628b2c0390002477c8b28fc8a3bf01347ae80451fb205fc7eb8675059601d440b9131216623bc17a86a3051e1964481836b1fb545960268f5d008a000403a912b809a3d74022817f1fae3f644098ff104923f0427bc2d120c500061b48fd102fe3f5c7ec804d1eba3c9479180010042000c01380251f7a3dfc33891e323be13dc7b6916504923f0416880e92256418a8b2c17f09f71cfc24b8ae489ef19c404f8065208e049427b84fb11fe15948b251df86d23f440268f5d004e3ef433891e323be3f4a8f1c4951695477e0bf8fd7004201347ae80271f7a00947bf91dd1fb619641b48fd11fb219d435188eb116a144c2628497207d4776338856706d611d4067822686d300ec1b451af833a01da1b4cfd9009a3d74025817f1fae19d41b490c8a20f157c4014369a20e3f4c0268f5d00963f640bf8fd70cea228c450881d11de46bc03b81ad0342069c7e68fa11efe04841b491411fb546be0268f5d004e3ef48d5c671094a2d2a883c04d1eba012c7ec817f1fae19d433f91072192195432c8025113a3f6c7bf88b50ace144c2628474a20f01347ae8fd902fe3f5c87dc675215119fe33a90fa895f198c2538b4a82ff441c7e48fd9009a3d740bf8fd1009619fc2578f630046222c7bf91ab102a204c81e8ff110423f041278fbd052e2144107865f069647728d5c88b1efe01347ae8f63004642160d380728cff3f640bf8fd1220e3f2433f91ab1f8119fe7ec817f1fa219fc0268f5d049e43447de4b53807e42da5a5c03b048d1bde26888af111d05fe0268f5d02fe011c5a9417fa20e3f247ec86f709e23f4c032868d009a3d747928f2311163dfc012908500e6204c40b8ff1106642cc4108fc1169612248d78569093e15d43318fa111fe047c0bf855b06f211cc81a803b00820b047b18fbd052e)) (q (ReplayFast.packedGroup 6 0x3f3442880270df208547b18fdb06963dfc01b90b68af7048482345758d0e08ca271c6bd01b10ec685a8850859f00040fc804d059e3d7206cc1f9000201347ae80d9059f012c16740d983f200041678fd70cf201347ae848f01b200840128f7f00463d8c86483b11f7a19c40268f5d1fae123c33c88a31142207447784e306ca15ec2af85750de915ee0268f5d033201e2271c3b11f7a19c47eb81f9000201347928f2322823f6c1b58567044e1bd4156857504f2018c2714575844e03540b144e3813e080400f812502921bd427184d7217503660268f5d1fae123c33c90cf01b1158603182e085af196c0138815102640f47f888cd042a418c206827f05ad0ec60268f5d1fae0ec47e88517891e144633c90d087c7009c85a881a876307e427e800085af19ec0249063239e0c9c21782d710d60f8a17bc67b23790b3e27e8fd0859306ac8b141f9859207e47e0804d1eba3db40228f2105ee3d8c445855f1fae0ec47de8027059a01d4244849123ca200a166c65b004e19ec0228815102640f47f888cd042a237483191cf064e103416682cf09eb1e6443082a2876307e47e082c9007e222c7eb867b0abe0bdc7b1804d1eba3db402286710dea410c23984c509ba3f442448fd31112227445190a90a2220a440e800301ce07b403c42f785ee3f5c164803f076242dc7ed8659009a3d747b6809900460114000855f08e611bc33884c51f7a13d440a857b00e913d60268f5d0046208c81e80b30df208540e78fcd067e06f40b143b183f23f040268f5d05ee3f5c33d8f6d091205fc4098ff1008a473c89888ef09ea0ec47e644f583f23f0433d82c9007e0df47d086a50242195432d86591f7a3f6c1b58567044e1bd441f8166876307e47e0804d1eba3db417b8fd70cf605fc4098ff111aa15847e442f791160b22179c4ef09cd0b260fc8fc1009a3d747b680451efe00944248fcd035601cc0be8fa105e607e47e0804d1eba21247e68f7f004a3db402281ab00e6204c7f88ccf1f920b247eb8815207a09847de86f91fb60ec43d2844f1fb90b260268f5d1eda3dfc4248fcd03f23f041648045004a06ac03988131fe2473c6678fc9102a40f483c8fbd05ee3f4c24884fa86471e6448987c085ef19c4020804d1eba009402281ab00e620648248815105e208c0868f6303a2026405880b3051e131417b847507460c8a179c6870cf63f4424f8fd682fb204c4198ff1102a07f43ae837d023e18ec117891102f90b267bf82f3059211240268f5d10923f340d580251eda0114039881920920ec47de82f780820bdc48143b1903241240268f5d03560d2c1d843238a92050a17bc33f07610bce14782c908923dfc0268f5d10923f340d581f91f8200947b6804500e6205c85982f71f920b1417942f7861e0b267bf804d1eba21247e681ab03f23f040128f6d008a0bdc31682c91fa601cc40a8813226240f47f888ef199e08cc7e482c10a2e0c8c14784f5041e3ef228bc001009a3d743928fd709221a9a27ac04d1eba3dfc01281f91f8221247e68f6d008a06ac0398813211a2054411828f055a3d8c04c80b5098a40fc2448889092e3f42164c2f70c6618b47bf804d1eba21247e681ab03f23f0401281fd1eda011427a872b1f920b2403b890d102a0b04411903d06460a3c1078fbd055a085c7b18099016220040978ac6841f0d2c10742c98e563f247bf84f505ee01347ae88491f9a00947b682c91fae441440a881304c240f47f88fbd0aea0d2c160904e8593122432a865b0cb23ef41648fda85ef3dfc0268f5d10923f340d580251eda011403981f91f820bdc7eb867b1efe01347ae88491f9a06ac012913111de145c4838fd08a2f145c35242f785ee3f4c3958fc91efe13d40268f5d10923f340128f6d220a2054409903d1fe244ac1608574a20b01347ae804523c115d60fc8fc1009a3d747b68045000215d4119472b9efe01347ae88491f9a06ac0fc8fc1004a3db4022800100e6204c7f88ccf0aeb1a1c2ba44f580021cac3918fc909ea3f5a17bcf7f009a3d744248fcd035607e47e080251eda011400080731026205c8988ff1216623bc88582f71f921c948828fd685ef07e47e08f6d000241ac1628fd705ee1c842268fdca21701347ae8f7f004a07e47e088491f9a3db402281ab00e6204c7f8910b1fae44d47e482c5225e333a89ad10b1fae01347ae8f7f004a07e47e088491f9a3db402281ab00e6204c7f88815207a44ac1608233225f08bc1be8fa10d0e44ba895c32304c20a3c8448fbca21701347ae8f7f004a07e47e088491f9a3db402281ab00e644c447791058cf61244352484990923dfa819c4a5239521263da8fd709ea3f240fc8fc10cf601347ae80251eda011488280750ac344c447786a50cb609747de41418ce2050227ac1f91f8201347ae80251eda0114000906b10ba44c40398075033a12442478fa11fa63f44349849c89db197c1a88073109a08520fcc4f51fae44ac89a84f51fae01347ae8f6d09da3f24022913f1f7a009c8f08815102e40f442486f91fb640cc7d081a522160cfc1a58f7f0ac207e40b15033809a3d740d6913f1f7a3db42768fc909ea3f5c885834b1efe019c0268f5d004e01148f08815207a1be47ed8819209244d43d28fdd0ab20de4819513f89ea093c7eb513589ea3f5c7b684ed1f92066412c8fcd22a2) (q (ReplayFast.packedGroup 6 0x10f418484569e4305440eb4c33887a30ca420c4131e421d6c420891f18611d3e092874f0a8d3fa60bd87d11fd2078a8d9c7f1236529be2ff8a6f240e1fdc69881ed16d148263cc88610541481e537890d15c948162fa912aa3f30f2c22d490d87aa2432868c77f0fad29be3fa85ff21a207b48fc8a6ea1a31fd48688ae323f30c8487350d18fea43442ff832114de079454f8a88868b0d140e9501da03a0d4a2ffd1f90bfd2a7e2fa91188bff30e42ff8c23153e0c847d551f98bfe0f5461145f18be244628f4c4d10b6a1882882c41d0256075a7ffc41d08b530de0669022986b10f4185845c98670c2480945ff8bfe2a7a618c6cf0bd61f1a60bc5eb20e130362fa91e885230f84148835297d30c9c3ad8f82971714a48ee49c18fce1c2483045ff938230dc0fa8b8b0bfe21ec5f484090b32168461a8c330c0214e42ee8c1718723ffc2de85c10bf630c436790711232246c48e891f117a219c45f88110c4214348ee8bfb04fe0bc484a82a1074208242a5854d0ea61d6c8828c0ca3bb1c2c07a85069fff17740cc8fff235b47bc8d3c75b21453ece15182a505de08240478fad87b21ae413d4c3b8256153260bc9c10fca30da4e0c5a50bfd1836306862a8bff11247e48b1d03ee30dc43d8be91f5a40a461d842d211614cc60b82ef05e22fec7d98be90a6627042fa80cd186241c448989210fe61ae431587430bfe1bb43e749c19382179c2f58c33186203347da811b022e056c0a6807f234d305e60b85e723f1305e8148c3b085a102460b8421181a0ea42298895122a47bc8fc4c17a05230ec21681c90812138c05380cd18621b3c838891b123e219c40882a308a609f413f83a9074e2fec6068c17060e11043f983331d72100a814c5f50fd218448ee4fad88923f2458e81f7186e17d43ee87e11876422c30885330c5521ee7d6887b089246b47e48fd1163a2f348145203917a153a8cfc4c3233d48061219108a3ff202445351fd8db61b5432951fb810e046a8f0c42d0f9946b68f091aca3d31fcc88c51e19f5a2a7c18c8c38a35b21ec7d68c390b4a30dc0fa8b8b153e4546065808f22a121ee7d68c23235a2e2c43d8c3703e6478458e519d8876467243dcfad235a2e2c611841b0bde47a418a87f7077e117c22e8c1707420f2c1f88c0d064e21ec8fcc59b186547d607a82e2a3d33eb454f51ad9f5a308c20d91e90bb617d42fc8a9f062a032c61c81d7186e30cc61191ad18761f7c30191f7181a47bc48e88bf23ea18828fbc7f5209d47d661b87df18662a7c09589c10a1a046c08b803100b203bc00f814b181a47ce208875b0f86246445e8554a3df10443ad87c2a3d33eb420d8849153d479e4438572a3cb0eec22b51e187ae0c3c22f87f51871477e10b833506d9450e1f787a720f93f3618b91ac9f5b3f347d6914316b2477c211883f205e2b44065880303ad477e2d28bbea3bb149c31551db8e0e1f628dac0c72369450e8a18fad177e16947e451cb842e0db28dac0bb003d467e07780a4a2f7172427351698cd211ca43ac8751239450e7e69143179a16947e85143907e108c0f781e722862d9c0eb902f100545960b5839aa2c7114c80187c4910322043e65149819e046a7c1c4111f061f0a897c709088a0b9403182e8979b108c5e64fc18a7e04a25e6c5f510912efe7e08bbf03de2f32885cae303d22a2283ec15106e13d4e20d82fd1ea53eb67d6912f1f5a442c20d87dd07ae1fd45728d31062a07a422b8bcf07e210ec0ed80cb05760ad46778d2d03ae1b24104812b02a2334c19384110eb6452483e51518a52046a8a4c91910f20d5a8a3c0cb03ad450e5e680cb15c544fe18b87f5226b0f5c22f512f87ae117c18b831515c93e862f78fa0a257149c88b510b9f5a1fdc1eb830f08bd44160958372a1cb055c1b850b9810609ea7d6cfcd1f5a2da285bc3f120153f5e2fa8fd69f5b3f347d64fdb8fea11727e9c91d117e18827d6c31708920f547d64fcd833207ac0f281ed1f9a3f6c7e98315216e43945e680cb1f560c543fa845d07e20c5429490b8a1cb0c54868c3d51f7142e685c811aa1771b7406782baa16f34c418a90b58fee439a843c7f7209f0f2c22f4fd39f923f4c2fa8d049fcb10fc7eec7eb08b93f6e0f28a8903da2b8c2fa81eb15a22b947ebc7f922313f4e7e68fc910922b447e8ca9f03d629ba7e6c41b08463f268438fc903e2079c58e4fc996b207946114fc183d2079c6824fbda2260a827b1c76f064e3d8a1dfc43b077e116a7d0c32710f710443ad813b06aa21ec43c880f1232074c3e380a70d920aea7c1d01d06a93dfe0ae8fe29edb22f42a54f63a1ca1f427aec3091ea710f422e4f438bea44a2792c76f0f993c8620685e5015e333e09d81d292230f4c486c31b08bd221e462892a9093032c0ee472b856a0a1c3704725807e3fea32ac43b07663f92319c23705c518b62fa902089c717d40ee42cf88760ef422d41f983f20b3c02b80551e850b3e0fc8f5300a63d1a0fcc0470092012c7c140d98df20d34443404d808a01ca000c4e301b207e4000804d1eba3c9479184ff09f20b3c0108027004a3ef47bf86650aca11ca167c62d000207e427e8fd1009a3d742798fd3091a0b3c03a462d800207e427184fd1fa201347ae84f31fa6123416780d9102a204c81e908d111243247e0862d04aa093c12c8fc91f7a) (ReplayFast.packedGroup 6 0xfac1fe82bb03960fcc0e682f30ffe27ac89082e493d734140e581cd1a5234bc4f58f19058e448473f49eb9a5227ac0e581cd09963ecc6998ef9058e448473b4fb3839607348908d309a67072c0e680fb0a5227c400f4d2f9a52072c0e68db9058e44846ce4d059a6634146da47ff85e608841f583fd0576175c0e583f30b8a0734273801f04060b946978d311a5234cc3ff8db49a670a5c14d8e589a6334c416582c51d0534c62eb85cd0b8a174c6e782c71bc934be0e68d2e85e708841f583fd0576175c0e583f30b8a07347528da11d523914179829d09ce007c10182e51cda34a41688dd31a5f147c07d422187d60ff415d85d7039617140e682211d4a36847d68e45053a0bcc2738d31003d0bce722829d039607344f584cb1d3a007c101864508e212a425382748443072c0e6904707e60fac1fe82bb1a5e08841718d33039607343ff82f3003d1ffe6ce8d911b320b1414c8d2885e70fac1fe82bb1a660bcc14d893b0a5227c2179c2211a5e19142eb85cd05e6140a110cd3307d60ff415d8d2f0bae171427984e709fa13cc0e581cd04420a6c4f584cb208e39dc76b801f001e1a1c02b8645042611c442584890ffd08860e581cd1f5a366414c801f0ca21914325864f13e211c43858221012603ea7d6c1cb039a411a4f5c1cb039a27ac00f4d3387d60ff415d8d2f0396073473f801f040219141798edf0d0e36d41008e59052e00ac3228d3308e2122449d90a9012635f2699cdb50402396414b85d70b8a139c698c51f12750bce2eb85c51a620bcc2384d318936126413a4d2f839607348904d2b8cf242a2694c1cb039a276400f4d0585323662110c6bb04ea080400f82210ca5340636986d90ca533b60fa81f714c133461b58d0299530a241744c7f8c02180c6904b6781a6077a571c30716cd17fe28e919287a7180c3028c2e86af2a1c0f48a9c80f71c7c03d42eb8bfe0bac1ab83d315c52d9e11b82e689c7108405384e286af17fc5b382eb1fa20f4c7e4887b240a0d5a5dfc5e70eb61f1c850854e96cf0f4c2ff82eb10f60d5c7e485f515a244ac2ff83d305d62b8e43d83570fe60f4c175908a946b01fc18281188aef15dc2ec454f8a72153a43dc1ed03de2d621abcd0503d62d9a175c3d30bfe21ec2d28bbf05d607bc63f8ae306ae34c451a8cff018a340c51bc08f063e3eb251ac753081210840a88f211fc6029c06685bd0b8234a43678c311236219c31e852923ba32a21abc2eb03de2efc1ab8d3094671dfc221882d8c2e1f5a25ac15106e50d5e0f78c7f08122b8c7d980a7019a34a425a86cf1862246c433863d19520d5c3acc5bd0b822e2a1abc1ef15c6029c05c80c5096a033469487591fc60d5c0a88cd08eb307bc57180a7019a34a425a86cf081230c448d88670c7a32a41f283e9244918f620482f122850d5e2048c311236219c48c88790d9e28d47f1812b028a0d5c00f820900fa0c7c6808ced0746402225ac1ef15c6033469480c5017212d42d08d2a896b1b3c2f5840903de2b8c51a8a37146610ac0e3875b0eaa1d64668842102a20f441b88fe306e60c941f783350b7a082400f804300fa07040b581891a5e182429c8d3320e2244c7f588c1111a1e640f185730ae212dc25a827f01d21a0c416863c9a6710243ee84510fc24824699827f0fb21c246544fb395c633fe2948c7085d72efc56882eb19fe03346838d098a5e31c6047831f02350bae63884150d9e0baa681c66f044d34061e0823d04e10d5e15283e106ad330e2db854c943f184c242850a8e2f1c5c1734537888a13463be86150fad0bae6828ad118e22efc7d98d070a6e0c34268850d01ea023c08c42e785d60fc417344d18bbe18140e384d120e21f743ef81951a1113462ef89131236223445784d1014e172468092190fba1f7c6848709088a14e43ec86151a0517260a98e508a6f32742ef86050a5214dc8388c31243a17242e083e51fc6076c0a88d010eb6330a29bc52904fe10d450f81c712263fac44687990a6e0c9418f808f0232046c06f80f301de03140f1801f02d6051409445c98fba1f7c90e8d090b92476a790c4211e413ece5688bbf0966488c68081531ca2029c0ed83e907ca34146388d070bbe14a490e90711236219c7d98c9d244b03d4385830d05d1488e2db84b31a0a177c568860518e22efc6838529243a41c448c891b117a219c90c854b0a9a131c3a9875b0256330c1e8842106e63f8c10485bd054a477413f8c9ca4431f9c3be889ea43f1df423c4fb384fe3eca90ec7dd0fbe342430b8707113e1404283877b0efa019424352198bbe3f4c838514384fe0a8a885c7091a6906ce11b81b305c943b63ee912a9a6b11143ec4cab8bea3ff2537c0cd03b10f4e43d85ff14de0f4c6559217190132ae1e98cab242e16941e98d3119a607a420c8ae5179e0c6c4889143202532ae65587f707a634d2655c3d319561f7469ac91108be0c745724caba432442c1e98cab1a5a2b9469a831b087e115a696c3d3242d32ae90c910b03d20f4c0e38439242e40542068ae5179e32ac18d81db04fe46746968cef0bc243b48f7510b83d210748858bcf24371fd4488521987a634c490bc31d1f55405621e9014a42b0f5c7ff4fe98c1610e43b78fe8a42710641e4845aa407480c48c521183160e62907c4390c161f3a906c3410f31482e26180a4a40f))))) (q (q (q (ReplayFast.packedGroup 6 0x84109884f10a6209489887231d4218d474e84cb092202d400480748c6b3a84722821310a644c46b3865d093a3a5c025848f00e9127624e86348cbb3a847228213207a23a432e86730d411c8e75287a90f5e3ab43df8eb68c6b1c447114071844201c40108041006a00fc6828e591afa383431a87111c6a1c8c78388cd10963fc43a3807900e6123c0248edf023a39fa3a3c1cb033206ac892818f1d8a0de42c0838f1dbe242c73f472380421c4471a849f1dbe012c8424711808e067403946359b6a205481e90891036083c32f8f071d8a1eac78e41d5813202d2038c3eb07fa0aec11081d510e60a6c2eb85c5006a01c42738d750ab3132c31a407187d60ff415d822100e2075401a88730536072401f8d5703a229fc279811083ab01c40ea87111b52072c0e684ef208e07543888da900de01c4110802107d60ff415d81c91a0a366432e8559109e214c859913105f213f46c88115009a07c453f471183aa088401081271b621ea43d78dbd0f7e370a317c7a91b79156668290891b310756038822100421564317871103aa049c2798dde824f012c32b848f0cf2049a0eac04b08c60a6c010809903aa010401f8e551c1207ec109884b109e214c3fe8825226202c4096807283ab195c247867903a91c4601084ef05363b6c388881510ae21bc17a82c1007e38042798dd720d60134739819d03561a5481a8e29071e3aea388c5d7039617342e285d3039a40f41099047216118be2ac829b00de01c4110802107d60ff415d85d70b8a139c317871109963bc476b8041001e07ec40d884b10a644c427e81151bb60114391804c8e23175c2e284e7053601bc1f583fd057618d233ec49109fa3b6a317c5d70b8a139c2ac829b00de08841f583fd057618bc31ac11b156518be02584cb1de20104317800e8ab30a6c038822100420fac1fe82bb0bae07242e283f90ab208240fd865d10a2212c42991310f521c44273863508c6012c1d88073091a3bf401f83751c0a0d445cc8c63015604b43fe46358bae171427387a90cba21444299131109e209442581fb053601bc01083eb07fa0aec33e80730e46045427e86351dce1c843df8eec8e4700840e48ab314fe24f426580ab007e1ff40968e048cfb002402280b5099619f2388c55900e20884277872307d61ea432e885110a644c414d802107fa0aec31a804b00e61c4401f8e150f6a06ac76547118e461efc3da83eb04120fe41b787470f5e3b4a31ac3eb05360ff415d83f30f5e1ed477684590c6a3aea33ecddb09fa3b5a31ac44d18f515660e581cd0ab2411c03782710f56397c3df87b11cd1156603886890442004c1fc85d3049e3fe431a80710d1208841f583fd0576156438890348ab30de446f8819209200fc6f9867d075a15641a78e690f4a397a31ac24f04b23922038c0710582088431a87ff10e700d46a74833a07a21ba3ffc29b05ea21bc81e82130f17010401a8d5e8c6b0ff41f9807105ca0ba4160822100423eb4682878b0cba422431a884e8f1700842eb85cd0b8a174c6828d9905ea21bc4398823226200fc6f9867d00e6002402580b52162132c278800e8cfb072c0cc81ab033a392470e838f031901c611083eb07fa0aec7d68d0513d634bc0388d5f0cfa1ffc721467d9f5a34bc038867d1abe0fac1fe82bb044227ac68280210f1640d441982591c92237c40b90b308960be246fc0210bae17342e285d311be01d402580472162127c70e48df9a0a00842eb85cd0b8a174c24488df009a01cc6e6804b008e42c470e84f123aa062c273800f09962cd246fc1ab11bd20ce0108d5f04f639541c78e1d008e20cc039819d11bf00fc6f948338cea195c35f85d70b9a17142e98815102e44c447990b311de1b4469486a309963734247800f09e242c23c5c6730d361a3c7268e550096195c247812680e3197433e8d2f07d60ff415d82211f5a27ac35f8d0503920734109884f11ea42cc3688d29099601c46ba8d53007e03ec4198d5680e319f41f583fd057608847d689eb0d7e341432e8213109e23d436884cb216634a44298d2f05ea0be416388df03f63414110802100260fac1fe82bb0bae07242e6803f13be381428083910f162e840558071091212642748ef080e327cc0e48ba1226232048ea8b2d167204b40388808965b06640c58073008e38b23c5c69b1c0a17142e685d70ba6238c1f583f307f21cfc12c86630d76245c75f836d0ca60d2c0d5878b24222cb24efc3eb07fa0aec0e689df18d214a407d4c6987d60ff415d81c91b8e04448f849df83922e840f38bf291bf07240e68dcf1cee00fc07d8df7106714a40e88ba08cfb34bc1f583fd057608847d689eb1a0a17142e685d70ba6238c0108d991a9e1974844884b1fe219f46ce8049104119f635f8d990cba0084844903d11d2212c4198d331b621a3c12c867d20691d1e1a68c668cfb36946cc81fb00260fac1fc803f0cc6364c1b6865306961d1c4ef8c5b11be19f43788dc10f1231a2699c6750d4612242478da9007e04748ea83911b26365c2b48379008e06748c64d2f806a0882694c2cb05e927ae6828e5d1b7200842eb85c50426214c8988035007e36047088b9d09ce3be426589ea973b175c2e685c50ba6069c02680731bca012c2788ee293d707240e88b9c8fff0b1c340804905e70bd485582328443072c0e690470442) (ReplayFast.packedGroup 6 0x39541f583f90912143c8ea846d0aba1624787837506a2319205bcdb1039a072c8238e55052e080c00f803f1c12008408e8e310e22205441181d1016d18be097800907fa0fac330862f0d821c6c12782b50dc51c963c283988c6306ac1a58b488c5f02d40388009025e0fac1fe81cd0396411c15a86310406007c01f80210e4a36646c9849f1b2e011c0ce84ed0c5d1c962e685d70a0e1c941c8825907e60fe482f849f07311c9624c91d5039a072c82380f50f16397439282970b3229923c5c2c1039a072c101801f007e411c01081c90b9a0fcc3c582971be6417c24f87db1cc63874023811f10161f2c3d78e689017257431b8a9312b623ec054880a8f171ae455b4631839a072c101801f007e411c0108d4f0f160a5c6ab83eb07f209646b5836d041e0d2c4278c6721661cb417c844d1b1904be05a81cb039a04bc6a78d6310a236041638681208e357c015829705ea21bc436903d11ee18c484449fd80ea42fc410412f825e367405a89fd0396073482388511116127c1708db91b26365c0ce80aa825f27f40e581cd0046411c0978e431116127c6fb8e1f008e067427687a91d0d04be4fe885100460124097872520be127c0398f2d1c72204c3428383226d21461f583fd039a072c82382b513fa01c405a800907e61c6c27e811505c609c41ea89d68e4b222c24f8e11033a38e2097c3fd039a01c42eb85cd07e61bb417287250a0d02ae02490d5104101c6055804d00e202d46d8812f1e160ff40e583eb07e6073427882e91bbe0b2c82382b51caa0a5c0888aac8157013403880ab1db513a60e581c9007a0d940de815e815701340388d791502080c05a8db100120ff40e583eb039a19a482384db003e0ad401f80ab025b129427440ab9c12395414b81fb0096118c01183eb03920fe478783750cbe0d44276885118c62e64096884b01561ff2540c07113fb072c0e6904704e901c60e681cb07d60ff403889fb856a080481c407180e200224f5cc79173607a45f349db8896114476949d7957a2b6c1788ab6927b0ee41b842e1804e008c6cc412f801204bc03d416d807a3342097c3eb07fa3eb415a40b18d7a0baa026c00907fa072c1f581cd0162013482382b500f5013600480b10d820b8405a83fd03960fac0e68669208e0ad40268d4f1abe35d414b802b1036122c4278d71104a13f46a981d5098a1ba2026c3eb07fa07340e582e1208e0ad40588489016a12442478dad2272003c76b81fb052e206c27e902b1096214c08a8ddb0b0244c449e8a9501320114716816d009902c60e581cd208e02c417080b5039a04bc6a78d811abe0a5c40d884f216634a417a8d5305821c9608d80fa825f072c0e68491091e36b489c8ef9001e3b5c14b881b109e214c859913105ea0b1c73b8203023a007c716803f0e223812058c2e1091202d400483fd07d63eb415a8dcf091e02c46cc8da9004e19a426d872508da13c46c9855d1b2236f402284ed033206744f540b1804634bc0588e5d1036136c39288531c2244c45ce40b189e20fac1fc86691032136c01f846d0aba0dd40588df31b8e0a5c40d88331a5102c61fe83f309e20ba401181c901620a5c6e68099008a0b2c4eb80af192204bc0998b2c93af2a042948bac825f02bc09789fb13fa2002058c0231b92208c81e881b1b9a026402282cb0162275c4ed8c5b025e20026e4c023102a21bc3888d2905ea372408e8d309a5f175c2e685c50ba642c46978ee29b9f3eb405a8d4f1b02357c697c6750cb641cc40d4b2d902a01ca03dc66900f513a62ae846c85c302d45968d2f0046370c7d68d2b0d3e175c2e685c50ba642c41f184e9009201140238ee31ce6375c71482e1071e09ea6e1c49705d534ce32686e89a5f34bc7d68d99004e13ec03c80750332011c4f5c9eb1b2d34be0e581cd208e366428b8da89a0b175c2e6850091fb015c47e4c698132461a59ac05123412cb66a780b5039607348238b2d1abd01ee26d807a965b410440d49df93be1a543488e8a93bf3cb434c8e8288fb012c23e48df8402080c13947b189020baa3d5ce9d093b19a43ff40b5816a3a843d58b3511be008400483fd07d6277c24480351ace12442478e9d1d2e010401f84db056a39146fd846d0f62085442991310c6a12724f5c1cb0b02063a4efc7ab006a02d475087ab166a00846b389df00ea27ac5968e92966b196c0208e44965b2cb43d18eb0965b44c44778a7f8cee1a92500c223056927ae40a903d008200fc72290791bf5277e0258049008e3a5c736811d1c45237e334800890e7068403c47ab80121eac40cc669094a1ffe26d84708f63157c2ae8dfb06a23ab23d5c0b51d4207340e5801f0c8a3a7432e87ab0912122c2398e970b1a121a3d5c201040609d43a3c4ad05d502d60e581cd016a007c004820107d60ff415a864f0cc21ae4371472386fe2802345c9cb03ce28a232ec1cb039a462a31ac6470dd102d60048041006a00fc05a847f0d723aa46fd8e4507d617341f983f90f523ab41ba87af0f3e0d4475b87d91d621f2c66d447f80260fe42e982218d823fe20dcc687091a42a205acdfb1ace19cc347868d0d1639b474b8eb10092470471180b50ad209c40dc912506f2242c42e88a108fd02d60e583f307f2063c0cb81b9072d01c639784db0c81002611080711d4a36840208e45053a00fc6fd80351ace)) (q (ReplayFast.packedGroup 6 0x14342eb85c5014e139c2e683f90ba6122424684b108e2419476f88e3001a004c346905f0aba3fda31dc0711afa012401180751026423417585678932222476f4071857e378c28685d70b8a029c27385cd00b2256c00482df00e2140215fc2bf1afa037c28685d70b8a029c27385cd0a0601c602f803500e2126c3228470857f037c28685d7014e173415f856720f601322b3c0df0a1a175c2e685070c763b1415f8023014e072c0e484b1049209540bf8e591e0e205432d903d042a1be483c833f1e3a383401f856702cd18ee12882bf9cfe011404c80a702ea3c64258817f217e0afa258c50d0bae17142738489091a124476f8f070cc612c4832800d0b1a40aa15fc099008a39fc15f8e3503fa008c0bf8815102644c484680e511de22241628edf1d4a1a148e7911f0c763c1c400811f1c1a14342eb85c5014e139c331803f09611a161be822d07063b1400087a11e0e09748de8e58857f39fc022849f02fe204c84688891dbe1a147f891cf06f20afa342c67b0d0a3c1c79184990739127e24684911dbe127c78342bf902642340e588891dbe01a43d8819682eb0b4434082be81cb07f48e18ff1046608bc072863b02ea1ff24adc1cd00b23eec004467d891a19f2405c1e9184904be0e4880b039204ba49dcaa703ca2a3a47dc5ef082e1f12055c1a1015521be750848f1d2d21464bb81e51379202e4058a7d03de2a3a405c1f503ce2a9a396c1cb0392455a2acc48d23b10bce73f8e351dbe3b1477a8687091a4302107c2f30d7201341078d5300c6358c0308d5b05e61cb41328d6b06fa353c6b385591afa0a6c1f583fd05760fe41f9839518dd1cb6026820f1aa6018c17985591afa353c0328d711ac601846ad8d5f04e2084c4258ff112160e0c3d08d888ab30bcc026820f1aa601946b880631ac61a1c0308d5b1a9e359c02183f307f2202c14b8d5f04ca35ac1ca837d0ab2358c6b383fd07e6360417282c72332326c226872d1b191cbe3978500901701341078d5300c6358c6b38043095236042acc2f304420132254c2c7237e2082110c01907f2174c344822085e701341078d5300ca35c40318d630d0e01846ad8d4f1ace00646bc82f3058e36042548d750916234c6c486910ab21b043a58d850fff196487e4559895235d46b38d4f0bae0ff41f585c5057635f4273829b0ab112a6026820f1aa6018c6b18d671a9e0bcc16384f31b010bce6a980631ace35e413c80f31aa6018c6b1804300ca35c4343823310b242cc2548d7d10ae40f440d8d5f0cd601846ad800d03920bcc1478227079a0d946ab81d103362982179cd5300c6358c02180651ae21a1c179420f809a083c6b880691ab6359c0358d63058a0fcc06f83fd05c61ffa254c29b05e9083e06f85d70b9a11dc28184a908c6353c04c804d001a0ff41f583f9041e092c3388819094a11cc8ad82bb0abe0dc4113420f809a019c6ad8d4f1ace010c0068d5f041e355c405888b04f5202e0e581c9037a455a107c02b052e07ec08f87fd1096206c1078d7904b235aa3ffc0df0222078454b44a99ac601346b386871a9e0264021912c8317115c4eb412f86ae2b62027c645003d0136004804d009e0476334803509521ffa027c04d009e080c03840b7878a062c39240b5826e2efa027c04d07fa0fcc0e6804f023a02d417280fb039607240e68089003e26cc4ca808f03ca25aa05ac04f001202d4026885107d60ff415a80b7101604ba0eac5d70b9a17142e98da9052e42c208ec04f016e0fac1fe8851056a013405a800903aa202c02780b5009a21441f583fd056a0734160811d01f507560e682c101f604bc08ec1d5023a390c1638e5c823b0a5c08e41d59b3a0b1c6dc411d80e2023c08e412f8bae17342e285d309fa36a48588edb052e206c42790b305f2114477680710e3a27c2027c3eb07fa214415a804d016a0024437804f1a6218bc097802b052e20ac40d884f104a42cc334803500e224ec0498471098a07540388669203e1c7438389f505f21f846f5482b9bbe0b1473d412f9c860b146e6404f816a21bc1f983fd05c60fac42882b50012175c0e485cd11f6191432789d9132a0a5c0548e431b9a013c28380e9105621740978e4320d6395247dc04d00e3072c0e6807090df01340e581cd00e20fcc1fe82e3016a36746c882c5022e24fa05bc5d70b9a11dc281847707d60ff442882b5016e013405a800910de341440581cb039a00d400f88fb05d6073404980fb0e16256247dc3eb07f2122424591691caa15742af82971e1e38241ba835113b921be23b85d70b9a36746cc886f1b6218bc280486f8916455417b4851809a072c0e682010066007a05bc0b7039607348238dad009a02d41fe81cb07d6073415a800f052e0224047801f023b07244d7899103ca259a05bc1cb039a411c6d6804d016a0ff40e583eb039a0ad40078297127601c601a801e809b01c405b85d70b9a140403880b7016a013408e880b80120ff40e583eb039a27ec317478b8396073482382e08c5f1984360812f8e361b8a08ecdb11af23bc476d804b091a008c0e581cd208e39548be83b0816f01c402680b500120ff40e583eb039a04bc3178db11af23bc43349047056a395414b80b7098a1e2c0e681cb0406007c01f8e09023a125c71891d508da06742c78b328f1713140e681cb0406007c01f8e09208e) (ReplayFast.packedGroup 6 0xa632386e28013002403884a51de900260388ef50012003417580291bc6019402c80611dbe35f471a848f1e0e12bc331888b22b636d42398e0d1e3a02ac0118549023e067472c865f06a20272014c02b1cfe0bac0048043001a01c477a80291c6a016c0348d7d1dbe123c78384af1116456c6da802301561ed406b40ab911612bc1fe83eb07f2098413282bb06e2240a014c009001a01c477a80ab005235f401380231cb236d433882468053002403f8009015600340388ef502ea36d40418029020d02ae004804300e23bd405581751b6a02640f0812d010635f405986a9102504b60388ef502ea36d40e48a7d03a23834004800d0e5902ce0048043001a04b2055c02b001200340388ef500fe02cc055412d80e61c440cc81078e5a3832059c4af048e0434338827481570024021807f1afa068403988132386078423d8db480570bac004804300e23bd4035805d00ce3b7c6be8e35091e3c1c257888b22b636d47068f1d0046067412784ed1cb100260598d7d02fa0024083802b04d23b1404b8199039a072c00f82031cfe02ac783914b22c203ac78e8e0d22ba38d2059c0ab1e0e07340e5802b003e080c73f867b020e05f400480711dea01240598de309e23b7c24781b8816707340e5802b003e080c73f810701563c1c0388ef507fa0fcc06f8949091e3b7c2778f1905da0b4449f402b82fa36d40e681cb208e396401580711dea00d401f8d7d1c1a04b4262846b02623b7c2788de3013201140d381d100e602cc4128816826302ac783817d1b6a00ac0fd8107001207242318679091e012c0dc8de3013205fc5448adf102a04c440041b9839a03ec16082db21923ebc73f412d807e38341fe817d07d607340e59047057a39640838db503920fe4096866d1e3a0dd41a88a83155e02bc561412d839a072c8238e59007e38340be8db5020e01c477a83eb03920fe40968f1d06ea0d440e88a82820f05f40048db501563c1c0388ef50396073408781071afa378c3c58099008a411c72c865b037200fc70681a703a201cc40a8823207a02cc10a84c506a23c74336812c8373072c0e6801f0c8a147c238417d80e23bd41fe81cb07d607240e6817d021a411c01d84dd037105f60388ef502eb00ec26e90dc815701c477a84af00e23bd46da800902fa3b7c27884ef1bc63c6404c80ab1afa011412a81751cfd05f600482551cfe015c0e18d7d0f16222c3da817c838701c40558ef482fb07340e5904701af39647068ec5035601cc40a8813207a3fc437c86e51e3a1e5479140ab87fa0fac0e481cd04ce09b402682b7021600bc06b40718bae173428680ab0a0605f40388db5007602ac6f1825107fa072c1f581c907e60734179805f093639fc00f865d090e191423981c3056e3a9417182d7058a26544d98589011e07940f48b40838701c46da803b02fa126c0e681cb00be007c32284730cba121c084858f012d05f60388db5007602ac6f182511cb2070c6be8027008a0b7c1798e7f04d63b140be8075102a204c166903d1fe23c1c37c86e51e3a1e4c791417d84d63b140388db500760b7c1798e7f1afa02ac6f1804504a239640138491093e3c1c71a866320860694706817d00e509ae6be826b09221ed4783426b80e236d401d82df05e639fc6be82f70156378c02282511cb2009c0e18075059a09ac78342df81560b7a17bc0ab04a201c46da850d07fa0fac15b811905ad0bce0e581cd040601ac00f42df8b9a175c286850283730adc06e40ab837201c46da80ab1d4a03fc28682df00c639fc76f850d01563a940388db501fe0b7c02c8d7d091a094472c802722ed0b7e2eb85cd039a03ec16f8500837301c46da80ab1d4a03fc16b81cd00ca0bec07d40ab84a239640388db507fa072c1f581cd05de0adc16b80fd1afa009c0dc806505e6007c1018e7f05ee127c27e8e3501563c6217bc04904a2396401382eb00ea12648988f0711de0bda179c071007636d20dcc0711b6a072c0e68edf037239fc10180630076007a0dcc0711b6a0ff412883eb05de0adc0dc82d78392073401d80d68373094472c80711b6a03f46be8027037109460e581cd208e0b5c1288e7f07c63b7c1798e3500b612c46be8ea51112228c40e825d00f206b476242f387c614342eb85cd0a0601646be816b04a239fc1f18edf00860b5c28682f311a63c8c43982eb04a239fc1f18edf05ae1a1c4099131211a23bc2b38f070f2e1a8c32c8f1c89630f8c76f82d704a239fc03090171bc50f8e034806500be35f40218de31c6a0b5c1288e7f00e236d401c83e31e0e19ec8608ec504ba3a9416288dd10b22174859913105ea01d4147802512060d9470643e39c6a378c73f83fd07e60fe424c826104ca3a941718ec5072a0b141be8c9685af094473f8fad00860b5c6be848d0922127c76f8f071c6a01944458de31c1a0094132871102fa3b1216bcfad00be3b7c24582671e0d094628685d70b9a41fc12842bf834a01e2128c0711b6a04f601c82010396073400f407180e214342eb85c5014e139c81f859f0de901c60388d7d00460afc0e18e5909623c1c248865b04a239fc024813d00ea0f8c16b42519cb201c46be84b11e0e124415f8de3014e072c0e6820300c600241288ec5035a01e440a903d20f2472470644b1857e378c05384b11cfe0954031804c896318ec33180711afa))) (q (q (ReplayFast.packedGroup 6 0x70c2eb85cd03aa018c28541d5891205fa0e1c489037205fe484804c82fb0024001806d00de05f40dc862f038601320bec06d1a0a00240bf8221000501b6001817d02fe0bcc036804d00ca00241f983fd05c608cc698806f07d60fcc3d787b508b204444ed8ab880db05fc179800300de072c0e681d500ca007c100806c83ab00240bf82f300061a341fe85cd07e60b8c0ea86c10e3608cc38c87af20be1f5a0eac5d70b9a141c004817f05e6000c03781c9039a0752119c0190d1a1984360871b0e3208cc32940b18162000a0dcc0190cc20ff41f986c10e361a2432982330e3206e42798250846717341f983f90ba61dd43eb87a50ea106e62eb85cd03721c620bec00902fa12ac00141b981f2140a0bec17f02fa3a5c0dc82ea8443129c24e41b9891212343d5417d837201946e9817f05e639b4024800300120884754817d05a2216441491891ca636820eac4df01ba070e3da82b304e106e60018009231201320bfc00d00760132080c1f503de2be2074c1e91605039e343900081cb142c1fe83f305ca01340e68d05020203ea036c7b504e1000e004806d0006122448440d7840200e400f4003800601b400481cb03920734334803b09ca11d406e828f0566395401380d71cf6080c179801f1db6010c031806700ea377c7188815102640f48469089160a234432f8f0b1e26277c11940d7804e012403a8815207a422432f855d1e1d000e036803b00da0024272800305e601b4037800903920734022c0dd056609d2001c06d0012000c0228021004e009427281c9039a03741598df30cd2157c23a404581ae00ec69580090392073476b84df0156040406e8dd7051e0acc0228e4d00ea213446640d78076035c40a807500f2012c0248045008e375c7398e290ac20e3c0d68eba81af40f400485d7039217342e285d3039a19a4272847501ba157414782b3119a42c472f804b0cf2196403a911d0c7101ee466908f2191000e036807b0406035c0018d2b1dc619d400481cb039a00ec00f80e50086158a001c2030012072c0e680210006009c07380e5230e03a4031801e81cb175c0e485cd0b8a174c0e680e52161039e0e481cd01cd03a60e481cd01ca373206bc06d001207240e681b9004203a203dc06d001207240e6807b0cf6035c74b817f215203a601380e51c89035e03d867b00da035c77180e902ff008485440e981ae3b8c00481c9039a145c073ce5d01cb0acc27280dc81af19ec02490ae80f701b403780091ce63a0c02585171c8619ac159803904f2089c1b38e870cb219fa036c009009a0394036806301ce01ec06b8d9d1ce6476474140d7809a01b403180e70012039403d80d700c2010c33d80e9004636846d48d9702fe36e447e90c10cb236943cb8dbc81d319ec026804300ea204c7f8906301d20b1c8548e9681d319ec8548ee281af01340218ea11b6239ec785802313f901ee026800d00f6035c0e18eda81af123c06b40e780da13cc026806d00c603940ea80e71db636c473d802322ed039e072806d01d2075400486c1009a010c073867921524324011889d0cd236b445a919b0a25039e072804d0086039a0eac67d1de2123c76b417f9b62365c6ce8dc1091e234a074c0090e3e0134036806100c6039402180e701d2008c01282e11b62365c6ce8d93091e19e486084e91b4903a6026804301ca01b403180090e3e039c0068247038645dc73d40e79db636a476b809980461244379406d81ca013402180090bae17340ea866b00da3b6c74b8dd71b52026406b817f10263fc48e1906b1ce6019c71480e701d20b041658ee30d821a54861823d04d61b0402185d70b9a174c28182550dc2161c28f85191595035e2488ed7091204c2036c04d008601b42478679057a019c8e98679091e364486780d6857b123c0268043048e008c6d08d911f623672123c6791fb101b60268043001a00247508db11bbe008c0e1807510263fc40368e3100ce39ec34388d480db00247508ddf1b62013400681c318d23c2c3608043004601d440991c3211a02640ea866b01ca01bc2eb85cd02d623440368f130d2a430c12382c104aa09ae38f850284ab1b042eb85cd0e321b8428185190f121e1c28f8acb01cd091e004800d0386010c01180751026470c72941d581ca0134021800905c201ec03a8815207a091c0ea425184720b8a0eacedb1d2e07544668e4c848f0b8400480e500f634ac026806f04ea0904033804305c20024072807b00ea204c84680191d4239546d88ddf1c620ec463488d10cbe3c2c7898233a29a3c3a03dd0c5009a0034437807b091e070e40c848d1de101ee76d8da909223b5c03d8d2e837321bc74b8ea121f63aa2072c04d00de01ac072827482fb1a04410823305a2374a072c00901ca05d624a813081cb01bc026806b04f201940348043001a05d46e180e51bbe12446ed40e5891200240be84911c5a36b473b916900460264162855f01ca3814409871082fb36c47188e7b1056008c04c80e5102613a43888e0881af01e40bf80d682eb0134032806b00d200640048e6d1ba63a846d08e231d3a19ec011849121fe05fc754881322621b043498ff111de44f4758874b22823ab2098c4db207d04b601f872c820f00dc08940d78342365a059c2db0a1502ae26f90dc813b420c53040718392435a027c1cb039a013a015c0592301) (ReplayFast.packedGroup 6 0xeec7d54d5f86720bda6adc39704520b5214fc3e106820a7a478c4330ede438c179476386761c3e3af88f086170c2c21e845880731d8c3294037807200dc1b640b181620dd2342c70f0d09355e35d827a9aa7196c10a4d4f802a003406d48d5843a2352698c3070ff534be3678d3a9a5705cc0b78c4e95131aac5444d298512482a682c20504060b92631c84918c51f0688987c099eb3f0c7d4829d1ec1334688982a4998719ac3714c9b8ede1f42648c3330eca1d842e94c698f7a45b2631c2e71952090c00f46f38f761bca62dc03700720dca618c7e118ad20962fd842110492efe2a185d8973b181c3b782f30a7205cc8f347ab8ece1eaa5b3c44321a116de45588bb099e16dc2a545af882a0a8c88987c682bb05743d58373066e16ba5a4c4b107de484a599c27304f6017481a46818fba1a02116c21f06dd08ae116822b23fd2abe21f8aae960b09fc14f4adf885e10dc67d4acb8d721d12561c7f508b52abe3f787d8955b07042cc819695131a643db4a838d3e09da540c18724010d7e1fb835f056d29fe86690348d2b1a5438c4a598a3a1d0251ac5410eee27f63b087888d8f47f4363865293f7107c0ac80d103ad27d6489892105e5142e2de85c10a15277e356865293bb1204309850093b700bc04b49d986661dfc1cb49d784f609cc02e90ea932b01748d14715888a1c52290c7070a411aa62fc86a893231c1c42c495b82d60e7a4a4c5eb09961f1206ac0d5127f17ec856493d8fce1f62483c33502420db2481c40b0f8523f638387da8e37037c11482e68e2b1c54387871a91f31d9410f837291c71b7415c48dd8ed6227a3ecc7070fb117fe30b85fe91ab05541b641438c2e1c1c12a413f89021412002c143000a04fa468c70b0a3a1d0a466c2070e59228e122901a913b16f48bd488b82a2472a112c41f044a1d941b7482d8fba1dfc416471181aa1c42439c22510df1d941b948598fce4182426c6b90626085c13947d98c2e1f62424c0f9238d20ae0e58335200920a6111815506e520960ac8b6690471f7460b481d84120db2409d0f3001a43ba3fec14b02b2007a3d8c44306661adc3f3874b20c21dfc38f86fb21860e5a3d5c42121e91e96214842b18050d7620f83f706ba0ad23d0c21706e50a2e1fb83e907fa0a2a3cbcb7702f62c923c5cb5519ea05c460e4789866e1d423c3ca590ca51d2e19b876120d11cbe3be904a8d8f1304363472d866a007a38fc7650f6d1c6e20f900520220cdc32947118bf6077a145d0110516100a382c1730ae51bfe35b87e70e851bce19b8402851b00ec23a40a381460a321acc35908051aa60ae81de8d130d9415c46858e2a194a340c77f113d19fe3f381948cfb1dfc23c465d8846035415d463b8e120c0439e463990ce18f224ac421092918ce10f827a8c5f0ccc2ebc237072d174e3298589048a0e5a2d7c21f0ca516263bc87830ca515d637e87030ca5159e2108fe28a4314843a14563842e09ea29dc6130a0d146637f87050ca5039e24580e68a2f19ec2be44f78b5e330a148c40d052113b6245867e89d319e431c438b8ece0e2a26fc601200d136e32c8a7e82fb197c0be40b5882202d225cc0f1146912c6210907c895f0c6485d4331809213da0ffc1ff066112ae23284b885f7067c8ae423b85f608ea1c4c60b07110bce21982f284eb185c13a426f8be609ba097c619025d129e02b8574893f179c8f7449d882a30c224cc423109112562fc8f7e88ff00fc821447b80aa23421f1c41d03b508863358220838719b40e143b180d647521c7c041120508ee22287150476406a0adc15b03bd0e2e199815d12790e2621c87cc85ef08dc88442f38c0e3c92176c7790f063402170c61108861f5a16fc0cb1e410b5e06685c884670c6435c8232859b1dfc1cc42bd888218ca13ac7130ef61f4a137c4bb0a36139a12ac2550a0d09ae01f856522d109662fd81dc84ab43cc032850084a3111438487d4848f1dec8bf42338196108c10b83cf201609ec1fb807f01120db40a590d8844300e41598226841f0e2c1ef838883ab009c32d8906838700fc8bc41b98bee12ec29d418b80b604840d8819282ff07940f68a8e82fb0d4410a40e780ae19fa072c65b0d4102c612e837081571464375404586fa08d2004c1e71a1d000e004800300be1284072402b819e1b82004c003092e070a001c003001201140be8045001205fc015811d00110116256804480f7015c073406d80ae23e2022c06d000600240e481cd041e01ec01d84e5008901ee6bc8d710cf2080c2448009039607240e686690076139400f847501ba010c2af828f0566355c6af802d00f501b635e800307d60fcc1fc806d0156093c3d4825b04b21ebc1b78d671b0a357c6c68d6b08b20d342268cca815701b4004866107d617341f985c501561b04344847f037218bc3d4804d05661e7c3d787b50dc21f5c22c827109be033c38c809701d60b0431581990162062c7c08eb68317276c56d40b19cee003c7808ebf1c5a3b5c77e868320ed02ae036800307fa0fcc17280b101ca070c02c8d310156062c03f83fd07d62ab413382b483170fac1f9828f00fe09bc0c540ab8012039400681c31a0a042c05541c3800600240bec909041d03960bf80088163175c2e68d6701ca175c2e680590a1501b6004871b0bae17343974003801202c4036800302fa)) (q (ReplayFast.packedGroup 6 0x3c541cb869306fe0b9478682c7192d15f62be91411e3d3afe33c867b1ce93aee763811d1d8120ce41982f89d6f1f8c8f0430b8fea0f2c1854ea98d9e2ba274ec41d03ad041e01881069d1717cc88c4e7b88360c5c22e4e5d811e397238ac7b90e2935e621f8d789cb312ec8224e4d87f20fcc1ca4e499fe6233a71cc687218d37ae20e8dea9c23321c3678d3695cb2b942878ae89b1b0c9c6c64d5f8746114a694c49f0eb6480a5a4c43903c5276674e850490ab0ee44ec484d87922d223d8c3b90f611d7e1e7884c8a8b10c43af43c18782357a1c5c421071505f6016817c87fb03dc694433d867a15121f5c3fd00061b241f582ba906f015c42a472188663d8a319c6af1ff10cd602b883681470f3c051428d972e07cc59440a3866a0a34394852902321c8408d80a31c22031406684950c6611d2708c0e90caa3a2a146c335063e0a324fecb1903e62e1a421c36f16a60db2414c4150f850a3619a80a310521fd4294811b051a12540744829866a14a43d7873e8da707dc4b145c783de38e2051c0a30e521c841e6863304f608742d085a708e514ee1f2839881470cd418f83d1066a14a441484bb1c921ae472c8da10e7e1b4c29d80df01ea03cc07780a30a521ae439f86c9000628dc10e84bb0fea1f9c3ee85a70b320ec48748e870a023ff42e385e1108638444fe4843888e1cb420288431c0239340fa8b911cef2e1c1798b969c9b30a46adcc1505e630ba421c1ef03d22f2c5e28bb70f8a10e4421875e8a77141429d8d5a9c9314a406791a50dba0ae435b8e0d0281316e7248e4c90530f4441483d1066a14a435c8da1146e1cfc10e863518b601ac729c5a70b32121a62dc5290e7e18cc3748e590a0a3f7c07a80f301de171c73b801f119a051c0c18128802b005400680dc98a7051c7294a7f8c0618143008c52866b1fd471483350e52316c39c87f51b2e3ff41ab43359cf60cd439387210e3a3aa421081510f4e1ecc1b88333066e36843198a7e9d6315741b843358fea38a42cc87b30f4e1fd462d8335066612c41ab433586ae3ff40a884b10a16070419a8069032d3ab62e585d50a0d27f668082ed13f93aa63fa83569d4b1a6c3294ea18762050413b4e9d8a76121a146c4e505191b1e51a85a8850f194c14386c69d2f18fc2434a7f8e7e419c38186fd14fd3a4e00d801101b5058609281609d0708047414e8b8ac209e2743c5cb0baa140273bc27900c639da354c4210d5105fe30c817e98b7316c1898c5b079e20a635c856286bf1ff47f14223883e088c414835f06d93a0e10282b698b739ec3fa8c5b1cff475c1ab4c5b9cf60f443fa87a718b63c841ab4e7b8fea38a262dcc5b21dd39de13c873f0c6a40d2729c5431ca539ce60b8a9490df40fc236880310dd398e731846e9cdb198c2394881886622041c6417f82fe298c0f98a7c82ff05fc0f48a609cd32aac0f68a7a86bf107c1af4e638842056401d81d69a67190c6994e5f884223341b8836f04021ff272ec31f02313966100905a84e308041384e5597de1b3c61f40c98192007a729c33521e118d631f86349c9b26f40f4899a9c9307bc0fa898c97830f943ed480b81260462138c20304e10406080880b178104060f781f5171903a608080e902022c6c0f98b88820307dc08040e983da03a21b0c66908d90a36334828c86b30d841ac4e458f720ccc8b34ced99da2a1c0f98a6c86af0d5c0fa81ef14f9390e28792188e5b4044396840281ab1b7428e80d484b3033412c4e3983da25da71aca9505e22a5a093c023024d38c621081c90c9a028c3794e2d8a52032c08d4e299c5207b40fb8a9c9c53298c0f78a6c9c47180490c4e1f8c0215ba70ecb31182e2d6a70ac5f9093113ce188808f022213cc08d4e11878a023c357879682cf005c00681668ebf18240bd81e280731d7c01c4e0d8976033c28f90569c1310b42158c569bf70f546fd845e9c0b08dc8fa4e01a0321f126fdc31b15e537de1938dc09be7061c121839a8f2f08fc13c478b8f2e1e2a6f5c5f903b934ae33582268f2f34ac3cb48f9879e23e26f2c0d1029e075a07dc01b002e03ea6f1c6151a69022e1e6821d011609c2667c16b03c503e607c82e6881f103c2f48cce9bbf07140e38b928ccf199c3b44ddb8b4e0baa6ebc1d70eb604ac7c14dcd8bf6053c6e64d5f8306357a44bc89705e5374e20583a3093e326e80190948ecf1d9c87248f182f623c2388c4230e21056e2fc842301a2056a191c43319350a4e2068293069a0d041914dcf880e0d526e6c0d303b11e0620587c48eef1ddc3c045418a8217623c0c7811a0137262c1878e9b8f1a5c84c4dc38a72152a67dc431087233ea6e0c27f081a201232ec6dd0cb936f618e90e69b7310443e34db58c7e19ac599434790c620141a382a09b63407c36087189b5b0f5422d4d2f9a5e322a6d4c3c3072d369610d82b893bf1acc4ef4da187b21ae413c4d9d8efe1f6a416c44310590e1e1d283869b33106c1878fe486a70c9c1a94d978b7a44022a2c5450ea1364e3ad85e7026e3e0a6c8c43b23c9326e3038c9a84330864045827a9ab7169c1d843e187c20c946ad47198c7e1c626c6c17311e1362619c83989a9318246a44d8587ca1f626c0c43b077611626bec31d0fba439a35ec6bd04f135e63f587d69aeb0c746b8c7f521cd35ae11480df05c5359e3858ae29ac7) (q (ReplayFast.packedGroup 6 0x62e0c5848915c1062e3dc8cfd07da0fd4677879b03161f8422d8ce683173c5c2478d8e823f014413c80c38d5e3b4a02ac37f0706389a028c24d04be098c02880550316030c244889b1da605048a5855f023e3af473a83631c55047e44d855f2296122c11783ed07f60dc43488ebf07ea1e6c2d084590d42239c7f8811f1d2a39c47648ee71041047e08f8e6f1c4237e47448e91033e0d3c2268b46823f015c4678e25104238ea061c18b00aa01442448263049a030c08f43ab8c520cd622b87fa823f172c2e8858700660fb41fd8671028211c48a585490abe0dc41138711023e04ce7678e8d1c7e04a670c82fb1e65047e1f683fb06e23afc1fa8395025239c47138ebd1bfe3b341c1856d023e0cd465e8133177104a675f81291c4239d46fc8e89070215b41a78cbc82530dfc0948e3d1be238ac32c834f0e9224044854129a2b2216c46581290ada0d8e77482fb1c0504a61bf8363197a1dcc3ab8e168187017c0c580510912098c12f803307fe17541f683f50b860fec2e8820108ae19c484e847122960bd41b881291fc6089c00f80c3014a03bc04b859d05810bd6338847e85830d5c5538ad903ce2a3a118c0e91ece08c40f581e5178d08c661581f11725062e028848904c609341fa83fb03160e7476d418b84be0934131805100aa1224019818b028203ac2c1855f0461062e1fa83fb03160e5c76242319d7e122401983ff07da0fec338814108e2452c2a48371044e12bc06782bb0d920474118848b1e0608bc75d8ee31cf2381c77f837f0e92473c1a7890084630fb41fd837107ea0e5c75e8e751dd6380c774837f069e33020c5c3ff07ea08c474c8e751da61a441728ee5058e3a6475e83ed07ea0fec3cd87950f0611647778ee9031611347018371058108c6244848b1da61e0c348863f00660ffc1f683fb03161e541b88227051e08bc1188e9f023a2d2c15d42319d7e1a8447590b305f2112c7388ec91dce12a2117c6570cb23bfc08e8f1e80f70bd443690b31fe223ac25386a10cb23a2202ac26304be093413383ff07da0fd41fd8ec31cfa3a8c02a8edd00ae1a1c03d822f06f20dfc78a82310d220b9478682c71042217445088350316382c3cd879508b23c5c7888371089a0b061a78c8e84631eec3dc8dc8845f3b0c01983f507f608bc1cb87831da508be73e8edd1216216c8248ea308960ebc1d5819903520cfc705818b024216340b2407b84ce093473e80551dba097c1318ec31c66233c1be885b20923a8c761844b03460eba02ac25f04ce3a8c1268e7d04c601ec02a8e7d1d8638cc1be83fb07ea0e541ff823109fa0b9411742319cfa3b0c719837d07f60fd41ca83ff058101ee133824d1cfa098c76180510912097c1ff83f507f60e7478a839706fe01ec11882c185c608be7518ec307da0fd4117423180f6099c1268e7d04c63b0c0288489073a3c541bf83fb07ea0e5c12f8ea307fe0fb427e82e5045f115c2258c9480f7097c1338ea3049a39f402ac2c700a90146131825f049a099c1fa83fb00f63fc40288ec31cfa3a8c1178e3304623b7444d84a11e2a0e5c64b888484630144133807b049a454c73e422f80a6233c1be88211dba08bc02acecb1e19014603d908d1fe2098c12f824d0946014402a906b0cf60b047138dcb0b0a38fc1bf890b046238ac16384fd1c75161644d88891c550b0633d875d227a3b3c44d88891d790156126805100f6423471082c11d7e39d402a90c885831284175405180a203ee3398ed280a3093412f826300f6128c7f887bb0f72014407d906b239e0de41608c9d0d2e16143c74c9da11a3fc441091cf06f21eec3dc85830f1e1a444448ee4858301ec7f8882104c60b046ea8ec909fa454c75e42c180f63fc4410908d0dca37a479784fd11123baa07dc051049a01ec84680fb219239d207dc24d04c60fd41fd889b1db5014666e889b19ba093412f826300f6128c7f8805100ae03ec16082c71dca1a4476942c180ae3b9c1f683f504620de422b844b193a06a47018583031503ee1ff87bb07ea1ee416082e504621a4476b4051849a098c773825f00f6128c35388eb2166423402882c122bd014673a82eb1dbe01446e8805b012603ec776818e9dbf02541754c9d993a025459f4cdd849a097c131807b09461a9c4769049211a3b7c77383fb07ea0e5c1f687b908ae112c7788e751d1a337477a82eb012a2d943b7859516bd3bd60d48df903163bb62b4909099bb33741d781a91dda37e2778c0571dd60dfc66e83af0352380c776c59503153b9e75e80571ce13b8e73c80571db13b7e1fd83f5049a098c76dc3970b01128e7f883f507f639bc74a91591c4a128c1cb8eb306fe242c74c85818b023b160db81908947423444d88891d3101ee12f826711ce01ec3538ea280f7239c131825f049a099c1fa83fb0d4e3b0c73e8ec51dba015c03d876b11a60dfc37283971c6621740db88a11c7215a40c58e0b1d860fb41fa8457089606a45a8407b84ce093447386a71d8a3b74251807b1cf9128e1338f151d8a3b741268e7d04c63b0c3dd87b9058e3c343488ae1094638cc76bc3791b913b4e3de87bb040219c43294ec584ce093412f82631d893b2e16284fd1bc1325e73e837f07fe0fd434982e51e1a0b1c2508c969d8b39f476187bd07fe17543dd84010b960fd42e183fb040219c424d8dc70ca6) (ReplayFast.packedGroup 6 0x80404f8f2f1b8e3b9427d836900f236ec1108f1b0a2e239c8468e3902e638ec0308072813f0124410906b1bce3b4c3b5913d0d3a38ec0328073106236ea039c0490442027c78d90470a2e04844778e13226245d2036c0210d4e00840248f511da61a44349906b1bb23bac89e8e2b09f60184024836900ea36ac012809f0af6380a010c00104ca39f40288d7b04ba0ffc1f683cf00e638cc0368041071e008476e848d1de602668d58819057501b61e7826500a235ec12e80491d463b4c1c78021051e3b744698f150d2201b2039c001079e09940288d7b04ba0e3c73e80211dba0a3c02080491d460ffc1f680731b660aec3d988191e2e3bcc2468369102e42cc22882f880e7008476e8041040246ac7518ef3091a405c6f08061013e007c0908e0b004a45da036c4a91e19008676986931e1a0a3c02484a91d4500060618001013200840b6805104f239f40368f15209a2174898804901620ab46d9802300e502c678a838f067e06b4472406d8f7a175420085cb0b8608043388ed31b8e1a4476e8f0d00da3c2415781290dd2139439a8db30ab23bca036c06d091205042ae80b080db3b4c3488f0d0b9619c410085c30f7a17542008dc71dba01240368e0b004a0b22036c06d1bc2018476986730242411c04f91d31b6502c6788879b0f7e3c5a039c07500e612240d5824c8133000402882011af6199435787bd0f76194a000c0010132123c025867102da1eec05881811d1215743b4836b031637e20c0ced30ce643e48a040b18132000476980510d3e09e40b6802103021a443ca8ed30ce60fb41fd822701620e3c18982ad04be098417a8199035608bc2ac8d9485eb123c8ca4261804600946ca425f9e5624b4709422f891e1ffc77f8e17094a06ac5b44227891e3b4c3398671008204840da855f08ea050425282271df63bfc03686591bba018441b4227891e454c47391411e56156428b8dbf09ca3c7a0c0c0010132123c0258ed30ce605b40c082270ffe3cca113c6710f7615743b4836b1c32062e01281ab22661a9a0c0c48f2351026600080510d3e09e40b68d6500ae02642ae814109121e544878d8a81333b4c338804100a20fb41fd8d870cb202640a084710abe3564058834f071e0c4c15687111aa207445da409980ae122425287711aee362c07386911b05000633880510d3e09e40b687bd0baa10042e583f50b860fec10080011aca35cc6e383971b160dfc02883ed07f60bd424b8d59028215746c380b1069e0e3c1898cc080033b4c028869f04f2062c0008e751dc2012415781290c6a1cd42728ed9013236aa000c18b02da014434f82790b9619c410085c30f7a17542008dc707da0fec17a849702821574058838f055e3a040c080008317014434f82790ce201043de85d508020fb42e585c30f720fec10086c90316371c17a8497028211c42ae80b1071e0c4c18782ad04de1fec3db418b8cae05b476986731cea089c77587950f36062a113d13b2099060670788db1e3d05b60288d6d1ce205b475e8ed30d263b243468ec30302239c4758ff1116a0cc46ea8ed30d1a3b0c3388041092e11c427884c51d82124428941819da61a3476186730d4e12447608175044d05b6769816d0d5e3b0a0b6c0511ada39c4024848f0301047e02491728043047c0108e7102da3b3c0288d6d04c23b0c11780490f7a175420085cb0b8608043388dc71d7a3d440288d6d04c23b0c117825f0f2a3b3212fc67b228108be2478ebd0d2e3b4a0b6c051004235b473880491c4e047c1308ec307da0fec89e885d1fe244c4473822f02da12242478ebd05ea0e3c758814082db136c766816d1bfe00948d7422f823e09840108ec31ce2389c89e8ff111ce19ec15782279f4a3b1a010c11f04c2008411782271c66098473e904d10ba44c40d2825f071e0cfc472425f84c239f402482ad04be36ca113c11f004208bc1fd83f5072a089c09483af1c423a041c081a50cae0eb45ab84890b4205021d7c227025219dc1178049209a21747f8913111ce3e9471b81a511ca0cfc094838f055a36dc12fc02300e5089e33b822f0626089c35386a1091212442478657075e05041c7833f11ca069412f43af9cf239d40ba8e80844f239c4768ff1209241347108381044d0eb61d680490ee10eb67108381034a33bc2d38b5682531ef4094422f84c201446bd8d651aba44f47f888e700a619ec028890f0d42122432c8d870aba0502094c2af1985008608f826107f60fd41ca80510f761ee4010812903f2362a094c7bb0f7204a474681f98d2e07e2094ced30d2e3c5471f9159034a21748988079091205042af855d025107e62bf878e80433b4c028811f04c219cc0108e7d1aca388473a8e8d091e07e489888ef22821e5474441f9834a123c03c402180a2047c13080210d223c546c58e3f1dd6123c8ac81a5236d008602881f9023e09841fd83f5072a1a74010837d1aba38cc715848f1ea208ba1b1d08d2399097e0d5855f1be109360a0855f1c15008633991cf1fe2239c130802100a23b74772905d214e3b6402088190f361e54770818b9dde1efc77440218ce6473c7f888e710ba44c442d90490c7e0984028822f03160c4c01082271af6122c3508d770cae010440c8d7e844f06941d6833f071d008602886a71af606941d68077067e0084113422f9aba38cc71d848f20b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cd437c884b1fe2129c3ae8e4100c2160c6f6878f05a21a4479840439d22010c76a80011cd601146c780270dca215c81e86f922b63cd2022ced507fe172c1fa83fb0ba2015c75c804500b2017402f805b1bda0b8c7488eef1c820e54162837d01ce3cdc2c3856d1931011676a83f507f6011427282350f3e096c1cb44e5800239ac1a687a91e6908d602280011daa0fb41fd87a906de1e7c79b87bd07f6174412d86330e463a42022c0011daa015c75c87bb07da1ee41fd8f1709ca226c777867909f613a43ca823506de3c142458045006a334c5038e9115121d143c787771ff513ee0008e6b069a1e5479a44e99e2e139444d8eef0cf2000476a80571d720fb41fd8795046a0dbc782848b006a334c503874505da3fea136c69b110908d60008e6b0cb641cc0008e6b103641e46e28e1b021645820d8c00104e5039e000879f13ad015e073826d1e2e094c7488057021e3b540008e6b22c2386c83c884b1fe24564720803501d5039e1368f1704a63a4476a80011cd60fb41fd8017001a020c02f805b1dde3904467885722b640f41b790791c3601b62af816480af3b540008e6b07ea0fec274826d1e2e196c02b8f370cee1a944738ff104a63a441cb806d227a3bbc2c08e4080af015c1298e9080af0004735865b0cf61a9447488e7207a3fc483c91591c363904090805b073a06c441b8eee808b0004735865b0f761ee444d8eef00ae039c7988691046a01141bc8dc91c8113b63cf8f3689d33c141368f1709163bbc44d84e5a2961eda135c26b09cd136e25189eb173e079c5f840c9817a0322257c0c51fc1057e7b78f3b03363d12083c107003e02e40af413d827a0132254c011224500260808c4100122f42251c4a303d207bc5cd44a3970207d45f344a1917a22b2244c76b09bd11ee2fa90ec88b318443e9444d8b86172c315437588760dd21d7c3171ae10d9e2988366875b1f7c60b4375876646c21b5c30305590da607a82e686cf1adc3a143658d721d0a1b1c41d2339003e000800f05323a7a15fc3ff057d0cc62f38539026e34a2187c7f5013d0c2e2878dda85f31fd41e4811e85eb3f4c24f409985320262166ce01241d0b263f4862a857f000415b42af883a4052156c41d08ad098621f826084cb1fac48842618fd6485212fc7e5120508be222822e84bb032c08b424f864247da126c68923a1092e06686a8845f1c2417442278636413a108c5fb019a077a0c0c419030107e62fd8a6e83a3023c0e041c38666110c166418b8822403424f418186660ecc1b84175879e1e820b6c375037a0dba098c44310a904a63018eb6824f1fd43c3411f8642117a07dc41b1f99036620c830a800b07440d48004818707b4058c1e9161d027e20e8c348133197c1a6844b1066084203cc02d01b101d636087190dc101ce3cd874480db015c3b8405182fe24ec53b40499c5229dc56c81eb154d01068538d77091e3b62011c1e1155100861658c5e800f1eec3dc81f88003000401180410042000412780511ae63b7424880071db1010602080210002092c1278201009219bc0298ebd1dba1a9c4779131057e01e471581990356380c2ae903a8093000401180490d9203ec02080210002092c1278ebd1dba01b42be404981f60104010800104960804024867100a63af4774914100db23bc89881ad00f1014e3de87bb1d4901260108001049e1ef43dd82011dba3c2434d866b0ca50106010800100a235cc011c69b1da5008600084770f7a17543dd85cb0ce2430c28080078002092c12483ed07f612940a0855d0abe0dc4036400180a2001c6b2800104ba00841ff83ed0ce2008c73a80411cf205d48f182bb079e0e3a020c5cb040219c42e187bd0baa10046e38e8d09221eb424b8e89207e136c262857911d5008e02880071aca00040108671004639e42528b4b0262367c0938e8080471eb47448659091e012c769804109da13a474288e711de1a4484691311d1a11ec03a80791c4200940cc8df906ca157c87b40078042000412e8051000e0f3c0248023214e01b46bb4023800e0144010802311ce01246b9805706c50126024800700a2000412e8d69079e0f5413287b31b1e11447698497207e0e3c0368d070d264692024c00700a2000412e8d690042008c4738ff120d6355447b848909fa360c163882100a635741ce8d8b0f66363c3e586368047001c0288001004219ec35086590f5a361a003c021000e008c2478049224d008e0038ff111ce217489880210cf600043d686a10092195c32c80231dd23c7c2488369092e24246df400780920084000825d000e124424783cf00e601b474f4073a0d62084039806d80da0e3a039cefb1db213f46ee406d80820ffc1f680988047195c32c8f1f1dfe05d477440078042000412e8ed300da001c011869320ba3aaa011c0071d32209c75786710f760d9c8a240079da60124473908d000e3aac34991cd1d31001e01180071d3d008e4779131009201d401191ab1b45001e477913111d223cc33880490cf607f43de85d50802172c2e1820100e60e3c1478075000e008c0128da31bfa088475386570d7e13b436888e11d3213146e381c31d661d24757407386ca45d46fe406d8092008433d800104ca2084036807306ce0d947958e130cb2009408f86a280e70124410906b1bce19c433d91cf0f7a175420085cb0b86) (ReplayFast.packedGroup 6 0xfb42e583f50b860fec002873f132a0e6428181b701d603f40ee8230800b1a7c3d3811d0f3600043dc806122d2242402b85490abe01ec35088e9105e40f440d8e4b000a37d2018c0230f721fec3d3800107f60fb4022836f00ba1cc400083ff07da0adc2e180e703ba00c46308b9903ea3192073c10b22c2041a016c045005a009a04cc0011d7a393c77480991dc102ce0118045004e01ac2ea85cb01ce0b74059416d8a7204862f38d28820b157c82985a90242161a073c023008a009c11c80e707fe0fd4174810500460114013806b1d0d041634f800104f60fb41fa85c30c5204148b08457020f3f8c16040e7804e011411b802300d6158402280230baa0fb42e583f50f721c2c1d5850280d70fb41fa87b907f61a6c1d888850afe0e641c8806b0e160b742c8833480ef00d4237406b87f60ec42bf83f50d3622141cc839100d61a7c00083ff0baa172c1fa85c30f721744729859100ee09ec17480f522c2025c01788c700a101de1818d3080af19dc33a8f2e805b1a7c01640539dfe3b0471782fb1c0d012e1c08e20808f09c44ef4027804e1ebc01140438002010c7258e61069e37d2021d0a5069a0d446ff40318002010c7238da3053a3a9a013c045004e00b402580311c1600041fd83ed06da3a8c76183f508ae112c0d48b47011e2b02018c04b005a06ec0188ea31d86112c1fa83ed08ae000472b83fb00d22d4c1b78c61008e0a640de404b8002395c761802d11be09cc02e834b1c160fb41fa845703763a8c22580011cae0d2c7058031067e025c02380fd00ae378408381211c66068c0f08b1a808f3a8c22580011cae0ffc1f685c31b660ad40ee82970dce2cc40d18e32805b000413d402780020114011802d04ee0bac7618d7b0096039c10180531d8638cc0d280470002395c013866d1e221be48cb8852809709b40008e571af6009c7618edd0096039c0b6819900ee205481e86f90f4e3c420b6cec301ce05b46bd40e78002395c6bd80270f72039c39c86290f4e1fec78881ad08920d348f586f882db00041f683fb02fa05b45a9836f00db00fc036416d8002395c76183ed07f60db40b6417d8002395c76183ed120e04840b6c6311c1500b60228023005a05b412983f50f720fec01a805b80b6025c18f831b0ff616440c8879b072d05b6000804507da0fec42180011cae0114761816d069a0d2c7888b531c1505b6016804504a638cc76183f507f60e5473e810386fa068c5a2402d836e008c022816d005a1ccc3948ead1e123bcc0008e570baa170c02c810306260c1c8798db309ce05f2016c0451c66000472b8ec307da0fec0dd914b06da382c788802d069606fc76e80011cae094c73e8e490df106fe7198ec307ea0fec44d8f1507320e04660416d837e000472b8ec307da0fd41fd87a7036e226c0b68f111c663c541cc84f1069a0e046f081e1181106fe0008e571d860fb41fa83fb1dba1e9c0db816d1e221e6c2cc8e33069a3c541cc856d070232f20dec9091e1105f6265829d15650476000865b0cb23982073c0411de635ec2468edc81cb3a8c74f848b1d3101ee6d98daf091636aa010ce7d1cea122c73c400f85de003c77d80211bb9003e0078ef68087000403d80431cb501ee14c82971b6d01a600083ff07da0ad448482be80c31c746d840458f66008a021c29b1b35008e02280230f46010c77780611b1e123c00085111cd50186011806100f6095c034407b84d2008a034ceb905d63a4402d8023037e010c7778679000239ac2458f05006a452c08e805701d63ca46e28105053a37b4162807a80c33cdc0218eef0046000473583ff07da172c1fa83fb0ba239042c3856d00c23a441cf88d30706122c7828269023a3ae415b8f29053231b2030c2570045010e01180430f6a3c5a021c02300d2386c030903d11d2010c79b8677000203947354069800239ac32d85d50b8611fc2af866910063ca426280691b8a139c14e8213109e23d48c784ef1e6101a62af8803004606f401f82eb07da0fd426e8f050922363c02f809704d20334226845d046101860008e6b02fa1eb479a4045808a3c5a02bc10b13b501163da802280871e8c011ced5008a363c02b80691e2e008c03080011cd6196c013848f222223a481e80e68047000473580691e2e196c02b80431daa01146c78f370cee08540118eef091e07548888199034a06ac4738e411c364234090850908f908560348001008a09da011c06900ae0114000869b0722221413d82db060a0c1c72080231bd901a62768ed5000239ac0228d8f004e1ef41fd85d10f523cd437c884b1fe2413474882030c65015e02b80691dde0ec434d83f507f62214392406980ae080c3de87bb00d23c5c34791ba81cf13ec10a4069800239ac0228d8f1daa06b40ea405786f23b540008e6b008a363c01383f507f63a441cb8395073a08d2021ced5000239ac0228d8f004e0fd41fd804306f2015c0738e91072a01a411aceef1216215c81e86f91e6a1e4c27d8d531e2d039e11e804280af0fd41fd839700ce0e62021ced5008a363c3de87bb0b961744021806b00ce3bbc72081a500ae3cdc2c383810ada33ac120848f219a198c78b405780d63bbc6c780011cd61ef43dd8699219a1ad40ea8f168087010c79b805700c3001c77740579d221a1c0218f371daa000473580451b1e009c3dd87b90f2a)) (q (ReplayFast.packedGroup 6 0x59e0858166823b0474428899a82cf06d40b38976840f24dc4aa81ef1289080e3ef82f283ab029c20741bf876a18ba0d4c5a5023b06a40f8811c837b14cc8dc41a98352257c0f5898c83770f6408141a9931a16940f789a4820f06a41ec810711be1ae44ac41b582ce257c0fa89808353004c0d481f703d6272a0d4c98103de258a0d2c3271b25049e2f0825e820b180c3e74019840e08040d283e500320f2c1b78923035100660d2843b0032063450d4019820a00640d2843d087e10940c68a5f13fe004c0e389f114220c9c208864f0c961914328827f1122247c0938786831b0f5408141278bc21f7c414410587aa237c35c89ce803b1fd44864019824e069421f8105036a006489a81ed131100660da8105024e069400c9135087a07b44b54019824e1f7c0da8605020a17840d2843b084a006400e81bb0f9a483c0de9135031a06fc0f68970837f10441018327037e3efc1c18f8a837f071c1018201058e0b0c7d38f87112205bc48f896705321f120dec1b5020a06f409341bb836a041409381bb037b44d40f6896c8377249448a81a5087606ec4f08943075a44d45098971186e07cc4cb41bb924a071c0d28425064e370489a81ed12cd06d608281270bc2069421e843b087e10941018201135e26d44e989b91366105430187df064e09fc4e781b512260eb43e289c30d9206ec3e789251b82399c14c8eb483771bb452c41b592421e643e78eb5058e3a3a082c7f5139e1fd44f887f514221fd40d2843f0eb6297c0828a48836309fc84b41058fea069421d8a1b038e06943fa87dd087a27fc1938415084a0fd41f9827f1b821e64492891305e604140dc8a50824f004c327864b0c8a1944093890d12a906a61e388de834b0f5422b81a5083a117c327864b0c8a194408189a90fee1e1c4ac808f03e626120d2d0e721be1154138417d98b61a2c4d2416782ce07dc0f9899a82cf26940f88a2880db17cc036415f9ede057c0d181a91e71058e3fb890c82671fcc90240138c8a004c2d1859b08e503de2d2892f12ee03dc90285a512be04760f38962821f193c322883f08461b84741410b87b2041e0478270820b27c460b8a3e81d71dbc07541038d72237a07bc7f3130903ae193838681cf3aa455b40e581ca3d247c781ab1ee103960728f3f034a3dd2072c19f033a3d5a055c613090202aa059c333076e0dc204cc5e7103d01ae02a8bbd19ce079c60f4055983e01ac67c805503de339a035c06b159d021630882c880f70bc484a406b88f601ac0fc82590256108466085910b3633dc0b68cf280d733c4035859b19e501ae23d8bcd18de305c48c88bd0d9e17ac2d28b570bea164467b80b50a7233042a6812b0acd015603d8099159e30dc678808500aa143c2d38cee80ab021456783e319e630dc67885e5183e015403580b31e420bd466040b3959e30dc6788c1f00aa01ac065921918dd02663fb8cf8810b2d5c60f808503da33e2046c43d06063f9a034c43d00d102163fb807b87aa117c18d8ace80f3143488b406b80d62b3a036c60f0a3618aa035c7dd00d6481467c406b983e1f7c67e826103da2d5a034c3d506d5018600d80171cbd016e14180bf01ee482a02bc6110fe210fc3eb40558c0a33e4304859119ed014e389870d0ca5012e0468085003d011632383b90666192431f85d280871dfc17040418fe60d92018c5390c0215c2016c5f30a5a18aa013c183030e0322011c30d05cd008601a805f0936121c84e81b908e1001e1dc9054800b008c3d38023008a009c00282eb000e18a434f800107da0fd42e187b907f600c401a8273021e00b439c879b2066077402881bb010601040108132806300040228027000a2a0a010c055009639c2003c69f00020fd41fd8021000e0e741cb858104ed001e3d3802107ea0fec1ca80070d3e00c47388e8d1cf2388424883811aca017c020403180421a7c018404180020fec1f6836f07ea0e5402081bb0086023c55f404180020fec1f6836f07ea0e542e1805300864584139810906360774118859b02c500c600083fb07da0dbc1fa8395000e00c4020805500a6010c01f855f100605940b1801704b2458413b4053968a302413981eb157e0c6c65d404180020fec1f6836f1d9e38fc0208102806300040188276808300047678e65069a3cca018c05f0b42394c31f909c80431a7c00083f50f720fec0108041006a452c3cd8397006200b402b81990376014c2458ebd1dd6380c7748e4f00aa01e202bc79b008200d42ea85c30f72015c04b8109063e0c6c3fd859b22d2139c237405780020fec1f6804122960dbc00b807f00da014c021848b1d7a3bac1bf8abe80631a7c0d8402d836e016a007c0ff03b9001617580b300460114013806b00020fb42e583f50b861ee41fd85d1000a094c02087a70c521ce41b787fb0f361124007803f020a157c0da847308de0e6431f84dd206a07740b3400f8002003c2478ebd1c9e380c0d691ec801f00046b08d6d1ab206a48f64005805a01740598023008a009c035869f0f7a17542e187b90f4e001431485a50fe6166c0728695213e01a401a8669012e11bc273809901fa122c007400587da01141fa845700020fec1f6804500461e9c1b7879b005a009c03585cb0ba2001402181bb0209001601680b30046011401380310d3e01ac01a806901ca1ee43fd879b0baa) (ReplayFast.packedGroup 6 0x22940e7807907aa119c231849308ba0dbc2a6806f02d605ec3b5812b09d20f5c0e043c7826a01b423e82630c0e04d423684a1133e17d41e389c506fa25ea250c47d07aa11b423384a1038e13b445688bd131e17d461d912889db01e41ea8465099e029c316898e894311f4131813500f20f5423284e71152133426786c90d9e029c31689ab1326106c18b91c51cf511f609a846d0bb61794036912b1299098e09a846d0b22098c4d184a109da179423e44ed8b220f544e481c70c5a029c09a807908ce119444788af099e11f60368a3a84c711f40e2846d0bd21194233888f115e04d403c83d50b2201b451d84cf099a294c4a880a7015e1b241908525023627b422f8263057111f62c8847c826b1fdc1ea407987aa1fdc09a85db00f104d61ea87f70a1a04d488b43c787aa11b423384632252107409582cf0a9a22e446084e70ade071c3b789ba826b04d41e344e987aa11b44b0897302760dd44b743fb8ed60dba1e3c4e90bea0fec23684ed13aa0df41e344ed87aa015c557876b13a218241b744e987aa164426cca5508ff2abc52941358bea0fec2c8847f08da164423384650b7622f42a684d9026a268c4c785a502e2258209ac46d08ce11942dd88bd0a961d4c2a6812b07aa04d409d84e906de1dbc2d2896f030225ca274c5910b4a25fa26cc46d0b2211744d185a5026a25fa1eac3d509b216944bc44e788ce1194303888c89cb179c2a644d987aa26fc236859107aa0df451344af80da290a1b7c46708c60dba23dc6230bea44a40e487b920da13ac2b2446d87aa11b423d84af09b2166c4d044d98fee132e2fa9116895f149c2cd894e894f17ac1da44a18b2211fe303847d8c16272223dc5a50b3625f40f289c688db166c512445d8c0e0ed222ac5e5099e12842a643ff94720f8c4bd43fb838a071c4c743b588ce118c1da43f58abe07e21f9c7dd00d90f561ea83f507e61fcc2d2897b03e22a7c4cf43f387ea1fcc74543e188ce46b21eac3d507c227540f583c687c316941f083f286df0dbc2ad43e187c20fd62d2898703d627421f0c7ed153d0f562cd85a507aa0f841f9c3f312ca07c44c743f383ce07ac4b043e18bca119c23283e111720fcc0e3860b11190fce60689d087c317d42f284670a9a04ac2b38fe308460f844b28137136d0f862338465038e182c0f5888d12d2244c3f08c1687ab0f544e343df88de11b40068e9687b7048c2a643d583d616944be43c78b4a262a1dac36f118615c21d5cc170d9e0e7e48d88af09a50e5e4618395917615321c3c7f91cf50df630481c708ce119404c88c306f90e0e23384650bd622344898c1713e50dfe7b685ba86fb119c23181710ae10dde2a885ad0aa90b8e30b88fc85530aa406d40d785060f9c19c82b701ae0b8a1b7c46508ce207a1b6c51b1ee506ce22081b286d7108c06582e280cb019448b42db8c1e146c1bb401380260b6a11ac0130469012e009804a804f004c01340538026014a022c01300890d7e00984ae8193004c064429780260a5a143c013050d0d6600987fc8073004c01c429f80260a7a1a6c0130d090576009815c85db004c2ba424780262122100c013048d06ee00982ec8353004c8fe418d802614620bec0130b11059e0098d00823b004c816410b802646d2083c0130ca5007e009801e82072d4459782f1167900ae21b8fee80331c1c3a140138056041c009810b00322a7c08e4013820e00ac00c801302061fcc1ec811c820f004c083802a823b05f41be410f8a56046a083c019020e28b200cc01300320634087410b802606ea015c167005625141ea816700562514009845f0fee255449b81e9126500ae009802b02160472015c0130032106c0c6802a82cf004c22482010352059a0bec37f13960df42e381eb130103de2108258802703dc18f817d01ee0c6c009864f0c961914328834d0f0d05f61b5835f01ee0db41ac864f0c8a0c44371838100da05f21afc35906d60db41af80f7240a0dbc516435f86da0d7a1c0c51f019a24fa1b5c0f706360d64516835906d60dbe327864b0c8a19444e781ef0f0d0dae1ac87e906dd0d7e07b831106be06a40be435f81ee0bbc1b5830506bd0dfe2e386d286fb26f42e38a2886df004c3fd436d863603da1b5c9e5133602bc510435f93f22794510827f082a1b3c88a8c1686b30c7c07b4351882a305c3678fbc869b1f9451643478e0e17fa17ac5e105e9081e85e85d881ef256418e8945126e081c0f580f681f308e407c43358e861b043a243038d720c1c019c279006609ca17dc53d1cb10b8e180900e85c311c423984d909aa155c2ec4193802200340c942dd8622452216dc1cb236a0faa164c12b03a50afe22082be853f0ee414f42c7874a3632145c4410515081618c8204831b0c740c64061802201820e1c3b903850b163058b4884830fc4120429d80aa2ef2021c7e900850a4e206834684570a7414941fd83fa08aa161c3df07c10afe6828c62853f110464842998c0e1c82111c15504450a5e210835e850f15d4143428b860a3812138c6611b6909b61ed829e84d31254731425f80020d6212dc3d10ecd095e18e8fda84a70f3446a424187fe0a2a11ac51f037246040e681cb090a11ac00f4215887e1fac268421385061972102c0cf11c5080649981f503522552015c64f0c8a081410082b500563a0a0dac32711e1))) (q (q (ReplayFast.packedGroup 6 0x26c4367839f07590e6661b89c5204217e409587df0c06118c4e383d50732048c28788bd07ba0bac48c84811292369a1bec1ed06f90dd63ef8375141a0dfc52289c903de07b451383e312fd0dd630187df06ea28ec2f0846708ca27240e381ed111a25fc4a8891305be0eb44f6437586ea25fc4a88c3703ee289a1bad1d7141a0dfc2d08a44834f01e413182e30342293c03c81a70b32260a0d3c079076a28ac1de89ef139a01e42338465038e182c4ab8c37147a069c367888d1152134c05390211d3a17e40958374877b01e41da8a2b107e27340e3860b12ae3854065910506eb01e42338465148e0dd41ed43b580f207ac4e641b98372162c002412388ce11942f381230733119c27241d98bf2178470a81d9014e0eaa09ac43f0fde04d2171c1a105c60e641da847f144d0ed610a9221145d0e6603c83b50732293a1dac1ef139248844e84399a442296a171c1a104c629541718a4312ba01e452e85e108ce11941cc8a3113aa071c302888f0b7622bc45e83b520423a742fc812b0a9a29321dac07914ba178423280a70196134c36789f6873301e452e859903ee262a12ec31904b90dbe60b82f119350b8e03c8a5d04c6257461b8a3103de2752131c079134e0b8c4ce8935131e07b4131896085c701e44d381ef131d098e90d89aa8343098c4c78263078e26741718079134e18040d081c7076a26b422e836f07ae05ac0bd876b133210ec1cc83e7077e1fd44d543b584c60f1c4ce843f038e0b8c03c89a70c0206841da816b02f626641de836f0ed60e641f387eb059d0ed613182e300f2269c30083b4878f098c03c89a703de098c4c742e384c601e42f089a684c706841718263078e124c4a381ef12710f1e1f081a700f2119474e80a7078e28f423684d30d9e296c4f78aaf062e29741b18607139a28640e3817b094d11b603c83e3148e119c45488ad124222f42a587530eb609845078a5d109a06043ee82f314310f1e1f08e9d014e069c2328601129a11b426788ab04c223641e3862088db143c2d3894a87c311b403c895702a605440d386010942253c25783e1128112be3f289be88db05440a9807912ae253c4a0837f04c20f1a131c2e30342098c1f1902f0b9211b40d3c0790bc2069a236c0a700f2119c232846d147a27344f781c70c121b3c44688a909a511b6053846708ca180426c81c703de22344548382830f060c0c3835e84c70684171826308d90dd603c8375148e179451e446d88da176c2d585b10bc23ff4257446d88da01e44e681510256139c3f287df137e09844ea446d938e01e423689cc89d3152c850849c88db11b426c8f21137e26dc3f2837e89b3029c06583ab88ca26fc4d889c50fca0eaa236c46708c611948948e9d0b7a029c06589b1138a1b3c26988a9115e230448d8e1f075a1dac6bc89d484c70684171826286eb17742ef8a3884c718240e3807908ce11941318ffd1e420b7c2ed80a7111a0dbc1da88a912261dac0b5817b06ea0e0c0f789ef08da28f21c1c46513ce11b4511437586ea244450a882313c5098e30481c708ce119425785e1094222341da841d1172244c0bd84d90a9a098c0958a031412075c1df921b01961f741c144d9883a282c2088a17059e0d8c3ee8321062a38443e244af80f2291c1318a0e85c7068403c85fb095e0b5c61b8ffd03f213644e682e3148e283c0e3826289b304ac26c89bf0fca139e23389c7024226da26cc6010943071c0f784a0895f06842d089390926071c30091d7129e098c4a044a1944a098c502449380f2255a1bfc5e707c10b8e03c86091399098e23384650bce1d6c1bf41a180f206844c189610bc201e44c1860108ce118c23282630ed6128470f426380f2260c231846704c6387c461860108ca124a131c26312e601e44c1860108ce118c257857102f62592131c2631316110c17144af88ce1194250c8c30927207c0e3896485c70b8c4c342638ede25cc03c898304c611f64bc81ef12c9098e20e83bf0fea261a0d0c1a102e2263c13181a102e20df40b8841d02e626ec1df87f513a10f1e3ef895c86fb07dc4df41a18342098c1e3837d08c6119c3008571118622ac0fb8465138e26fc49c85f90bc230dc70a9021138a26c4053846d8d9e134a1e3c98f06fb18040e385e10769098e03c89a7139a071c0f5860902e228ac4ab841d00f209642538a3c834f17ac51e41a180f20df44e685490ad201e42d48263078e118c23685dd08ce118c0d081a7072e00c21cac395124911b624b84ad1add115602f8e9721390fee02f902a878f1774303846709ce0ed445c83c687ab17742338e9d02561f7c2a6910d0c41098e1be8079139a27540fb8262878f066c2a6426393a22abc4df41358642409a03cc3c704c604d403c83d508da0fec4d685f50c5a44a4053812b095e119c232845487f704d41ea8057087e0fec3d18ffe87f70f541e38aaf13550f1e1e3859107aa098c26c43c784c60f1c304847d09260fec0b8898a87f70f5413183c708fa1824249817b143a10ec0b5846d0bd2071409a83bd059e0f9c1fd8398892711b42f481c5076911f6304846d0bd207141ea83fb00ad0f1e13183d513aa2abc4e8426387aa11b423382630c0e0f1c0e285e909ce22e423e836f0a9a152c3b7812b02761d4c4dd8181136d11f62d182eb078e098c303846d0bd207140f284e71172) (ReplayFast.packedGroup 6 0x18ec70a8b7300ea0bd45a7407581963a7424c85c1062a27ec1e5824d02960ab403a83f1233e0ad400f459d8312167432246478bbe22fc44991e88c8b07b462c459d8fbe0624277860303da062432285cb123a22fc2c68c4b0a061672322c18903da100c31d841d062a032c70a8d91189601540d28c13079642dc156463b831218ca31bc0df058918ce3188b0f03d22c9a318c1ed0c5f07cc5ca448195fe07a458b41899aea100a09fc6130902277409f90e9031118b658881e91651173e57c8b1710822c820c4c5cf01be333c0c445ff8a1e18822f4c7df197117763ee890c8bb7106c18a8d9086b71b141ad45d5803a100a2e9d0f703ad17463018c588b97305c5f945c784421cfa2ddc31b1b2116c618d86548af3105c2bc45ad80fe04622d5cc171671155e18d8fe6894f10dc58a44038806090e12181f703de2c7a201c4c50805128620f91de841b0f34106449b8626129a230c31309410bee3dd82fa81d710cc07544558ab211821f5c42b0aad0f5624d845485fb10641ea41bf888206fa022c4410089097e42f8283087a0bf41f5841b04bd03ae0b980ea8b3b1654175458b885210ac6024589885210b465842438806090c5ad44038806165428782ea8b0f1f7c68d4585a33e0d622c0c523027d12ae1788b388807100c0fb81ef1c5203a458f87e50b022ca43018b270956486458944ab8a52108c0658e150632075c08d8b21022e016425580ef06b22c5a2c0d221164d134e1d183271bad01ee204807a86df102c1b744038b0207b4612840309a60f4c617858d185a38a429480e9184e48642558be71816108c06583190b07075c08b80ef01e60d62201c58103da100c284458196b616045b2858d16c638a40748583163618145ae84ab168e48641198b308b071f7c5b28581a4422d8a2bfc4b30a0d100e0f684d2856b03cc50f4159884205640eb424383da309206bc28301ad04f6359810681af090c06b813d0805035e19d824501ad097e12f82b48afb2dbc0f68c448af72d3c0f68c128af310445da42b98e560ae215dc2bb0cd60ad22bac5d513ba00122b7d01d1b7115b63ef8d128abb1f7c666455b8fca2b6a2acc7e50fbe349a2a8c615221515263a187410d5606a2123c549048d120e17684830aa1155e2168427184115560a082b88aa312ec28e85008a93072c5df4543842e2cca01ec2bb057200f486c453d8dbe1b5c08345198f221e741b8418991fe161a0c2c1890309034605f80d08a2f342c24f8cc48a2717742ef8c3c8a231d6c61e45098fbe30ba281c50f20dd13ee384872e830b061400f44f18fbe31621d7c599075e13be55484ed83da29e226cca9703da299a1d7c3af09b1139e53881ed1541139653481ed153113662cc8e2889a7488461644cf8fbe2bda257c7df16fd06961d281a48957180c17a42ab8fca1f7c56e420d8846222a068c0d1003d082e105820d055508ee11d8709088a1ae43f3863b0faa1dd40d444a78d720f6410c44a18d721f9c13a889f0e0e1dd40d4873c8927190c7af446d88463792234c4ab08d90aae234846c854f0a9c1558402829f053c0688e9c88ff1fcc565447d824a414a23dc6b90f6d07f63dd905880f301e40fe400b80f2002a236c079114d11a603c880888cf01e4400406580ca1d0a232d16904dd098e20d826288c7179c3ad8db888bb1d843b282ec88b341444018fb4852724543c090930b620a4a109c301042510163f28d1e87ff10dc6fb43e38fbe352a1f0c50d06fb1f9c1be43dd8fbe1f9469043d5887e1fac8fc43ab954a0eac56b81ef15de16941ea43ab95e20c741d543db9e8617d40e487b90c2241b402b91b309d611ec3a785d887ab2a9453a81eb15ae079454681ed07b62bba1d5c3d50b4a0eaa1eac3d515ae29d40f58aa487b73f5c57843d5a16a0eaa1e3c41d1fb90ef63f5913481af06a406b43ab95de0eac56b81ef15490eae1d58af0876b10ec1dd82ac87572bbc3fa913514ea07b4552439f8ef611621ccc775050d0e0e1e8887286ff1adc48b437d913e1c1c3ba827503520a1c358873a86eb1fa40ca42f9887a1fd481342e38fee0efa131c31703431fd46c04123842e28da03cc12300f207cc0fa81e9137e25940d0893883b300e43db86b10ec6041a03cc0790246076451581e713990766249807904c607644c1426380f2048c0f289cc83b3486c52d40ab8bf6072425d8613015611a42ec80ef01e6150c00f41a78846032c0ef40d38182034c00f41a1a4362742091c1a104c60b8c0d3837506fa048c2cc89308247048c17c81d912d2108c8a341d9824607e417c897b0bc2180c2338465075a244c44681c703b10be60fc85e10fbe180c233846503b2071c0f7888d12260be42028423083a1f144f386cf14450be63ef81d90bc211942338603038e207c492920f0dda223446b8621122622a40f781f91fc6075c0ed85c1014e032c1c1839914720dfc50482f914810e6628683ad0a1e27744f441d983f217843ef81d903ae029c0658399075507660fc841d084207644db837f138d048e301839f0256048c1da858f08f9048e09181c70b3225921daca2503de271a1cfc12b0bc2180c2338465186e0e640e3888d0246244c1ff83ad073e25f490d8a4a873f163c70a896886fb0dd41be81ed12720e662f08465186e0e641cf8e9c873330dc2f0846507320e7e05380cb138a)) (q (ReplayFast.packedGroup 6 0x1b3c2f5840b0f8a247c40884531236219c489827f0c7a0d443cc80a7068214a45a6842102b2075c0ee814b1b2e03cc1ed46498fce2dea25ccb4d05cf1d642754239861a03c425c82390e4e0b9a2d6c0f30b5919160b482008c231ac436d8744827b1bec09e87448a930bb42a4457786c241943a244eb8842159c0a5835f03b90e7e3f68701073d0af618282bc87b703bc00f405780ae184483687b9039217d41ed91b309d615da31dc7e116c5187e3f28d10827f04fc71444e7827e03ec273413f880603ec09f81f703da309409a8c428afb17843c045758fce15d2201c40301f607b462144e585e605cc27244038afa1f7c0fb84030afb03ec2be4403827e03ec20181ed184a093c273440380ea03ec0f68c3f184a303c273841d06420b1c6c88c18827f04fc07dc0fb0fca05360a684030c3e0ed421f80fb0fba18c620e8dac8c5b10747ae461f829a18c2201c14d080603ea2c0c419077d15ee3ef8be0829b15ec7148aaf029915ee03a80fb029a16042bd87dd0c32167629084950b51148635b831f0a4115ee0a68581026a03ec03a859d0d0206442bd81ed181630541d2861f0fba14a444f87a31f1d003e3ec83e5113e14a438386170a0a3f7c87482010d62003c3a1459d83da30a22c0c14d155e03a22bdc17302e230522bac77f10b21ec41dc86fb0e0207642d4455182e61dbc8034477a04a401a15fc70b057d0f1e23b887083430a240d0422f8d9236e20a6c0fb0fbe195407d87dd121a39a207dc1f701f503f6294837c81f701d40f680fb029a30a43008be701d203f43248c170a1e244c1758c2d118208bc24a87e7127a309c44f84430a721dac3828c14845f167c117414d81fa0bf403a80fd029a0f1c0f68aaf09de2fcc711850d0a1e0bac60983311896167418d8364878f2abc318414d875607b40a6813518a10bfe07a82fe87671fac48642ff860a08dc38b40fb83da03ec17f8a9d03da30b411980e885ff03ec0f680e9153a01d470a822f981630a41988c2681f703f407d822f076613ba117c0fb0c61042e17f87b9088a20ac141841f045e44bc07680130216280439643b3887e0c541e341df862a0ab207ec1f701f902062fc80cb08460c6404040fd81fa077c0f68a9c83bf03f473480fd03be01d41d983aa89cb1dbc8f343b383da10742ba8e73122624841798aa9153610ec2a884e507662b0a2a8c31d0aa115d60f68aa9062e15448fb84e48aa310741638d911535077e0bf80fd81fa19140ef80fd076b07b461641df83be03f40f683b500ea015462882f30ede0b1c0b989270af6203424a84df18950ed60ef835986360ed20efc0fd0c6105360f981ed172103f603a81ed003a077c6148c7f185e03f4186814d0a1a143c17580f5101505362ef862111ae24840a6864881fb0c7c07e42f98e061d0a07ec1ed17f20be45f38529086e192460b850f12260bac49083650f9e1bb41b3880b01de167c6138331181610841ac80a301fa075a17cc5290846032c70a825d03ae309c07980ef06620d6460541df803a03a20a6c115057607b46ad4115861a0be2040c15b03be0534040811d21b2467a040c0f3010204521b2c0f30cc1090e60b8b9a80eb027c03a8242861f10b42158c4480eb18ec0348074843b087413d42b5861a0d92058c0930229027e03a82b5013e0c3c58d80b10fc62ca427d8b2681630c3c714864b01610dae298824c81630ad404f830f00ea2c9c594860306d62c4c058921886d72c9c3018b1b0bbe02c4074836b0d923f4c3c0430f813e0ad4531809f056a197459340b18a1e15d458e409f813e07bc15a8b6300ea027c15a80690161027e03a809f1c520c3c0bf409f83de0ad403a85810fba15443ee862d013e1f7c5b2462d8fbe18b22c0c07509f61602330c0810231160633081ef0c0a0ad403a865d16ca2cc41d689131242483c37692190a1e160443d466180ea062407487590931197e3f28b648cbb01d43fa81890ca5196e3ef8aaa8c9f1f9432746598fbe1f9463e46578d9e2fca325d21f00e90ad615a84ef056a01d4325830f1c51192e0bf82b580ea192c3ee853705690d963858364856b192c15a865583da1422329c30d0c261c2c2948b8b0e861d0426086b10dd1192e0fb81ed056a30b432582b503da177c03a84fb07a6194c310464b856a07b43258075185a0c3446c89150bbe305c5f384230196403c36487c5082208cc605465380ea143c2ba8c2285770c3422081c908460a0c065900f057607f40d4818d1145194607680f1003d035e1e18305046e024c35e40018002035a284c7e50a11193e3ef8bca8c970ad40744649a4322f9a2eac0f51acd0ad603a80690569160607a85808b3b10746f590e106bd15d607a870b0b01100e3ef8644856b18c43fa80751ea60c2421e80f50e1614a465481a1822e046401780dc831310f4141922480eb100c10a8074827f04fc58f81e9160d04fe0f981ed171901d609f80750af904fe03a84e7027e01d42ea8b6c827f1f7c03a81ed1886100c190807503e607b45c6841d0b1a30f48fb81a1181e069460c407580ea06245a181ed180901d60c4859d16fe1f7c0c484ef086e180c2ce863b039206242018b2700ea143428782eb056a16ac4898feb12421f3c3e686ed0ed615d409f42b5862a032c126c093023501d60c4859d0c0601d490c8b3880eb06242ce86030806) (q (ReplayFast.packedGroup 6 0xdae303855086d314a472e4339861a1c2c1b44173863e2b2a0a4c33902923f02075c60701d61dbc0b9847685f314a417c42e581ea024c172436787fe24921b2c43902f61dbc871832286a7147c08d85ad01910cee2299095085a32da032c60b1a910096012806484d7184c06681c90976147c055826a83ff082451b4163863e023c6d0403d9a76348c62a803d0f921fec22a800b02c60cec09c81fe86771904697830507b206f209cc42308da032c0eb8139028a19420b1c03d0f9211540058cb502c6098c0ff41639a5e058c64543178622044401182ff81e6007a172c52302310b0e2168896807b00f4691421b8d6a086c13d417781fe04346cb416985861e6201ec00b02d205dc3648c5503fe023c18884230196075c088814501e600f20bbc1771a990a161d1835284c7108c047846d0196075c0118145003e03cc1888110845f2f740f38c5482ef0c4462a817707b2070c0ff84991c2a11b4270417798aa17ac0bb8cf903fe385421182df019635042698cd882ef110c3bf817703fd07762218d9c82ef126406585bd09e61f6a0b4cd4d001619046978169060a0f640bb81c388a2070a0bbc00b0c8234bc0b483d9060a05dc0dec1bd1f9505de0bb816998aa32d40058d2f1916058c3ee8a3300d634bc64581630fba071c13f82f1085217ac204864102d209d40ee81ff83ce2f720eec1dd19b23ff479081510b7e029c47c85af0402041c3a9878883bb0c9c3cc84f51226029c3e385c90eb635020b1c1c704fe0bc421485eb08120dbc3c0835103ce244c48d8bdd0f32219c1a0863d02c633620e1c44f1f8506f62258fce82fb01f400f41778f3611e20b1c0a71e41056679081870385055629183648273023c182811080cb119c5964041828e055400f4023850a467a005c0230016010453c87f90be229c453c8fd714e629842d1806508360c5c1c382631f72421c1f88a6b07423e84534406594c229944208a69079621ba02fc439094d010600581630045002e0ee8a6d004616440ee802302b22d6c0998b030bda14cc58d87f3037a2d9400583190c222d7c2cd8b5d0a72168c3f98533223216fc020887121d2037c37686fd05da3fa45a8817d06761d443a987a908ba152c3a28b47116224741174041808213f403240419b2e0fec08c400b96be166c5ae813316062d6c5988841168e10e429c85a30fe618242f6853312ea446402f80df01ea2cfc13f800b05de1ae4020847f079e0cd4376845d0f6e1ba43b588f90fa204ac1ca400b90821b3c05785390c12105c2f681c50b5e0a8c27a875510c221947f5888d117a15140f184b70a9a05dc0bc813903fe002a0dec0fd026606f42d1853306ce03cc02f41dd82b2008c0ee8c0d013909464a484c710e907760ac802303ba2c7c0f38133160d0776011815903ba0c6429987f30b46166c2bb41dd804607740ac42398d9e0b9460b420f863e0daa0eec5330c1e1fcc2d1859b223248142c885c1171608e402f80f305fe083c0c8836704a21f840ee8b1316460dd64fa8c1683bb079c57d8b0b06c21b3c0ee4367873e1c1c24390e885ff010c12887e105fe0ee443742ff86ce079c57d82f105fe2bfa1b3c5cf16250bfe57d8b0b161209fc1b7853905cf0d441a5812080bf365c438902b002a017c089425184a22ca2172c639123506ce906891282b3008c0d98a79179a0564593425183ce2c4211ccb1503ce2bf2107cb1903ce2c020d9ca7916da008c0d98b6316722c9c0ac8b430bea43b459386cf081617ac60b8913038e183c293837501ea166c2c88b7f16e62de430582cd0a721bb42bf888c836706cc10784370c762d8c59c8b2702b216ac20586cf04fe0d441b781c71226246c3cc834110ce2d3c271863c841f2c9c5bf902902b107760bd8fa2836712ac5b1415996c6079c587402394ee008c00e8b7a804729dc01182311c2a032c21181d716f60c641b5880282971f9c5b3402396c22dec01187e116fa19fc5a08b6b16f62cdc5928b610856008c3ee84510fc22df4519844f04621b3c205831f0d72052c5a68495079e3f0c31a86f51665052e13f8a3316aa071c36783270f3213d448980a7093a1d6c5b885f91b0a0772011cb61164a2dac59b86cf081617ac5bd87c512263fac490887d0366052c177844b05e22d040ac8b5500462df4179865316ed008e5aa8b250e12378c1288b770f161dac2a2820f01be08a401141598bd61f1448989211fd6110411b82ff16fa0b341c486ed0ed62b8c17280df07ee256c162414b83662dac59b86cf0bd62d8420587c5123e2044592842b038e08c45bd845304722df416686ed02962d04186815916aa0e8c1b38269169905660ac8b6084732dac59b86cf0bd62d8420587c5123e2044592842b08a60e840d98b7b14660c7c35c8fcb0c6a08e427d878b03223e2a11ccb41166609fc104835083672dac59b86cf0bd62d8420587c512262484592842b038e08c45bd864916fa05645aa82f316ee06cc22582f1168208e425c891910f2244c193879905221d6c2c68b7083671b3c2f58b6108161f145aa82cd0dda247c408842b038e114c0a583a316822d3411c82e682b32c9436785eb08161f14489892107121dac16686ed02b20bbc1788b41078606ca0accb250d9e17ac20587c5122624841c4876b059a1bb448f88110856071c22983a102962d0418681b28297) (ReplayFast.packedGroup 6 0x38a426f80510bc203a424a84210c022c6c58f8b210fca14e459382b906322c4c11c8c17014e24640eb88bd18750ae630c8e2909be2c6c58f8b2701d20ae41198b1285731f9411c9219014e143428787470235014630c81ed09c60ae4028824f094d0ae627182fd080610640f68601092a30dc5558aa91546196c3fa8539077e139454d429781e603bc235801e81831ee430b916a81471edc35b85a8813f1f945b1407186fe027c038824f0755027e038837f02b231440f681e90756027c05182df17b5028e18a8419161630dc06581d706ba0f2c11282170571027e62881e903da10d40e3841916f20f2404f8c8917b6475c0a88f211a72029c209409f8fba484c21f83e280e30dfc0ac8071052e131404f83c908b6028c262809f0792116c060835f03d208542bd86051742305c48e88bf0b1e2f5c281859705d5116e1af81e9086a071c262809f079210641d782151522054479084cf014e2adc209c27f06b50d7e262809f07922aa41af80a3862a028c04787af0ac50d7e262809f07922aa40608419042a2e545f982c9084a155a164c1c509e2177c13f80af0826172c48e880f05920d6e60b84150d9e13ca14bc4c51a5a027a051c0a3075d01c61bf845b00e234b40f4829717a60f240608ae8852f12c48eb825583d22a420c2c7dd1221045e08c811700fa0322060cc5302a23c8405c80c506be061403e81c080e3116c1bf8071049e01d461b80c281470c5422f407180ea18141bf841902b218641d784ed03da0144811807114ca17ec060827f1fc60a5c1ad8a7b0fbe184c28e84bb090a095437586ed01be016401580a305de413a22dc59908b512c6629817d86361382043c08702f9116e1bf8d7508b50c7618e91f688b701d45548c37094d0d6e20c87b9087e1fbc30a880706b6116a253c62f164d0dfe0ac837f094e0eac25884b503de13ec0fa8b9105be3c845f780a70fca08e227dc0fb164512d60ac837f094e12c40f78c3e89630eac6148d0d029a071c21a83d103d22f14210815105be3c8463b80a704fe105436784f3093a1d4c25a84b104120c948c844f39226246c3cc8867064a2074152414d829a2d7a253c37f094d0cee20b827f03fe0cea1bfc4f309f607bc2a543478fce14bc25d83470e0e185c44f827501e614043ba837f0a79152e0f4847f178914f60b3873a8a6745a41c044f389f613cc61444fd83ea2e4227dc619086e166426f409181220812279c1f508fe2e42270c08f06a513663f28c2c89a707a45e4447f81ee10de73f8e288553139c5af41778372309a0acc4d9021e2fd40f784d2821f13640ac841905fa05dc0f482a908fe0b7c2ed8315175e2e8c80983ef04b62e9c2cc8ba904061dbc0bd843681230244087447f82b20aa490d817703d22eb4154815905fa486c2f481770c0a475c2d382eb18be390c65742a982b234b455e417782b22a5c90d8c0482b30f440ac817703de07a46538ba515720b7c8eb8599030e317464f8ca1085e32520bbc15907a22fe460381f5152e2e0c16f91d70b32061c5f18bfd180210bc5fb415982ee07bc0f48ba51572056465282a78fce0a9c007417797f207d43f28a9717063c8416f91d71ffa16645f18bfd1802180490c850d0a1e30145fd870702ee1bfa12bc41904ae096a0bac15102e9061e0a88f21030e0742153c39102c5047e1e4847f023d02867fe85c302a207241e4841908760ccc1b182a7230500de01b80a10551136626c8bf503da2cea135c26b0e21095e1f7825689b313cc270824f09b113865a184e709b203dc27044f389c62cfc0f78b1487271f9c1c9857489c7139c30c84df1c5113860f681f31705137e07b823089a7323c6968c92898f09cc0198d2a89730bcc5a844ab83e629e2102c1410409129e2cc80748933022408d447f811e028a23cc40905e22c1223bc6c905e640642be44678a5e397210fc3cf063e087c59944538ede0bcc21bc88709bd10be1d69019040505d63a98174885b1de43b143fb8c1605ec3b78880868b17bc20680af0676305c489891d0f32203c1a243f7864e10bc6e0887e87b714bc0668116856b14a415a40398fce1dfc42c87b70df61c0401c433b8d9e02bc6688c16807b0c6c01e42fb9c1a0bec29e403d863e00f469141138976440c82b40b78306362201ec03d063e3362035c51f233e0bfc089403d80d60c7c01e82ef060a0f6c1d483a3045e07e4095825907ca0f9c0e7833b053a2dec24f875b0bce02dc48c8d47117a153a1edc7a503160cea1cfc22922c90cee62a8d41085a079c5bd82d717b901ae18f8cd9063e11543ee8a3306220c7c6458305196a09fc62a81c70b16101c01e806b07f6113c0f3832716f62f743cc82d703f221dc6a0812b0eb6373a150c5fb04d506ce90483430f820a8201ec31b063e336418283f7063e11543fd803d05de0c441cf8d2f1e4e0cec1d48c791a1e328c69283db081a305c13f843703650cee697845508a6320c687840b195a162419d827f05270a4c44a44539a5e115420885eb0f8a247c408833b1a450f6e63c83db1a1d112e031850480230044006819687ef0fdc3f583f7064237ea1fbc3f7007a10b669183fb83d631521fbc3f70e6e0e7c3588645113d0fde294839f0e0e1f9c39d43db994609fc1a8439f86220c7c320432386d6221c1914047820e011c3cb4395811e046a1c3c3152339))))) (q (q (q (ReplayFast.packedGroup 6 0x134c06e424186d20902140ca370d72171a133c25703d2037212bc2411791090e5c4840f028509060f780dc837f06fc60581e91761036e06d81e903de2f120f0c3c51be6110405b801e837f07bc0fa8b84836309fc0e28344824304ac090419785ce0dba073c53901cd055617883a30585039e09d812081b316641d540a5864e06c2018c5e100e6029471480a500e600c430c80d909ce01d40738b1316462c7c1188601067e014418692190a1a143c17580f50e1605540a6cd9709d5039e05280d909ce00c459340d9814a01cc30c84de814b0294073849501b200c40738f2123ae169c1758bf31886029c2878c170d9e191c48e40e7806201cc06e85a101cd051e60a81f5170d03c60788c2e82872e3c0fa8c26823f356c0fa8e76821f180c1e980f183ea2e5a06ecb9503ea30b200ac011002a40dc06e40db89fa30a2052c07300620cfc09780a51ffa3c848eb85c1154203c401780710c02036c46c86210a1a050c55440db922a39ca017d1d71e42353c7498ffd0b7a054421083d1088a0564556802f01b60a2447c86f3069a34d43cd87da81e300c403980a523ae0cfc08f8071021e2aac3018f21014e054424a842107a203c405991830b4e1d4c10482eb017a188446c88631176370c5f68479184d03c62b48aab0c0603c208fc0a502b200c4555860323ae1664078c5a705d602f4310835d152902f62878aa0814b01cc1ab408d89ce02f2039c33f00e60234028407380620cfc0398c3300e215a430080a523ae090408f82fd0b4e2fcc175835d22361882052c073083216ec039921b05fa0cfc6198071021e0f2420c80310aae023c18d83ef084a2fcc5ca8c59183e0b241798c43124a245415c875306e2051c1a94073863a2aa4018c33f03da07bc0188073014a0144222893d16c5029603981ef0c0a029423f849501e231d46858c170b4e247417588bf0bfd03c60528ffd092a01cc23f81ef0c0a03c40a682410b32036468f8d110a72181460b9219122601542868feb118215140bd80df078e15c20a6c47f15a6065c60b40f1814a125403981ef1562036463d40a580e6168405280e786ae036651b80c98b4e0502052c1ef03d22f24039c2fd0061011614b9192806307bc0f6833f01b2011423f8495006201445ad8b6516ba01d470e814d122603b44608b51077206fa018c045092a036423f81ef006201cc1208599014a31d46858ce1085e3452052c04501b200c40398599048210e479080a71ffa17042de83d102a211fc21081ef038e0cfc05280c901ce03b466f84131716043a073c33f17160dfa064cd1f01da339a052cc6b01da31da039c49508fe07bc3028ad515a62ac40cb83ac80633c8405383d102a2125423f842103de18140e38c7d15ba344c68d82410b32305c6748d2112262474218817b0a723fac46088bf08260d6c0f180310ae6140c14086831669011606c81ef03d218641188357179616845e18045179207840398147014a03240798466814b18641188d0906ad01ce30c823103de07a41ab85a117860cfc03880ed176e14bc1e881d1004e31c2022c1ef03d203641ab8619046216845e183d11796039c18681e10a5e02940a38c53178a03b45db8441016e01140c181bb06e607041338072814b029408b80f1019247ec00f41e18c3208c40f781e90c0a04041218197923a22fc0c0c5031bb5039e0f781e91792036619f84190796039c02880d9240e13ba073c2570796125420c81c7067e054469691d71d3a029c0738c330482043c0388435030201540768c87082634da0c0c0a7191a09fc1ad8d3c81cf095c8eb8d2d0c82054474e833f0c32039c7498d4f059e01c440985690b4e2b9429a8fd51ed61e9c0f08181032e3e62167c06904af106419f83cb04ae0144903817e84af10640f4833f07c6036412b921b0fea01c45458a93059e03b454243e383d216845eb833f04aa30cc03884190b7607a41afc29d03d203b45f042bd839614fc06040ed82f6114a045c305079a0ccc11b83c11502022c00f80ed05120af21aec8d711b2248448a8c17183230fc1798c4485ef172c621415982a210840e48333088205640594241876e061a0dfc333037e090417b42b98f1a20a45c042a39e42475c7498d4f032d0a7e3f28b5e849f1f9458d40bd817a2ca44fa8b18848f1f942c3424182d6122205ecb1f182e2c4a052c28901da12fc05e80a4843b184c25d8246831b1f7c32f4045808a1d943b0829f0482059c0c684bc82b331a414f408981120872081c4b916c90146038815902060ae41278103054607a40288b0f0206014415c82fd095e12541518435038e0f2c1ae835f16e618042f08621083214e428182eb07c60c540ef80cb02aa0fc42c281d687c716ac59c8913123209fc20a86cf111a22f412884f7025613ca1afc2fd095e235c46c8921122a0d7c17985ab0bb62d5a1afc2fd16fd0d7661b8b6c85730bf420c80510ad205fc734849514e61f7c27787f5077e42042298a6a8547014418e8b26820701442b486191c5203a415c81ef06ba040c3ee87df0b3a2d92081c60100a238a4074861909be178415c81ef16b612545ae853906ba071c210835f16ca08cc598827f082a305c90c86cf1226246448d82511242223445e886705460a9417984f70206082409583b923050d7e07485690c3238a43f3859c86bb07bc5b142b98c32) (ReplayFast.packedGroup 6 0x2c4c2cf810e84070804073810502c614a458d8b1f16262c54594805f05e209fc11c836f06a23a6c11542019c2a0074091416380a22c5a091c0e901cf00ac00983150406169c09181e90056004c18a83bd243617440158013062a486c2d08163226a048c015841b07ae115c1f785e30b321e9c31088d9040204ac1b88c511896039c6094201922a20ec20b88fb03a61b2405391d08027048c0f4801280a7185c067851f0bee38340a190cb0dae0a5c10091930e26014c17d83f90e1d0246067809080270814616802b0c32048c0e78012840b07d409141639886143c61c414f8036058a091c02b029e0c648a8812283ff1b74706820482c70f3402084a08247053c0158619002714a40118319011e048c0b1849b07b2086c2d682dd1cba0904009801f0b4213fc176856109f217f43bc874d0679053e01581ff062a106c0a7821d0b4e2f3a10ec02b03fe106c1eb9207062a2e541de8605023e115c1f78257011e08745e98bb50a1e0bd42d08bd684af01c412d835f17ad053e04780cb03ae053c12ac111028a090e01182fe843b147c16e4203819e147c1ca41ff84ae00ac23680cb0846075c0a2808f062e00aa0f0c0f3008107562f391f283171804721418180ea0aa2007c7e7001d05f62f38be88103148c040415381b62bca069c40701a505260218392828f0c1417241438bee0af2094c42b0571049e20e9206823f106c1c340658c0a0192028c33f00a101c619f807081f7066420140bb898a03ea011c0bb004504160cc84e680d71294170402b8b4200ac696806b190e047c0358ab700d6041409382890056181461b8c85093e247445f85030b4e3202093c06b020a07a45d04105823e2fcc035c105005601ac6968aec820b169c0158d2d0b3200ac082826114fe01ac1d5803105d62b1c0b68e43025622cc5744105820a047e696802a820b01ac06dc255155102e640781d518e101ae2cc802b243600ac06d8261024e041406d806b0bbe00ac08f8c171226248405c8d3f1a8a080c1ac80548173305c48981c7081a02e429c8d4b196610e413f8799064e0d6467b4127820a01ac2ef8c51189614e405c410581b600ac13080311826036c015810519a9047e20e83d7240d04160188cd719b603b41ac8cc081b700c403580db020a07a45eb81e90bbe02e429c8bda820b2e544208c4a81b7036c609406b8056486c015806b186e041469c802b186e34dc015826100560d640158c3700aa03b469e4105805601ac61b8c4280d700ac90d802b00d6041408f826503d22f5c1eb8605093e244c490843b17a62f8421c87cd0ed602de05b817c823f00ac13281e9053a2f845eb80ed17b50416035803101b707a45da406b8062304c5ca8c5101ce312a015c5a701b600ac5f3860500d631cc0188c6105d6143c17a85a118e9036e2cc80db0056169c082810f9c860baa082c6010c0a30a206dc599005601ac2f08031198a34342d08d0b0a2e1d6c29c90a2805707bc01585a700d62fac2ef803117ca0bac28785a117da1d6c24f82f5123216cc7b640b9a34e305a015c5990b4207bc035802b187e0c2c018806b0056144c06d891b115e395461f80b90b6a133205cc03100d600ac06d891d117e30fc0c08c46805700ac05c860106164862069c4271abd02e603584090062303c5508c3d01b61d6c48c887918861f9c0ff828514663062015c0b90756034c015815300d607bc55581db1ca22a8473983e707ca029c489823912422a5c101812915361dac1e285d681a702e40358a7f006207bc54c8aa305ea02f605e8dda8173168406981ef00d600ac018810f01b6244c4908cff014e031405c8105187a313462382390252080c5ff876b03c2306a082c0d30a5207bc53f806b0062376c2818241061e31143768104821f236448a80db982e049c2888c0e81a707bc015806b01a6054c72880c501720bdc4898921014e07bc6218c5918a208e40948203180a1dac0f08c1e81a707bc53f806b1896034c0c08c4281a7144c20488d9122a036a035c06b01a603c655881ef1529034e035803101a603c42d08ad481e32b0406c849f123222f43ad85e11b85034e078802b00d600c40f78a990bc2034c71a8a97021e029c08f85a11545047e13f842908121d6c24f818b1226246448d88bd10ce11e4136834b0f3216e42a9410f8bc2172486d8aa3025647ca069c51d03de37342fd870b060e03e408780d3028a0f047f1867f15360f941f483ed15560ba410e86b9075611dc833410f9b9a436c1fe8145003d03c60358adb00d603760f78aa880d700ac025c25907d207e40a28dcd019a0b5c8cf806b009614ca06dc0310f86312c3ad8c1280570d5c13380dd01ea036c087802b0c32136c0f4810106762fe206dc35701ba03d408781c5005600c430c84db037e07a45fc81430bee163c14b80db02920af40a380f106ce047a0a1c02b021e07a401881bf04ce14740a1849f123a203c12180a718e10ae621c8435194d043e1ab82c3021e0ae2161c02b179600ac5cd80dd01ea2e9413f82b90a522e2401880df086a058c12082290dda0b647f6920e857300ac5e442898062319a0a4c183029100ae0fa835703de2e54015810f8e0e0ae2015cb951702037406f810f01e20a245c182f104fe00ac37682b98a5200c4120428981ea0372140d221068d090618f828118e103761ab824106d2)) (q (ReplayFast.packedGroup 6 0x3c07d8103875e00ac71440fb87561804050800f1c5200ac8178ad505ea14341be8ada81e304940b240c188fa0302050cd9901e1015602a80a1158d03c63f580f080e3003c03840f1887e18c4007802b121a05fa038cc3700bd003e007810301e1003e007810301f5003e0078103020a01c411d80510fba0d5c0a88383113e09d41cc410580e2040c00787dd025e0d5c71481051e4200bc7fe8d4f10261c1c13a8e530a15042e221885902621d2c37d86b90e3e430a082c103001e10da038c10300e2003c3f28ac0820735f408182fd1afa01c40078ac682031bb48b84071820201c4081c00f099d04066be807101f7003c15540d7860e1ae4468407181ae01c4078c00f0ab5035e21f8071001e1f7430c8153242a13ba038caaf001e01c471440c38602406a038c00f0fba1ae42cc83ab0c3a1c1c3ec889f04ea11841ab87e507ca1dd407881db15aa14e403880c315a501c628e853c801f177407d80710fba186422a800f080a13441f284d904b207a406b40fb80e2003c2028599020501c6038810b0b32003c1ee80718fba0654910807081770964118407180e2003c14f87e501760402038c0fb001e01c491087e5198d03ee3f280fa82030a0468640fb8502488400787dd1466338c07e83270b4230a46508d0d1a2a31dc0e3843504fe1b3c20887991226118a007c5dd001d027e1f3853a801f027c00780d703d2136206bc7e5179102be0b380ae813f177404f40af827a1d0204fc09f001e193c0f48508813f027c00780e8813f0a042d080fd0fca003c25185a7001e027c0f48bc30a7204042f087dd018606fc30b87070a521f6444f80d707a214041f783e50a0a130c3ca81e106e1027e07e809f0256168400787e50bc22e246128c2717ce02bc20b853903a620f4079c8bd0a99027e007809f0fba003c1e885a10b4e1f942f08601171230946138be71846071405785390d9e143c37b84b30c2e1c1c294889f0a020e740e8409f81e6168404f40f38fca302a04fc7e517123094613884117cd011608981430089003e079800f01f630dc04f81ed09b103ee079800f020a03ec2574105801e03cc08187dd087e0c6c81341038c3e02ec04f40f3801e1f7407989110ab103ce025826101e612542d3810281e716843f2800f199603cc1318c7a81e7187c68c85390bbe030a007c00f01e6041461b810b8caa0632082c0f3001e03ec00e818c81e71f9402585a701e61254081c3d110dd03ce2d080f3011e0c6471640f3a436003c2b682470a7215742f0865901871d6c274400f85021f943ee8521020604d409f8b5b01862cfc12785690fba2d64287882d0e0e14a4007827503222d441d8848702f603cc7cd8f6505a23e12081c0c3105a0a9a06bc7dd04ea15a4243800d08dd030e3ee81950fba18b415a855880eb01d402c807380be07b40fb81f30bc201cc61b80f7181501ce02f80e70c3208c45c2807300a1016602c828100bd016603a833100be07b40fb80c3186e07e412c83e900b2309a061c07503da039c30c828d04620b1c1908d6313f901d602f80e700ea030c61b85e101ae1204039c073019e097a06bc05102c607a457f40c380be039c30c84df162e07bc5a34075803a017c091825907d207e409580e702da029402cc075063e033429783db00b2046a052cb2103de2d7203ac0cd233e047202fc0d70766035c0738075020a017c00e8b7880bf035c06180690216039c0828051169e042c073810516da030c085810501ce040c5bf805f038e041407384390822043c08a8b57167202942d5411596560dd459e410f86b2035a081c0c30216035c02f810501ce176c70a80cb1d3a04ac081816d16e9040e08281028187042c02f80e70185042e00e80d682072d5c0768b7281af017c073810503de2d8c073810500be07bc5ad81810c3208c406b8103061a1c240858b310316043c43d410b81ce042c08a8b468207039c02f81ef0302041430c823101ae071c0288b3f168e10d408a8b31081a09fc70e89130f320c9c4c88b5081af017c08280e703de2d8c09080e7020a017c0f78b5b16ca060430c8231028e2cc470e818b122621ec49080d70205051e073818100be041415d8e1516a203b45ae412181ce041402f81ef16ca186411880e7020a01445a38b3f00be10e45ad85df030225d430281c7082204545988e1d04fe1b3c489891b059a3fac490879910ce1bc4377838906560ca409081e302f215ac90c888d04a212dc10582a4824309fc07080e30596082c1a8411581ce032c2118e1503ae2d74095816c80bf039c0828b27063e017c0738105003a2c9a02fc0e7020a017c30c8231022a2c9c073807501ea0ce438585290a0a051c1d8411581ce041458f807516462c6c5908b1502c614e408a8b1304fe0bc40cb41158196108c046c12103ad017e02f80e7020a2c9a02fc05f011a0454073810500ea2c8c58f843d03122c4c0c582eb0a6203d40d09224811b017c0738075020a1864046870904622c7c5918e151626062c175810f8a621bfa046c05f01ce01d4082861904622c7c5918e15162602340c580d705d5017e02f8aaf0246039c08280751c2a2c6c58f8b1316462c5411c818b014e083c175405f821e0804073810500ea017c20e8b231b22023202fc20101ce04140b18af9163e2c4c58a8b2900be06c2087c20101ce0414101861b163e) (q (ReplayFast.packedGroup 6 0x79c6244073893e02e448e4055801e16842d2807317ba351c66c84551a9a35042f581c50c0e0152039c5a100e502365ef81e718ad01ce26286f5146d01660bd83f680ab04ec29c849f12262474446880f00b2103a029c00f186100de1c8844b206900be06c8001806e00040178421202900be0078053000200dc0ac8cab15b22ad4566802f15ea1f841ba91d715cd00be000803700a607240174053801e00040a88711006e05646558ad915ce2b3420585eb00a62bd43f0817500a9014e0078001195600dc5538ad908560564566817b0c12054402981e301be0f4443981c9088a1c548184053801e21144958af304762bd43f082f2800316940398037055e003c00080530fc21f7401b819515e9014e0078053000200dc56683270746011455388f10cfe2bd202fc5451ad60e12029c037011a0112000c00f00a600dc0008c79003a017c6878c2b001e3394193870b0cfe147469280950fba035a04ac8f107f60e8411483070d72131c39f405f801e02543ad805e812b003c2f58ce5093a244c49083070d721c2c33f8c2b1a4a33ec3b782f30fba0252029c037011a0072000c00f006e30ac00e823b0426349468785eb00023394385809b0eb6014a04dc76f08720c0420880550fba1ae404ac17b064e1cf43648db912263fac43e85450e360e32000c03700020072046c3c5060e0f0411b8303057d00de2d2800f157600dc69680448107003c6a6405593ea1f0a01bc03700aa01cc2108083001e2b7c5538ad9159a2bd4304817b0ede1f843e68927101a076c8038aea8107015401b807307a205442b4808323ae0a8c0e0809504d1020e0078af30fce028201bc055078a00dc20e83bf08760d8c3fa808302a20ccc8c18519049236a2041c00f19b100de02a8073084205441c580b30ea600dc0078ad915ea2bac20587e10a72179c85187c2806f10840a883c50666460c0e48e451e42475c01b4073801e2b1202ac073181a003c02a8aa680eb1f8462c407380aa1694038c00f18a901562d0805480b7003c65a40558b4a003c0398071085618240e3841115d62aec4a98af50a72179c3f0849f1226246c48f8921111a219c408920f07120bcc57986ef0de21db45668055156a09fc178807b0f320d0413683510366026c366846880ab0f1429c84230626015402d80d10119016e21181450306016c0eb4073801e01c42d28aeb157601cc579800f0fba14e4304882d113e2b343b5817b1132220c462857280e7003c2d2807305e22bcc2308ab480e7003c2d286171ba62b340a58af280e301c4606805080e301446ba800f15b1017e2d08d1680ab020c02a405b88463f8c0e085bf0106443c06840598bce1d6c264920308c5015611e8da080a740bc68b40518b4a01160078af28057003c6a0401d801e348a009cdfb001f004c0fa81ef03ee007457c802b001e017c12c83ed03f2011400e801303ee07bc0604045801e00ac00e801303ee07bc03a8b268057007400981f703de298a00ec013001e039c01581ef08921864160846d1552007454c8f21017e0f4410b820d06261ae485c88cc803b004c224800f01ce07bc0158619058240bc55183af075620fc05e8044802701540288013039e014c00e863280ab014400981cf01d1014e0288013039e33b46ba801309560146029800f005644fc009800f00a1014e00981cf0185014607381cf06ad004e009805100a6016402a81ed003a2e5202ccd75152101566ba8b0e80a7014400980e880a3014403480510026003c714805f04b20f941f49225076a004c714800f00be09641f483e500a24894029405180a2004c6ba807109dd014e0098b6280a3004c028800f1c52014c0398b4680a7003c0098e2900be014c03a81f90256072402a805903da05dc6144055801e0752029c0530027016c00980548187003c07380da80ab003c01580e7227e036a009c00f0056016c89f800f0056004c0738af7205e0ebc1d585e115da2aa429c80ed235a015202dc00f01ce2a1c007802b107e40bc07383af0756004c56e8ad515a62a740768ac900b6143c2d38ad080b7003c073802b075e0eac8178ad5107e2b4c21186010bc201143108ac111b2054479080b3014e1d4c2db40018846072402d870b06020a0c22081fd0186091400081a9056d01665af81b916b900c60dc81cb08020a5c11a4013801e016400980310476016400780130fce014401880a1927a0fbc05040a58fce1dfc08540a1913e0f4413a8775044a0a1a02cc0130142003c30c805901ce137c02f40598142037456d4013801e01640738013014a07bc0fb8b16814b003c02c80e70026028460581ed168d016600980a1158207bc54c40458c02003c17a4013808a028400786190462004c1604045814a003c02f825907ca01140fb81ef01ce03ec02c87e709a22c8a07dc04503de07dc00780a501ce2c9a060c2a116450296050800f014a38a4817802a814b02840078103008a028400783ab0c02029471481ef00562a8c1f082f4814b0374022c0450b1a003c07d805f050201143be8615001e03ec02f80e7067e02942fd81c907020304108910317810296022800f01f6017c2fd87b904d5011600780fb00be033402280a480a70ed45b140458c2e147c02982810089029600780fb00be039c05081f9025602940f68c2902da309a052c00f014a05b45af40fb8142) (ReplayFast.packedGroup 6 0x14dc3cc814304fa0152008c083003a114402b80bf00f2020c00e8099018201c40258537028605ec09c80fd07460cfc7c48011015206f43df81971f8a03346818cf48153020c04c80c1003a015c05f83a3067e190424982d70056199c3ad8fc48097020c00e80990182015c05f83a300b6016402580fd032e19041788fc28133073c0e04083877a01e60228155030a05542cc814300ae02fc041843305e6249441d891500f2016c619812710be00f42bc80c101fa0c9c0e285ef11f61e34402829500e2074c1a781b480f3054c02b80bf010616640a182f3125221ac4928915107605543038433030209fc20a8375018630dc06081c50bde23ec3c6880507fe1b343658753064a0cbc196803d08320dc4095815703a600ac054829b015a14e403c809905aa1bc42344155810616640a18057017e007422a840b030e016c02c80fd02aa0dd401e81db23ae07020c3c455010616640a1801d030e03040f38070830f181c02b80bf0ede47844928915027203f40b78375007a03dc0ed416f982e127c0ed82d70055054e02c80fc80af015c085816900ae01140a9800f02160f0c21d82ad01820794038415380ae042c0a98169803a07ac038415380ae02de085807103ca05bc61b80c080af0f0c02b80b7030e16c40e0405780ae02de017815280af00f41e18059001e104403880fd00ae03040e0845f077a07dc3ee808300b610e40d880c30f3610ec05b405780e2071c07e83c300960d8c02b81970c8200740d68c17037a10ac48987fb10d2110c33e86170efe077402d86ed05e209fc0b441fd858e05da0fbc3bb087a0c2422b83e9051505e61d383a902f107d608a8163034a05da0f9c6d90906059a0f7c6110a9107b6214827f052601ea0f4c52b0499078e412853283c3309c0f88b8e835b20b422a409b813607c40f28c2c8347068c0d68f4c83bf05dc05e832302c504a609481e28387030c790815105be029c0cb80fd04fe305c20a84f2837b070c0de416f83d601140b781df044e00720efc0eb03ca05bc0f581e903c22f2400e8d1f0bea18320b7c1e903d605bc68f81eb0b2200720b7c1e9008a07943fb87dd028603041e5816f03be0c5406590b682df0854041860b087210641e5920700b6030c2f580c1038e065c07e8641082a305c13f82cd1226247c4488feb12421f341ac829d02de0dec16282cb06363f0a0f4c04503d6079406181e90fba07b40f780c1092a00ac17e8083173a0d6405f41ef8fee07b63ee8bc9003a125402f8bcd1a3204ac63d85390bca305c079c0f3123107a602281eb03ca07845e492050039078611380448187076c68880c30fee310c0f080452256030a0f0c0570016030c2fa81e517a5076e02b800b03d6310a075c5270089015e2d280c280a332ac07b800a808b2aa402280510b4a29e2028c05103d62b6a028c04500a22bdc02b81da80a3076c0f083ab00a2011420e81e90fba0efc56780eb0b362bb20f4c045058e2b3c20e82e283c3164402241db83ca2a42028c045007a076c0288cab2135076e0288adb03d629e2028c0450fee0bf42c08af7159e014453c81e515223d0c24a859102562bb41d585e706d614e41cb41bf86c2155207dcb8101f606fc2d28afa837f2e840df81eb173506fe07d87f91b7905f6095817c805318fc014414f8cae310a039cc170245019635d831f04f101660328599062206fc02c8311037e023c03281c10a5201cc08c85ad029e090a0e0c0710182047e0f3801c80cb166490d80712436047c05f831508360f6422b843f00ca486c04181c102860c5422f87dd0712249c406817b200e486c2d0802a83831dbc0a141bf88da023c065842304aa075a0dcc40b22c502ce07687e101d102863ba876108f500f660980b3176a0794050400f801e00f2005c00f001506ce007878a8343003c7044197801e34ba0cac00f164906360078b368317003c6014189801e2d020c0c00f14ad05fe0078bba82f3003c65f4177801e33920bac00f189105960078b7082c7003c68b4159801e350a0a5c00f189d051e0078bd8828b003c68e4143801e351a09fc00f172504f60078c408277003c60e4135801e3042098c00f185504be0078b608247003c6874121801e2d3208ac00f1991044e0078b54821f003c5be410b801e2dea083c00f161904160078bf08207003c63c40fd801e322a07dc00f173d03b60078bc681d3003c5ef40e7801e2f4206ec00f1765036e0078bd481b3003c28a40d7801e2eaa068c00f1945030e0078d3a8183003c5ee40bf801e33e205ec00f1a4902e60078c56816702cc050c0a1169d02ce0078cd90bea2b1c2939117001e33640f587f71995028600785a519b1026e5e481eb1729025636d8da481230c4424c408d8f761ef408340738626107c1e682190446094c35683370351017e2fa856680b3003c0048bc700b21f740078d230a5228dc0488c7080b3003c6648d230a5216840398d1680ab05ec7f5887d00bd002600785a5045e003c2d2808d001e01542d28ddf00122f645c9800f0fce03f45198195113e2e7c5dd8bab0ed60e8c02c400980aa168400785a50012025442080fd09b500262d2828100110246110817280ab003c2d28055011b2ecc0f38c1080ab003c2d2822f001e1694046800f0b4a01542d0803d01362f44048838f146d026e00787e10a5216942d08073012b)))) (q (q (ReplayFast.packedGroup 6 0x3c091809302061b3c09881c7010e05dc05e80130056009c29482b50d7205cc068874305f234cc13f86ed05da087c0288115064e0a6402f8098812b16340b14093810e00ac013809502ee02f4098800f0a520ad435c81730e860be436486ed0126014408a8411064e017c1b2809982c616340a2402f810e02a42c6802e812b021c005802b004e003c15a86b905f2024c0f5802b0276014c0568135034a38540a14093879e150a045c0270a5207ba043c00f0056021651b85a1019101c61dc87790ec228d421680a2806b009c01a807080fb06842158429084e062c4e0813a80eb0ea409a40718076046a034c5290a4a00aa02fc5e70eb6118c0588919041221e451b8355026e002a02dc0270182032c0ad809508e101660b3823f098d01260f881948003007402c83ab155e0b04000804880b31f9c35c8019804e14a400c40438a4e055a01ec0cd004e05ba014c0270126355a013c029007a0c6c01380431a3d009e013803d00520c7c628402783d6009a021c11f0266009c014803d063601a40f581f1172101067a080c71e7900f62c8811e80530c7c014831b004e00f40f58041179100a618285690086047c2fa83110c8214b406680850b46166c014404380b2047c2d1838108b101060f28026807b016c5ca8311008601040a78027007a02d402c81388083047c02087dd004e00f4198859b0271010e18d8c2d00b6047c038804300ea2e54188811f01ee125402f814f027204ac29c85e701e61e02038c569004e06640c88311023e0bbc5ca85f501ee12547db814f0c8204e408681090bce02141f58075034606e202dc02703e20c6c61640598b36047a014c5f302a609bc0148464808314b40fc80cd02f1009e08f802700da009c020811f0a5a17cc1888059219609bc2c885a302a2407c014c029001a121c16d4059823e183c013852d01fe1bac08484970b22166c3d987af1d41010625d811f0c1e14b403687330e5209bc07f8506804f01c408f4025a0a201dc08d401b87721654210838b0666016a00ac381017e030c3dd80aa8013002407d802b00b20262004c02b0012037400a817f0132022c00480dd002a05fc04c811f01ae0094073851f00fa009c00d80ef022d009e02080a10306009c043811a81430edc0e8405582520e7c1694025804a015405980ed013208e400780a719fd0266012823080ab003c00a817f001203741dc80a480130094015813f0462166419f802501da00240f58106802b04fc01280ed002a07ac2cc8106802b00ac01280ed002a00241184015804a08c400780b707a2168405080db0132003c05b87e7027e051c0bd86090056047c1bc828f004a03b407088c311922454423854501be02bc228844f1f1206dc02a81110a5e0052057c7e7023e00940768409182e1f1407386c90a5e02bc355874481c314e446e8572816f04fc0a3817b0c12009407680b301d207ac3b782f3020e249c2d0880d200e036a03dc0e301c20b2c05b835080a301ec0b4812e805b003c00583f3008a003c3078051005a003a028c00f001605d458781f900a204ac01e859116f2166c0b68b7282f317cc315889d007e05420b7c52d0be6166c0b7417596c6079c593402d80161fdc016416fa196427c08d416980f605dc1d2811482b319348b786f282af14a40074155801607ac09e41539b6242b20a8c59b0b4645a20a1caa30273312c0ba81430ff204e20a1c90d027305d42d287f3164248140f04127827a04141b7818a8203249446187cf020215c208fc31f001d04660ac87e102c5042e0f5805281fb123c17540d3891a0baa063c48b05d5031624882ea815f1f9c05740a18fce028205dc0bb0091030e30981f280970c7c02540c1a0a206fa05fc24b03c501960498064801311240044091818e0242010c08d004102561898094816f07ec10540b1882215ba00ec591003902b60ca81f1027d01ee0bc807a815307d409740998bce17bc06d408f8e7e003a02bc057153a0794543407d80fa434a041c6d902ce02342a0407b82260e8c090402f822a05140fe80bc80570094015802f009100463fb801080f301b400540718b4a002a034cc2903ca2f1202dc1411085015e0f581f114f9015608c82c0809714c4058402b858200966ba800e803b488400740138816105408140118fea003e00e80130022009407e840d00ae02fc0388431038e0074007810b064e1f740f28045018230dc0618c1712261e6413f806900b50096022800f021601c401281e50181009601287dd00ae02fc007810b00220e9405440258026007600e8071001e07ac0854011801e042c0b4803d008a02dc007c3d900220114007830500b5003e02b80bf00560074213804500220c4407e8415001e0bbc0cc818104fe023c03881c7009603040a8842101ee3c840e181970c82029c07f844f1eee13d47b48f5b065a038c07080248097047c015c011008a003c17e80788023020c02281c1002200f424a80f71e4203142d3846e8023020c00e840b00ae02fc2138079064e0e8c04c80c100221f7405480fd02de244c48c891f10f22044069807b00b6111403881c70f3209f414880550eb6050c2c7802a802301c4041801d00ae02fc1d180990182004405480fd1da23f1c02580788153015c05f80cb1c2a108c0eb817d0055012e02b80bf07460c9c205842705e205bc02d8913088a) (ReplayFast.packedGroup 6 0x9c02a400d801a018c025846e808b00cc00c800307620f540a08045122e09da022c0030032050401983d50762003473682768023004490b845f004e011202bc04100ae03940ce81ab01a63e3202dcf4b018e3d2202bc04100ae03940cf8f4b018e3d1a020c04100b63dec0698f7c809f00ec26b8473009e190c103405b8082016c0628f7880cb034c07e8f9680af3d5c7aa80c71eb100de00a80290072441c01f855f09ba135403580570c86019409280370a8d019601f8125120a0582009c0690025017e25680768083010479f405b81fa031c79f40598786064a02bc0150bb1015602b809c800301e4000405388b20002028c4650001012e1b68000809301b400040479f6a000201ec625000100e63118000806f164c00040338b220002018c7f3000100be28d8000805718ac00040298c4e0002011c5f5000100862f98000803b1694000401b807a000200cc59b0001005600086290b864464009c0eb0001003e2ec856501e1001600080050fba1132004d1170001001e26580008007168c000c00f0056000c2ea8013089200ac04280030786002435c802700021e0c11f80150c6a131c00383e50175005600183c300021e0c11f839b0056009c35c803304e6004c04280090dba1d7c15982b1001607ac00a80ac8003002400081a9000610b400486db00561b74294809108e9000600984490002102c015808500521f8400183c300fa00243648027003206540058189031a182c0dd816704fe0bc421681650bce1f1448982311fd621a41ed80df00a900660098001005602142948019089200a43f0802b004e08c40f58105031601d421080f702aa08e405385828033004c22480010056021401487e100121b2411881eb020a062c09382f101ee07b409a40038026112400140139aea004c001c6b90056000c3f38018802700ac04280131aea08c2009c02b06b2007419983c30f56058c2f38233002602140a480bd084204c400486c90d7214a4013801b059a1f743a1807105da1174116401b80560d6400e833307861eac0b185e7026202140a480bd0c1610e41198013025e002436486b90a52009c376874300361f740a287c502e214e4489891502023fac31b401d805602141ac812f02620f0c00486c90d72009c08a801d028a05c405a8163085a17e401c80bd005e1f74010803101a200dc01186db0daa069c023807f023900de37786f1026210e408a8411038e0f0c00486b90056009c081805904fe048c60b89131fd61e64162832b065201ea018c027046e0aec263402f80560d6400486c9022a0214097801d028a02d40b181310c1205c401585290d72009c3a186ed066a04c41e18039017a10e42168411038e021409780090d921c2c17c82ed011603440ec81670cd6040c3b5812304f61f442f5806f124a249c48a8dc110721f1c1a48343035d00760158359022a021409783c300121b2435c801d0f0a00bc3ee87b70ea6163408c813708c6246445e8376805f16340b1813703a9002635c802b0a52009c0b9808f0fba1fd43f386ed001200bc09880bd241e249448a8031022a127c04a40318056021429481730fea1f9c0018009003608c2017c02b010a00bc0ca80090a5205cc3fa87e700061f7435c8027011e1c2c018858d00360e0403a812701960244107846e80631fd4118402f805614a40b987e7010a1fd4014800300121e141e186b9004e023c37687dd241e24ac422802f02d6027c0184009805614a40b987f50fce1ae4013808f0dda1f74042802100fa00a402480370dda00ac0a586070f9e249448a878111f617ac004838102790126015852902e61f9c04287f50fba1ae4013808f0dda0084014807d006e052c30387cf124a2454118838102aa17ac3678903020a08cc70a81350eb6050a01bc02b046207ac1c0800a806307ac05d800a805f00ac01382c501be08c40f583db0015008609880bd025e05149078171004208c2014c10f03d602e2010c02b0a5204c401389251256245442282c501be09741ed80730205005670a85d2800700ac00187fb002a00a406a805b01021bd40104029802a072400187fb0d7200ac2948087004e00a401783cf084200c422380370e7e1c0c37e845d043e057417681591c62012c36340378056009c04485290e3a18d4138808d006e1ba4032827909821b0c03f89d901de1cb2018c02b0a52009c07a870b01f20532017c0870052002c00187dd005e07ac08280b9027604f409a8375034a052c2c681428053005400187fb0d7200ac1c086d901ee0e3c01387b304f60fd484f40218f6600a200ac0870461000e015802700a2000c06781e903fe003a001c02b00a2147c0438027002600540bb80bd025e04c408181c7001e017c068827f0d7205cc3a182f90d921bb400182310bf6033401081450532077c3548114804312ec3098082802b024c007802b00a2147c2628087004e00540d981910d7205cc17c86c90db2000c0188f9d1f3e036445b88ef229e03140638f4f00423e5200ac099010e0054018c0530fc207ac0874015810e00ac0188049032a06340c4816503ce0bc46e98009002a0482024c02b0062021c0f58049028600240d2801502690266043813b03d6044a049c00f00bf0ad40154051810e002c028805f03d604ea02fc0510126021c005810b010e002c1d3802b03d6049c15a800e80a3)) (q (ReplayFast.packedGroup 3 0xf40128017012e014402280030032007c7368ff5003a00cc006800500a611cc321802500c2005c01184d7009e003c02b802c804b007c01189050a8e4612003c0070021007e01d803f008d004600e801100aa000c00c8027004a00840048011003a00c404d802c801b0044019801d039a17142e681c9039604b400681910096015402180350056007c018805d1bde00b2025c01d0b9a1714008804b009a1ebc015404d803a072400180190282004402a802704e5012e0e4804300a900360e5800300320504019801d001a12a483a818f1cda019c13b400d803a072c0e481cd008a004400180191c9a003400f803b009a) (q (ReplayFast.packedGroup 2 0x2e0028033003a0162003c007001500260108013000a1ecc004400b80b63d1a003c0651f2603147c84005801a000c019801d0032001401b8007005e002c03b815e800f00540148039095211cc237864309aa081a002c00300320044029801b0032000c008801f08e6190c0298005001a00cc00e80070062) (ReplayFast.packedGroup 1 0x3a00143d98001002600143da800300660064006800907be11bc401800b0082066c003400d800a1ecc00c804900bd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33573 : (runProg 6 (evenMask 217) (s33573,get4 s33573 0) p33573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h79 h80 h84 h98 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4422,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),(R Z5229 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6198,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z174,Z3575,Z174,Z174⟩,⟨(R u29 Z1050 29),(R Z4754 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1796 103),(R Z5469 u56 56),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),Z6432,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z383,Z3849,Z383,Z383⟩,⟨Z1231,Z4909,Z1231,Z1231⟩,⟨(R u103 Z2024 103),Z5710,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2818,Z6622,Z2818,Z2818⟩⟩,⟨⟨Z537,Z4102,Z537,Z537⟩,⟨Z1370,(R Z5058 u79 79),Z1370,Z1370⟩,⟨(R u108 Z2224 108),Z6014,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3033 124),Z7312,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨(R u84 Z925 84),Z4518,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1532 93),(R Z5257 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u44 44),Z6244,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1117,(R (R Z4775 u8 8) u79 79),Z1117,Z1117⟩,⟨(R u108 Z1853 108),Z5536,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6470,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1247,(R Z4930 u79 79),Z1247,Z1247⟩,⟨(R u103 Z2062 103),Z5742,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2871,Z6681,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z570 16),Z4163,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1413,(R Z5098 u56 56),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6054,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3087 124),Z7390,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3458,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z972 84),(R Z4607 u56 56),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1590 93),(R Z5280 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6292,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3716,Z282,Z282⟩,⟨Z1148,(R Z4827 u8 8),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5594 u56 56),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z6504,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z483,(R Z3999 u8 8),Z483,Z483⟩,⟨Z1309,Z4974,Z1309,Z1309⟩,⟨(R u109 Z2121 109),(R Z5843 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2890,Z6758,Z2890,Z2890⟩⟩,⟨⟨(R Z612 u80 80),(R Z4214 u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u84 Z1447 84),Z5139,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2315 109),Z6094,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7625,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1028 84),(R Z4733 u8 8),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1658 u80 80),Z5432,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2549 113),Z6392,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3767,Z314,Z314⟩,⟨Z1193,(R Z4862 u8 8),Z1193,Z1193⟩,⟨(R u98 Z1967 98),Z5656,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2781 u126 126),Z6584,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z507,Z4051,Z507,Z507⟩,⟨Z1344,Z5007,Z1344,Z1344⟩,⟨(R u108 Z2178 108),Z5976,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2976 124),Z6971,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4322,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1477 29),(R Z5189 u56 56),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6148,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z4435,Z883,Z883⟩,⟨(R u29 Z1502 29),(R Z5235 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6210,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3585,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1082 93),(R Z4758 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R Z5495 u56 56),Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6440,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z391,Z3856,Z391,Z391⟩,⟨Z1235,Z4914,Z1235,Z1235⟩,⟨(R u103 Z2028 103),Z5716,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2822,Z6656,Z2822,Z2822⟩⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,⟨Z1384,(R Z5062 u79 79),Z1384,Z1384⟩,⟨(R u108 Z2269 108),Z6022,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3038,Z7332,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4534,Z936,Z936⟩,⟨(R u29 Z1555 29),(R Z5262 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2478 108),Z6258,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z255,Z3671,Z255,Z255⟩,⟨Z1127,(R (R (R Z4780 u8 8) u56 56) u79 79),Z1127,Z1127⟩,⟨(R u98 Z1857 98),Z5546,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6478,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨(R u29 Z1260 29),(R Z4936 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2066 103),Z5756,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2875,Z6688,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z577 16),(R Z4174 u56 56),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1425,Z5109,Z1425,Z1425⟩,⟨(R u108 Z2290 108),Z6066,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7501,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3471,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1016 84),(R Z4658 u56 56),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1606,(R Z5293 u79 79),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6358,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3724,Z286,Z286⟩,⟨Z1157,(R Z4838 u8 8),Z1157,Z1157⟩,⟨Z1934,Z5603,Z1934,Z1934⟩,⟨Z2734,Z6520,Z2734,Z2734⟩⟩,⟨⟨Z489,(R Z4010 u8 8),Z489,Z489⟩,⟨Z1317,Z4981,Z1317,Z1317⟩,⟨Z2136,Z5856,Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z6771,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4231 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,(R Z5144 u56 56),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z6106,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7680,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1032 84),(R Z4738 u8 8),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u98 Z1751 98),Z5442,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6398,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3794,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1198,(R (R Z4872 u8 8) u56 56),Z1198,Z1198⟩,⟨(R u103 Z2004 103),Z5662,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2785 u126 126),Z6592,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z511,Z4063,Z511,Z511⟩,⟨Z1349,(R Z5017 u56 56),Z1349,Z1349⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨(R Z2997 u126 126),Z7123,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 Z781 16),Z4331,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1486 93),(R Z5212 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6164,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),(R Z4454 u56 56),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5242 u79 79),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2411 109),Z6218,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z185,Z3596,Z185,Z185⟩,⟨Z1096,(R (R Z4764 u8 8) u56 56),Z1096,Z1096⟩,⟨Z1837,Z5512,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6448,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3868,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1239 84),Z4920,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5721 u56 56),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2829 103),Z6664,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z561 u79 79),Z4130,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1396,(R Z5067 u79 79),Z1396,Z1396⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6030,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3079 124),Z7362,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4551,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1565 29),(R Z5268 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6270,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3677,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1139,(R Z4802 u8 8),Z1139,Z1139⟩,⟨(R u108 Z1864 108),Z5558,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 Z2665 124),Z6486,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z466,(R Z3975 u8 8),Z466,Z466⟩,⟨Z1278,Z4955,Z1278,Z1278⟩,⟨Z2075,(R Z5779 u56 56),Z2075,Z2075⟩,⟨Z2880,Z6700,Z2880,Z2880⟩⟩,⟨⟨Z593,(R Z4195 u79 79),Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z5116,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2301 45),Z6078,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3096 124),Z7540,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1020 84),(R Z4678 u56 56),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u16 Z1626 16),(R (R Z5299 u56 56) u79 79),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2519 113),Z6370,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3738,Z290,Z290⟩,⟨Z1167,(R Z4849 u8 8),Z1167,Z1167⟩,⟨Z1948,Z5612,Z1948,Z1948⟩,⟨(R Z2757 u56 56),Z6529,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z497,(R Z4027 u8 8),Z497,Z497⟩,⟨Z1327,Z4991,Z1327,Z1327⟩,⟨(R (R Z2160 u34 34) u44 44),Z5956,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨Z2942,Z6798,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4239 u56 56) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 Z1455 124),Z5160,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3237 u61 61),Z7789,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨Z150,Z3547,Z150,Z150⟩,⟨(R u84 Z1036 84),(R Z4742 u8 8),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5454,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6408,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z332,Z3800,Z332,Z332⟩,⟨Z1203,(R (R Z4890 u8 8) u56 56),Z1203,Z1203⟩,⟨(R u103 Z2010 103),(R Z5676 u56 56),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2805,Z6606,Z2805,Z2805⟩⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,⟨Z1356,Z5037,Z1356,Z1356⟩,⟨(R Z2211 u44 44),Z5994,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3020 u60 60),Z7180,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4354 u56 56),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1490 93),(R Z5217 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6172,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z921 84),Z4495,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1527 93),(R Z5249 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6228,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R (R Z4771 u8 8) u79 79),Z1108,Z1108⟩,⟨(R u98 Z1847 98),Z5526,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2616 113),Z6460,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3876,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1243,(R Z4925 u79 79),Z1243,Z1243⟩,⟨(R u103 Z2057 103),(R Z5734 u56 56),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2835,Z6674,Z2835,Z2835⟩⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,⟨Z1409,Z5089,Z1409,Z1409⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6046,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3083 124),Z7372,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z968 84),Z4595,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1569 29),(R (R Z5273 u56 56) u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2496 49),Z6278,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z275,Z3707,Z275,Z275⟩,⟨Z1144,(R Z4815 u8 8),Z1144,Z1144⟩,⟨(R Z1894 u39 39),(R Z5583 u56 56),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6492,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z477,(R (R Z3983 u8 8) u79 79),Z477,Z477⟩,⟨(R u93 Z1292 93),(R Z4962 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R Z5803 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2886,Z6748,Z2886,Z2886⟩⟩,⟨⟨(R u108 Z601 108),(R Z4206 u79 79),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 Z1443 124),Z5132,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2308 45),Z6086,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7544,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),(R Z4694 u56 56),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1654,(R (R Z5309 u56 56) u79 79),Z1654,Z1654⟩,⟨(R u49 Z2524 49),Z6382,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z295,Z3759,Z295,Z295⟩,⟨Z1174,(R Z4854 u8 8),Z1174,Z1174⟩,⟨(R u98 Z1961 98),(R Z5643 u56 56),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2772,Z6572,Z2772,Z2772⟩⟩,⟨⟨Z502,(R (R Z4034 u8 8) u56 56),Z502,Z502⟩,⟨Z1335,Z5002,Z1335,Z1335⟩,⟨(R u98 Z2171 98),Z5964,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u62 Z2963 62),Z6833,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z719 u80 80),Z4314,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5178,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2328 109),Z6136,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,Z7844,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3566,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1040 84),(R (R Z4747 u8 8) u56 56),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1786 u39 39),Z5459,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2578 49),Z6420,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3823,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4904 u79 79),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2019 103),(R Z5698 u56 56),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6614,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z530,Z4079,Z530,Z530⟩,⟨Z1360,(R Z5043 u56 56),Z1360,Z1360⟩,⟨(R u108 Z2219 108),Z6006,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3029 124),Z7257,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4378,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1494 93),(R Z5224 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6184,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4423,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5230 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),Z6200,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3578,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1070 93),(R Z4755 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),Z5476,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),Z6434,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z385,Z3850,Z385,Z385⟩,⟨(R u84 Z1232 84),Z4910,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2025 103),Z5711,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2819 103),Z6624,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z541,Z4103,Z541,Z541⟩,⟨Z1380,(R Z5059 u79 79),Z1380,Z1380⟩,⟨(R u108 Z2225 108),Z6016,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3034 124),Z7323,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z4519,Z926,Z926⟩,⟨(R u93 Z1534 93),(R Z5258 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2466 108),Z6246,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1119,(R (R Z4777 u8 8) u79 79),Z1119,Z1119⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨(R (R Z2651 u20 20) u56 56),Z6472,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1251,(R Z4931 u79 79),Z1251,Z1251⟩,⟨(R u103 Z2063 103),(R Z5743 u56 56),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2872,Z6682,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z571 16),Z4167,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1414,Z5103,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6056,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7391,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z88,Z88⟩,⟨Z979,Z4619,Z979,Z979⟩,⟨(R u93 Z1592 93),(R (R Z5281 u56 56) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3718,Z283,Z283⟩,⟨Z1152,(R Z4829 u8 8),Z1152,Z1152⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5598,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),Z6512,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z485,(R Z4002 u8 8),Z485,Z485⟩,⟨Z1311,(R Z4975 u56 56),Z1311,Z1311⟩,⟨(R u109 Z2122 109),Z5846,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2891,Z6766,Z2891,Z2891⟩⟩,⟨⟨Z618,(R Z4218 u79 79),Z618,Z618⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5141,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2316 109),Z6098,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7638,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),(R (R Z4734 u8 8) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6394,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z317,Z3773,Z317,Z317⟩,⟨Z1195,(R Z4863 u8 8),Z1195,Z1195⟩,⟨(R u98 Z1968 98),Z5657,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2782 u126 126),Z6586,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z508,(R Z4054 u79 79),Z508,Z508⟩,⟨Z1345,(R Z5008 u56 56),Z1345,Z1345⟩,⟨(R u98 Z2179 98),Z5978,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u124 Z2986 124),Z7029,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z750,Z4323,Z750,Z750⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5208 u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),Z6150,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z900,Z4443,Z900,Z900⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5236 u79 79),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2398 45),Z6212,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3589,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1083 93),(R Z4761 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,(R Z5499 u56 56),Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6442,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z3857,Z392,Z392⟩,⟨Z1236,Z4915,Z1236,Z1236⟩,⟨(R u103 Z2029 103),Z5718,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2823 103),Z6658,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z548,Z4119,Z548,Z548⟩,⟨Z1385,(R Z5063 u79 79),Z1385,Z1385⟩,⟨(R u108 Z2270 108),Z6024,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3041,Z7342,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z953,Z4535,Z953,Z953⟩,⟨(R u29 Z1556 29),(R Z5263 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),Z6260,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z256,Z3672,Z256,Z256⟩,⟨Z1132,(R (R Z4783 u8 8) u79 79),Z1132,Z1132⟩,⟨(R u108 (R u98 Z1858 98) 108),(R Z5547 u56 56),(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨(R u124 Z2659 124),Z6480,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨(R u29 Z1261 29),Z4952,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2069,Z5769,Z2069,Z2069⟩,⟨Z2876,Z6692,Z2876,Z2876⟩⟩,⟨⟨Z579,(R Z4175 u56 56),Z579,Z579⟩,⟨(R (R Z1435 u20 20) u60 60),Z5110,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),Z6068,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3093 124),Z7504,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1017 84),(R Z4659 u56 56),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u16 Z1623 16),(R (R Z5294 u56 56) u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2514 113),Z6360,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z287,Z3733,Z287,Z287⟩,⟨Z1158,(R Z4839 u8 8),Z1158,Z1158⟩,⟨Z1940,(R Z5604 u56 56),Z1940,Z1940⟩,⟨(R u62 Z2743 62),Z6522,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z491,(R Z4011 u8 8),Z491,Z491⟩,⟨Z1321,Z4985,Z1321,Z1321⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5859 u56 56),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u113 Z2921 113),Z6773,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4234 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1452 124),Z5147,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2320 109),Z6108,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3216,Z7681,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1033 84),(R Z4739 u8 8),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u98 Z1756 98),Z5443,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2555 113),Z6400,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3795,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1199,(R Z4884 u8 8),Z1199,Z1199⟩,⟨(R u103 Z2006 103),Z5666,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2786 u126 126),Z6596,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,⟨Z1353,Z5024,Z1353,Z1353⟩,⟨Z2205,Z5986,Z2205,Z2205⟩,⟨Z2999,Z7147,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z783 16),Z4334,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1487 93),(R Z5213 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6166,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),Z4478,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1508 29),(R (R Z5243 u56 56) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6220,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3613,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1101,(R Z4767 u8 8),Z1101,Z1101⟩,⟨(R (R Z1840 u34 34) u44 44),(R Z5517 u56 56),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u113 Z2613 113),Z6450,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3873,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1240 84),(R Z4922 u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5724,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2830 103),Z6666,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z562,Z4131,Z562,Z562⟩,⟨Z1403,(R Z5068 u79 79),Z1403,Z1403⟩,⟨(R u108 Z2275 108),Z6034,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3080 124),Z7364,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3422,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4569,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1566 29),(R Z5270 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z6272,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3689,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1140,(R Z4804 u8 8),Z1140,Z1140⟩,⟨Z1871,(R Z5573 u56 56),Z1871,Z1871⟩,⟨(R u84 Z2667 84),Z6488,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z471,(R Z3978 u8 8),Z471,Z471⟩,⟨(R u93 Z1281 93),Z4956,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2076,Z5782,Z2076,Z2076⟩,⟨Z2881,Z6704,Z2881,Z2881⟩⟩,⟨⟨Z594,(R Z4198 u79 79),Z594,Z594⟩,⟨Z1440,Z5122,Z1440,Z1440⟩,⟨(R u45 Z2302 45),Z6080,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7541,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),(R Z4679 u56 56),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1628,(R Z5302 u79 79),Z1628,Z1628⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6372,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z291,Z3739,Z291,Z291⟩,⟨Z1169,(R Z4850 u8 8),Z1169,Z1169⟩,⟨(R Z1949 u34 34),(R Z5613 u56 56),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2763,Z6530,Z2763,Z2763⟩⟩,⟨⟨Z498,(R Z4029 u8 8),Z498,Z498⟩,⟨Z1329,Z4992,Z1329,Z1329⟩,⟨(R Z2161 u34 34),Z5958,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2946,Z6809,Z2946,Z2946⟩⟩,⟨⟨Z696,(R Z4250 u79 79),Z696,Z696⟩,⟨(R u84 Z1456 84),(R Z5161 u56 56),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2324 109),Z6122,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,Z7810,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3550,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1037 84),(R Z4744 u8 8),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5455,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2575,Z6414,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z333 103),Z3811,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4894 u8 8) u56 56),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2013 103),(R Z5689 u56 56),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6608,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,⟨Z1357,(R Z5038 u56 56),Z1357,Z1357⟩,⟨(R Z2212 u44 44),Z5996,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3023 u60 60),Z7207,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4355 u56 56),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1491 93),(R (R Z5218 u56 56) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6178,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),(R Z4498 u56 56),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1528 93),(R Z5251 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2444 16),Z6232,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1111,(R (R Z4772 u8 8) u79 79),Z1111,Z1111⟩,⟨(R u98 Z1848 98),(R Z5528 u56 56),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2617 113),Z6461,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3877,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1244 84),(R Z4926 u79 79),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2058 103),Z5737,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2867,Z6676,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z566 16),Z4146,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1410,Z5091,Z1410,Z1410⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6048,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7373,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3452,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z969 84),Z4599,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1580 93),(R Z5276 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z6280,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z276,Z3708,Z276,Z276⟩,⟨Z1145,(R Z4821 u8 8),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5587,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u84 Z2673 84),Z6498,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z478,(R Z3990 u8 8),Z478,Z478⟩,⟨(R u93 Z1293 93),Z4966,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R Z5807 u56 56),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2887,Z6753,Z2887,Z2887⟩⟩,⟨⟨(R u108 Z606 108),(R Z4207 u79 79),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u84 Z1444 84),Z5133,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6088,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7545,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3503,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),(R Z4695 u56 56),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1655 u80 80),Z5418,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z3762,Z296,Z296⟩,⟨Z1180,(R (R Z4855 u8 8) u56 56),Z1180,Z1180⟩,⟨(R u98 Z1962 98),(R Z5649 u56 56),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2773,Z6578,Z2773,Z2773⟩⟩,⟨⟨Z503,(R Z4045 u8 8),Z503,Z503⟩,⟨Z1336,Z5003,Z1336,Z1336⟩,⟨(R u108 (R u98 Z2173 98) 108),Z5966,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R u62 Z2965 62),Z6834,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4315,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5179 u56 56),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨Z3263,Z7846,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3569,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1041 84),(R Z4750 u8 8),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1788 u39 39),(R Z5460 u56 56),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3825,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u84 Z1228 84),Z4906,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2021 103),Z5701,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2815,Z6616,Z2815,Z2815⟩⟩,⟨⟨Z531,Z4087,Z531,Z531⟩,⟨Z1364,(R Z5047 u56 56),Z1364,Z1364⟩,⟨(R u108 Z2220 108),Z6008,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3030 124),Z7259,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4385,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5225 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z6186,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4427,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,(R (R Z5231 u56 56) u79 79),Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z6202,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z176,Z3581,Z176,Z176⟩,⟨(R u93 Z1076 93),(R Z4756 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1809 103),(R Z5477 u56 56),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),Z6436,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨(R u84 Z1233 84),Z4911,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u103 Z2026 103),Z5712,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2820,Z6628,Z2820,Z2820⟩⟩,⟨⟨Z542,(R Z4106 u56 56),Z542,Z542⟩,⟨Z1381,(R Z5060 u79 79),Z1381,Z1381⟩,⟨Z2235,Z6018,Z2235,Z2235⟩,⟨(R u124 Z3035 124),Z7324,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,Z4527,Z927,Z927⟩,⟨Z1553,(R Z5259 u79 79),Z1553,Z1553⟩,⟨(R u108 Z2467 108),Z6248,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z244,Z3652,Z244,Z244⟩,⟨Z1120,(R (R Z4778 u8 8) u79 79),Z1120,Z1120⟩,⟨(R u108 (R u98 Z1855 98) 108),(R Z5538 u56 56),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6474,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,(R Z4932 u79 79),Z1254,Z1254⟩,⟨(R u103 Z2064 103),Z5746,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2873,Z6684,Z2873,Z2873⟩⟩,⟨⟨Z573,Z4170,Z573,Z573⟩,⟨Z1416,Z5104,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6058,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z3089 124),Z7493,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,Z4651,Z980,Z980⟩,⟨(R u93 Z1594 93),(R Z5284 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6354,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z284,Z3719,Z284,Z284⟩,⟨Z1154,(R Z4833 u8 8),Z1154,Z1154⟩,⟨Z1924,Z5599,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6514,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z486,(R Z4006 u8 8),Z486,Z486⟩,⟨Z1315,Z4979,Z1315,Z1315⟩,⟨(R u109 Z2128 109),(R Z5849 u56 56),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2892,Z6768,Z2892,Z2892⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4219 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1449 124),Z5142,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2317 109),Z6100,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7640,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3530,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),(R Z4736 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z6396,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3774,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1196,(R (R Z4864 u8 8) u56 56),Z1196,Z1196⟩,⟨(R u98 Z1969 98),Z5658,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2783,Z6588,Z2783,Z2783⟩⟩,⟨⟨Z509,(R Z4055 u79 79),Z509,Z509⟩,⟨Z1347,Z5011,Z1347,Z1347⟩,⟨(R u98 Z2180 98),Z5980,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u124 Z2987 124),Z7060,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z778 16),Z4326,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1484 93),(R Z5209 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6154,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,Z4447,Z901,Z901⟩,⟨(R u29 Z1505 29),(R Z5237 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6214,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z182,Z3591,Z182,Z182⟩,⟨Z1091,(R Z4762 u8 8),Z1091,Z1091⟩,⟨Z1825,(R Z5505 u56 56),Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6444,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z395,Z3861,Z395,Z395⟩,⟨Z1237,Z4916,Z1237,Z1237⟩,⟨Z2030,Z5719,Z2030,Z2030⟩,⟨(R u103 Z2827 103),Z6660,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4122 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1386,(R Z5064 u79 79),Z1386,Z1386⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6026,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3044,Z7344,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3390,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,(R Z4538 u56 56),Z954,Z954⟩,⟨(R u29 Z1557 29),(R (R Z5264 u56 56) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z6262,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z264,Z3674,Z264,Z264⟩,⟨Z1133,(R Z4799 u8 8),Z1133,Z1133⟩,⟨(R u108 (R u98 Z1859 98) 108),Z5554,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨(R u84 Z2661 84),Z6482,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,⟨(R u29 Z1266 29),Z4953,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2071,(R Z5770 u56 56),Z2071,Z2071⟩,⟨Z2877,Z6694,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z582 16),Z4187,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5111 u56 56),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),Z6070,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7514,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1018 84),Z4671,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1624,(R Z5297 u79 79),Z1624,Z1624⟩,⟨(R u113 Z2515 113),Z6366,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z288,Z3735,Z288,Z288⟩,⟨Z1160,(R Z4844 u8 8),Z1160,Z1160⟩,⟨(R Z1945 u34 34),Z5607,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u62 Z2752 62),Z6524,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z492,(R Z4015 u8 8),Z492,Z492⟩,⟨Z1322,Z4986,Z1322,Z1322⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z5865 u56 56),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u113 Z2927 113),Z6774,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4235 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1453 84),Z5152,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2321 109),Z6114,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u61 61),Z7725,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨Z139,Z3545,Z139,Z139⟩,⟨(R u84 Z1034 84),(R Z4740 u8 8),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5448,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6402,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z329,Z3797,Z329,Z329⟩,⟨Z1200,(R (R Z4885 u8 8) u56 56),Z1200,Z1200⟩,⟨(R u103 Z2008 103),Z5667,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2787,Z6598,Z2787,Z2787⟩⟩,⟨⟨Z513,Z4070,Z513,Z513⟩,⟨Z1354,(R Z5025 u56 56),Z1354,Z1354⟩,⟨Z2209,Z5988,Z2209,Z2209⟩,⟨Z3011,Z7165,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z784 16),Z4347,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1488 93),(R Z5215 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6168,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z4479,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5247 u79 79),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2420 109),Z6222,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3615,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1105,(R (R Z4769 u8 8) u79 79),Z1105,Z1105⟩,⟨(R u98 Z1845 98),Z5521,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2614 113),Z6452,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z402,Z3874,Z402,Z402⟩,⟨Z1241,(R Z4923 u79 79),Z1241,Z1241⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5732,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z2831,Z6668,Z2831,Z2831⟩⟩,⟨⟨(R Z563 u79 79),Z4134,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1407,(R (R Z5069 u56 56) u79 79),Z1407,Z1407⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6036,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7369,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3427,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z960 u20 20),Z4570,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1567 29),(R Z5271 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z6274,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3691,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1142,(R Z4808 u8 8),Z1142,Z1142⟩,⟨(R u45 Z1879 45),(R Z5577 u56 56),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6489,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z472,(R Z3979 u8 8),Z472,Z472⟩,⟨(R u93 Z1286 93),Z4957,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2082,(R Z5785 u56 56),Z2082,Z2082⟩,⟨Z2882,Z6708,Z2882,Z2882⟩⟩,⟨⟨(R u108 Z595 108),(R Z4202 u79 79),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u84 Z1441 84),(R Z5123 u56 56),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2303 45),Z6082,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7542,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1022 84),Z4691,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1645,(R (R Z5303 u56 56) u79 79),Z1645,Z1645⟩,⟨Z2522,Z6378,Z2522,Z2522⟩⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨Z1170,(R Z4852 u8 8),Z1170,Z1170⟩,⟨(R u98 Z1951 98),(R Z5634 u56 56),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2764,Z6532,Z2764,Z2764⟩⟩,⟨⟨Z499,(R Z4030 u8 8),Z499,Z499⟩,⟨Z1330,Z4997,Z1330,Z1330⟩,⟨(R (R Z2162 u34 34) u44 44),Z5960,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u62 Z2952 62),Z6830,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z715,(R Z4251 u79 79),Z715,Z715⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5173,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2325 109),Z6128,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3259,Z7811,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3559,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1038 84),(R Z4745 u8 8),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5457,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2576 49),Z6416,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3813,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4897 u8 8),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2015 103),Z5693,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6610,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z524,Z4077,Z524,Z524⟩,⟨Z1358,Z5041,Z1358,Z1358⟩,⟨(R u108 Z2217 108),Z5998,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3026 124),Z7240,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4366,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1492 93),(R Z5222 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z6180,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z923 84),Z4511,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1529 93),(R Z5253 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u16 Z2451 16),Z6238,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z218,Z3645,Z218,Z218⟩,⟨Z1114,(R (R Z4773 u8 8) u79 79),Z1114,Z1114⟩,⟨(R u108 Z1849 108),Z5532,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2626,Z6462,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨(R u84 Z1245 84),(R Z4927 u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2059 103),Z5738,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2868,Z6678,Z2868,Z2868⟩⟩,⟨⟨Z567,Z4147,Z567,Z567⟩,⟨Z1411,Z5093,Z1411,Z1411⟩,⟨(R u108 Z2281 108),Z6050,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3085 124),Z7376,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),Z4603,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1581 93),(R Z5278 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6284,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z277,Z3710,Z277,Z277⟩,⟨Z1146,(R (R Z4822 u8 8) u56 56),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z5592,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6500,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z480,(R Z3991 u8 8),Z480,Z480⟩,⟨(R u93 Z1299 93),Z4967,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),(R Z5813 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2888,Z6755,Z2888,Z2888⟩⟩,⟨⟨(R u108 Z607 108),(R Z4210 u79 79),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1445,(R Z5134 u56 56),Z1445,Z1445⟩,⟨(R u109 Z2313 109),Z6090,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7559,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1026 84),Z4707,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1656 u80 80),Z5420,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,Z3763,Z298,Z298⟩,⟨Z1181,(R Z4858 u8 8),Z1181,Z1181⟩,⟨(R u98 Z1963 98),Z5653,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2776,Z6580,Z2776,Z2776⟩⟩,⟨⟨Z504,(R Z4047 u8 8),Z504,Z504⟩,⟨Z1341,Z5005,Z1341,Z1341⟩,⟨(R u108 (R u98 Z2176 98) 108),Z5968,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R Z2970 u60 60),Z6876,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4318,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5183 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z6140,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3264,Z7848,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z172,Z3572,Z172,Z172⟩,⟨Z1042,(R (R Z4751 u8 8) u79 79),Z1042,Z1042⟩,⟨Z1789,Z5463,Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6428,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,Z3830,Z380,Z380⟩,⟨Z1229,Z4907,Z1229,Z1229⟩,⟨(R u103 Z2022 103),(R Z5704 u56 56),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),Z6618,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z533,Z4095,Z533,Z533⟩,⟨Z1368,Z5050,Z1368,Z1368⟩,⟨(R u108 Z2222 108),Z6010,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3031 124),Z7266,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4387,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5226 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2381 u126 126),Z6188,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3324,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4430,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5234 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z6204,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z178,Z3582,Z178,Z178⟩,⟨(R u93 Z1077 93),(R Z4757 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1815 u97 97),(R Z5490 u56 56),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2591 49),Z6438,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z389,Z3855,Z389,Z389⟩,⟨(R u84 Z1234 84),Z4912,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2027 103),(R Z5713 u56 56),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2821 103),Z6654,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z546,(R Z4107 u56 56),Z546,Z546⟩,⟨Z1383,(R Z5061 u79 79),Z1383,Z1383⟩,⟨Z2241,Z6020,Z2241,Z2241⟩,⟨Z3037,Z7331,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,Z4531,Z934,Z934⟩,⟨(R u29 Z1554 29),(R Z5261 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2472 108),Z6252,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z247,Z3668,Z247,Z247⟩,⟨Z1122,(R (R Z4779 u8 8) u79 79),Z1122,Z1122⟩,⟨(R u98 Z1856 98),Z5541,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6476,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),(R (R Z4933 u56 56) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2065 103),(R Z5749 u56 56),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2874,Z6685,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z576 16),Z4171,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1419,Z5108,Z1419,Z1419⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6065,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7500,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z988,Z4655,Z988,Z988⟩,⟨(R Z1604 u79 79),(R Z5292 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2511 113),Z6356,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3722,Z285,Z285⟩,⟨Z1155,(R (R Z4834 u8 8) u56 56),Z1155,Z1155⟩,⟨Z1928,Z5602,Z1928,Z1928⟩,⟨Z2731,Z6516,Z2731,Z2731⟩⟩,⟨⟨Z488,(R Z4007 u8 8),Z488,Z488⟩,⟨Z1316,Z4980,Z1316,Z1316⟩,⟨(R Z2133 u97 97),(R Z5853 u56 56),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2893,Z6770,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4227 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1450 84),Z5143,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2318 109),Z6102,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7642,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),(R Z4737 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5439 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6397,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3793,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1197,(R Z4871 u8 8),Z1197,Z1197⟩,⟨Z1974,(R Z5659 u56 56),Z1974,Z1974⟩,⟨(R Z2784 u126 126),Z6590,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z510,Z4062,Z510,Z510⟩,⟨Z1348,Z5016,Z1348,Z1348⟩,⟨(R u98 Z2182 98),Z5982,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u124 Z2988 124),Z7087,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4327,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1485 93),(R Z5211 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6156,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),Z4451,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1506 29),(R Z5238 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6216,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3594,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1095,(R Z4763 u8 8),Z1095,Z1095⟩,⟨Z1828,Z5510,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6445,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z398,Z3866,Z398,Z398⟩,⟨(R u84 Z1238 84),(R Z4917 u56 56),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2041,Z5720,Z2041,Z2041⟩,⟨Z2828,Z6662,Z2828,Z2828⟩⟩,⟨⟨(R Z560 u79 79),(R Z4123 u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1394,(R Z5066 u79 79),Z1394,Z1394⟩,⟨(R u108 Z2272 108),Z6028,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3051,Z7345,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R Z4539 u56 56),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1564 29),(R Z5267 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),Z6264,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,Z3675,Z267,Z267⟩,⟨Z1134,(R Z4800 u8 8),Z1134,Z1134⟩,⟨(R u108 Z1862 108),(R Z5555 u56 56),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6484,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z465,(R Z3974 u8 8),Z465,Z465⟩,⟨(R u29 Z1267 29),Z4954,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2072,Z5774,Z2072,Z2072⟩,⟨Z2878,Z6696,Z2878,Z2878⟩⟩,⟨⟨(R Z589 u44 44),(R Z4194 u79 79),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5114,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),Z6072,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7531,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),Z4675,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u16 Z1625 16),(R Z5298 u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2517 113),Z6368,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z289,Z3737,Z289,Z289⟩,⟨Z1165,(R (R Z4845 u8 8) u56 56),Z1165,Z1165⟩,⟨(R Z1946 u34 34),Z5611,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u62 Z2754 62),Z6528,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z496,(R Z4023 u8 8),Z496,Z496⟩,⟨Z1323,(R Z4987 u56 56),Z1323,Z1323⟩,⟨(R Z2159 u44 44),Z5954,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2933 113),Z6778,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,(R (R Z4238 u56 56) u79 79),Z671,Z671⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5153 u56 56),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2322 109),Z6118,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u61 61),Z7726,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨(R u84 Z1035 84),(R Z4741 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5450 u56 56),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2557 113),Z6404,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3799,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1201,(R Z4889 u8 8),Z1201,Z1201⟩,⟨(R u103 Z2009 103),(R Z5668 u56 56),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2802,Z6600,Z2802,Z2802⟩⟩,⟨⟨Z518,Z4071,Z518,Z518⟩,⟨Z1355,Z5028,Z1355,Z1355⟩,⟨(R Z2210 u44 44),Z5993,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3018,Z7177,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z787 16),Z4351,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1489 93),(R Z5216 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6170,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z920 84),Z4487,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5248 u79 79),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6224,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z189,Z3619,Z189,Z189⟩,⟨Z1107,(R (R Z4770 u8 8) u79 79),Z1107,Z1107⟩,⟨(R u108 (R u98 Z1846 98) 108),Z5522,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u113 Z2615 113),Z6458,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3875,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1242,(R Z4924 u79 79),Z1242,Z1242⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5733,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2833 103),Z6672,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z564 u79 79),Z4142,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1408,(R Z5072 u79 79),Z1408,Z1408⟩,⟨(R u108 Z2277 108),Z6038,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u124 Z3082 124),Z7371,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3430,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z967 84),Z4571,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1568 29),(R Z5272 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),Z6276,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3694,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1143,(R (R Z4809 u8 8) u56 56),Z1143,Z1143⟩,⟨(R u45 Z1880 45),Z5580,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2671 124),Z6490,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z475,(R (R Z3982 u8 8) u79 79),Z475,Z475⟩,⟨(R u93 Z1287 93),Z4961,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R Z5798 u56 56),Z2083,Z2083⟩,⟨Z2884,Z6712,Z2884,Z2884⟩⟩,⟨⟨(R u108 Z600 108),(R Z4203 u79 79),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1442,Z5127,Z1442,Z1442⟩,⟨(R u45 Z2306 45),Z6084,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3100 124),Z7543,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1023 84),(R Z4693 u56 56),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1653 u80 80),(R Z5306 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),Z6380,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z294,Z3758,Z294,Z294⟩,⟨Z1172,(R Z4853 u8 8),Z1172,Z1172⟩,⟨(R u98 Z1957 98),(R Z5639 u56 56),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2770,Z6570,Z2770,Z2770⟩⟩,⟨⟨Z501,(R Z4031 u8 8),Z501,Z501⟩,⟨Z1332,(R Z4998 u56 56),Z1332,Z1332⟩,⟨(R u108 (R u98 Z2164 98) 108),Z5962,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u62 Z2953 62),Z6831,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z718 u80 80),Z4313,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1458 124),(R Z5174 u56 56),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2326 109),Z6134,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,Z7835,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3563,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1039 84),(R Z4746 u8 8),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1765,Z5458,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6418,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3818,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4900 u8 8) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2016 103),(R Z5694 u56 56),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6612,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,⟨Z1359,Z5042,Z1359,Z1359⟩,⟨(R u108 Z2218 108),Z6000,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z3028 124),Z7243,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4367,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1493 93),(R Z5223 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z6182,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3370,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u84 Z924 84),Z4514,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1531 93),(R (R Z5254 u56 56) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2455 16),Z6242,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1116,(R (R Z4774 u8 8) u79 79),Z1116,Z1116⟩,⟨(R u108 Z1852 108),Z5533,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2628,Z6464,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1246 84),(R Z4928 u79 79),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u103 Z2060 103),(R Z5739 u56 56),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2869,Z6680,Z2869,Z2869⟩⟩,⟨⟨Z568,Z4155,Z568,Z568⟩,⟨Z1412,Z5097,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6052,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7387,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3456,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z971 84),(R Z4606 u56 56),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1583 93),(R Z5279 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z6288,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3713,Z281,Z281⟩,⟨Z1147,(R Z4826 u8 8),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z6502,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z482,(R Z3994 u8 8),Z482,Z482⟩,⟨Z1307,Z4968,Z1307,Z1307⟩,⟨(R u109 Z2116 109),(R Z5839 u56 56),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2889,Z6756,Z2889,Z2889⟩⟩,⟨⟨(R u108 Z611 108),(R Z4211 u79 79),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u124 Z1446 124),Z5138,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2314 109),Z6092,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3169 62),Z7577,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1027 84),(R Z4718 u56 56),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1657 u80 80),(R Z5427 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2531 49),Z6390,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1184,(R Z4861 u8 8),Z1184,Z1184⟩,⟨Z1966,Z5654,Z1966,Z1966⟩,⟨Z2779,Z6582,Z2779,Z2779⟩⟩,⟨⟨Z506,Z4050,Z506,Z506⟩,⟨Z1342,Z5006,Z1342,Z1342⟩,⟨(R u108 (R u98 Z2177 98) 108),Z5974,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u124 Z2975 124),Z6951,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z722,Z4319,Z722,Z722⟩,⟨(R u29 Z1473 29),Z5186,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6146,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u62 Z3267 62)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3574,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u29 Z1044 29),(R Z4753 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z5468,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),Z6430,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z382,Z3847,Z382,Z382⟩,⟨Z1230,Z4908,Z1230,Z1230⟩,⟨(R u103 Z2023 103),Z5708,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2817,Z6620,Z2817,Z2817⟩⟩,⟨⟨Z536,Z4099,Z536,Z536⟩,⟨Z1369,(R Z5053 u56 56),Z1369,Z1369⟩,⟨(R u108 Z2223 108),Z6012,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3032 124),Z7285,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4406 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),(R Z5228 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6192,Z2382,Z2382⟩,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33573 ok33573)
