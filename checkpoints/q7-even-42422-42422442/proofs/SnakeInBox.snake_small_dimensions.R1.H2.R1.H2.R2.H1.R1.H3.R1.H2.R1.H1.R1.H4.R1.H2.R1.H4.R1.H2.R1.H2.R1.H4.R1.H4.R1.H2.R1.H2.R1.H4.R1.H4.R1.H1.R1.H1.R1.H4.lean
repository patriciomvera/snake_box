import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s26593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752982736926) (lf 57349) (lf 57349)) (node (lf 34637770711055) (lf 1117002670025932872) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 90170355646486) (lf 14430150867) (lf 14430150867)) (node (lf 113039213253971786519593046) (lf 9076861023945032040484) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 95117487743115) (lf 1144014371850010678) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577388711) (lf 116559910174766) (lf 16577388711) (lf 16577388711)) (node (lf 1728667) (lf 1071964473856475204) (lf 1728667) (lf 1728667)) (lf 8523849793)) (node (node (lf 47832447049751) (lf 810740301567524880) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 123158724870216) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 792723697592205320) (lf 7852597349) (lf 7852597349)) (lf 3178801)) (node (node (lf 8412526037914533249156) (lf 112160655638556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127557309112516) (lf 138004682096648) (lf 127557309112516) (lf 127557309112516)) (node (lf 13429788191944442740780) (lf 9076861010750892507148) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3211639))) (node (node (node (lf 1335435) (lf 136350717116483) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 7527055302971760164908) (lf 1450033) (lf 1450033)) (node (lf 134704470319301) (lf 1044925283906158628) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805189939383) (lf 8781532981377116962864) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1171471) (lf 963882476215304259) (lf 1171471) (lf 1171471)) (node (lf 2039977) (lf 105565196386356) (lf 2039977) (lf 2039977)) (node (lf 16980386013) (lf 1130537660848177232) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 85837127663780156267462668) (lf 98965710602256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575601) (lf 123159530176596) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 1098975073886666760) (lf 16443547845) (lf 16443547845)) (lf 3178821)) (node (node (lf 11879653543) (lf 783718704742776862) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114897932) (lf 1130511268005314572) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740300103726) (lf 7674638246268285353998) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 92369916657680))) (node (node (node (lf 13221798021) (lf 819750794189783086) (lf 13221798021) (lf 13221798021)) (node (lf 7084346957107568115856) (lf 112161729380396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53332287348821) (lf 1130533259983028262) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 1044942872669519940) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 26939175854089) (lf 1144030864524427348) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466539) (lf 9150503894947532996662) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1130534363923857512) (lf 17114603743) (lf 17114603743)) (lf 3277079)) (node (node (lf 1843359) (lf 117657408552976) (lf 1843359) (lf 1843359)) (node (lf 112713432342661) (lf 9372081019704308629600) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 1071986461069115400) (lf 16040911015) (lf 16040911015)) (lf 3539287)) (node (node (lf 1417261) (lf 9150449838557864919070) (lf 1417261) (lf 1417261)) (node (lf 1712331) (lf 1130494775464869902) (lf 1712331) (lf 1712331)) (node (lf 2007157) (lf 792723697592205332) (lf 2007157) (lf 2007157)) (lf 9664225296))) (node (node (node (lf 9740205138888510980100) (lf 12080930868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11363716799950764785684) (lf 7896026214343152943150) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 761931) (lf 1130533260654116912) (lf 761931) (lf 761931)) (node (lf 139104664527069) (lf 8781713156148537688168) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11879456909) (lf 17046986878) (lf 11879456909) (lf 11879456909)) (node (lf 8389107741) (lf 116561118134336) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 792710503452475400) (lf 876647) (lf 876647)) (lf 3227941)) (node (node (lf 1400995) (lf 9371720694350722990108) (lf 1400995) (lf 1400995)) (node (lf 126458200129670) (lf 96760244690952) (lf 126458200129670) (lf 126458200129670)) (node (lf 1117020816129425576) (lf 7674638245168773726220) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342691)) (node (node (lf 130304007577741) (lf 963864889532268588) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791060552) (lf 1130538755930636302) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104933028021) (lf 7231916400593078714404) (lf 139104933028021) (lf 139104933028021)) (lf 918820090991370268)))) (node (node (node (node (lf 90119) (lf 1008895937332641822) (lf 90119) (lf 90119)) (node (lf 97318524510375) (lf 1144030864859971668) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 138001863180310) (lf 14430134419) (lf 14430134419)) (node (lf 136905775538359) (lf 882796792335859750) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95118293082253) (lf 1008911880586788928) (lf 95118293082253) (lf 95118293082253)) (node (lf 1581239) (lf 117659421818926) (lf 1581239) (lf 1581239)) (node (lf 1810525) (lf 1107993270875504708) (lf 1810525) (lf 1810525)) (lf 8389599329)) (node (node (lf 10256777044239291965446) (lf 11275468816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575607) (lf 9298276015816687157320) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 1098968476816801800) (lf 7315693637) (lf 7315693637)) (lf 3424565)) (node (node (lf 10847144907794593103878) (lf 8265096193911231774748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663115) (lf 138005219033096) (lf 1663115) (lf 1663115)) (node (lf 139104127590605) (lf 792711602964185102) (lf 139104127590605) (lf 139104127590605)) (lf 3449251))) (node (node (node (lf 872488965) (lf 810742501865848876) (lf 872488965) (lf 872488965)) (node (lf 35737416605713) (lf 98967589650476) (lf 35737416605713) (lf 35737416605713)) (node (lf 134155184283858) (lf 1107975678689460260) (lf 134155184283858) (lf 134155184283858)) (node (lf 9150697582724241866934) (lf 8560226095687728234544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81604190059559036492267526) (lf 1117004868713644108) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1007679) (lf 116560312827956) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 138004279394392) (lf 14832803997) (lf 14832803997)) (lf 3293449)) (node (node (lf 34636696838159) (lf 105562780467216) (lf 34636696838159) (lf 34636696838159)) (node (lf 1581233) (lf 138552693194836) (lf 1581233) (lf 1581233)) (node (lf 7449944167) (lf 1044942872669356040) (lf 7449944167) (lf 7449944167)) (lf 3293509)) (node (node (lf 128104984289445) (lf 94568603549726) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323589) (lf 1044920335097200652) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 7674728318260832927758) (lf 16040943791) (lf 16040943791)) (lf 819744752043212816))) (node (node (node (lf 1543577607) (lf 954858789453594670) (lf 1543577607) (lf 1543577607)) (node (lf 864788446778294416) (lf 116559775957036) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 66526963769431) (lf 1130537658029604902) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130793) (lf 9003074065242245660740) (lf 16712130793) (lf 16712130793))) (node (node (lf 44531361882121) (lf 1117010363385823299) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056363) (lf 123157516910646) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 1130534364192292972) (lf 2089183) (lf 2089183)) (lf 3440925)) (node (node (lf 1843357) (lf 138548129792016) (lf 1843357) (lf 1843357)) (node (lf 954875284611965060) (lf 107762542403652) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1908841) (lf 6493893502061884063756) (lf 1908841) (lf 1908841)) (lf 3342681)) (node (node (lf 26941055082509) (lf 9150503881753393463326) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730767) (lf 936833944174329870) (lf 16040730767) (lf 16040730767)) (node (lf 66528306044981) (lf 1062977062656868372) (lf 66528306044981) (lf 66528306044981)) (lf 1134986279256612880))) (node (node (node (lf 1006739467) (lf 1135006073083625524) (lf 1006739467) (lf 1006739467)) (node (lf 16443154597) (lf 8265006131814288850990) (lf 16443154597) (lf 16443154597)) (node (lf 104576584825608356753915930) (lf 1130537658700693552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548160517701820) (lf 9076897092324469669996) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 936845489248256140) (lf 1144050655733727352) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12685058221) (lf 9150548936441364922432) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1062926485121237000) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 10773348923200854310916) (lf 9150395794262824747036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 107762541953032) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020815994978472) (lf 9002803818478277361676) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309929)) (node (node (lf 8707709976289488486564) (lf 11678318638) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632368042000) (lf 96767425511444) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104664461493) (lf 8781442902787499622436) (lf 139104664461493) (lf 139104664461493)) (lf 1008892084880957468)))) (node (node (node (node (lf 1106053) (lf 1134996726899245086) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 15033761888) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610181) (lf 138004682096662) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775440087) (lf 1071947978161979430) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 112711552835717) (lf 1116998271643877440) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953493673) (lf 9298167915131978907694) (lf 12953493673) (lf 12953493673)) (node (lf 6510321693) (lf 138002668650576) (lf 6510321693) (lf 6510321693)) (lf 3162371)) (node (node (lf 1286299) (lf 9150359758868735950864) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 117661435084876) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 1071947978161569800) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 127005338443943) (lf 9150548916650155622428) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 85221546573836) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 1044913185855029262) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 1008900885470511148) (lf 1409392645) (lf 1409392645)) (node (lf 1369129474381414416) (lf 105564659515436) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1761367) (lf 1130511269750145062) (lf 1761367) (lf 1761367)) (node (lf 8121147509) (lf 1098975073886994480) (lf 8121147509) (lf 8121147509))) (node (node (lf 10671497359) (lf 1144026463994478659) (lf 10671497359) (lf 10671497359)) (node (lf 1548467) (lf 9298167918430513791028) (lf 1548467) (lf 1548467)) (node (lf 9298167940976408625308) (lf 138004682096728) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162383)) (node (node (lf 86441664369572064459407374) (lf 8265042144118633463824) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 9298167937122211463254) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1044949469739221000) (lf 7449927719) (lf 7449927719)) (lf 3457357)) (node (node (lf 1400875) (lf 9150368773764572102686) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1071941932861472780) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 936826793724870670) (lf 17114718383) (lf 17114718383)) (lf 900809545336029200))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 9150593961442522431532) (lf 16308936883) (lf 16308936883)) (node (lf 66526426865737) (lf 1130511270421233712) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 1098992666073038928) (lf 1040507) (lf 1040507))) (node (node (lf 10035389073414974177288) (lf 15033172035) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362575925) (lf 138550679928886) (lf 4362575925) (lf 4362575925)) (node (lf 6510288977) (lf 1108015261108060268) (lf 6510288977) (lf 6510288977)) (lf 3359007)) (node (node (lf 1843393) (lf 9150296715071022415900) (lf 1843393) (lf 1843393)) (node (lf 1761481) (lf 85221680726024) (lf 1761481) (lf 1761481)) (node (lf 1621353597059760200) (lf 792710503452540940) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539291)) (node (node (lf 90671650296583557193433100) (lf 9298167906335885885470) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1826959) (lf 1130531059349127182) (lf 1826959) (lf 1826959)) (node (lf 112434676557187076642734132) (lf 936839987327189014) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 92369916755996))) (node (node (node (lf 7453250302387237781643) (lf 918834390481076278) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 9150485876150976970798) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 1130517868833275972) (lf 2056413) (lf 2056413)) (lf 115457101795695841518534718)) (node (node (lf 29139004465171) (lf 7379400270195359711248) (lf 29139004465171) (lf 29139004465171)) (node (lf 16980091053) (lf 9371954901322555981888) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 936826793187459080) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 99517145063557) (lf 8265006121918684200988) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333810761) (lf 10402594824) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 8707745985290935238668) (lf 16040943819) (lf 16040943819)) (lf 3244397)) (node (node (lf 8707709976289488437388) (lf 12080971828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 114359611818004) (lf 15101206729) (lf 15101206729)) (node (lf 9298276040563618382004) (lf 936838888352776228) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1116978477548462108)))) (node (node (node (node (lf 1138823) (lf 112161461657676) (lf 1138823) (lf 1138823)) (node (lf 8781442908838841073806) (lf 16912810108) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632900) (lf 882795697320525860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805995245751) (lf 7674728336952530599984) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7527046280383705464964) (lf 1144019866924638272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2039989) (lf 139649654702126) (lf 2039989) (lf 2039989)) (node (lf 6241755165) (lf 1130533262801600592) (lf 6241755165) (lf 6241755165)) (lf 3293443)) (node (node (lf 1286173) (lf 7822203192758487072784) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 138552156323916) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 96762929217544) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 8486322024707295297670) (lf 9371954881531346681884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 792718755963994124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413527748780) (lf 7674584203072756809742) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 11275624515))) (node (node (node (lf 4630683653) (lf 1135001675037114412) (lf 4630683653) (lf 4630683653)) (node (lf 97318524493969) (lf 109962706092076) (lf 97318524493969) (lf 97318524493969)) (node (lf 103367511432038939215151126) (lf 137999850078246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147481) (lf 936856480538820676) (lf 8121147481) (lf 8121147481))) (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (node (lf 1564851) (lf 8265006136212335362102) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 138005219033176) (lf 6376054815) (lf 6376054815)) (lf 3457297)) (node (node (lf 1302685) (lf 9150503874056812068880) (lf 1302685) (lf 1302685)) (node (lf 97926681079912863791333380) (lf 136354475212896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908967) (lf 129749620555784) (lf 1908967) (lf 1908967)) (lf 3539285)) (node (node (lf 15772000427) (lf 100066161770526) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 85221680775182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 1071934784022446094) (lf 16443662547) (lf 16443662547)) (lf 963849490866397200))) (node (node (node (lf 40133315338247) (lf 1144009973803499566) (lf 40133315338247) (lf 40133315338247)) (node (lf 64324987412517) (lf 139649520484396) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691900403601495457864) (lf 138000521166896) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056427) (lf 1071984262045827160) (lf 2056427) (lf 2056427))) (node (node (lf 97316511015053) (lf 16644333688) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 112163071557696) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 1130537662861443182) (lf 843877) (lf 843877)) (lf 3490079)) (node (node (lf 303139) (lf 7527046286976412385308) (lf 303139) (lf 303139)) (node (lf 14430052487) (lf 10402054152) (lf 14430052487) (lf 14430052487)) (node (lf 136904835899561) (lf 7674584201973245181964) (lf 136904835899561) (lf 136904835899561)) (lf 3473761)) (node (node (lf 103915728511141) (lf 139648580960286) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750395977) (lf 1130534357884059662) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576213) (lf 135247849783318) (lf 139104664576213) (lf 139104664576213)) (lf 810737553593761820))) (node (node (node (lf 42333143965709) (lf 1116992774085738550) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282388647) (lf 112161863598126) (lf 12282388647) (lf 12282388647)) (node (lf 2056415) (lf 1044942876092203076) (lf 2056415) (lf 2056415)) (lf 1148555359906676926)) (node (node (lf 10182981046450943836164) (lf 7379409277394614468624) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362592303) (lf 9298276011418640646208) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 96760244633608) (lf 1990819) (lf 1990819)) (lf 3457325)) (node (node (lf 125905692565637) (lf 8265042150715703230492) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 138004279394312) (lf 14027399365) (lf 14027399365)) (node (lf 68726792233005) (lf 1062926485121859596) (lf 68726792233005) (lf 68726792233005)) (lf 3285391)) (node (node (lf 61026184060967) (lf 12886278208) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724066449) (lf 138004547862548) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 9002947946860493013028) (lf 2023543) (lf 2023543)) (lf 92369916772382))))) (node (node (node (node (node (lf 90117) (lf 864780749256523806) (lf 90117) (lf 90117)) (node (lf 61026049777679) (lf 1135017068535447624) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 91269867290646) (lf 16309199059) (lf 16309199059)) (node (lf 113038991888536552793096246) (lf 7231916401692590342182) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 112709673787531) (lf 1144014369366499382) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499317) (lf 9150539919346505515054) (lf 1499317) (lf 1499317)) (node (lf 2056395) (lf 1130534361507938372) (lf 2056395) (lf 2056395)) (lf 8523817057)) (node (node (lf 10256632915856606773254) (lf 900812294115098640) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228243487) (lf 136352864600136) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 936838887815544840) (lf 7047258181) (lf 7047258181)) (lf 3211569)) (node (node (lf 8412526040113556504708) (lf 9150503880653881835548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679563) (lf 134150821412872) (lf 1679563) (lf 1679563)) (node (lf 139104127639757) (lf 78066802130958) (lf 139104127639757) (lf 139104127639757)) (lf 3252619))) (node (node (node (lf 1335443) (lf 139649252352126) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 8264925065921484406828) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206597) (lf 1062939682415673380) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372063017957968363734) (lf 9002893910262034235440) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 17043571204107) (lf 1008918477656555596) (lf 17043571204107) (lf 17043571204107)) (node (lf 1116998272919437480) (lf 109963242962996) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 15101304989) (lf 1107999867945271376) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 14832345229) (lf 100065222246416) (lf 14832345229) (lf 14832345229)) (node (lf 12953559217) (lf 9298167936022699835476) (lf 12953559217) (lf 12953559217)) (node (lf 16443547813) (lf 1107982273275625480) (lf 16443547813) (lf 16443547813)) (lf 3195205)) (node (node (lf 128104984289447) (lf 1008898686111711262) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082885) (lf 936833944040112140) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740300070958) (lf 792711605648752654) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 774708755769425936))) (node (node (node (lf 107763146522757) (lf 900815593925050414) (lf 107763146522757) (lf 107763146522757)) (node (lf 864788446912544936) (lf 9150503889449974857772) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 48934106603593) (lf 1071947981182058534) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121032793) (lf 1062957271447437380) (lf 8121032793) (lf 8121032793))) (node (node (lf 44531361898505) (lf 1008923975214694486) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466523) (lf 116560447045686) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 1130537662458789992) (lf 1827031) (lf 1827031)) (lf 3326231)) (node (node (lf 12953313425) (lf 9371909838938003128336) (lf 12953313425) (lf 12953313425)) (node (lf 117111747289221) (lf 138555109113976) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023655) (lf 1099008059235991560) (lf 2023655) (lf 2023655)) (lf 3178841)) (node (node (lf 26941055131685) (lf 9371810767442782191646) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827025) (lf 792718756098211854) (lf 1827025) (lf 1827025)) (node (lf 66528306159701) (lf 936838887815544852) (lf 66528306159701) (lf 66528306159701)) (lf 1116982327450206224))) (node (node (node (lf 1188989884648439812) (lf 12080144436) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12148170917) (lf 8264961095818015064110) (lf 12148170917) (lf 12148170917)) (node (lf 1007709) (lf 1071953478740197424) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703836) (lf 9003074085033454960744) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14026940557) (lf 17046683715) (lf 14026940557) (lf 14026940557)) (node (lf 12953559213) (lf 9150539929242110165056) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 882782497342062600) (lf 843843) (lf 843843)) (lf 3260709)) (node (node (lf 1466531) (lf 8264925057125391384604) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 96767425511432) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 792710506137124876) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178857)) (node (node (lf 103915460010125) (lf 11544100908) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632368042000) (lf 90170355646484) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905641205973) (lf 7674638258362913259556) (lf 136905641205973) (lf 136905641205973)) (lf 954852741669879836)))) (node (node (node (node (lf 548871) (lf 10940039198) (lf 548871) (lf 548871)) (node (lf 105015240155303) (lf 1008923975550238806) (lf 105015240155303) (lf 105015240155303)) (node (lf 1089988771796639890) (lf 114359611818006) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672231) (lf 8707745999584586399782) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499305) (lf 9150548926545760272430) (lf 1499305) (lf 1499305)) (node (lf 6510321749) (lf 1130538759554515012) (lf 6510321749) (lf 6510321749)) (lf 8389599297)) (node (node (lf 1269787) (lf 7379472327789397770256) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 8265096220299510841420) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 792724797103849480) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 10847144912192639614982) (lf 9150539909450900865052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 698136016963354636) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 882783596853772302) (lf 139104127590573) (lf 139104127590573)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 819749701120606252) (lf 1409359877) (lf 1409359877)) (node (lf 1369129474381430828) (lf 100067101294636) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134154714497220) (lf 792724804284579878) (lf 134154714497220) (lf 134154714497220)) (node (lf 9372063017957162926262) (lf 1044931877553242160) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9961448974183116652550) (lf 1117004865827602499) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 417835) (lf 117659824472116) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 129752774836312) (lf 16980353229) (lf 16980353229)) (lf 3326217)) (node (node (lf 10551816850382935736334) (lf 7527172381168909221904) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 139652204838996) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1062957271447273480) (lf 7986815079) (lf 7986815079)) (lf 3342661)) (node (node (lf 15637749925) (lf 9150359766565317345310) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 1130531059214909452) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 882783598196326414) (lf 17114718439) (lf 17114718439)) (lf 819734301515366416))) (node (node (node (lf 2617319431) (lf 954858784151855150) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 117659287601196) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 1107976778201088038) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114409) (lf 9076861041537218084932) (lf 16712114409) (lf 16712114409))) (node (node (lf 44533509398541) (lf 1135024762163740739) (lf 44533509398541) (lf 44533509398541)) (node (lf 2056347) (lf 9298167919530025418806) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 1099008061853302892) (lf 1826975) (lf 1826975)) (lf 3473693)) (node (node (lf 15100780689) (lf 139647641436176) (lf 15100780689) (lf 15100780689)) (node (lf 1026932878649892996) (lf 129752774959212) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500738633) (lf 7674485122781442850828) (lf 66527500738633) (lf 66527500738633)) (lf 3359067)) (node (node (lf 59926672416805) (lf 116558836432926) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958091) (lf 1130517865209397262) (lf 1958091) (lf 1958091)) (node (lf 66528305913909) (lf 1108015258624950292) (lf 66528305913909) (lf 66528305913909)) (lf 1144003925214478352))) (node (node (node (lf 2885804043) (lf 1144013272338382900) (lf 2885804043) (lf 2885804043)) (node (lf 1098981675319574692) (lf 105564793733166) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827037) (lf 1107982275759226928) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 9076897093423981297774) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1204243) (lf 1144052854756982908) (lf 1204243) (lf 1204243)) (node (lf 12685058205) (lf 123158187999296) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1098955282677071880) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 10773348927598900822020) (lf 100066027552796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 138001863180296) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 9076590794773249785868) (lf 7449976939) (lf 7449976939)) (lf 3342697)) (node (node (lf 8707655931444491223180) (lf 1144009974139043886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432137) (lf 138000520839188) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 9002803831672416895012) (lf 139104664330421) (lf 139104664330421)) (lf 10940022812)))) (node (node (node (node (lf 1138821) (lf 1144003926154002462) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 1117015864165466208) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 135250333057046) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775308983) (lf 8707908129171172032550) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 112711552966797) (lf 1135012670153392192) (lf 112711552966797) (lf 112711552966797)) (node (lf 1581237) (lf 9371954891426951331886) (lf 1581237) (lf 1581237)) (node (lf 6241820749) (lf 1044949473161969744) (lf 6241820749) (lf 6241820749)) (lf 3195139)) (node (node (lf 1302683) (lf 9371720687753653223440) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 123158993305676) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 1098969576328445960) (lf 15906709733) (lf 15906709733)) (lf 3473723)) (node (node (lf 8486322024707362447522) (lf 123155772080156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162573) (lf 738675560435449868) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 1071934784021905422) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 11544059948) (lf 2483134469) (lf 2483134469)) (node (lf 97318524526761) (lf 9298023798844391161900) (lf 97318524526761) (lf 97318524526761)) (node (lf 65426915254295) (lf 936839992360697894) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440393833) (lf 1107982273275953200) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745239183) (lf 963886874261880899) (lf 11745239183) (lf 11745239183)) (node (lf 1548459) (lf 136351522422836) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 134150821412952) (lf 6510338135) (lf 6510338135)) (lf 3244303)) (node (node (lf 12819095695) (lf 109960827043856) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 136353804124246) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1062963868517138440) (lf 7986798631) (lf 7986798631)) (lf 3539277)) (node (node (lf 3154485291) (lf 98966650126366) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1130534357749841932) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 8560226076996030562318) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 900799095143686160))) (node (node (node (lf 11208351879) (lf 1116988376039227438) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 9371954890327439704108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769417) (lf 936845489918836784) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 8707908152260916215888) (lf 2072827) (lf 2072827))) (node (node (lf 10035389090457605750796) (lf 1117015863829921888) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362575917) (lf 139650191573046) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 1108015258960576620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408159)) (node (node (lf 15101075601) (lf 918826693429919772) (lf 15101075601) (lf 15101075601)) (node (lf 1892553) (lf 137998238859272) (lf 1892553) (lf 1892553)) (node (lf 13282196222757368004680) (lf 1044912086343385100) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3318163)) (node (node (lf 90673421238059478307651596) (lf 9371954882630858309662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1958031) (lf 1062934733740933134) (lf 1958031) (lf 1958031)) (node (lf 139104933028083) (lf 882802288551657494) (lf 139104933028083) (lf 139104933028083)) (lf 774708756574732316))) (node (node (node (lf 1155085) (lf 954863187500105782) (lf 1155085) (lf 1155085)) (node (lf 11437260579116744491030) (lf 7822338317239982850094) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810587) (lf 107762542116932) (lf 1810587) (lf 1810587)) (lf 1148555360443678942)) (node (node (lf 46731190509587) (lf 85771570872336) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980091037) (lf 136352327729216) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 78071231266824) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 125906229469349) (lf 105563585773596) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852041) (lf 8255111176) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234301610) (lf 936825694213242892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309933)) (node (node (lf 1433647) (lf 918834390816620598) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 138002668584980) (lf 14027399313) (lf 14027399313)) (node (lf 9150688575524852891828) (lf 8560226089090658467876) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1134992876326379548)))) (node (node (node (node (lf 1204359) (lf 116559508168788) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651726) (lf 17047027838) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762089264516544363790356) (lf 936838892849070116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310323415) (lf 882802289893998640) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7527046286980976582794) (lf 13423108168) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1581225) (lf 9372062977818008420398) (lf 1581225) (lf 1581225)) (node (lf 8389369885) (lf 1071971070926241872) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 95667175669776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9371810785588483047582) (lf 139651667968076) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443613413) (lf 1044931877552914440) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 97318121824421) (lf 136349911810076) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344237589254090412032012) (lf 792710508485935116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 738668410120208398) (lf 1957999) (lf 1957999)) (lf 734172510832263184))) (node (node (node (lf 4630814725) (lf 1144008874291871788) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766697) (lf 7822338316140471222316) (lf 106114751766697) (lf 106114751766697)) (node (lf 16577650899) (lf 1044926383417786406) (lf 16577650899) (lf 16577650899)) (node (lf 66528440295513) (lf 8560226106682844512324) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9346855575561) (lf 1117009266760155220) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564843) (lf 105565330604086) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 1062977065811017832) (lf 8523603999) (lf 8523603999)) (lf 3195157)) (node (node (lf 10671595665) (lf 9371864802941729341456) (lf 10671595665) (lf 10671595665)) (node (lf 97926681115941660810297348) (lf 138553498501216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 130849266401288) (lf 15638257831) (lf 15638257831)) (lf 3359063)) (node (node (lf 11745452171) (lf 9150404802561591132190) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 85221680791566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 1098956382189322254) (lf 16443662515) (lf 16443662515)) (lf 1008895936393117712))) (node (node (node (lf 40133315338245) (lf 864790095440904244) (lf 40133315338245) (lf 40133315338245)) (node (lf 33538661720085) (lf 7527082325669036064814) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900407449987498056) (lf 1044931880975925296) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2072701) (lf 1071986461069115480) (lf 2072701) (lf 2072701))) (node (node (lf 114908697059469) (lf 16643981379) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074909) (lf 9150503900445091135552) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 1130538762373087342) (lf 876645) (lf 876645)) (lf 3522847)) (node (node (lf 319523) (lf 7895981168451274506268) (lf 319523) (lf 319523)) (node (lf 1892567) (lf 90170355646472) (lf 1892567) (lf 1892567)) (node (lf 128108474212521) (lf 738667310608580620) (lf 128108474212521) (lf 128108474212521)) (lf 3514795)) (node (node (lf 97318390243469) (lf 9372062969021915398174) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388905489) (lf 1098963530759962638) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664576181) (lf 1108015258624950294) (lf 139104664576181) (lf 139104664576181)) (lf 819744752848519196))) (node (node (node (lf 42334217707533) (lf 1116992771199623222) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577388723) (lf 9150503890549486485550) (lf 16577388723) (lf 16577388723)) (node (lf 1826971) (lf 1130531062973005892) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054)) (node (node (lf 10182981059645083369476) (lf 86871082516496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592287) (lf 112163608428616) (lf 4362592287) (lf 4362592287)) (node (lf 1089999768121016482) (lf 129749619998728) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3359023)) (node (node (lf 6641602578041397330052) (lf 109961632350236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 129752774836232) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590572) (lf 1098955282677694476) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342703)) (node (node (lf 61026184060943) (lf 918844286421270600) (lf 61026184060943) (lf 61026184060943)) (node (lf 1008921229187940496) (lf 130852286480404) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69827109511223) (lf 9076734923155465437220) (lf 69827109511223) (lf 69827109511223)) (lf 774708756708950046))))) (node (node (node (node (node (lf 155653) (lf 918823944785068062) (lf 155653) (lf 155653)) (node (lf 91276186993368266130636814) (lf 954875282463555660) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916691) (lf 96767425511446) (lf 14295916691) (lf 14295916691)) (node (lf 140204444672243) (lf 792724799788285990) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 95117487743109) (lf 954868685058244672) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711606453) (lf 9298113871936450363438) (lf 16711606453) (lf 16711606453)) (node (lf 1663131) (lf 1098986071620747332) (lf 1663131) (lf 1663131)) (lf 8523817025)) (node (node (lf 10256777031044682629126) (lf 918826692624613392) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523341871) (lf 138551887888456) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 90165859352584) (lf 7047258149) (lf 7047258149)) (lf 3244337)) (node (node (lf 10846928735012479320070) (lf 9371864809538799108124) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772262603) (lf 138005084798984) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 792711602964168718) (lf 139104127639725) (lf 139104127639725)) (lf 3277175))) (node (node (node (lf 729663413244969092) (lf 139649252048963) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 26941189365777) (lf 95669054717996) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098999269653364932) (lf 1071946881670430756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372063017957968363702) (lf 9076680886557006659632) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 17043571204103) (lf 13691543628) (lf 17043571204103) (lf 17043571204103)) (node (lf 499763) (lf 112162266251316) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 1130538760359821392) (lf 14832804045) (lf 14832804045)) (lf 3227913)) (node (node (lf 990895282651873420) (lf 9150404794865009737744) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581245) (lf 9371954912317672259668) (lf 1581245) (lf 1581245)) (node (lf 15369543845) (lf 936856480001851400) (lf 15369543845) (lf 15369543845)) (lf 3227973)) (node (node (lf 15637749927) (lf 11275583518) (lf 15637749927) (lf 15637749927)) (node (lf 130305886871749) (lf 85221547114508) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 8560081961807954444302) (lf 17114718443) (lf 17114718443)) (lf 783715955024183312))) (node (node (node (lf 1105927) (lf 918829992434565166) (lf 1105927) (lf 1105927)) (node (lf 864788446912544912) (lf 9298077842039919706156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 1130534359494672422) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554793) (lf 1071964470836396100) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44533509398543) (lf 14362632278) (lf 44533509398543) (lf 44533509398543)) (node (lf 2056371) (lf 9371900852629469298742) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 1108013062084804712) (lf 17114587351) (lf 17114587351)) (lf 3375389)) (node (node (lf 1286289) (lf 123154966773776) (lf 1286289) (lf 1286289)) (node (lf 125907840311429) (lf 139654620758136) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 1108015258624950280) (lf 16577781927) (lf 16577781927)) (lf 3211609)) (node (node (lf 24741897609229) (lf 109961766567966) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958097) (lf 882790748645785614) (lf 1958097) (lf 1958097)) (node (lf 66528306159669) (lf 96762929217556) (lf 66528306159669) (lf 66528306159669)) (lf 1116971880478695440))) (node (node (node (lf 1188989885118226438) (lf 1116991674574110772) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16443154611) (lf 100067235512366) (lf 16443154611) (lf 16443154611)) (node (lf 778315) (lf 1130534360165761072) (lf 778315) (lf 778315)) (node (lf 1139548161054703804) (lf 9076861061328427384936) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 114910844559501) (lf 1135043456478969976) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953559197) (lf 8265105220901695832128) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 936825693675814920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 1351717) (lf 95667980976156) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 96765278027784) (lf 48933703852101) (lf 48933703852101)) (node (lf 9150634525732254580904) (lf 8560081960708442816524) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211625)) (node (node (lf 130303739076749) (lf 900815594260594734) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010118275088) (lf 91269867290644) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 136905641074869) (lf 792723700276658212) (lf 136905641074869) (lf 136905641074869)) (lf 963856087936163868)))) (node (node (node (node (lf 155659) (lf 10603749406) (lf 155659) (lf 155659)) (node (lf 97318524477583) (lf 14362673238) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 127553751547926) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 1044926379995103270) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 112711552868493) (lf 12886237248) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711606441) (lf 123156980039726) (lf 16711606441) (lf 16711606441)) (node (lf 6510321741) (lf 114359611883600) (lf 6510321741) (lf 6510321741)) (lf 8389402689)) (node (node (lf 237595) (lf 7527046280379342618640) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 116561923440716) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 91265370996744) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 88859811120685952352403462) (lf 9298113862040845713436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140421) (lf 85221546557452) (lf 51132727140421) (lf 51132727140421)) (node (lf 130307497500845) (lf 936826793187524622) (lf 130307497500845) (lf 130307497500845)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 918828892922937388) (lf 2483101701) (lf 2483101701)) (node (lf 1369121227842879504) (lf 7527136367765052981292) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098999269653364932) (lf 1130500274633703462) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372058511608756486326) (lf 1062946276331159600) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9731956875) (lf 1135019264605519939) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558540946620442) (lf 123157382692916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 138004547862616) (lf 14832738461) (lf 14832738461)) (lf 3195149)) (node (node (lf 10551960982613777399830) (lf 7822320286348798918672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 9298276022413756923988) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1098986069003108360) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 15637815465) (lf 8264925058224903012382) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 1062934733606715404) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 8707745986390446866446) (lf 140203773452463) (lf 140203773452463)) (lf 864780748316999696))) (node (node (node (lf 1543626759) (lf 963865983540813870) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 9150548925446248644652) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332425) (lf 1130538757541249062) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708437736) (lf 1044949469739286608) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 44533509398537) (lf 1144031961552699459) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224227824150015983770) (lf 9371954895824997842998) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 1130537662727225452) (lf 17114587295) (lf 17114587295)) (lf 3490077)) (node (node (lf 1581201) (lf 8264852999531353325596) (lf 1581201) (lf 1581201)) (node (lf 1026937276696404100) (lf 85221546491912) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282196222757368004680) (lf 639588118806249484) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391835)) (node (node (lf 59926672416781) (lf 117658348077086) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663119) (lf 85221681332238) (lf 1663119) (lf 1663119)) (node (lf 68727329169461) (lf 792723697592205334) (lf 68727329169461) (lf 68727329169461)) (lf 1143993478645571600))) (node (node (node (lf 5033287691) (lf 864791194952532022) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 9150449847353957941294) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 1130538758212337712) (lf 1810643) (lf 1810643)) (lf 2089087)) (node (node (lf 1543675923) (lf 1144052852273938499) (lf 1543675923) (lf 1543675923)) (node (lf 16980091061) (lf 9150593972437638709312) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 1107962482066030600) (lf 1876131) (lf 1876131)) (lf 3227943)) (node (node (lf 99517413531813) (lf 9150404801462079504412) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 114359611817992) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 882782498684698636) (lf 16040960235) (lf 16040960235)) (lf 3178861)) (node (node (lf 8707709976289488486540) (lf 918833291304992820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206733) (lf 107762541953044) (lf 15101206733) (lf 15101206733)) (node (lf 9298276040563618513108) (lf 9076590807967389319204) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 94569275613228) (lf 1204357) (lf 1204357)) (node (lf 7010555477762724118670) (lf 1144037461929738336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327403610133) (lf 747687708499165220) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310421719) (lf 9076861025044543668262) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6346382602072256233604) (lf 1135012667535679552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482921) (lf 136351119769646) (lf 1482921) (lf 1482921)) (node (lf 6241820701) (lf 1130531063778312272) (lf 6241820701) (lf 6241820701)) (lf 3219847)) (node (node (lf 1269907) (lf 7379481334988652527632) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 9371954907919625748556) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 882802288551657480) (lf 16443580645) (lf 16443580645)) (lf 3506491)) (node (node (lf 8486285992611741450374) (lf 9150593952646429409308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625468997) (lf 747682759690207244) (lf 59929625468997) (lf 59929625468997)) (node (lf 1067481769849749676) (lf 1107963581577740302) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 1116987276527599660) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783085) (lf 7822320301741961707564) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856315822162) (lf 1130517866820010022) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528440393817) (lf 9076861030542101807152) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11745353871) (lf 1008922875703066708) (lf 11745353871) (lf 11745353871)) (node (lf 1548443) (lf 138550545711156) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 138005084799064) (lf 8523620447) (lf 8523620447)) (lf 3375377)) (node (node (lf 14966579343) (lf 7896125277042280857616) (lf 14966579343) (lf 14966579343)) (node (lf 97926681115943860034904130) (lf 138552827412566) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 1098992666072973320) (lf 16040927463) (lf 16040927463)) (lf 3244369)) (node (node (lf 11745468587) (lf 9150395795362336374814) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 1098963530625744908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913395) (lf 1044913185855569934) (lf 7986913395) (lf 7986913395)) (lf 954852740864573456))) (node (node (node (lf 1171591) (lf 1135002774548742190) (lf 1171591) (lf 1171591)) (node (lf 1482805) (lf 136350985551916) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438565960) (lf 1130517867491098672) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2089211) (lf 9076861048134287851600) (lf 2089211) (lf 2089211))) (node (node (lf 10035389090457605734408) (lf 1135030262339436640) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362575901) (lf 109964048269376) (lf 4362575901) (lf 4362575901)) (node (lf 15101305041) (lf 1130538762238869612) (lf 15101305041) (lf 15101305041)) (lf 3440927)) (node (node (lf 1008911880251736208) (lf 11275567132) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1646727) (lf 10402037768) (lf 1646727) (lf 1646727)) (node (lf 1621361843598311496) (lf 792710503452557324) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3375457)) (node (node (lf 97318390292621) (lf 136350046027806) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065159822) (lf 1130533258372415502) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 136905641320661) (lf 936845484885409814) (lf 136905641320661) (lf 136905641320661)) (lf 783715955829489692))) (node (node (node (lf 24740957888523) (lf 1008906383028650038) (lf 24740957888523) (lf 24740957888523)) (node (lf 11437512784544503578662) (lf 7896125293534955274286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827027) (lf 107760394633284) (lf 1827027) (lf 1827027)) (lf 1148555360443678910)) (node (node (lf 46732801187861) (lf 9150287701274697891856) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 138551351017536) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1062927584632881160) (lf 1990891) (lf 1990891)) (lf 3375405)) (node (node (lf 99517413499013) (lf 9150449837458353291292) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 16845045768) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 8560226075896518934540) (lf 1941613) (lf 1941613)) (lf 3162479)) (node (node (lf 26941189349415) (lf 12215189558) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206673) (lf 127553751547924) (lf 15101206673) (lf 15101206673)) (node (lf 9298262528114529304756) (lf 8707800041680603316260) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1144003926019784732)))) (node (node (node (node (lf 1335431) (lf 1376419) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715618958) (lf 6715398563727063498796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 1130517866685792292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323383) (lf 8560172052492199690288) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7527046286980775231620) (lf 13422362691) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711688361) (lf 100067638165556) (lf 16711688361) (lf 16711688361)) (node (lf 15101305045) (lf 1130534362313244752) (lf 15101305045) (lf 15101305045)) (lf 3449251)) (node (node (lf 10478164998020038606868) (lf 9150368766067990708240) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 9298276018015710412876) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1062946276330831880) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 11342766245) (lf 138548935098396) (lf 11342766245) (lf 11342766245)) (node (lf 100344827885064449117683724) (lf 1130500272888872972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1648386740300103782) (lf 747675609374965774) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 702640711203520528))) (node (node (node (lf 11074117765) (lf 810743601377476654) (lf 11074117765) (lf 11074117765)) (node (lf 97318390276241) (lf 7896125292435443646508) (lf 97318390276241) (lf 97318390276241)) (node (lf 16577716439) (lf 1130531060959739942) (lf 16577716439) (lf 16577716439)) (node (lf 8121131113) (lf 8707800059272789360708) (lf 8121131113) (lf 8121131113))) (node (node (lf 26939175854093) (lf 1117009263874179139) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564827) (lf 109963377180726) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1130533264412213352) (lf 15101321431) (lf 15101321431)) (lf 3277077)) (node (node (lf 1302673) (lf 116557896908816) (lf 1302673) (lf 1302673)) (node (lf 97926681115943859833552900) (lf 139653010145376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 134148203937800) (lf 16577847527) (lf 16577847527)) (lf 3408215)) (node (node (lf 15772016811) (lf 8265006123018195828766) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 738675560569667598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 8707908115977032499214) (lf 16577880275) (lf 16577880275)) (lf 1008885487811190800))) (node (node (node (lf 1188959098322862084) (lf 918833290969448500) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64324987297813) (lf 98967723868206) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691900407449987481672) (lf 1130531061630828592) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 8389566573) (lf 1099008059235991640) (lf 8389566573) (lf 8389566573))) (node (node (lf 11879456911) (lf 16912769148) (lf 11879456911) (lf 11879456911)) (node (lf 8389107765) (lf 7896161332227578953792) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 1130538762775740532) (lf 942181) (lf 942181)) (lf 3178789)) (node (node (lf 1351843) (lf 94568469331996) (lf 1351843) (lf 1351843)) (node (lf 1761415) (lf 91269867290632) (lf 1761415) (lf 1761415)) (node (lf 136904835670185) (lf 6494001588452941152268) (lf 136904835670185) (lf 136904835670185)) (lf 3195235)) (node (node (lf 130304007577765) (lf 783720904437121068) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395921) (lf 1130537656418992142) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028069) (lf 6494001601647080685604) (lf 139104933028069) (lf 139104933028069)) (lf 864780749122306076))) (node (node (node (lf 42334217805837) (lf 1135007172595253302) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292327) (lf 9298077843139431333934) (lf 12819292327) (lf 12819292327)) (node (lf 1728715) (lf 1062957274601717828) (lf 1728715) (lf 1728715)) (lf 8523849849)) (node (node (lf 30238650327059) (lf 774711504548495376) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523358271) (lf 116561655005256) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 96760244649992) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 8412526040113757855906) (lf 7822338307344378200092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638077641) (lf 138004547862536) (lf 15638077641) (lf 15638077641)) (node (lf 13429720636300764741676) (lf 8707908114877520871436) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3482023)) (node (node (lf 25841409253391) (lf 954873083440300104) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 134150821412884) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 1062939679261392932) (lf 66528440148023) (lf 66528440148023)) (lf 783715955963707422))))) (node (node (node (node (node (lf 548869) (lf 954852741804097566) (lf 548869) (lf 548869)) (node (lf 91277957943850287122169870) (lf 13691584588) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 107762541953046) (lf 16309215443) (lf 16309215443)) (node (lf 136905775538391) (lf 7674728331454972461094) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 112709673787525) (lf 963875884313002048) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953510057) (lf 8265105211006091182126) (lf 12953510057) (lf 12953510057)) (node (lf 9224371956932425629850) (lf 1130537660042870852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523620417)) (node (node (lf 10256777044238822162438) (lf 954855489643642896) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341855) (lf 139651399532616) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 1062939679260966920) (lf 7852630117) (lf 7852630117)) (lf 3309873)) (node (node (lf 10847144912193109418018) (lf 7896161312436369653788) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1925323) (lf 135250333057032) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 747675606019391502) (lf 130307900154029) (lf 130307900154029)) (lf 3342711))) (node (node (node (lf 1089541) (lf 783720904101576748) (lf 1089541) (lf 1089541)) (node (lf 35737416622097) (lf 7527082324569524437036) (lf 35737416622097) (lf 35737416622097)) (node (lf 120960574963908) (lf 1098968479434702884) (lf 120960574963908) (lf 120960574963908)) (node (lf 9372063017957968232630) (lf 936845485422542896) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 25840603766799) (lf 13690830915) (lf 25840603766799) (lf 25840603766799)) (node (lf 1007677) (lf 9150503893848021368884) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 127553751547992) (lf 16980353237) (lf 16980353237)) (lf 3260681)) (node (node (lf 1302559) (lf 7379562399781945344016) (lf 1302559) (lf 1302559)) (node (lf 12953559217) (lf 136353669906516) (lf 12953559217) (lf 12953559217)) (node (lf 1892455) (lf 107758045659144) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 11879653541) (lf 8264916051025648255006) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 137998105247756) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 9076590795872761413646) (lf 140203773485231) (lf 140203773485231)) (lf 810737552788455440))) (node (node (node (lf 1006706695) (lf 918829986596020270) (lf 1006706695) (lf 1006706695)) (node (lf 864788446912512144) (lf 9371864818334892130348) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 53332287348809) (lf 1098969578946330662) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130805) (lf 8707908145663846449220) (lf 16712130805) (lf 16712130805))) (node (node (lf 26939175837705) (lf 14362001475) (lf 26939175837705) (lf 26939175837705)) (node (lf 1400987) (lf 117659958689846) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1071986464089030764) (lf 14967038111) (lf 14967038111)) (lf 3391773)) (node (node (lf 1581213) (lf 136349106503696) (lf 1581213) (lf 1581213)) (node (lf 1026937276964864197) (lf 139654889193596) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892519) (lf 1099009158747635720) (lf 1892519) (lf 1892519)) (lf 3277145)) (node (node (lf 59926403964965) (lf 112160789856286) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712271) (lf 1130511268139532302) (lf 1712271) (lf 1712271)) (node (lf 68727597867061) (lf 129749620555796) (lf 68727597867061) (lf 68727597867061)) (lf 1134996725959720976))) (node (node (node (lf 1188989885118226436) (lf 1116991671687995444) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12685058213) (lf 9150404811357684154414) (lf 12685058213) (lf 12685058213)) (node (lf 1007711) (lf 1098975076504469552) (lf 1007711) (lf 1007711)) (node (lf 1139548161054572732) (lf 9076870070726705397868) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14027202705) (lf 1135043453861691459) (lf 14027202705) (lf 14027202705)) (node (lf 16980123837) (lf 117660629778496) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 76971719622664) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 10773132750418740527108) (lf 98966515908636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 138000520839176) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129196200) (lf 8707655913298387664908) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3228009)) (node (node (lf 6936768500368374268044) (lf 963865989043896366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513262256791027728) (lf 137999849668628) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 139104664461525) (lf 8560081973902582349860) (lf 139104664461525) (lf 139104664461525)) (lf 1008895937198424092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116979577060089886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 1117010366607327318) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 129752774836246) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672183) (lf 1062940778773020710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (node (lf 2039991) (lf 9150593962542034059310) (lf 2039991) (lf 2039991)) (node (lf 8389402717) (lf 114357464399952) (lf 8389402717) (lf 8389402717)) (lf 8120967233)) (node (node (lf 253979) (lf 94567664025616) (lf 253979) (lf 253979)) (node (lf 17114341567) (lf 9150539935839179931724) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 1062940778772611080) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 100617059377319) (lf 117658213859356) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162629) (lf 76974068498444) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 78071231332366) (lf 139104127393965) (lf 139104127393965)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 954857689941966892) (lf 4630585349) (lf 4630585349)) (node (lf 1369129474381430800) (lf 8265006130714777223212) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 134155184283844) (lf 882796796832153638) (lf 134155184283844) (lf 134155184283844)) (node (lf 2039929) (lf 1071953475720118320) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 1144026466477916236) (lf 9731956871) (lf 9731956871)) (node (lf 1564861) (lf 9150593965840568942644) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 130852286480472) (lf 16980353181) (lf 16980353181)) (lf 3244301)) (node (node (lf 10551960982613777399822) (lf 7896107262643771342864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 114355115524104) (lf 7986864231) (lf 7986864231)) (lf 3440973)) (node (node (lf 1044931881915957412) (lf 95668115193886) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306960629957) (lf 1130533258238197772) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 9002893891570336563214) (lf 16040911023) (lf 16040911023)) (lf 900799095143424016))) (node (node (node (lf 2617368583) (lf 1008901984982138926) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 882802294390292528) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024123) (lf 1062963868517204048) (lf 1024123) (lf 1024123))) (node (node (lf 10035244958226898321416) (lf 15033720928) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1548349) (lf 136351656640566) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1108015258624950299) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 1843345) (lf 86871887822876) (lf 1843345) (lf 1843345)) (node (lf 1026937276964839556) (lf 137998104625160) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1621361843598311524) (lf 738667307118788620) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490139)) (node (node (lf 59926403915789) (lf 123155906297886) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 1044920335231418382) (lf 16040681615) (lf 16040681615)) (node (lf 112434676557187077582389332) (lf 936838887815544854) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 734173611149213724))) (node (node (node (lf 9597722763) (lf 864791188510081078) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 109962840309806) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 936856485035114564) (lf 1810635) (lf 1810635)) (lf 8523800687)) (node (node (lf 115460667555987) (lf 756690508969115664) (lf 115460667555987) (lf 115460667555987)) (node (lf 12684992669) (lf 9298167925027583557696) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 792711602964119560) (lf 1925351) (lf 1925351)) (lf 3260711)) (node (node (lf 95119098552453) (lf 7527136358968959959068) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 138002668584968) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 8560172032700990390284) (lf 15906726091) (lf 15906726091)) (lf 3195245)) (node (node (lf 8707709974640019669132) (lf 954862088324022324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 138001863180308) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513076) (lf 7674728330355460833316) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1116982328255512604)))) (node (node (node (node (lf 1335429) (lf 95668787241006) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715651750) (lf 16644374648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135043605) (lf 792723704772952100) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421687) (lf 9076897053841562697766) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7526974222789667537028) (lf 1144019869408149568) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711590057) (lf 138550143057966) (lf 16711590057) (lf 16711590057)) (node (lf 8389369933) (lf 1062963871671484496) (lf 8389369933) (lf 8389369933)) (lf 3260675)) (node (node (lf 1269899) (lf 7527055287578597376016) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 136353133035596) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 936845484885409800) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 8486322021408760414342) (lf 9298167905236374257692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 792710503452598284) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 6493992582353198022670) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 1116987273641484332) (lf 2483200005) (lf 2483200005)) (node (lf 97318524526737) (lf 8265042159511796252716) (lf 97318524526737) (lf 97318524526737)) (node (lf 12617996333166656897046) (lf 91269867700262) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 8121147497) (lf 9076897059339120836656) (lf 8121147497) (lf 8121147497))) (node (node (lf 6420178585566483398790) (lf 14228414548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2056381) (lf 139650057355316) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 135250333057112) (lf 6510338079) (lf 6510338079)) (lf 3408145)) (node (node (lf 999903581552459918) (lf 112159850332176) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926090784102505085681668) (lf 139652339056726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 127550328864776) (lf 16577798375) (lf 16577798375)) (lf 3424597)) (node (node (lf 11611234443) (lf 8264961087021922041886) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 1107970729880502284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 1062927584633487374) (lf 16577896691) (lf 16577896691)) (lf 963859940119330832))) (node (node (node (lf 1368199) (lf 1135002771931029550) (lf 1368199) (lf 1368199)) (node (lf 29140480991253) (lf 138550008840236) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498068) (lf 96767425839152) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056435) (lf 1062977062656868440) (lf 2056435) (lf 2056435))) (node (node (lf 9731956877) (lf 1144037461594194016) (lf 9731956877) (lf 9731956877)) (node (lf 8389140541) (lf 7822338327135587500096) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 1099009161364930670) (lf 123709958095056) (lf 123709958095056)) (lf 3473695)) (node (node (lf 1335331) (lf 7084324429206577840156) (lf 1335331) (lf 1335331)) (node (lf 15503909065) (lf 16844488712) (lf 15503909065) (lf 15503909065)) (node (lf 1621361843598295112) (lf 6493992581253686394892) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3408225)) (node (node (lf 130303739125901) (lf 138549069316126) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 1071941932995690510) (lf 1712209) (lf 1712209)) (node (lf 136905641320629) (lf 96762929217558) (lf 136905641320629) (lf 136905641320629)) (lf 783712101566103580))) (node (node (node (lf 24740957921293) (lf 12215148598) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544503578646) (lf 8265060175009817395246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827019) (lf 138001863344196) (lf 1827019) (lf 1827019)) (lf 1148555360443547838)) (node (node (lf 10182836931262867980292) (lf 9371648630159615164432) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362592311) (lf 139650862661696) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 1098956382188716040) (lf 1925283) (lf 1925283)) (lf 3391789)) (node (node (lf 125906229502117) (lf 7822320292945868685340) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 127553751547912) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478797) (lf 1044912086343942156) (lf 68726792478797) (lf 68726792478797)) (lf 3244399)) (node (node (lf 26941189316623) (lf 1008911880922333248) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 129752774836244) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298276040562678857908) (lf 8781587017975575740452) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1144000075715338268)))) (node (node (node (node (lf 1204363) (lf 1376323) (lf 1204363) (lf 1204363)) (node (lf 8781505959233624260750) (lf 7379481350381815316524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726246480931749908) (lf 90170356072484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310192311) (lf 8707746005082144538672) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7527046286980976582788) (lf 954875282128011340) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 2040001) (lf 8265006135112823734324) (lf 2040001) (lf 2040001)) (node (lf 15101305037) (lf 1098992668690514000) (lf 15101305037) (lf 15101305037)) (lf 3482023)) (node (node (lf 10478164998020038606860) (lf 7379508356586416799760) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702576) (lf 8265105231896812109908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 1071953475719790600) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 128104447402149) (lf 139648446742556) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 882790748511567884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493627318318) (lf 7231916388498450808846) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 734173610343907344))) (node (node (node (lf 13221601413) (lf 819750800632234030) (lf 13221601413) (lf 13221601413)) (node (lf 106114751766673) (lf 8265060173910305767468) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830145746) (lf 1062940781927301158) (lf 135254830145746) (lf 135254830145746)) (node (lf 8121131097) (lf 8781587035567761784900) (lf 8121131097) (lf 8121131097))) (node (node (lf 44531361898509) (lf 1135023662652096579) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056383) (lf 112162400469046) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 1071984265065775208) (lf 1843423) (lf 1843423)) (lf 3162391)) (node (node (lf 1581215) (lf 9150539902853831098384) (lf 1581215) (lf 1581215)) (node (lf 117111747322053) (lf 9298276029010826690656) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958119) (lf 1062977062656868360) (lf 1958119) (lf 1958119)) (lf 3424599)) (node (node (lf 8633859947400709554314) (lf 105563719991326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 747682759824424974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 9076861011850404134926) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939924496))) (node (node (node (lf 9740205138888510980100) (lf 1008905283517022260) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11363464594523139899412) (lf 9150395804158429397038) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 778333) (lf 1062946279485440048) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 1108015258624950360) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14026940559) (lf 16912449603) (lf 14026940559) (lf 14026940559)) (node (lf 4094009373) (lf 8265096213702441074752) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 639588113840177160) (lf 827427) (lf 827427)) (lf 3195173)) (node (node (lf 1368227) (lf 9150359765465805717532) (lf 1368227) (lf 1368227)) (node (lf 1892487) (lf 137999849668616) (lf 1892487) (lf 1892487)) (node (lf 1117020816129425608) (lf 7231916387398939181068) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3228003)) (node (node (lf 103915728511117) (lf 918828893258481708) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 1107970730014720014) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028053) (lf 7674593222366639472676) (lf 139104933028053) (lf 139104933028053)) (lf 864776894858919964))) (node (node (node (lf 81000834017446539126980612) (lf 1135007169977540662) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577454263) (lf 8265096203806836424750) (lf 16577454263) (lf 16577454263)) (node (lf 2056403) (lf 1130533261996294212) (lf 2056403) (lf 2056403)) (lf 8523849825)) (node (node (lf 47830836371475) (lf 783718703803252752) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309039) (lf 9150539933640156676168) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 129749620015112) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 8412490009117514285188) (lf 7896125283639350624284) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 130852286480392) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788191944845393964) (lf 9003056020057410568204) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3195253)) (node (node (lf 61026049810471) (lf 13423149128) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839167571) (lf 135250333057044) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 8707908128071660404772) (lf 69826975031351) (lf 69826975031351)) (lf 810737553727979550))))))
set_option maxRecDepth 524288 in
private def p26593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3db23aec78d0eba13927c2c5370ac13e0e0af81969f030dec28b85629eff0dec7bec5171ef714e42b14f798a720dec28b85649edb00bc7a18f5f9dda017a2e7cdf30b9e37c47b6862f0c9637e47ae8ddf009601947a0c6a30d561e3438b87230e923d027aec53902be3d7a7a0c53908b20dec6f7832b005e3d0222cc3611eba11627b6c5391eda37ec7b88ddf02b6012c2998f7780ca1aa43a986f103123dd629c85130ac206b46f181f903ee3dce6fb83d31b313dc6289877e80cf15b42ca400180ca00040334f6d9be214e42898f6d1bbe012c03286a30f1a1c8c7b18def1edf0dec2af4f6d8a72057c0d28f6b8502065a7b3c32b005e0cea7b2cf671bed3d7e0d2828f032d1dfe0d285608b9f37cc6fa8df11ebe377c02580650d461e343bf8f651ed219243258dfb1bf216d432e8f5d0b9d3da6351878d0e463c867b485391e413d96351878d0e463d947b4c37b1ec637ba7b2c5391ec93d9e0fc8de29ecb18bc790cf631e4237ba7b1c32b005e0cec2098dc29ec30f4c6cc81f71bc606b42b34f5f9be214e40af81a51b9e065c024826d050201946fd86a108661e2c35f810701da370a7aec4151b853d6e36386d29ddb3bb43914f59805e3d0a7abc15b0a6609c40c54f5583ee0622507c28f141d3d4e32185529ea30ddc6f84f4f80c63d3635587170ed615420eac1df03aa0b327a5c47707693d2627a85b29e8f0ecc04c4f4583f206227a1c32b0a1a3d06208833a9e7f100421f4f3d8b6e148427d4f3b88260cea79cc049020e00140314f3784e23c9a79ac02d00523562799c7530d513cc628a864b0ac93c9e0ad8f269e5f1bb4359c7830d653cb60ad8f2b83123ca677980629e4f14b4028818a9e4b16dc32386289d37015c74d478189ca18043ae878d0f013a9618b8ea49e470dfc790c5170abd3c7e238846b062619da2fbc60f0d3517c60ae803d02f516662fb84eb0be1165e2cc84e90b2d1be63be86f89e3b06cc1034f1b8a4a060a78cc56d0b653c5e03780949e2b16dc29085ee9e2713e40124f1189ce3c3e27485b29e1b1c5c3b5416982b200cc0e781689e1701bc05b4f0980de0262315c5b70be5189e31384f10c553c1e0af81998a8a0662782c49d093e0d3a386c7890e193c0e03780969e03045c08880969dff100c2df4efd8f1a1dfa77dc161036e009277cc01d09f53bde15a82c703cd3bd60af854109f53bce73c86a09de30ad42434eef80c21b7e36f8eed8f1a1a8a382c7830e093bae2a88ee983123b9e73c87629dcb1e2c3804ee3836a085239bc7890e6d3b8627d86570b7a121a76fc5350ac10ce619583389dbb11cc24283b69db705640b445b98cae16e276cc32b0a060d9c19c45b98b72121a33cc50306d6154a263c5eb0ccd027e26381368137133418c86788027026c009809e9daf0f740694ed5894a0cfc1db4eb98caa131430f86769d6b195430286769d67179c2ec84fa8cd3195418784c10cee14f417384a10cd211862b68694874313046ea439d873a11841d04dd58caa0c3c33c4dd188721a7436a4d95967219f459e4d9395d62cf43408b3a9b2312ac3344d8f870e196426485a50cf20aec2b946958ca6199c33485b70a3613ea349c00f0d2a1a4a6c6c6550c0a19dc23a85be9b170c5c7614d878a2e0d1a6c1c50502d11a6e189867480b3031c06480490096011c02280591baa37446c6815f0a8e1a6a02cc0490096011c6c380590092011c1e383c51b2501662a3815f008a3ad402c869b8342065202cceb50092011c022820d00b218bc34d818f1402364414086371b2928061be856680b33ad410680590092011c759818f1b1e0a041478d951b062804297837d06f236446c584131d713ace0638eb29d6b031c75a4ed38842108c2434ed1899e0552767c15f0a76068c0ca4ecd8a521552765c60309ba154a764c5150ac13ae600580011d713b1e25283ba9d8b0df44c1c53906c1257e488898300f6257a761c6550cf53ace0248047008a057c2a3819703423aca760c15d0082009275fc401090d3af625284868d771e3435d47758f161dd25eccbd917ae121a75dc52500820d2a394c7530e51361e1e38d868dcf1e3436f44598862116234dc15f0a8e06840cb420b8d361b9a038c11700e10826105820905993ae628185531d220cea75bc07900f625723a3c7790e8d36366c6820d1ba13ab61e38eae8da33ab43684eb58092011c759c3c71b113ac632a86789d5f0f1410d4ead8f2a1d52755c3c718a53aa605a81b504353a9e25284269d4b195426485b10cf13a8e0af854703311abe3c186ae8d7b1de435e47718f061dc2750c2ed1d3f194c3344e9d8f1a1c8a74dc547032d3a663aa873b8f2a1cea39fc6c70ead1bde3c786f68d3b1a7439f4e978e521d4c3724e958e121e2436446758caa19d2749c5531d231c8c3c687649d1f06d410b45698a6e157a2b3c56709ce15a2746c16102c60b32745c933045228e234fc69f0d72034a744c71b0d8f1e3c3634e8782da0ba40f347b18f620092742c44507fe1072741c3ff08713a061268e7f836a0ba41664e7d852a17ba73dc6dd1cf31e2c37446ff8efa1bfa37dc7950df539de20084289ceb1c64739c7950da11b663ad86d88f271e543c94e7185d207a2737c10d00ee047c521c0d312731b1c3c786b6922324e45218079122124e603b807d127139b62b982c7090d) (q (ReplayFast.packedGroup 6 0x1bce38b86f29bbf056c76681f91dd1370e1c183ba9b17056c0fc8eea9a073b9c2a847878a7a15b427d476b807219e47488dce84f3057c14085450325065e0af8197032a09e410446c382be362a002cd03000a3d440cccd030332377c0258dc31a0637c40cc8ddf0f0e00142968f450d561c5c3b585548d53037405b41998d5210c46f881991bc6340c0d086c29b9f0cac2818f3a941f00bc031477b824e0552354cdcf141e377c3bd8d0300921aa47b1476f9d120c7a354c0050a5a1aac35487170ea61dac37885531e6e14046fd876f1bf1283e6f881991bc60684507477b8f0e37c23b7c0050ede377c35487530de23c9c13685431e491dbe2a282811e491ba60ad820303110cee195833a8317056c0c544dd817601820cccd031be206643bd84dc8007000c03044dd800a10c43618ddf09ba0ddc37446c3800a0ddc0af8e9b04da1dbc6e787170d561b0c79c477b9a0637c40cc8005044215240d78dcf000a0ddc0248f63000a0ddc35587170ed61dec2188057000a0ddc35587170ede3a8c3b5854702be1e1c6f784d90aad37be00286791bee37ba3c3c64300091dbe3c3876b000a09b41408dfb0a5618ec765470f80923d1403283b08333340c6f881991b9e13740028377141e377c374c76f0dd21e2c387476f800a14b40ad81891bea1dba507c00502be3a6c1408dfb0c7610cc5074199800a340c6f882210a9206bc0cc8dce9e8b00ac031419980ae151c6e18049000a0ddc01580630d561c5c3b581990ef737ec295863b0aa906663bd876b000a0a040cc8f250c5e37e428085569bef001476685531bee14042d48f3d1bf13c8624e84d69e1b056c7a24df58a5a3c626f9c5030a5215426c5c5451ed506660af80050502066431381f30b6219b46fb85290b451e1678686aa8ef316c46c5470f8d423d8a377c4ff0aa1180e7768062800b373c6f9870f0c9237ec00282710a66056c028864b1bf216d43178df10866180c3c287790dde062a387c70f1a05366621e8f689ab301740e686a9045a1d4c3834c1d8dd21e2c60dc6a100b90f461e8848695ff030402e40059bbe37cc29c805702be06940cb828f1be600141b181a50acd1dde25284288edf07e47b9400d801a02aa391c3630abd1c3e6f980051be20db47aa46c18f1a1dba35fc383090d1ac63c586b089d71e0c3bb44df839a14241cb860084ff141c116422f82b608ba13dc59f0de61c5c3bd4103801a040a084c7950e1e0ab2032c6c10ef21a9a002cdf300ca011402b80551bbe373c6818d9902b609ec31786490c9637c46fd8df904e214cc21985b50c061e143c387790e2e1bbc35386c3031a041c0848005014e017a13dc0551b32340c6e780571bbe14e40228df10e46378c0d68f791bde2bfc1ac827b1bf609c42198561065613f426f8dc284f706b460e8c1b0ac213ac35f8629017202ec13d827f1ab20754584c32904912bfe0d68c1d0aca3cc42898df91bea18fc32e841116122bfc25386628e4737c406080010d461aa43c687530e461bc478c84d91e413d566f78f418a723dba795c15b018207dc0008ef303093ca60768413007203ea522c65d14893c660ad8f549dcb12fc26b49eb8a26019a35fc5170a2a37bc7b68df880cb0194681442f82be3a6a215c42b08da10ba33dc5371e4908be0c4822f0a0f3b9437444df8072104c076833b020e1c84099c78b0d7d01966f980650a7204cc27e84df0c9637e4283850d1bea37bc1bd8f351ab2031c6f181ad0ac5137e0998f1909be13647b88ddf0096018c35487530de206247ba8df50a1237bc7bc837b1ec1116601f8458874f07cc2cf413587060f52099c3a70c5e04cc09a864b1be237e478c8f4100c504d602580471f1a377a099c3a70172378c06080c71b32356479586491bf63c647ae8ddf02b6012c2998f291bf63074785813502660f4c33d8df70cde07e44f54f8b844e27a2795c2a1074d18062b5857c876303b408343a789ba0e9c6fd83b11bbe18046e74f2983e63caa300cf190a66056c1388f2903150ec678c8f8b1f1e35640af8c1d183601bc1e683d1076237bc03186a30f1a18046f843b18a2e00fc1bd834b069a0ec40128405090d3e3e06380bb1bc63e367c48d989f1736640608de300c6068c7bc8def0a721a8c3c68df10e463d0c7648df89f1308347674f7789e600927b2c04b00c53cd6289803f06f611661d9834a874f11646ef8f650a6e307460d8027005e3cd46f7851706f60d841a5843b087a0ec41d384869ecb37c40258f649edf145c7b74f698876121a7b2cf6900c53d8e0318f198056370a2e7c4c3090d11666f884591ef2173a300c7231ec511666f880b9183a306c0d18de30182031c6cc8d5908b2173e6f7802f1ec61c8c3c686a300c613760248dce88b3145c1bd806f02be00fc1a5834d004a0ec41d38405090e130c09a8f0b0992063c31340659be6173c26f84dd09b23d943178f771bea11646fd8f891bbe012c3258df90a72019428686ab0d5237bc38b875306f61e1c3788361031210c40f986010cda19bc78c8df69f133d747b244599eca18bc29b86451be237e428680011bde1aac38b874906f611627c3c60509f53dde7b285070c9637e27b2c4df09b23d947bb8f719eca14e47b845bb8b760b327bbcddf00963dda7b2c4fd1bea14247c38dee9ec306b47b08f649f0f14e47b74f6d8092) (ReplayFast.packedGroup 6 0x376c0af8133199e372c076805d0d463a74083843113063b141b1837b0376392c72f803d1f6214447004cd3999e35140368e350182011c60d4ccf9a8a00ac6e545a38a621c7a2d0c5a109c2168a131c38b02f7144419c41298a6200a405d812880db06b4036817b199e3df472a8d811a8a392c1dc83691f7d05ee72f8d4502f6098c72585170a721c52131cd4500da360401482630c06333c6a2806d1b0200a47a18e690a2a3dea667cccf1c02334c1b18d4500da36040148263019201843518e9d1d9e0dec7254ecf8a223ba2667c5390a32158c6678cd386fa3952667cccf1c9601b46c083d707220ee45034ccf8a3214e4500c37b0ac51c561bf8562870b0e142b946e38722037448242678176099c72a42639a8a012c0238e151d0236fa0cbcd4502f707641b6817a80db372c0cb806d01ca0ca41248ddb03b638040e08d450056397c13180ed0c9639a4287841504ba3b6c207c6e301f5098e0368a01032f399c0d18e150a62351402581a91c0201b40cb81890406099a0cbcd45005a1bc4799806306c6397c1b68e4b007e3eba036c1ad00d9059e1b98e5e80db0ca472a826319aa334403681df02ce385429d819682cf351472a826300da076c700802d0382399c025853100c63514025802d0d461a843738e791db6059c0c5850f04aa09b4734864b0545082629c837b1e6101b6036840f199e082438a8e14999f3514013802d02fe3802207c26300da399c6a28cd519a2139c28c8e01005a065c2078e1484c735141b481d902f7145c725406d9a8a01b40bd8e01005a1c541318e148e2b399c6a2840f809614c41c68dbf01b209040f98f2c871b14c402580c30253080c081c0611de60622036c2cf1a8a0044013803f007a392c7008dcb0a2214e40368e1500963f0c031406d8a2205641958d45199e334c7408ecf1f0636fc0f9826d1bb6011c06180ed00c61a8c3508e9d0dce1a4c099810306720cec0b5806d00d6041c25c8129071a103c12b87149f871a8c74e8fc19f62397a584cd45018e0e441f24267878e36fa0ecc3631ef505ee0ec826702f517c61bd834a8647151c0ca426384120c8c0708248841314ec66a8cd1032f015c0cb41e381ca2c220c9c1e303b605fc2f884e709d2098c0cb82090032064c0df827d0599078e13381e29f7f0e444fd4fbd8066072476d4fbb8a4606027dcc46b087d3ede37387650aa13ed620085ce820701343588133020602a27d9c72b041605aa7d8c4130675078e0f1817a9f5f145c6fb4fad8a223b6c74b833a9f570e4449b4fa98a7614647c1819503021d6c0bf4fa78a4a06027d2c52502fd3e8e0ed817e9f431b9c0b54f9f878e3952371c6bd0dc53e76321876a9cdb14b473643bf80963d121dcc3b908de0efa19bc039066d1e2e2a380b30329084e109878a9f3739bc3ca4f998ba613ea2cfc4db0b3d3e5e0de84fa8377086c16081bb004a03bc23a847d07a93e5674885548b3f07ec2cf4f9389de16427c8c7950722155a7c7c52d1ea13e3629a85130ac13e261c78ed88aaf155c1f2433788260cda7bac5150a6e19142b04f73893e135a7b8c38307693dbe18982cc9edb12843314f6b893a109a736ce6d1bbd3da607f86928f2b00d43ca450d8a1a0cea7b1c5010aa13d866f284331bd93d7628187609eab145c1a54f5183ee1e3a2b2c5370c92159279dc4d906713ce61c183b68aaf1cd439245558aae13642aa4f2f8e6a0f9278dc51d1b853bfe26681369dd7130426b4ee987220ce2765c5130ac53ae634887209cdf3a446c14e6d9dce360a6fac63d160537be6c1850300721d9474e833a9bbf013c6fa4d8b8a5a06226c1c5030aa11e561c88ed88f1f02ac79781888f1b083c3c5c5410329003e35e800e8f13151c1b041978342065a3c1c04b1e591df616f8e6e8ec314b46c5475f8a5a377a3a9c52d0aa91d4632c8e6c8e9b011c6fa471f80963c62334c1591b05131e32984c6874319a41d0411d821a0472095c10f025504be087812e8cbf193c32f416782b2059a0b5c15902d5047e086811e82430434090411b821a046a19ac32b06690cde1958336867b0cac19e4131821e04c2096c10f025906360ad818c830b056c0c2418982b606220c3c15b030d19c632886708e2f0dac6f746db8e3e1b6a367c71f0d9d1aae38b86aa8d331d4c34c47318efa1cc235cc77d0d711c263c487088e231e3c38846978f1e1a5a396c78f0e591c4e3ca87128e171e5438547358f061cd2356c78d0d591a463c5869089cb1d84272474b8ebe1392234c75108d11c4e3a584688e231d3423442ad8e260ab234bc7110559003e34b800e8d231a4400746998d32003a751c15d1e353a6e32b8efe82d3142c0b4409f8226027a6c8c6531b2103be08a80ee8b7f195c2df41bf82c206fa339c6550ce519de32a8676832b057c0ca419382be064a092c1110249060e0ae8182830305740c0417d82ba05f20bfc15d02fd15ce32c85728ccf194c33346658ca61992331c6530cc5094e0b1825282f705740bd4137822604da335c6530cd51de626487789d03014c7c44dfb86263ae204dc655013537e602b8ea29bef0eac1a5476b86d61daa0f8c4db0b3d07ae0f582b303e11d3e3438ab68e2b11a415687150e9d373e1b58dce9be301a40554def8072373a6f1c56d0b21116628e84588eb70c4474046cd8d9a0ab438ac75b0e29))) (q (q (ReplayFast.packedGroup 6 0xf1c5c544c7894e0bb4263417d84d205f27fac07d023d3fce28e851b08493fc632c85718ae2121a7f7c401084d3fb62ed85e909f53fae27884e70be53fa62488fe49fcf11f423b843e9fcb0b7c03b811e938712d425b89c29fc712a42ef8fe185e6199a7e6c4af1f993f7616982231fb9087630684c50ced086610e82bb04313f7e30687789fbb06cc0e94fdb89823f6618b8eb09faf17341304fd5881203ba7e9c2e71d3d1e4628f817e8cbf0b7c09085cd0d9e1e4432f42679d3e146c13385949e9313c47a44fd18386097a7e7c4c91ba9197e2bc84970cbd3f361798e9e88730ffc22284389f97178433343898a36019a038c389015a01c27e4c4a105e213041898e9f0cee3ac42c28e689f8f02147e34237836a08dc05985b1062e086a7e3c08100493f161788fc38942199a098c301097204042fe813104ee3f0638686d49daf014c10d4e698a7a1a52732c6cf0e71397e2dc85f29cab10042124e4b88ca0e7a12cc25902113926724839a82430b64249807d01ea0482724c7310d9538d628e8e1583ce06e42c84e018a3205f26e5c07b014e08940978ed70d721b5a6dfc5111f79360628a85171c912bfe0238afe9a8b0a842af4ccf9f7a031c7774a0189b20622156c505005a1a8c35086e71cf219a40b58d8b05b206cc1564723805a031c7778f4e80b3016403142ad8a5a012c6c582ad031501b637e8206801b00341e9806c855b092c17f82070dfe0ab238ac52d0a0a154237ac4c10ced180e01786031e8514360158f451dda373a1dfc4170a19084e029821284cf13d42f942018a0a00b429680470d461a843738e790cd205ac3a68d8b0316092c16c81fd0402042437a81d283c70f141dd419780560db47d8400d9a8a372c01582671c2a0034732852d032e38d472f8377077e1a8c7998e9d0ed2373c725855109fa14142808e011cd201046ed41d98a4a333a0cbc2671c2a35140158dbf008e030460e8dde80bf3ccc02e400d9a8a00ac6df8047001a017403180c11c6a06b40cb400d84ce38546a2800d1c0201b429a802b1b7e011c35186a11d3a39e402f81ad1c6a030478c840f09b239a428a864b1cbe1c8c6a2802b1f623d04725405f80be065e0cb8e5e80bf1a8c74e8e5f1a8a00ac02f84fd0a2e3f0202fc06d0a6a3b7c2b1864b06f639a47a18e4a801b01b429a8d45005636fc02385190356003471a81d91dbe18bc3258e5f1cd210540f1805f0d461a9c74e87471e86117472584d10e2a39520f1c1ab1a8a02ec0618d811caa076c0f1400d9b7e099c70a81f71a8a03040d585190056011c02e86a30d4239e43588f1909c6397c0068a009f833ec47254a018d76351401582671c2a056c6df80470d2601a46c0803d0302095413480fb082a39a2207c50f04ba017436f816a84cf103c73282671c96145c0368541034a2802133cd451b7e099c71a80c1008e00bc7e08e6900ba1a8c74e8e5f06da3d0a7e0c40f1cca01b47dfc515034a192c76f4faf899219da207cdbf04ce38d46a2840f0182000479987691cbe190c20785549f531cf421a4f9f807e0d227a7c5051f793d362928041069d399e79987690aa9167e282859e88470c4c33b426780da03ae10785410342015c0ca406d80da3994733842304ce380428285290aa2108c0758d811a8a1da479980591a8a03ac6c084230ed23ccc26e8dbf1cce01b473282671c02141435e8f9e9e2f14142948fb71f791376014804709b9099e72f82671e661da43508e790846399c0368e650a5235147a78e150096334c71a8f4d1c96149402085510a023c5a7a7c2671e661da42118e6700da39942948d830aa2392c27e8501008239a4134819d0301099e21180eb1b023514133805980b20002133c4231a8a03ac6c0802900c203241334f4d8d463a742118d4501d63604014806d1cca140c7d88dca9e2f39a46edc1a704d20602667c04106991af601485290192167e7a68060881f103c6a244239a8a01b42078e6481d701b47328d4501d6103e1bb8e5e879b103c0b540eb9a8a108c0368e6501d638042828ccf1cce14a47a78d4482cf0e2c19c40eb999e35140758dbf008e018c0758dbf1cce01b473285290d423ccc0b387750ed238d42cf855081d7035c01e815d00aa01bc01280eb1b96333c6a283c7079a3ea471a81db1e123c5c08c84ad076a3a8c12a8ddb0092018c07b86bd0d4d3ea6733806d1cca0f1c72a8d45019a24cc1a889411cbe033400086a51e661cd43b483e708923b320b3cd45008e00f40368e651cce1a8473c81671c2a3df61018d8a99ab0de42f84cd18a5215440c9c7691e6600020b3ccd519a2066c0c941078a223ec2036cd4500da38d40b380cd1caa0f1c0834b098a2e0dfc2f8c03f1bed059e6a28167084701246ed4167820e0f1c72a8d4502ce399c0368e351a8a372c015805d0d4239e46698e150d4a1cd43518e9d020e0f1c72a805519aa33442118e4b161236042f88e01007a3df22f8cd45005614447e044238d4a1cd435186e7078e395402a8cd519a2145c1bd8983079a0f941c58d871d7617c47da8e01007e108c6c08e690a1e3ef27bec19f1f513cb628b85f09e1b07a41f2838b01390f461e683d099a714c4786427d80c206ee1f287350d49041e6df8d451cce01b471a8cd31cf2168c70a81a50d62011c06081fb015601a46c0842f04fa09b429d8057032a) (ReplayFast.packedGroup 6 0x28d639586ab00b1037e1b68c568013002406f8b7a92ef0f1c5e940df80120ad416381ed03c6037c63e8bad004e25dc65d836f146a0f4c66385291f36082251ac009056a0b1c0f681e301be31f40138bad12ee32ec1b78bf717a6011c2868caa92ef31f44bb8a2786da32aa4bbca270d463a745fb8c7d022211cc2408cab084e0cdc2098391192e0df451a807d12ed037e5d6802700823fec6118b7b01be289e5138caa947f012402e4a2780b22bfc1b98bd304130f1c64b40df975a1a8c35086e71cf23b6c7a784d90a1e32ec6658209034a30fc0258f1919a62f4c1e98cc68013037c0048b4d078a2dc40e682b5058e07b4242847b08e60eec5b6839309ae134451f490d88262bf2004c0df0012078c0138115022e0f145d180cd121a3b045cf90050a120da42ab8338921b002406f81e3004e2e4c285890d0dca3ccc1e9900e921b3fec76d8b928013037c1e2800880bf05a402f86e48013002406f81e3004e24341c99005192601040028f4f0dca3ccc1e98aff1791243624284730776031c0e680df056a0b1c0f6890d0d5f0f4c07444df9e9e05c63728f3300b1002606f81e302e2289c2858fbd0dca3ccc37086af018e0734013805d0012011c03f839309bd289e1e280de89bf0f4c5e4417181be078c0b884df0356073401382b5058e07b42398481182a012c526866b184e29141c58397144e30642ae84291b0d291629a848508e6300452283bd05423c8a600c48508e60eec5224a4d818e073415a82c703da121423985150c96289c52683bb1481293629a8f230abe30641b185091ebe0ce2513c535072e0e4c60c8f230009137e0e68a2682e3069406f8535039a0ad416381ed1f0605c428c8e01050a15820b8c5351f060ad416381ed08f612043618c0118523efc60f843f184e10cc31a828f1499037e06f81f303c605c426f8729858e0af45a680cb1d5a2db226fcb7f09be2d322bdc6e70e05137e0e6822d0e061b0437384df02d2141e5b4804116b505c616382bd01be086c0f981e3004e141c7fd81710a163b6c3708705045a0b1c15e857a8a0f0b1c15e80df0436078c283857b819a031c7568ba28a0f045c08a8ec103e6009c28387291ab215ea394c117022a3b0439480608a0f045c08a8ec10a0e0004394c6a30d4a3a74382822d039a2e7c5c68509032e2e92283c0090a0e15ea383c3c7193515ee5cf8369078e2e8a283c1cd045a1c0c356807f078e40120b8c0271ff62e4c063822d0e061c1c3568f3300ba002403f83930af5037e0f181711ff61ca480080df16b6031c80985071829404e0b880df20020ad416381ed03c61ca47fd89e3034a009c5ad80c718423004024805d09fe15ac35186a50d821c142be895907262ef42bdc3c70009037e285900103c605c4394856b1ff6045c08981690dc21dc4382857d12b20e4c2bd8b6d01be2d422bdd00103c605c4394856b1ff6142c0b486e10ee215f41c987050af61b940638231018e3fec0f1802720263ccc02e80491815404e15a82c703da243c1fa868d149d037e06f80b6a003078c0b887291ff6009c5c98b4d0a163b6c36e8e79144e40045ca90118096334a800cb930a16009c76d86e70eca40040d28ba8a01f2bfc5c550018a5215441bb8ba49ff301241d84a27856a0b1c0f689e292b307ec05e822c8e533fec6128bb1004e05a437086e50d5e3ccc5bf80c70e52326c1c989588e53121423d847309022bfc394495980fe002402e4729878e2f620b8c1e3056a0b1c0f68485022a04442398481022e3b041de872919022ec45fd8397039a25644ef8171144e03d42138a3a8e5311cc2428117022a3b041de81e3056a0b1c0f6856b0e523fe45a6900106462e527fcc1cd13c51ca608b81151d82009c0b88ff9039a1ca45b480c7201e30bc283c1f90a62012c11685070311403e08b81151d82067c63c85290ee61bbc805c78500b11dce1bb8c728e53073408883970a12137c5108959144e1dcc0fc872906720cf407a8be516aa067c1b78bf49ff315ac08b81151d82009c5cf8b4d0a1240045ca819f17520dbc2948ff90dde2e8c3b28e9d1f1140060fc8531009609ec0c441e3a01a078a7ffc0610f0a360a0f1c2b5058e07b40f18ffb022a045c8054ffb9ffe3fec5d64fff839207346114ffd9ffa07ec0fb8c429ffb121423d847309022efc0fc8bd8905b045c0898ffe83c7078c15a82c703da121408a82bd08e6045c0898c5f1732318c60b882d039e0eec012815f042e30ac7fe820317863ffe1f780b683c70ad416381ed090a045423981171ffe317c5cc900d182e073c41683bd004a057c27681e3102920b660b81cf022a045c4168393072e314c627802502be13b41a5837f035e20527ffd00d057a0ad416381ed1ffe0f4c10a9001022a045c808900f004940465ca8b8b172607dc0e58ffca01f0ad416381ed20020734419500d822a045c803500b90660092804cef300c1401e0ae8024905b045408b882d004940168028393071e2e7a802cba3072e31ba800c2b5058e07b47ff8115022e2eb4012815d09da308c0e48815200231f40f1c48508e6400c0f1834aa0070dec0d75001856a0b1c0f6815d18462eb40e4848508e60cc41de882d07220f1464b4fff822a045c0af80249ffb045408b882700493fee0e58b929ff3045c08a8ec1173e009c5a6836f0aa21da47998ff795fe)) (q (ReplayFast.packedGroup 6 0x15b42ca856303ce05bc803423180be02ac52286af0a7200242898485058e045415a8473022e08c41db83370ada16542c881e702ba009427d816f1f1a27862e98666866f00a44f0804b00c21a8c3508e9d1cf2334c64d8c8117f60e4419b8cae93c330cc6178391037600022cecdbf1d2e3b3a118c05f01562914357853900120b1c08a82b5022e3b041bd81e7124e08c40258049180508c608b81151d8200a428980610d421a943ba87050e6a27846198c43182a072466783e70462136c26c86870b39278601480610d4239e408b81151d82334c6128ccf0a1e278466b492786f614e41e98f411f0203a414e89268d5f02ac02c805f058e045415a811717522ddc6498c3b018e28dc65f8b9318f23b040f38c21035e072435788fc972728dc65f804b018e00a41c8836900c21a8c3508e9d1cf20ce426c857b8e3e15ea51bc04b018e00a408a811703f2334c37686f10e0a3ccc116806103920da46108ec118f120b61e38bce82fb0a2c6fc40ab80be01640be8b77078a0f1c5d48bcf00d232fc0fd8047018e00a405586b30d4a2bfa0bec539058e0ad40be81e70012144c0ae8115022e0df4012816f0ac50dfe014802f173d05f6004805f06fe05f441683c7146d20b61e282c7057a20b41e3821a924f3a2c493482d878a2e4c02f882d1e263c5c0ca8ffd053623fa0cac53b034a065278bc3ef17253c4e5c9805f1c030fbc600c91b12522f36111890e9727002415a84730b2e2e4c333477f8c961dfa5c9c37d0012144c2ca84ef13c3192c2af437f8a2611cc24083a906fe0d1c2ca859709de05a47914285809e3d420bec05f078a00245a68b6916fe144c16382bd08e612044f0828516ba085c0fc81ab02fa2e0c5aa842d082e2a02142c53b033e158470082851f0527865c98b5b039211ec24081a50d862e1c5ac843f16e210cc4f04b9396b607245bf82c7057a2d7410b81f91449293673d818892b300b40148b928af70f4c5e740598af60f1402c47738ee60dbc1ba8c6e8ee72db41b38b688af715ec02cc0590ee620565b6879986e22dc23b9c37706ea32322bdc05900be1dcc3cc8377174a32bc1e38c1f179a07247a7857b12b11e663b9805f169a2dfc5ad81c91e9e1b843828959078e2d423b9c05900be0b1c15e8773169a2dfc1e38b51043602f40fd8117022a0574012811113d2246c4b2816f144a01f41f78a788ee7045c08a8ec109bf0dbc3b940758d46017202ccc01102a01d426f8a4d0f32045c08a8ec100b23ccc3b48e67995e37cc6394d59808e2f32600c3c509bd1e6608b81151d822e7c01785030f31293626f805f102a01d45268c01183d29365c98505005a1e6602f83c5176214a43cc855089bf01d45d2848508e6045c08a84df1d820edc004851f02ba205402f8a45004a29342b6859502de1abc4844a4d890a11cc08b811509be3b041db805f102a291403a8549149a31cc1c0839115f5293608b81151d82293463744df80be205426f8075183d30063918f17008e32bc1e98bcc949b00a48058df31f22326a26fc02909bd166634a8598948b03340638ba2946f03040638b8a902b2dc403ac05f022a045c03a8815169a2da47608b5b1e9e1b9c3b286430aa920563218a37102a2e7a51bc05f022a045c7608815172600b42aa87998ed23ccc3cc48159cce016601480588f333fdc0abc00100b203345d1407580be190c03a87650aa901d674e87170aaa1da47998b55005e000402c80cd1fee2e8a02fcb9900be316c0048c57146e3d4c60282c7022a0ad40888117004a05740ab815f03ce305c615803300a22d8c0d78be900b21f4440a879901da1a8c03a8692946f315c02f8c5b1732002423d84811e2630ac5268c6b087e28dc1b18788946f28dc6ac8a44949b28dc013854516c60ddc6008c4f149a30127a9c36306d60dc46278c5313fb14744fe4f139e260ddc5b14f138a5a28dc5cc8f531ab3009c3b48f3300b22d8a600c6c3033a016460b86a31d3a1b9c7a1833b02d6319c20682550a36191c3154a4d80920ddc51b8027002e11ec15e8041182e2fa47a286a31e661b9c3b4816b04ba319c5228c6b0c8e16dc1408f3d0c4a15b47584a458a5618ec2a94a378a0614146278041182d28d608a81171e2527f61d4834a87c702e41f2405f822a045c02f802502ba0ad416381e709ee057c02f81710012144c1f189fd0b2a0df48018edc93fb057415a82c703ce13dc28984730b2625e62af864b0ccd1e0e2ef866687c72e640ae82b5058e079c02f81710012044440a87d11d9601f403b88190f420fe41bd8edc82e3045408b8f7680bf05c400485130ada017c1e28c57189e2e64239848118a63b741c8859517d2010c213816f03c7104c502417198ae017c627802717322d8c1b6817118a60e445f48a35066d05c602f8c4f18ae2d8c1b68c63004e2e64239848117d2010c213841300b21a8c74e819709b205c40cf8c2b0f06080c1e38bc282e30df44fe405f80122e6416382b50082079c1bd853916c611cc240805f07523c8c6c3859702d3177c214405f98ae314c064837300021a9439a8c5318ae044423d847309a2135c4bc8a3700fa0f8a004c1e30012317c5cc8a45189e2d8c0208c17004e315c0b4837318a60f1c5e180470176017a0b4cb630082305c013817102d129160048b9918be078c013850916c62fa462b836d032e) (ReplayFast.packedGroup 6 0xf480640eb80e603ac5e981f113be0ab461f80530012066c3c742ad83e22dec06480eb17a60f5c242847300e60eec08a8117055a32ec02a80091d8206a43718c7c855b2dec0648029009601843518e9d03e203ac5e98115022e1e5463e80551d8107c65bd8029019203ac5a5810b184607c465d83750a0a284c61f804b0d7a018439182ac942703ac5e98073022e044c0298009041a1aa23c7c20d064507c661181f118fa277c1638073056a07bc3c749df8d222dea3c7cb7b0a2e03240758bd307ae12142398073077604441bd834b0376004406e800883e32dec01480c901d62f4c1b481f11d9e317c3958e810d5630fc358c04b00c1067e4ef819e81d72dec03986b101d6015c02c40eb8d6202841eb848508f603ac1ea46b18d2213747798069017e011c61f84e3198e303c01484dd0d461a8474e80a903ee317c3c7818b1e4e14cc65d86b100191e3e01483d7090a11cc03983bb04e200343588cbb0f2a31f43c7859f18451e3e2398481008214947a68ddb08511ac629f81ad0c923e042b08c7d09fa3ba2348c3731955138e10185310f1d02a60ad86b11cf206240c280a909c603f4348459f86ea14b42cf49df93be01dc4a94979897604ba4a1c7731ffe31ba49ac9f7142a1a14509491198a6326c6698c328647015c191471d8df21c7247ac91111e924ae4958935017602fc5b64935969a030c5d1492b96a22e2c0648bc8924f0444485c11302a923f6242847b07a9212e18e815484ff0e5c510400f80b2003c02a8b50830307e413f8cd281f7070414a8182801f2d345b1870f00b20114034805716ba242c5b1805900ae0af405082c7042a2d740fb892702b62d645a68069008a004415a892b11fa144c4ee81e703020954239848104d22dc45aa84291706105407680311096003c07d492b924e2d8c02c805716ba07dc15e80a1058e08545a682b503da2dec0e689dc924f2d8c02c805716ba07dc15e80a1058e08545a682b5124e07b45bd81cd1449249e02c83551256249c289853916c6016402b8b5d03ee2d6415e80a1058e085415a855f0356192414681e7170e09c450e492b924e2d8c5a681c903562d6a493c05916c6015c5ae8b4d00d21c3c022890b9f1e2dda47ec1c111f915062a0827c91fb07243c88b5a8e1f1c3c47e80bd01822d3247ec05911fa01545c5490580562e3247ec70f018e2d4402a80588e5319247c2470f80b22e6402a8bc301762d8a381c3c717711c062828fb68c132ea40e48c2082af055c5cf459d979e07dc61d4341982a07dc5de41e393d60f520ddc92b11e201f4485419f91de241403e88fc82af072460c40ab858e0af408b8113016e0f4c10b405f856a11cc4bc40598156016402f8115022e078c0af8025004e067c5d48b77192629140dd8ec118422fd40e48341194e055c3528705045a07cc6fc826d0502303466284330e1d0d061b98ca68377017c02c80ab033e2ddc0f18c79022e04540af8025004e2ea4649839106d229140dd41f186d216720cfc117022a078c0af80250156002416382b50586120428981f10ada3bd4304819f03ce16542c98edd06823d043c486070d5f174c2df46098a2615b477a8547090a11cc1618481085e3e047c68609076e16fc2e9859084fb057c0d28a3683e3045c08a81e302be009401380ab00be1214163847b057a11cc24081f1076e069419186c304363b0c21f89830f161abc522827d193632346058701194509f623d8481087e0af4761827d190231cc6448701180d09f623d8481087e09f47d58ba484fb0d8c15e847b1d861c0c5db8c130722012413e4703926e0e445d88b910e0310cc33789428d5f11ec240843f090a11cc1db8b4d16da2da45ac872916e22e1c1c8843312690cde19b8c7306d2323219bc36d06e631ba0ddc1bb02ad08c623d8481034a159421f41f183c6151c0d28f8083c702ac02f8115022e08c45a68b6d16ba032c0f1833716fe07e429886af1d822d6c01981c9045a1c0c38086e70eea07c476d46af96da2da41b28b70866f078c1b18231169a017c0558b6d01961abc29c8337183a3b720f1c0ab04622db45a686af0012144c242811508e6120408b8a1f0ada249c0ae8ec1004a0edc5b4859507222d540b78b71084e078a493c0090d5e287c2b68231169a017c0558b6d0196144c24282c7056a11cc0f38927076e165250fc23116ba02ac5a686af00be0b1c08a82b5057a045c10b8b7f03f22ed4760837b03ce2d6c0e48a1e976b2db45a6848508e60edc5b4839114f128de28982c3090215b47c684fb0c9619242df423180be02ac52286af0a7200242898485058e045415a8473022e08c45ca804b146e300c1db837f173e018435186a11d3a39e46698bb10ada16542c881e7174a05747a1802509f62ed40b785d31f19300e51b8231172a012c02f80ab148a045408b8ec1183a25645d880611de6334a51bc231172a02ac5d1805f148a045408b8369173e3b0460e895917262ec2118c0ab046228dc6198373186d28de02f80ab148a08c43578539146e30746018c9b06e632ba60ec2b5058e045c08a8ec103ce1abc29c80ab00be0af41e98f411f0203a410a829d1801300e014805f015629145c94a3786c600a402f80ab148a121423983b7066e28dc5c98c3306d230ba5c9c04b183a334a51bcc9b06d2320219bc0090a260b1c08a82b5022e)))) (q (q (ReplayFast.packedGroup 6 0x6ea03fc01d001215b428f853f09f6015402b804500fe2efc5dd8b8b0a5a00a403086a11e6639e43b48f370aa22f7c28085b717b501fe02b804509ba1a8c3508e9d0d5a39e46ef8b95005201a43ca8c2f0012147c00880fb00fe0e2c1aa8eba89bb018426e89049207016402a8057003a00246158bc318b62e646028c530a5a00a41ba838d09ba318c35186a11e6615b429f8e9d1cf21da43ca8f37189e31ac79e8f6318cd1cae02c80550e1e1cac62d897718a623f41ba890292ef2e6402c80551786015c6158045001225dc09483c518c525de1b1836f189e1dfe1d48eba8e57016402a80570e1e1cac2ce8ffd0efe240e02a8355078a03a4481477f9ffa0dd41e28c3303ee2f22395c2bd00b201541638057042a27a20bfc03d02fd09e616382bd04f23b5c361453b857a11ec3bf8c6b180a14ec16384730902015c19189df04fa016410d8c57087e3ab401f8eab0e5610cc26884d7084a2c7a3bfc53b0a261dfa496c6670b25247e29a815d146d24361be83d491ff02e43c840a9808202a2478c1e1075a004a3c8c111022e1e423d8c53b1d951e460f0809482ff147c0f2817e8e572fa42098c4e8dc70eb478046a58a261652348c5131ef5138e15a84730b2e165428d866681d7045408b84f7004902a60ee879080132dec5fb80eb192e00241be8cbb195602a463e83630a1a011c4bb43cd8e561aac00041f18a46376a0cdc0e3082d02a60758c9706f2002600480a90d2103c6287825d079902a660780f118fa002400880eb192e02a45bd802d0052308c5d685251bed02a60788c7d01d6325c05480b9082e1a945d640a981d6325c0788c7d03e2105c5d68069033630fc004804516f61b8c35084e301511b8e004804500b907c60f8819b187e03c463e8009008a00440758c9716f61b8c5d6806901ce317c3d7c1f70e4302a460d46e3961237dc0728525035d07c65bd80f118fa03ac64b81f1017202ec20b8bac83e3066c0508c3f01d6325c16382bd03e21b8c47f83c5043d1b8e0758c9709c7080c27141f183e202840cd8c3f01e231f4004801101d6325c16382b5057a317c10a81f711fe038c0f68fa51ff62772348c05517a5082601484dd00d206ee05486a08337015c00440f181e232ac198847309022fdc079c427121903c65138b7a8013066c65d80f318fa1c843488bad033632ec00480f318fa1b8c1048bd300d2140c01a832b08e612141de82c7056a04445bd80bb037623c43d781ef02ea2fdc48f80f501e20cec0238eb88dc703ac64b83c701e631f40cd8cbb17a61b8c390c36f16f51b8e0048691175a045408b87b10d4b02ec5bd40f380121a445d680eb192e0b1c08a82b5022e3b040f780f3004a08241e28bd302be30fc1638111057a331c10f82030f4a1f5403b8826841303ac10440f38d222eb408b81151d82308c004819b197603ac64b811116f62fdc3718343078e2f4c3528047017601a4019815909ba1ecc478892d0d4603cc34946e396f60b1c34882b5022e045476081ef00122eb40cd8cbb01d6325c08883c717a602ec0dd86a586ee32aa004c0090d2303ac64b80e3033632ec0758c97082e31f41e28cc70d22009c5bd8bf706de1a946e78caa8d4b14a40758c97082e39bc63e4691833632ec0758c97078a331c294841718fa140c08a8111022e02544ef8025078e070461f815d17a6308c027820300761b8a216ce7b1db5082e01d817b0e56082c76d4417807e0eac7804359858e0ad40888117012e004c01e81e8801300240f8c0eb01ce325a0cdcb7b03e2066c1ac8c3f01d6325c5848c7d058e0af41e383c517a6331c10f8203144e27921acc19b01d6325c0f88b0918fa0ad423982c3090214ec4ef803d0ac6308c5fb8515199609ac216825d082e27ba0cdc19b034a30fa0cdc1f1035a2fdc0cd8c2318be03ac64b804b06b21c8473c8cd309c70f14663435981d6325c5848c7d0a222682156c15d007a00920f8c0eb192e2eb400483c7078a2f4c663806916f602ec02381f10346138c61f41f181d6325c1e38bd3175a2dec05d85390012121416382b508e63e042b183bd18fa14640f780e70222289c0dd40eb96f61a4415680eb175a00fc4ef8c3f16f61a941ac8bd3008e030c0f88c23005a2d2c0858061071a08046638cbb0a7e06b47c046a596f61a4435249df822a045c0af805700491a960f88c23005a0d645e980c3008e01843528735022e03ac5d682ad007e044416382b51e190ab60f88c2318fa144401d835917a60ab405c8b7b06d2011c03086a31d3a2fdc4d0c19719550ab61eb8c7d06b22f4c0f88c2301d62eb415681c116f6030c1b480470d7b144401d8eef1db50d660f88c2301d62eb41eb811702260d6462f80d9055a070402a86bd016e31f40f98211041a00ec2888cc7187e14c45bd804b0dc7293476d46bd81d62eb401f83d706b2317c06c82ad022a045c0898055016e0094119881c86b307c40758bad07ae0b1c15a822103d2035c156c485022211cc08b8013012a00fc1da41f181d62eb408a811702ba00f40128c0f00aa2f4c5bd804513be07c461f80eb175a0f5c16382bd02261af415681db18be08540fb89a113ca0d644f381011e551af65e980c313be07c461f81ab1976069c62f874d0de23ccc030802b17ed07c602b81f0855b00f4242811108e6045c04e8fa5076907c60758bad0337) (q (ReplayFast.packedGroup 6 0x16401f8c2f002201fc1b189830012144c118407f801201fc06d836308b2137c06d807f00120d8c22c810b18f1059607186e282170db465340db81b6080461d804b00fe316c0858c79005e0024088811702fa004402a816502ce2f3c0308c210d461a840f28e9d1cf2027478c838b1e7505f606d807f022a045c0be82ad184105f603f820101b630ec62d804b021631e4017819900c21a8c74e851102fa2fd2100c0db00fe316c0858c7913be00f45fa8c210a2206640008ca70d463a740cb4199819a03044168c9282fb3ec46534167821631e4288802f0012044408b816500c21af435181c11d3a059c04e4165817203343718c92821700240888117007e0ecc04e8f0103820794610810b13be30ea085c02d0172012c03086a30d421b9c73c8edb19a613642bd8cbe81b701fc0048111022e059406d8027005e00b401586ad17da02741bf81e50331036e0b2807f02fa036c2cf89df007e0f1463740db80fe05940be80db13be00fc01e8c6f189e1c8c06083c71789036e03f816502fa042c0048115022e036c760837f000a326c6298c330a0a166206dcc2f01b6012c6278bc501820804030437f8a3a3352100cc4f1ffa0dfa085c0090d5a01cc0858111022e0044022805700aa0274780850d03ca02e426e8c1900c22d246178201178905f60b2807f0012044408b833102fa0f34008804500aa14341d683c50dc6027405c81c103ca018435e8c1706820dfa286cc530a1a30ca1e6c17d02ca0f342cfc3c51866012c38383c507a614365e480c120121d321e6c17d0a060cc40b2807f079a30ac025850d17d10f3606d8ffd079a011c1bf80c100c10dfe3508f331cf21da46c5837e879b2efc1e6859980961d8206dc0a101560f3405c80db0a5230cc025894282fb059403f859f0e5605f406085990e062fc20bec2c7057a314c1e3817c8b331cac05c89df007a002408880c1079a166429487650ed237bc74e86e71e66104c3d78063002635640e083c70cd20012395c3d3078a314c38ac0c11791167e0b281930b3e2fc46f983c517f5167e4ef807f007a064c0b2800900021a8c74e86e70f5e0efc2cf856d078a001464f86690a3607042ca4707878a314a2cfc2c7057a167c0bec21b02fa0c8a2cfc0a10b3337cc1e6c48508f611cc240870717b1059603f890502ca00fc01e859f0e2a16641e98723032637cc5fd83cd0e2e399a391cc190a0a33446404599807e1c5401e80090b3230645f68bc50a0a011c03086a31e661b9c3b4816b0aa209742958529190a32243918c808b3300fc38a803d002e0f343ca81930dce140c19d840d0012360c2aa852b0c5e16645f18bff02d609542e58bfd0a3618aa2ccc5550c5e360c2958df30dce140c19d840d0a8e00241df87170e5605ac12a8009056a11cc6598e670b3232da395cc251852309c391c56d0b6e146c77a45998ada1662286c50d18ad1c560048111017203340618c4f17860f4c63185291b061d9474e86e70e561c8c009459f82ca00442cf80b9019a030c0558bc28b3f000403f8165007a00fc00b89051e661da438a89030096167a481cf330ed21a8c74e8009185e0dfc5f2856d0a7e0efc6c18c470a56146c62587a18b6e13ea38acc19182a140c2d1c52d0aa10596482807f0012045408b89df12060e2c1d9895902ca1c5403086a30d423a7473c872b1db23064617815d0e9a009402a85a28e2b045408b8045009600940ae8c1482cb01fc482890312b2277c0b281af0e2a018402387a092b3002408881170172033404a87231d2e1caa3d0c7a100c11c5600483b307161a8c7998e9d0ed23b6438a8c2e8f43045408b8045009600945df80d70f41240e4ef890500fe044408b809d1e02070405c89030cd21b9479980610096011c06b8bbe92073c0405c8009022e044404e81e50382277c60b8c15009614b40c08061184a1a847998e790ed21d346c18902920b01fc0048111022e009c017802d00562fb41d9809d03ca2f8a481c3d30b451ebe1c581570d591e5635180008e570e2c1d683b318a63b646274723801207040f28669182d182608881170c111c860e0809c8d5b0eb41d98c6e8b47044408b8bc50b462ef2304c027005e00b46278c170b470ecc0f2809c8b3b1a540ddc47b057a19da0abc503067101fe387805900ae015403f81af02ae03a4484415780b2015c03f81af057a01541638215008a004400483c509ba055c61d8c1518562e540dd8c2e89bb0de44fe415780b201140ab8c63197e30945d88c8103770dbc391415792b23bdc02c80450e1e03ec3788f3300c206ec10189dd09ba055c1b7860889bb316c1b78c4e81f714c4669818904062f0a03fc05900aa015c022870f001201fc1e2820901f6318c6278c2b1786316c5cc836f025103ee07d84dd17ae2f3c5df8f5d1789137626e86a11e6639e43b4837f0e9a168c65f437f9876310c6f98c2e84130de43bf40fb80120d8c3bf837f037603ec1b78c2f180e1d343788f33147d03ee0dd837f1752303461d859d01f506ee5e7836f178901fe02c80570e560154022870f120601fc0dd8bcf06ea2f220ddc1bb06ea302c5d18c33005201a43d741bb9752303461d859d005203ee034872080ff015402b804500fe2ea46068bcf18761674104407f808a015c02a80fb090a11ec03f83d481f72f246058ba318661374014806903ee) (ReplayFast.packedGroup 6 0x408b811306c60dec3548001016606b45b480090002144c2b080df0f2205fc0138b5b16aa144406d864b1705037e5b48b6d00020024242811108e62d341db8391033e07040ee812916b502ae5ae8b51009e0004004848508f60f542b680f303e616c40b38b5b01be02aa0b2c92b1be22d3206fc00906c60dec1a88b6902ca037c37541678352247a0b2c189030a14cc1368b870c92189a079c0090ada14e4289847b057a16cc07987290ced03ce0d6800081bf00ec74e86e702f601fc1c581c10d4902ae000800f835a1a42000c009090a0b1c08a847b057a045c000800f16c62dc40558b5102ca2db40798f3516d20d940b38b5d042a07dc0be81951086009406f83d4832b0004079800f00123cd415e80ab058e059c10a8b6316a22d740fb816502fa2da45b8811508e6120408b8b55084e104c4248355004905f6242847b04620f520b3c00102ca2db40798b6301562d4406289df02fa2d52079c00116e205945b68b7706e22d8c0558b51018a003c0048111022e03cc4ef8b5d03ee39b46ef8b690dda0ecc382809d038208b2079cb7116da2ddc1b8800f08e6120401f8b69070203cc5aa416581560b1c15e8eaf02ca059c0ca800116e2003c0048b77078a2dfc294837f16d23e745aa4167800202ac5a88b7100122d740278b5d001e2d8c1bf83c516d22dfc0cb816716ed065e281836b0ec10596000800f001200440b240ab80aa065c05583c7032e00045b8800f02222db44ef8027007e00f45b48b5516b60d9420985111f5a0cec0e0872500261cd41c584d107c1065e00080d7001d04a6288820a81f7044408b81e50129036e1df825d1f6501fe01d85111db5017e08a8117102e0092000c0db00fe002424282c708f60af44ef812900b2015410a80df07aa01fc00080fb01b6277c094870f00b2015400482bd058e0854289853906c6157c2b181ab053a3bdc02f8e010b2d04a606d89df025201540cb412981f60d8c004845902520f1419b4129890a11ec1ea800901b6059207dc00101b601fc16382bd01f6277c1be83c7042a0f147fe8a6e81f704a406d89df03c6065c06d89df01f6012c0238bbe81f70af406d89df058e085400080fb022e04540f1802501d628d4094807f00123cd40cc8bc5185e07dc428419982ba01fc0048f3501b6277c000802f00c21a8c3508e9d1cf20664131838b02f60ce41a08a0084c7036c4ef807f00123cd40ae8199005e01843508e79057a0b1c10a85390002144c0888117013a16440e0805f0d7a0d441a08817031206142ae853304da18a461441998222045c60a827903321af20f1c12900fe002479a80db13be000416382bd008a015410a80df03c606ac0bf40df803a14e4289856d0b6613ec1aa80df0abd078e07d826303c631bc488802f2011098e0888117184a320401686bd00c20704351809d1d3a098a0f1c111022e078c0e0809d071609e46698f2f0dd909e660a8c2f005a3d7c0bd41e38302305435e8c2e8253002403f848508f60164094805504f23bdc0f1427980b201fc29c805500b2007400481ab146e23f2094cedd00b20074387800101b6002403f8513058e0af4094853913be015410a80e9122a3ff42b685b309f6037c7a041299dba0dec03f40fb819a1c5206fc47b057a3ad2000c0db0012000462b837306da314c26e8c4e8003315c06f80551786036c4ef8c051856012c0ad811301f61c3c5cc8001005201a409486a318c60f14074835d06aa24bc47c87b31ed103ee06f82bd01b6277c1638055042a0074615804b00fe14e4004851308f6182479a8063189e1a8c3508e9d1cf23d0c07d8c6718c615b42d984fb0b6e19da06fc0db13be30ac025807f00120454088811700b200943048f3502ba313c60b851101be018c3518e9d0dce05ec76d819987161c8206dc01100b200fc06d8c4f01be004406d807f0012066406d801100b2009c03f800902ce30ac629823118c60e340cb8bc2846314e40088059058e0af411883d3042906660d286c30a75041e23d82bd1d61036e008805900fe002406d8167020d065e06b80aa820f012c29c803d007e009c00b80090a260cdc0cc810717c62fc406680610d7a1a8c35081c11d3a39e40bd8cd3071627ac5fd4107807e0cdc025803d004e00247a286a30d423a7473c8cd3020e033413c81970672307c657838b0d7a07044f54279807a002426c8511031230940f98230820f00140838c8c8463005c28982b508e615b42d9859d04031644048859283330cdc025800917da306463780cd1e8a2e4c20786a11902321473c856d09f616dc64485330e3e0f4c5e240db80fe14e400880090a260b1c23d82bd0902066406d837d1d8a3ab42af8df90c2610fa06dc19900fe14e40088059007e002423d82bd08e6120421380db019a31bc5f88c8d0826069413e82791d62326c651866f1411036e03f819901b605f624084730022016401f84270a7200241638111057a069413e842f0646086c3c5890711de03d4141890081b7036c0088059007a2f8c01f8bed0a22009c03f8009090a044423d80010d463a74373817b1db60e2c0e089eb02fa004a0ccc0db00fe004402c803d007e009c0048c2f17ca305428881671866033400086a31d3a3ec461b417d81ae0f520b3c5390a260df4085cd451d95036e06d836d186e01fc1b185390012069476540db8022))) (q (q (ReplayFast.packedGroup 6 0x1be436546b38142037a356c963026e29da354cf0b00223c22352c0a7139d1a461138a8c84a309442df465f919e13ea313c3870ae50f8e1748e7f1d1a094427d426f894a0cfc1f18424840b0814137812a89c718742714053842e014c10d46099d1a3e5c16645d185f60bdc4db45bd844e08a451145ad85f216b2029c0531f0516b617b8a628b3f029c097459d931204dc58545999cea0c7a2bdc03f069d15862de84fa8abb132433945418532143229dc229149d143e19f842a877f0ba4110822714222a340b683be8a1b1a2c59c45078b5a13ea271c61709f5137e7528244870b06e41c244d9897204ba242c2fb025d0fae1f58ed4812712b41778093024912062cd809a88470be417b8a930eb62b32207c03d1f450fa608084b902590f8e23e83b487c3126c7f243cd89860f521dfc1b503d10eee1818dca845b12ac116404586ee01121d6c52d0ddd06861c181a0832f12cc0cb40318a0200c2013c50f004d0e961138bcc86ff00ac51f437d80963df201cc0391f610d7e0278f18842308cc108435585be083a0f1c4bf03c505c625f817083130bb40c4418585c206120c1c4c9030505f624f817c81cb039447843418a26360219bc36d1eb10b0e01c83be816b132c05a40db8a3e036a156c0411f4909f62578fe084f3015c3c4426380823a8a118c30f1baa1e1c33b422d8ca60ea41d18ef11d3d084618b85ad03223a3a107c4991fe9082e24c876f1fe90806260842283c70e0c1f683d483530b4c114831e82cb12547f241378932059205ac315016a04da0d1c54308760d820d0cf1b076d067e5d38ba5090d06666e8812c832f11047414195899a0c6433b41898bc219920c2c49b023d060e2d5860b0ce505f61c183ed077505ee0298f0682e3127c1f684d682d7163c6c841678b4a13ea0b2c079023d04a61878ad481f7182c7c340eb94de2b54113893281bf0c6477f40db807a07940c140ab874a0ebc24340458a063d643208e92806712941c18fb4806314ac3198552804f09740b5400f804e0d7c013853f16fe150c5c3854716ba149c0078b7702e22dc431d803116a2080c02781891cf21d8c33c85070a0a153a018c02716e2149c0078b77078e2db41b880df004e14fc1e38b6d001e2ddc5b8837102ca13bc2738009056a11cc4964027801e2ddc013803116d20dac5b84031804e0d8c0078b77001200c42828b5b0efe2052018c027001e2ddc40a802706c6002422c8b4d008a2e0c5aa80310a3a003c5bb80ab16fe14a4088877f07522d6c1a38b710c86153c3b286e7006619a42cb85df133601f458b4045804e0d8c0048459169a0cc40078b7700020ad416185c1008a141c0208b5504d609743cc8b6d075204444b38aa500f2039c4904045804e00240078b7709ba2052013c00f16ee02ac5bf852900120454088811701b62db406f8165170614042a887650ece1b9c39a802716d2147407d8b5b008a065c01280eb0fd620cc2ca838b07662d3403b83e4808b14a42a887631cf2004402289df00aa2d743748b5081f7000400481a70151009e0078b770a5214042a887670e6a1d9474e80df0012044408b81291f362d6c5a68027013a03ec1c583e281bf003c5bb800101be00220b2c0090a362dfc0078b7716da044423d847316e2135c32184d102ce2c0459c89930eca1d9c1c086e70e6a00cc52781650b2e2c4c2ef807d069e00fc5a6416587160ecc1f480771699036e0078b7701562dfc29480010012036c06fc1dd00661c045ad4027804e037a06dc0ab16fe003c5bb852916e2190c0c2800f16ee2dc400480ab16fe05ec74e80db0b2e1b9c77e81650cb605f43218b6906f20d1c2ef8b0282fb2dc40078b77170619040078b771706140400480db0a5206545b4817d09ba065e013816b04ba2d520cacb71030b1dac5aa417d96d22d6c2838ea31e9a095420685d081b70ea406d417b801e2ddc3b28b7102cf190c7664165801e2ddc29480090a3a147c28d8b6916b62e0c09487651b0504a601d8e9d01bf0efc5aa40ab801e2ddc0558b870a5600242b6800108f60af433b86370b6607cc107821116ba2d4402781890dda39e4359876302520f141b180df16a104a6007855516ed02ae004856d001e2ddc15a847b08e602ac1b181290a3a0de45b88b6d09ae190c2688555119e1d9434a86e70066164a094c0ab06aa003c5bb8b69078a2db41b180090ada0004094852d16ba06843c64129801e2ddc281800100123e6c2a88b4d0eca1d9c0f08e9d0e6a138c1c5815707ca009c47f40f39a06062206dcb6907160eb40ab8035169900ce0078b77000200240e081e103ba2d345ad80330cd102ae1e280ab001215b40078b7701b603cc6fa889b0f422e0a079cb6d001e1e645bb40df8ee611640b240db8156003c5bb80090a3a146c3b98df5170502ae004856d001e2ddc15a811108e618bc1e280ab09fa13b428e851f0d2a2da43b98b5b160a25ec2aa803b0eca3a743738339067619a432f816a815700242b683c507a6003c5bb80ab0ee6000400482b508e6036c44d80b912561a5410087908157002422c83d30ada003c5bb80ab07522db4495879901b7000400482b508e624cc44d89ff047a1a542c940ab856a11cc1a387830b21003e0048001090a11ec00781a30f1e1ec42a0890c801f000400480ab06fa003a055c009000202ac00780550a72) (ReplayFast.packedGroup 6 0x244454681ff0e9a05ac03782270b5a0b54564831f0e321c6c37d86c7123e06c4590416b8e9a07fc036842302d60f8a3d8c51f0b21098616d8261123d1e5e010801d016d1aa618c865502263a343548e9e8e9b172457546d98c1a3cfa0d8c4a505fe133418c81130caa026c2cd80df0142081c0d882cd12ee1afa354c5850e99187e30f8f3e85570b6c48f8e95125907fe508829b03fe0aaa2cec233031e0c4474741ff816a07fa146c01f002a025a0ffca11167a264c54681ff051a01b42ce87b10b3e1b4c363806f132a2c4c09b82db1559167614689ce850f0b6c48f859c83ff0a344b181ff1b2a2d020ffc6a901720a1c42581fe850f01bc4a18ab083ff1ecc3d8810d05b636545778b3f13a212ec2cf86d30daa1b64386879703fe0a1c56541ff8ca2092c2fd869703fe19c24b1c28d01720a740aa428d942204fc146882c87a3194c253840107a10a365468999051a01b44b182f102d609961138264933304fc575499585e205aa4c4ce89123d1d9e3b3857c92f31a445754963827e364a3c1c4a70f0523f62e0866484c303d413047b391fa265a37ec0fb0b7b12ac2de406d8b9202e40aa80b500d9172614d8a108b8b129c333406d80da293a107c2e70ccd01b610780b900da05522dec5890bba198a18dc313063513962558d910cce160c2c48f9880db1394036899289cb1ecc546406d80de2ab40368a8c890317142e484e4823714e427d406d841e046c18784c91d62166c352806d0606273a08dcb3d0366083c3d8811b0da6167c4e7420f841e293a231c5df0cc501b60d9811b00d9083e09f85bd041e12044b1897103660be40d4871901be1bec0508462890301bc5568a8d041e04fc06f80a109020be417f897913ed12060d985bd02361bf4231c481040d046e03b86c70236118c7f2420f80de2ab409f85bd13262a3410781b300ee26247f2846302361c6c0d489f7054220b24c4c20f0366043416c86c50d8e1c6c0d489f715e21944084824b12f30a2c55c420f85f20c1457841d184961b34107411b85be043436386f70d2e046c12b81d08e2b0c4c38a4977880a100c129495985ee06a2384c6c50d9204243848fd08387070c08449438cfa2aba2eac5d51d3524e628c81ea926b240423e8ed4925f130c79f492d81ea3f5a495c5e30baa141a48fc2db092a03d408e43e986020fa248ac0411f4d097e364870904bd09de08084b904ee3f0409642619d2a0982488c06f155924360108017012d141e2d3850680df0a4c037490b89760c1c0964907860e25e2482c5791625240e17b831e92030cfc75348ff8a3e164a0c8c191043116a62d485af09f523f64ca867d133123e61768fca877f2bb454783bf14a123c61f18aea91df129475f47038e062a422f0ce8d119d16062c085e10176030c6b048cf895e3f343a6856d0135226e2558d910b061d32381c70314d11af620484868d531aa454845bd8b7a1af453448439bf6298a35ec227044a28ba0e9c6bd03a520b63ca8aea902f12941da48158a8618923d9c225149d1ec6181830513a51ebe08686cc8f4311fc23884268f3301dc6a4479584222cf23c8c5fd07fe066625c81988e3b169438e478f9272035238fc2d50e3d1e1e78580111e051d9e3b887668e9b0654734809a8e530d3c7a6803f03cd1c8e2648eb10cee1694271471d8b563fb22f4c2e90bd2162c332470185c204da354ca930cfa2a3a2ebc4070c0e175c128466d898a3f62313cd210cba3472037c06f15d517866778d49019236822c0ccef19c202fc68b457f8582079a2a0c59b1f9d033e0c28939019d14ee264818302ce3ac2286ccf70cba33d20dcc1b90c4d136e6b18d190176368a037c31d00dd119e1f184238c1e06521f1c50d16750c6e30f8ec280df01bc3368299052a24d2175c58109b615fa132c78f132508463428b3883af15d433241bf9d4a2cf207bc5e104f901be14c8283167a3a9459c8a8d0b5a08443c3813905d612bc09280730a821ca47e6857503ae0f8c05c824504fa17a42ed86910222046412a829504d203dc03786a90b0606fc13241d78f0e08442a0872904fa17a42ed8fcd02720bac2578125022204642c281e103ae079454682658d2216b412a80b9139e0a5413280f7059a3c2c77c831b014e13242d586730c361c0438c831f054a2b240988b2e81ef029c6d18cef1b1236146cb86390c8600b407680491b4e369407b85650d760d8c3518f4487c726b44d383bf83521c747ee4205840a119c097421185060842029c77900a6151410b42118a821d341088723098e14ec7528acd1332294c59282f705aa0c7c744816484231d342a0872901721e1c2118a11077e2cf410885850b160c5c48583e28847264c17485410e521d343c3816b0172242c75282d5162a108c3c4478f85aa2b24589878b85ee1e263b781368f0f150459d474d8e9a150434885ad1676264c16a876f098e293c0b28b208e9b1d344c9477380f2290a3a6c2e90a822cec0b582d50d2216b418f871b0d8e04dc589472b857607ba394c6550ca62d02391cea516811c8616a81368e3f125408f43bd88da11f41de4205821e39cc37d82050211167e25d859e8e2b183c7d746a58d4a2a32383c4c91d611a7e34f86d68e071a2c54747019ce6268c3778a0a855702e40aa41ff855607fc13a46f9860604ba377c0a706061362371cfdd0d7b)) (q (ReplayFast.packedGroup 6 0xf4c5e343e7944e168a19dc52d009631440178503050a31a455c85530c823162142c5030cae194c13485230bea2444206862f06763a4450a421582e6069c32c84830cae0b2c23c84710ca605742928a33042a0a1429f846718ca31b40188c6904d224443178ecc850b1da4799804b1e8a2faa10ac17314ee0852117c5510f0a1ac210ac04b19a6149432c8483059611e4238815d042a119c66d42158096334c79b8c10830309a44884173830206ac5bc8c3d0096069c62e8003192a03340b9821507a6330210ac53103f2334c11786ed0e6a13ac1f386870b4105ce0d581a718ba2de461e81810006325415086590592195c15f84710ca6057410a8bd1134e07dc29f8a3309f631ec28f852302e632f47b88cc3071e29ec53e85c714b5000e02583c5078e33045e8853119a6030437882851e66000a0c0c1ab16f230f402581a718ba060463d802f06d232541e28cc119a61bc479983c715fe2f420c0c1ab187a2de40d38181052a098a0c0c1c1146614940258c5d0a7e330456e8bab19aa3254066818095bb28cc29f8cc10382012c62e80c70301076e0ae85190237196432b811a81b30f4c5c0403d807a076c06c8f08959b196424182cb08f211c42338c8a95731da47998a0e872f0e5c19c4ab1878e2f52557cc351862082462041dd8cb2194c0ee4a378a7e28cc51b4a9398ee32c453bc53f146507760ee88fe94c70f145c04a538c5e19e45ba4a0f86de283a528c02f00c61a8c6548e9d066d29361b68ca8948b13fc2a74a3f8c5e153a51bc3c518e128d652a8a9504462bca519c6590cae057429284fa945f33246f98c7e944f140c2808c869447072c76d4a21809e07dc0794a1f8396356a399c7330d9e0d5250ec9490af224da50ac52d0aa503ce29680f282570bec168824b063e04ac38c4a138c92159a505c2ed09423f2a504c3831d7928060178509067526264c4831e93fb1974684447d88fa11bc21249ef93de24cc1ec893693df0f7c1ee8afa93d709e4309842e93cf039c07083b893cb1cfc26949e1893e3d2c26b49df85ce19924eec49d1ced15861c184cd0226194c1df809b032a16242c185ab0ac1274e18b8674936f133c3bd411d85b60472467c2f3119d0846343821085c30b5417047b385e21eca013c037004d0b1e16380010aea0ad40f6484b805a0012105c2df04150d9e69383671a6d1d363a68d9d1b7207e46d1474d90961d3470246f985be047a170c2df05c1031605386f8817b160406080bd018a33924d3c47909060f52065c0cd0196337a2a3c54709f5226e44d8e2689b7136c4d38cf3018e35322bdc3cd06c10ece1d9857a9137226c6d849ad89ce0d824d3c0bd0182339a4d1c01f002a02624bec15d12f92686257866a85c30b84519499986de38e24c6c2d5023d25f60b081e892f312342458ad692ef15d4000424f8812093a4b1c5170699255e248848d091625f2043c0870049093e12780ee891f123c248848b1319253628e83468af714742bd412d8da204b2126c655049a3dba384c70915d2113c56e494380f2255a496c3c11f69226e06080c51a5d212e0fd81f71c211d361018e2e8e53358c0e78de48e1311242208ae28dfb12cc21a46a588da16fa33dc91f09bf3d6c1f4412b8606043c0954463870602341f78ec6879f0c643a643bf894e13246c786631d3e3acc15785ab1d610e26253846284e7060c26482730b06363a139c4e50dfa0abc33b4265821a03d4384891e84c309f41c48fcc84bf146c2ca4231894e3acc33341fd81ea097c48f41e19dbe14d4787418f8b960982095ce730e16042409581fd04e505ee036894481b7063c059821480df092c143406d942201b41328ea5053625e2036c06f10960a840f0823109be01b444d827d1f9a146c0888265099212bc75280b902f619dc33982bb05ea16942d583cf0d4a09f47e6851b095e0bcc6d38575023204946c28da300e6036c31c867b077e103420980930e52367a1e7c3cf0b721e5a0bdc51b095e0bcc08881190b6e17cc206812501b605ec352867b9b0a36246cb8da319de03b401b804901f21aec351806306c60db422c8d9e82f705ec1e8867b035d137e13284c900da044432a83130cee3ac430e85a511360bcc2578e8d0d290786118806d1136099405c81e109bd08c644d8265061e3ebc132806d02223f3413e851b0caa0bcc1878e8d0b6e132411849118a4617ba482c4a91fdd226e150806d028e23c23cbc79709f5078617784af03c23f322f0c3190222195417985e0909704e403645618ac2121a421c4c9078a37523d9c58b0bba19923a6c1130caa3a3444d46439bca190c6f34703849609de18082768b3f0434087894c860b0c142cf426584ca2842356c24b04c11a46173878284cb0a843ca826483c3078409245ad89523ed20fac1f504e50b1620480ef058a121a233c5431dc10a1e0d982d90d2d09961328aea811f023c0924265828e01b20ffc5b90be906c659d8905149d05ae17889e080db07fc75285c9017205540ff806d055e133475883d301bd01b64c985c9017205543a685c903fe01b4037816b155a0b540d882870d5a1b2436387370e3629dc24c82d50d5209942538a8f14fe03d42e582611d0a092c4218a86850f089c17c81b105aa1aa4253876f050d06c616a81b10d5a1b1c38d870304cb108c2d68691063d06c6233826482d7) (ReplayFast.packedGroup 6 0xcd45be417f80060f5c0d3833482af14fc27d40458f1a00e610689a68063000c5b5838f07ae069c06c8a068007011400181db16f1000e001804503b631ec1ab8031005e14240ed80a901b2055c61e804b19523d9430186a319863a7429182b70072103c6a9415783b602a406c815d064605cc106852317a2330c0238a508007076c02283570152036416482bf072e31740018c3c808b055c0228a37190501160ab835714c6055c1ab80d9055a0f1466c817f188a14b4022417f885e0a0466d852b008b011465840f3809603ca0abc3570a5200c42b580a903ba1d943b18e9d1cf21dd4156817f02ae2dac5c282c316ad05fe06c83a70645055e1568e9d0152055c1be8c3118920b0c5f3415780620ab4294856b015203640ce815702b6012c0c5826d02fe14a42b586570ca619540c085430c5a19741a88a028303170427f8549030216d43ae864d104106061e38be082ff3a7401884ff015218bc0bf81810dda322c66e832b1402170c3ae41dd806213fc054854d0c5e060401880a902fe18f466e83ad04c631220bfc62f0302152410b4157878e2f02081ceed0d6100c605480d90cb2195c0ae81db006231ec65e817f0a3e07745d5817309f6317401a8c3d0a4e14fc66081f916f2031c025810280630f1401881dd18fe33242948b7d005e31fc0548cad02ae333410a8bf90c5e1daa0abcf431d221032018c0310152057463f8c8318a2147c0b98acd186208243af804b16d500c605480d90cb2120c165847908e205740ab8a2f1be605fc28f8bb302e6119c01a8c4519b60a140188cd882af1d9474e850301520ed428f833502ae0e2c0178338876b32b438b8bf8872f3ab4191435783b632541568ca106ae31c405485550eca3a741618bf2855b195c32982ac86af1904648433b8c5e30f431e818118910cd632c86530f610ade01a839680c301843518e9d066e32b210ac52304290ab629182690f4217d2148ce9909a5098e32b86550a8a0a0431242178c6e18c466142158cae194c3d085ec83e302a406c89fe834f03642418471076e05fc1da40a983e202a40ed81a718f603641b181d91d7624541348cc308fe17043bb40a9834e0d8c1ba8377042a02a463b863708f20574238865909060b2c29284671971082631786330302321a054c0d902ba31dc156852514663aec0e081730a4e14fc1c58217196228cc293854f00963aec1c580d9055a07043b287630d8239e41be860101b2082464c80a909d508261048ab0842f2abc622856b0ece291210ac1a718ee036448a826907cd07c60d381db06c603645bc8b6b122a07640f885010a962e142f28a1683e3076c5bc85a303e2069c5b58a3308f20574238865909060b2c2928467171205cc5af83630a4e03640ed8b790caa08543b686c11cf21d94005818b0a9e17ec41241f182ba069c5b5852502e62d7c0ad8a330a7e2e0423c84710cb2120c16584671712149c06c8363055a01040ed8b7905920adc2d08b6f041217c410a81ed16fa1dc42b5874b0b6a07c45c24215946614fc5c08ebb0716036415681c1041218045be41a7834e076c5268b78834f0dbc1b58b74833b0f1c5ee41938aa21d943b48e9d1e66061c6288bef181203341bf4187805e3e220b9c6590cae151a06cc19d01b1055e32c865311fe16440f2838b169e00d40ab40d982e603645af8187186230e41b7865909060b2c23c847102ba064c62684670a46312419b86411f29064e295863b0ed62f9a0c3c0d916be069c61681730cb20b2424182cb056e11e415f847102ba149451984670a7e313410b8187186a082466a81ed04c609a414b8291189218cc51a4187987203341ba8a330a7e311423c815d0a4a11c432c84830596119c626863b03263b3206cc2a102e614b410a81a716ce0cec3b18e791bbe2d4c06c86790eca06045c2850116ea061c1b1836b0aa62daa0c3cb8504da1bb45c485b516ea3a740ad86590cae11c4329847f02ba061c51984fb16d6109428f832b08222df43ae8b2d0aee0cd20c3c26d0dda2e245b382c9057e14fc10b8b81030e07e41ab8a708ddb195c32a8814830f2d9c16482bf0caa085c5c081f9153617fc54540d9830e07e406c4679842a19e40b9433b842a05cc19d86798c5e060431e8b848303195c3298180867705cc2aa821506762dac0b9852d06c6153c27f8b7d0efe168e5b785a186e22dd219dc21502e614b4281833b170a18f42a7440d8c8219e219dc21502e614b432b865304d2294c4884215842a39e43b186f11e661bac74e81730a5a195c32985a1081a0cc419d8269122218bc2d18c9115260dd4766433b8a4a196424182cb08f211c40ae833b0a020f9c65a837508ce155431d8cdc8b431684206c40d144e012c3768a0f190e190463b46ed8a5a153a206c6570ca609a429185f51222103431786ed0a060dbc7b346ed98ee168e1bb87528b430f5c32b86530b4213fc1f38269122218bc2aa836306ee1dfc65645a18a5a195c32985a104d228fc48845a186f2154e238847f0852076219dc33b06ea154219dc65909060b2c23c84711942119c65286330a9d08560258173034e08541bb836f067513ae62a8ddf19a632741e98bca87cf13fc2808ccd0412328219dcc5919a62a4a10ac173042a0cec0178284842b012c0b9821507ce1da47998a0f0677012c0d38173042a0cec6698ddf1906))))) (q (q (q (ReplayFast.packedGroup 6 0x74443588811026216445787f511820b64125810f0366048403e80f50d8a2e3c08441d1896a07443ff883d10ba0eec28141d18ca20b640e88805100e20043fe87cf0242092c0d987ae83a30b64328810f04b21f8c4248873113e06cc0e84259821e0b64328815d0a4e20fc43887db0366048403e80f50d8a09646a74527821e0b64328815d049614943ea8845123e03d403e81c38d8a353c0e18d508a4b092c08782d90ca206cc14381090da61b14182891f029a1e6a291c32506160c3c186883b10521fec413882f0fa6247c3628e73060a05343d144ad906a1a0c4184045895a0c9446c85c1008a0c3c15785230cce129c341886b0b962302291c5c110be172c2e288b4864b054414f83250caa149429188d30cfa235a292c325053e0544329865511d6239434188d48a471a2433f88e88a1320cc46e857911490c96192816102c60b340a685008a0705343d34501802e00740108111012a016227fc16102c60b8c4be8977059912b643088d90b8e2372233c58f05e225f21c8c4ad11b90aae11488328257054423388dd10c2053c0a0880b111a12b432780571d4a1efc1c888510292092c09587eb0556040445b841d118913be276801709ba0de466a817d069513ae12582aa8257089c09544ad8d022382233c14908cd120e1fb84d688cf119c430447f802e008404a8995121911e627b84ed0f060e24178859488cf05c43f5828f10ee12842338fc50b82177c35688b688cf0a8427b84ed0b2a0e2433185c10d5a206a230c151111910b62ef8e76883b131436c440f8222194c1798e8c881b1fbc03b883487cf032c44986891121032e346868f11c9031e30d8392817b160405e80cb19e2031c6a543e580f601e44b0421b943a243a04bc42f0435006600c8011012d0f562228790875b2aec346868b15922b3c1c8c08912d62aec0d38ac71372053c49183ad0dde0e421d6c6d30d8e1c840b88abe834f18341d6839281170fbc6e140898112022c5688123895e069a045c147157605243468ac8811305245648147157602243468ad081130524564807307ca26e40a38abb0112248c25b868715a6022c5158ea514ca0f54062408b828e2aec0a48ac90d1e2b3c3438ad3024621dc0c182be8113051c55d814915920224045868d15a2035c071868704fa3f34569851b056e16521f2c1491592051c55d88770d0e1a3456988cf15a10f560a38abb02922b2436986f71fba15d43468fcd15a10ed60ab86768767186c30a84fa875b12fc21f83c508da135a1d3c4b70189074e03b81d31fd10e5e30685d302ce0e4e262867287233a94532425f895e3f3413e82bf04bd0e3e250838d87e23b921abc5df13b90cee176866683bb1304250867702ae3ac20c5c49501ea07720b3c5ab02cd012e016804b085a062a19cc9f914361a0450c43358a6e0c8e324855e859701b43dd42c98a06012c507878514290b0e50889f90d1a286215fc2f102d61ecc74f858509f5055e29e84611d3d015e3078200808f15b40ab4029808e00a402b412d896e04b426942b789920e1c2d283d4849b18a41268622855b00fc1d9834f0a4219aa142c4c50c1a19ca140c2870e35021e07180128107020c043427787e60e02136c7370e5d098e2608672845f0c4c758421b861608d474741f99cd6385c0fc8e36842f037406b8058842b1a7c0974103846a040a109c9e5123d0836398875884130bc474f41f3863208720f8c6d109a5077648f8e650839076e256808b0249072625780e3034f0bcc092419d8c5219da0c9c4ab11f1061e398839c8303092c2fe827682ff1284775417381ce038c02c410386163b8a079c50b1445036625e84d680ff072c03f40cd839235e2061c4c5090d02a611e816d03d5018603c8e4880bb139c277859480af02ec02e40458942083a01ec1f9150100e64a3803187ba2c5a001c00314660d4c0f8400381b2000c1eb803d0646015c022815d007a05cc27e803903b600c400180a900c231ec62e802f071e0ce4066855680c3036401c81db00060f5c0d380a900c20e3c0c34061800600c401c815d007a05cc27e80d9085e02a41408c8b0a56064a01ec03903b600c400180a9007a030c27f806118a230c4510804b178e1d841e98c8280c3000c01c80a90062076c01e8061018731ec62e8c3d005e14241c780cd02060ce201ec03903b600c400180a901e631ec0178509071e0ce4392873507ca076c018800307ae069c06180c917a200f45d540f3807200c400183d7034e02a406c86590caa13fc0bf8c31075a03cc3b181f31cf206041c98ba1081e00f42738bc706fa16cc6414187870227ea0bfc0a9006200e40018061830e3a743b283ad03b60cec2aa403983b600c400183d7034e02a432c865702ba06040bf8c7f197a00bc1c88503175e00e4664853f09f6148c666819d1882012c0ee8c61007a2f54061806083bb14b4066822e833b05fc0ae86570cb200e4664853f09f6148c666803118fe00bc00180a901b2015c3c6821318c22f54066804700c100e60bf80310006036416482bf0b36067462083230072318410d80cd0166242201cc17f0006067462080d90646166c1eb8038833b05fc001818118fe0e445d781db197a140c018802f07ae069c054804b071a1d845ea803d18c106060ed800307ae0e0400183d7034e02a406c89fa8063000c1eb81a70062) (q (ReplayFast.packedGroup 6 0x103e25383e6881b0bcc4d043e78a2a144c331426984d23eea1f0c36d0c050f5608a8fc7058d0f46262861e879b184c49742ab86020aaa06dc31101b5036624e80d8877712741c643b5894e10b21c8c49d1ca90226044896a870b161c1c2426585be099206dc23901b50c9617886a8861b0c4c391430b87060fbc1e64309898a0ecc33b42dd8d06286a12cc4c5046b0b9c18781ef876a37520b1c225045904860b081630caa0c3c16641138722223204ec2fb0b320fa202fc2f103dd011609080b90ca6005c00e804505e202742078e8d0226249c27f8221061208ec11a899500be096440c87f90fa204ae03c822c813b02e404e832105ba051c23f409d8616011417881210172057c4ca809d061e0c5c1658259025601cc446880b10a20746113822c82570114178815f0172048404e830f06190276022899505e2057c09080b90ca6005c00e840f1d1a055423f870f05360b2c04e88190ff21f4411a825900f208b402f40458172005c010812b012a103c0e883210089074609581d1024201b405c801700420c9404a412b817204ac1dd80b5048a07460e8881c8777048405c812b06190c962078245062e071a186c12302a90c2e18481c7838e2232184c12101720b2a16cc4b70775071616d813682430524090846082570ca416e412182560b6475280b9063a04ac0e28995048a048440e41c5817207143f582d508fe02743c488a4860b1dcc390412b941604aa04ec16102ba088416e809d05e2079a16ec16102ba0b9c0f3804485b3238434288d884b30f74452422d874e029c34f41f982ca06720e2c2fb05f205043fe4165853204aa084c10d0e321c6c08486c7038a1be205bc0b705422362065c223063d02de05b84ed09f218bc0658e7c82bf044c0b240cb8516057c12c81f9019602dc2798f25052a08b2155c10107a908b60a782ab0d1e230c43a85fd020206046ec844910bd057e31780b709da057c27c815d052a17cc0d784a7045909660fc862f016e0114276815f09f20574401828b052a21b442d85f3035e06042538887045b10047a0842683f304f4065c1d10f7d02de0e880b7019604f40a087ba8197032c34781f8819702dc15081d1027a1f0a05bc1f905420744145829511b2032c12c827d016e1a3c42f40b7816e08b4155c68f101108b61258181045a1a3c3f3422d831e08b4253842908021a3c46142598292053c3d387a90f3e1e6c1258181031e1edc4ee87b48197032c0a78258850f088c10541c385f2082a065c0cb0385096634587c6845b1a3c45a41f98542074402288910f5a04f4401815f002e05741458295028a21b40d7885b0fba092c0c0818f110e2214200842b0eee3cb20e8c2a10241071e34388e0833b237434588d882cb195418c8e8c82430a5414580b90a02011427984f902420594448885b10da1f74125818f110a071c0aa88890d061a2444b88930632133406f83d10339071e436885b112213cc27684f9028212744018181110e12f420089dd1e7e109c2f7862509de05fa0b2c0b9002e0084090809505161404279815f09f205740b2883510f2219420687ef05a608a417b895904962e5c5ce8d571aba35445cd8d5504161c6c13880f50d2e22a43638d6b1176071c2528fe90c5210046b388d3097a02ac21341658172005c0108121012a0a2c28087eb1066057c0ae81af09e613b400b84f9045201dc6b1863f0c7235a46b585ef0be618a421e843b094e0f4421380bd045a3cb2090c14902ca04820e1c68b11a9059603681258d1e2362090c28b008a04e40a480b909da005c27c80211122216c43688891006060444381210bde17cc17984af1f9a24147a38124824309f41f340b78d1e21d204ec88d05561efa022c293064a0c2443b809d0cb60114192830b06120c3c27b84f309da13e42d980b70c4a17bc470885102be07e42fd88d8816f0274192830f11c204ac27b84f309da13e433f865e813b0c94186809d05361fe204ec325061e027414d8822813b0c94185801d00420c340a680b7021e0c2417a8165024205440a381d1013a070c18287c30d061eea0e1c24b0ca21b4c14384ac8243043c0a68165064a0c2c00e8021061a02dc1848017028e02540e8812110561ea40e187da83a3005c010809510521e9c3ec81c3844a029c3cc4121829a1944087832505ea092c09086d3060a1f1c3d186910a4a1ed2090c32506120bd409082870d22148a0b2c32506160084328830905ea005c0ae882710aa20f441f87a505b2092c0e88691028e21243ea809502ca01dc07a81c283a30c2c429868302a2213a090c87d107201bc434409d90f21a0c43a4045864a0c2c184830f061a0bd404e8045107223ac434881110fa21540d9865105b2043c12586970da60c140a687c6808b0114192830b06120c3c17a864f0242043c0e8886b1076220442c82dd0366092c34b86d3074e05343e541d18cfe0112090c045064a0c3c186867f1025011604e804502560c941858309061e0c3417a883111ae202443a884f10be23540d9824b05ba043c32881090d8a04840a387e682430f840a687ba813b011409585c1064a0c2c184830f061a0bd415786910cce09f4255809d1062235c43a884f10be1f9c2cf88b51146194412581b305b21b34090409d8b82011413e801700420c94157866709560274348830b06120c3c18682f50a46) (ReplayFast.packedGroup 6 0x106a212c06d028a1ef21eac4af0559027e18c809e877f001c46843b3828e1a344474321911e1a3c46d41ef899a07ba156c4c9046909b617984af055a048a08bc32b065e0cb408b4061865e018208bc493073609b420d400782a2001c44740c987063ed42008117022a0d740128343084d001e0038171114d01861908fa8800f001c44e81490fda03241ed806087530d241a3801113590e861a3894d0a42198a1a7c2bd056a07721a6c31703b9062e25084d6819f172c0c54007800e0504406406186560cb4390849900c1001e1c780068193053c3e0400b897619c2003c0c9069e053c0a4800700161304327810f065e0cb406787130e221b14369834d0f821c0406281711d4a211a1a6c79d018a1f5c2d88fda819f122424d849709ae0fdc3f0400b81920d3c0038149029e0e84340864f021e0cbc19687cd0fee126c38986c50e0205c44584007897612e400383511199001e25c814f07420d8c26783a90c5e116c3a486ab06c6002c00381711d4a0d341a887b91142213403c80a7044e018c06743a98d16236a1d0c151111d0d3e0a7814902a21f243f9889505aa0d3c47681711d4a22b442b81370d8a39cc377835111950d3e087832f065a194425d83a108d21b3c390817111590d360a4834c819303241a888c6869b0d443f240c9869e12e4087814f029205441d486c7019212241d9849b092e0d343f083f70d023bac3fb43b389121f243f988950e42125445688bf07ee10ec26b40c98d8e0cac197832d0e22193c1538c750f921fcc08f8379191e03245b943a982a2053c25c832f0da61cf41f484350bf20a3c43f87ab10de031442087790d02220a1d0c48907190d3e25c810f065e0cb41a788e70c9e0e8443d83a908d21b3c0a781490f8a1fc43808185115601cc14183f7126a219c48f88bc8753239c24d81490fe10e8625c8397865e040421b87410db60fa21a7c32f069e17f4180810103310d3e1a7887f02a21a2c437434f869e19f434283a0869f12e4087832f065a0d3c1cb864f0e221cf421a85f902a21a2c1008898872f0d3c47684b9065e053c0a481510f921fcc44a8397086a17e4100439785f6043c195873d0e821b1c19086db131a31d409780bf01760de4697434f869e0e5c47643a182a222521cbc4c1091205243f98499090622b21a7c49b0d160d360a481510fbd0c9e18981dc809709c40254321865a0cbc388430d894a177c23e8425102e100c2c1805e80ab01544c1430989420b9474f8663055e0bb4290862b0de90b961d4894c83df0c3c17384ab03dd087e0da821e857f146c2b7805e802f005c1ea41ef802e07ba11ac0170469096600b825884e7005c1844047802e011a0b3c01702cd09a600b83b282af005c0ab425f802e0afa11dc01704bd08c600b839683bb005c0ee4083802e020a0fcc0170ac1046e00b811a839f005c11841c7802e09ca0cec017077d059600b84e482c3005c2d4415f802e141a0aec0171255054e00b871c8297005c29d4125802e0c32090c01709c5044e00b869481f7005c07d40f1802e3fb2073c0171f8d038600b8fc8816f005c79e409d802e3aca04ac0170741017e00b84fa804b005c012405180a23d5a022c5bb0ccd00de02082688043105401b80f0802f20741508021002e0492011c6df004d008614d881c802f0084022801702961efa00bc017103a02dc010846702ba058417881e7029e2432010c16503390076168809c802f008427b84ed00be005c2c88593047e05c40e740178042194c00b801d012a053c011409586420c9c746402389ee13cc27684f9038d007600b80950042037407384f709e611ec09a85b30472207200bc15f00be02541d780210ca613b400b802309f2132400e834d06a2102c0b880ab057a0ad433b86670c8e038200ec02101ce0254329815f09e6007419f836101b200cc15e821d01c30534092409580be057c01084f709da005c2ca834b069e11e411f83bb0249017e089802101c2017c04584730956073c04a83270241017e089815f09da005c1a7805f094e054a02fc11300be054e0a981ce80bf3f4c02f411382be0084276801707ea3c140708dc302260d2a0afc23b004207e44f3805f06420c9c0af8fd280bf0084070805f044211c4172405f82c2057402f42e59f9a223427b84f309da13e445282e51d4a071e0e3865e85cb214417c883304161faa092c88d024a0b92238c14f004107e611d802113ce054c0fc81ce82a70084193823f02a6142404a80090241025604a82e4839f13dc27984ed09f2073a11dc02101ce008411d823d10390b9627684f709e613e432f41cf839e197a11dc02101c213dc276823b0b290b2e03e86e306a908ee27b84ed1e7212ac2c9411387760d3a010c11308fe008404a411382260086752802082270b2c23f81128043008411d847f03f307e4446423b804211fc16581cf91ba1a344464021804208ec40e411382a2044a0cec151033a223204ac1cf11b9008623f88dd00421efc04a806d039f19fc470415f88e211cc746409582a20912010c851048a0c9c09084f909da13dc279815f0f2e005c01082e5012a1efc23f883309ee13b40ae84ad0f9e029c5de8b8b039e164c00444ad80ee2e2c053880a895339cc1d342e582220b94090447f808a1efa230c4a902a903c607680f0887b14d4791443b88ea2402216c4031411))) (q (q (ReplayFast.packedGroup 6 0x1a3c2718ab313aa2d1416882fb1d4a120454a84e58b320e9a271c4cd0d1a1a1c11d8b4709a312bc1ad825e84773a940c1821d050a0bd42d2823b152e2ad44eb8227074e0b442cc44cd8d1a1a1c3478139016a13346fd81f3032a2b3c5938ab31686266c2c586ad05e223f2266cab71656267c54c82d1123e089c17c876e832b026c0ca861502cd12ee53583a7137d12b6579844f15c107561ef8ad482ef130c2eb860d072619dc15d82b905d2060c0b3847302ee0cb4738829703a9126e21b8188892f09a41c9423587ba2602089c23502250e16178846d080e199c2348e9e868b2b6c03c8974823b071408e80f515ad02462398091078e0f4c1dc8385068a017a206c1150d79075632a81d5062e091a025c5330a22012a0abc4af05de054c2d5840d086e055c1284493889e2a02241c227135d12061138a9488ff0f743468b1888fb0f7456c447b88da3ee223cc57300bd11ce2c6858700bd0cb615d8177065a079a238c407087d11a62c585f288cf2cac2268b0688b7252434489468833275c34489d4862b059414d8a0c85af051c0b2c2d702e2059216bcae702ca0a9c4a083151d4a2cdc58882d70d0a2cca16bcea5166e0bf42508a0b155605244c787210d8a1b1c739871b0282273448380a1073a088450682d704be16bc0c8439d85a20c7a1ccc2f10f050c56573816512820e645888a8905f205244c782d50f1100561798783002908363d980fa82d71234226833309a608341ce4165928201b420f82a712820594752839915ce1a3c4c78b3302d6292c7f486c70e2a1c6c4ac8ac682d726543d984190632052a0b2c2a7128205941548ae7038e0c520b2c2a7095e2504573868f1666116c0b5816488b704e44e68399151208b421dc0730245059618b82f30222194c07b816504fa3f342e985dd00ba057c30485f704a6268c091416585e609f42de81650ba610ea0b5c7b304be05ac21dc15f0c16274a21bc58b0b0a017a20fcae70d0e2cda20cca89131e2c4409589cc877f2b9c18ac68f16650a9e1538b3485af0efc52542a7854e054418a894107320b5a173ca89044a292a153cb2f05ce107c15342e785ce2cba1dfc22915cd0e66544822715cd0b5e16b8b34823f0b6c08f412b87ba04aa16bc41902a20b5c18acea506290b5e16b8315877e2b9a16bc437083225045738399131e05c402b831505ae2c443b78700886f052420cc41900da25021f5c5b507d50c5617c831488331a344a08419083e0a9c03644259eb63fa220fc29d141910661738ae480f7106403d807912b5106651e807712fd0cae03c832a800f001c240440b800e1a621fbc0070d250fae0038780877f1a0459b43998d162cca1cbc07901a50cbe24f83f71dd50cb614b82468657290c0c243218d3e241a069c0a701a61ad435b8e730e5a392c062431585ee2982173c68d15cd0aa61ee8b10854f1a2459942918aea0b2a0fac6d30daa1a5c38681f484e70bc40ee420f8f66052e26486770c0a052a0f7c3151d51050e0c1825e825f101c02f41178726031c13640c9898a0abc15a8eb11fe209ca05fc4c50802129c32986631d3e179c15782b504e615c475840618a420d1a003c32b06420c3c003832d08b6045c1f583bf00c2203c25b816709e213d41738273117a10dc46480c9072e083c43d81211e3d001e19583bf065a116c08b8321061e001c0f781950bf2169413988c7114e050c3e084b307ba0a42030c13f0641001e4068321061e0cb408b80070b4a09ca003c8c706420c3c00385f91f5d001e1df84b708920e5c1908117000e1244086832f0522018437e82a9054e1cf43a086c70db6047c09780bf024a05343d54291877e1124148432d86423f3c195c8e307d60efc34188da822f0c8427384e9022e116c173c2e7039d045e1df81170656113c45c432b877e045c26884e909ce0c841f5800709220cac196845b05ce073c45e80c913be15d42c58589106e107c45540c9800e0efc24885c101e20324433411789d2139c19083eb08b60b9c0e78399117a045c4ef80f10816219a08bc4e908b6139c19082e7039e0fac1cc88bd084a001c2c58589106e22ac03e811701ea0a4c433439989d2116c273832105ce073c2128007077e1244195832f065a1a0c471843b1172119c4ef85750a2614741cc872f0e6e106431e88431c75119e274845b09ce0c8417381cf117203c4205886288b70efc22d868911bd116e1f588da884b0c841df842508770c841f583bf11b6229c34488df05ce12ac2c48e9e86430fac19083be884f129c04e8662884b0f740a687c0846308c43528166883f1ccc1cc4291800e0efc248832f05221bf2205c3bf000e247c07a86c90e6e109a1f5c2a1103d0ece308860700bd0e1e1f78134857f0e0c1f540c981921ce4367891e84a3101c128426d8caa3ac408382af0226121c11ac56f1d3d063e125818e83930e1c2c287508193001c195832f01ea107a04cc4a50191001e0038099084a1fa204cc7ed0132051c343888e8133238c1d9843b11be005425784c9046a0c8200fc5150a26103200dcd251b52030470c4015899212bc3298111038e09f47e6818304be09b42e985dd057e059c11884870ce6102c322801f002a006c09180990392035c13b857a88770ecc21d8fe311bd10ee0a38320886f10dc464844f116510de22484411179109e195832f0916) (ReplayFast.packedGroup 6 0x2a3459d81bf159202a4597840b083a2c842758299155902a659d864f05aa0fa408086d30d8e15340398a1101522ab400e824b03e906c616a831f0e361b1c0d841bf8e2a0f8a0d8c91f083a2c8a0c1caeb0362264c0df8a4f05962a3208ecaeb0306083426f820f023a2cf224dc5d709350476261811d018e06dc5908b391592063c55685e908da19cc256c61504d210dc6c7446d8b4a054c0b3825184d209420dbc2f1017e16140e74071836e01c2107c4df0306083459e813d0ba23a942ab420d9bf62cf20c1c561028a04f44c9856d0ae22cf40a1c7b305e2060c1078143057208346c784ad0cc908362368585086e198410685be8ae32cbc09e8b39139e2b2415581811642131c556456d965e293c4e784451591155e2ab8a4e8ac3158438a8b3c8ac32bac26f8b2f027a15841788b39167a049427384e90bd2073c55680cf164115864168ea5149e0b8c2abc2871519137e0a28992888b137c1aa40cf87fe111406741dd85da07722a9c5ff0e050a0617c824b0502032a2a8c2230039153624c898c8a970f046cc454785e2162c28a866a88bf38ec726836d1a610e5e6e984331c490ba61e38218858312641cb41e188be0852054c2e9047a05b474380a903e20b040f04545832a245a065c2d305f2032a29ecab30d062ada29dcea514b914de4cd8689133914ce752826a8a5b094c600452981ba037a293caa90d222aca194c32915b11496752832c8a4725cc347899a8a4328c43478a548a13129c7f980be8a0f101c357450394b21a1c51845018d0e252a17ec2fd13b513fe2578fcd00ba0b3227dc9bf0d0e276227cc9d50d1e26fa27bcabb0d1e2b3a196c4cf065a08443478b4489eb07dc68844f387ba246a278c35507b22792277ca49031e28aa272c689162d138e52b868914a913461ec8176896b12bc12c44ad8ba6017a23fc3d9160d0f961f288f700fa244a1c2c40107090b1608a82c484a7094c118c0b90461025e7a4809688c304442d6442d8cae10b2205c11311e10f2e0498d92862b006c18a42df81721182084c2df0211074e16f81d2874b124426941f9894e07e2194c68f162d0c3e17c82fb13610b8e17c82fb135d0b3617680f10ccd0b263478a948577131c550428d81e21992129ca6b044a28c2118c3a504522892081c4c3073a397a04bcf11008d00fe1b782c8806300041e582c6803700fc48480310036040c01f8289012d040e00d8031020600fc144842e803708c401f801b132a11fa00dc03f0062006c129426b88162a52129cfcf04a5006e1e9801a83c3146c135401b803600c4118829b1f1a0784171829b09860c3c33b8f750cca11fa00dc0310512006a129c23105b9006e118801b05ba00fe14d8030803700c4194814705360a4c1e284c300620c3c33b86150caa11841718351017a27bc1ae828d0576226c12982cd1df600fc4ff836b0035102e3448a96814b369468d80bb1ac9028e05280a30815123e593868916510ca6194803085bb0b7450b447f942e1a2450c446180021c3c1e5c57506b10e7632984a71f69030e32a80c2863712342458b0e85eb144c49c40ef858203bc77d42bb9c5234c40608db28477130c1e2831a84630a7c018421389ce3e4a04bc3d3012d07c670a81ea83db12dc0f883a683cf0d6c2b141d583da147c0f3419587ba29e20bbc491089a084a0abc37706d63492019c2fb044e1392018c031006604ae49481298d1e251a019c031006624a4343894b023b087415c82850c1a08c2019c9290d1a2522018c031132a00cc089c11d013f1a3c3468b428127138c343868d168d00ce0188995013e138c32a81f3043a0af404983510066123c0ea8128813f00c44ca86870d1a2d1c0f98fdf043a275c54b82bd05ea089c1d381771ce62ad438c839c806300c404f812b065a044c08e412b813e00c420084cf0732138c26281f31fbe183410e828505720abc15d82bd0a7e1754095805f08c23fc2095c5e30c9a15642898519048e07a204fc0310d1e1a1c346809f168a2d0c089c2f1094e02fc3338585013a031e2d580c6813f1a34343803107322d1c0f9809f02ae04aa04fc1f3047604aa018c03108fa25e404f8113065a047475285e9032a12b44df847f0975044e14c809f8062027c1968dfb023a044c5508af315c225cc0c78aba82270e1432a84c302220bbc257827d090e3fac08983cb07250476579868915e9027e04f803112f211f425a81291386047225ac031096a1344271caf70cfe2bd225ac09f006225e423e81299d4a087425a8351025112d657089bf0976113423fc4b703e1027e018847f065a026c1e9809e88ff00c423e813912f211fc25a811d95422b844b9811d0d8e1d5c269844d099b0d4456a447f83e62bda196caf70d062bca018c68f0d0e1a3426684f102ae00c42eb812b09dd055e34686870d1e0cb45a18b4502ae09f47e680c70b0a03c2196c68d0d0e138c2eb82e90d1a3a9407b821d050a2a5c4eb847f02ce0744039832c89e313c45a18b450bd20652278c5d703e613be5a3849b86b6126a271c0f7168d133634686870d1e133427184ef00632c5c01889d513362d1403c8ea503a22a52277c95702562adc59589d91636267c48f84b707ba1b1c3ab84d3089a13b61a88b0682573a94306821d050a0ae409582318f6608c40a1412b933a2a5c58c89d7044e04aa271c4cd0d0e)) (q (ReplayFast.packedGroup 6 0x133c037868701f60c2c54c899f021a2cac09e84fb024a0a3c56941398d0e0a8450d4125899e0c2c33d82990e9d043634384cf0616131c1cc874f0a06088c1478ad3003a04f427d40fb80de1a3c089814501f62a544cd810d159e0c4c26481250cee0a0c2fc8ab302722c9c0ce832d0aea162452a82cb065104e6259844107fe247c362873b08690436037868f01f604f44ea81451336044c50b84c9021a2c9c263819d15661c0c00e85f9146a19cc17885850b56073a086c67b052a2aca07dc06f0226051409e81c70e2a050c0a58139032e03ec0868299154a2a742228a28821b043436286c71ce61c6c1f480cb145503ee07d89c7042226a209cc089129e04e400e829912cd065e4d78a65047219ec540410d923e2b0c2a88a4881f70b5417189cb050226244d9406f899e01bc55d80fb051e0c2a07dc06f157605144b9811309660c4c38a8af308921324092867709ce13a41418aa1019e2b84213840f0242147456c8277065a2b540fa8a3080df05144b9810d14d6044c17f813d137e0fa408086d30daa1a740c980fb15ee19442ff819715c2131c1cc8aa100de28c207dc6d30d8e03ec56c81430685064e1f486d50d3a04042598af30bfa10e40c082bb15c103ee07d819315c2247c550411382260efe26782a1058507d624884f0821f0fa4080810f05a2007412581f4877b0fa4739871901950ede0dd8aa087132b840bb8aa086cf2b641ec8ad481eb2cac07a8ab6867f0f6458b420f80e2083a196c2f1094e0f8a0ddc1bb065907f616d81fc86170cb44164115894a0452078c6070a0d020612a80f080e3020403841f585fe07d2136c26d0ce5011632b8044839b0cfc08f8073039a143c28d830a839b143c48084030bdd03360668729039a287a066cdfd019a38b21a9c44108922c9a081c38302050d0e1aa8a30815b0fbc056414b8f060abc0a54281850226ba0a5c5df033a052c18dc51d08550c364af88f486170ef4753422587ca24ea058c5df01620cfc1fc83530b120c3209cc13912c9045608a840504490b3607b815483a71094377415383a6054c4c842c988ea11ac21442b796061a24582428d878a08620ebc1d70749094611489e2815b12941c180af015a020c15b8024844b195426486be81e30a4c07841a183422c9c2298afc8343113c2268b028253089478e40f1853203c2048c08d00e20c2c1ae802506b60242078c23900720efc267840b065a13e409482c90d1e05144cd81a10652031c1468575059614842f48585086e03c4128428d85da363c14642c9865a133c20584c715c22bcc245844f028a25cc0d08329018e0b341aa82c90a410b3625b86c70eae134c1ec84cc8343133c20581a1065904a626781550036148427c832d099e102c2578fcd06360b34094431b899e102c7e684af003614841968929059b0b641948583018e0b32164c5e908da12b41c94291811a07aa140c9bf044626a2096c441025908e611c8a5c84df13cc2a2412d820204b211cc299047105ae1ec816a84730a4c11bc2c914d5075e39f8fe88073075c01c813f1541083614c840a83af00e409f829513f106ee04984ab0375074e2208449131506ee47c809282a7112422789868273088c4ae4039827a00e40dd82c8807306ec01c809f8d1e2aca01cc1bb0252027c17681bb063a054c18a820d098e04e4347831b09660c741948b270072266c390844113c9054e04f81bb0d1e04e411382ed063a0cb4290899b0136074c0a981d6841b0f3c196409f813e06ee0dd820d05321a1c0a18ab6837706ec48d81bb041a248409c88f305da243c28083cf03120a4449b41bb841a06ec52e813912ca0c74248823902ca12cc5128fe90d8e1d5c47c84c709562a040ca8236847307cc3438a9883770a640dd829914523fa4363871b019508de22084d283a706cc0e9420d8532076e3468ab4837704e44b340a98b9202a20d8c463085a11ca054caeb155a025c1e58529012e102c1e580a9044206ec4e8823705f6025c00e8b31043a06c415781db132d06ee04b840b07961c540dd823d0472273c087864f041908de38a8aca8377025c1614157812e0f2a09ac135027704ec0ab845e82770d941b883731a5104d61b38d2e812f025c09a80a9829a02a209ac08d0b1e12ac0454097812e053457540b187f209ba04bc097167a1a1459c82a11421025e04b8281070e2c4a04bc281162612ac0588135167a19440dd89cf0276264c0868097041906ee09a8b3d0ca202c41408b130956043c0dd820c826b0a045898a4f151a08dc0588ac9026a06cc17c82d301961c6473981bf07d202840618b2e826b04f44e740b18516284204bcea10162132c1f7809702690ade1a183b681f716f43c185df07120ac41578d8d0b0603ec02f86750a6a19320ddc8f90f29068626284ab0ca60e0c1f780c3081a02bc0418dc30342160c236849681871314255865307060fbc09a840d056e0d7404181a102ce09a420381bb01850e1e26480b3070d04862c1858902410f8e3338e9f0a3604921c3c5b1070d0a0618e838b015108de1118a4e84230a440c440a981522c4a107c0af004908365468a4f155a0a0456440a995d6284405482a10421081623d8047808e3a7a03ac3f700e906fe73982048307100428440a981522baa08ec715081502a60a2811d0306264c1e5813d028a167c11b89cf05c6) (ReplayFast.packedGroup 6 0xbb404581c105b213fc130805d047206f4336824d13a501be03e808b0066133c20589950a4201bc291812300e6058c041c525047101be03e8521099e102c019809f098e044c045806f0105036e03e85208197011c3bd409b808e26dc03ec29300fa00cc09f89b2813326cc04d85b1007101f603e8033019501f6019853d1d4a01f406d8033008e08e404c8995062a2a941ee848d03da11042248526813301f40198239074e1b4c363853d01b602647f483d512cd036e019810d01970a744f840b19d4a08e204cc033145101f60198047124100ce01984cf00fa0c2c150803300fa286c34389f880fb0a7c14d803305b901ee4a18a2c80df12cc03d40339d4a02640378033008e02c406d80cb013617840e38143048a08c4009807d07ba3adc6b083c901bd01f604d859b0066108c04c85e1130229e455f807d1481036e058809900de00cc023891b05f2032c2f088f3038e050c49b852d0416243a065c09900de005401940b180de00cc04c80b1002a026c2cd84230bc229ac4b98abb00fa050c5184015808e133c00a8154816301bc0238928813301bc1df803280f711040eb406f853e00ce0198047099e01ec20585e100de05946fd808b0a460c5404d859b0a4213dc03e8525046d01be75284b300f6133c20580330bc2148c248808b00de26541928329094e0f740e2835313c901be03d84cf081600cc2f085230136166c04580470a5a14847f486c50df601bc54a8af303660be4359820680df12cc03d808b099e102c01985e10a461a3c22480cf03ae2b840fc847c80673a94267807b081601bc13e8fcd0a3612bc08884f90116011c04c8165062a02c45798a9505a200ca058c4f90116133c20582550d1e148453582d902060ca204cc06f00f613e404584cf081602644ca832907ba12340588af3152a10ec0e840b18d1e11240f68a6a8133026403d80470a5a133c205806f05e612bc27c8af3003a0f8c27b4099899e01ec205806f1f9a13e4045868f0302148425d8a6b15760b6436b80a706060ca437f81210252166c34d406f80f601ba045c047025501f617f8fe90d8a1bec359812880f704fc14d89a5051201ec023829b062a01f407d8ace80fb06044fa407b9d4a01ec04c807d07aa253a03ec07d00f602c404c808b07aa266a045c0470112060404584b505ad022e4b2898f12ba096416c84ab130101f67528dfb00f602c404c83d5055a253c4b28489094e12ac0a9823503d901ee75280b101320a2415684a7095601ec4dc89d5031e272a03dc4910232011c25b807b00fa0c3408f86c51ce60e9c5418a7b09a20d44538407d808e13bc7f4807d0d8a12a4137407d896e01dc0eb8163092501ee03e82e7023201f403d82a9045a2a2203ec4b700fa022c0ca81c50d8e1d5c1d2844108922a0a058c099008e02c41ea88f28163026402382ad094e02c44a08dfb128e011c061c93d031e248a058c047128e011c067893c8133011c22d841901620c5425b8ea504d60e9c04c86d30d8e011c22d8491123e030c08f81c5091e0f7c03982b7057e139458c40c39ce61d5436986c7008e116c12a8491074a071448f84470892123c15b81cd09ca2c72058c41909c614cc023845b074e029c18186d70dfe15040944099828e14da03ec0c51eb601f2045ca7b019e29ca03ec2db026e074c48f8a3a80df011c768406785a2240a023c14d099e01f4185804700fa01bc3478b331bf613dc267840b00ce265429082d305ee04f427c838701862a5451a80a1019606cc0df871880cf01f4037808b008e01f4267840b028a148c037868f166604f427c8329091a13140638099094e100405f8183036e019c1364099896e2c9c48f86c70eae0d440d08b03067e134a023c04700de01f4045c09f01071494040404780de01f45738dfb098a133c20581450106148c27b818f15c2129c20081830192199c2ec8047022d020e579807d877e02c4092868701b6020c3a780f70376131c0c4813d0936076c58d8b2b0aea13ec28184b700fa05ac2764083877e04bc25585bd04aa036c09286870162194c0a281db09220fbc1c1835d098602641a8840d165603d42338083123e022c79c86c90b060cc439b83b308360ff421f412f81b6049434380b1077e2c6c09e84fb028a076c09783b5165504be25b835108fe05dc583412581620efc09280db076e2b6455080f7098e062409e849b12e62b842ba850300fa270c0b584cc824b02c41df8653024a16f4255838306ba130c20680830116160c1d9843f06b604ba092c0db028a02c412a83bf12e604f44e1835106ce0ed40fa40db81620efc10e82b901e20abc3068285040a11ec2ee8666816301bc20f83bf0162036c0e38b1081b7036c7528a8881b705144c780db0286292a06dc2f9050d02c6573806f899e065c037814d061501be0a6819700de0a643a78aa080df065c04981250bbe04f427d806f01620a3c09c8093094e2bdc56a8abb060e111c08085ff03320ff4214406f832e04e40cb806f024a024c1cc8783056604f427d8503028a076c56c83550d8a39cc1f48abb01b627e2092c145032e076c09e84fb04221a1c595812515a60a2c50d421195c219ec1478aba83eb0e2456a41db933e1a1c4b941979d4a01ba04fc09f1541052e0ed8aa082272b843478b2680df0534037410d95661a2455a40fb8302285a037c113028a)))) (q (q (ReplayFast.packedGroup 6 0x2444a080ad128e015c7ef860d029223cc05580b3129201c479f893c8167020410e82af0572128407880c91d3d02b6048894112520234040806f11e61a2c4a48dfb017e030a048c081098224a4046806f11e602444a3868b0302033c4a48923127a0384100822f0c3a185c05585a702be109c04e831a8157243c49482fb01560202048c06f11e60204260808d00ae248c381867b0bf224f433b80db055e246c3c1810f0c9e2522046c08d015a252c0488046815b02b44a3808102a224a405a8081008e054449482fb029223cc05980ad128e1284176834d1d3e17ac2ed8327127a248c15589410192243c055c52d041602aa064c0c7086d02d63458948816702cc046c08d125102ce0408047015e2524056868b128d02be250833a815b0a6402340ab82e224da048c0810d021a144a48a0b128d02360a88080810b054456c4071863a13ac345868115a62b3c0f983ac80cb382472282031b55010e69d8d0d040633ca020c3e500ee261201cc37f00ca3fe2012c2131d95005600a8025029a05140654025812e0a6400bc2930815005604b814d002e083400a4017829a00e404b801706a20444021802501c607ac0468fd5008201c428d851d08560d740554025898601c4074808506b60d740128409012210fc22c809f0a260c8a021c0970072005c0a680d703d602347ea820f00861474020c1f11bc60abc38380ac802f0d4400b8003028a130c01c8071012e3aec0888041013e0d741e080e302e60094162824f08123f5423d80ef056207540574041835614640f34017800600440ba817902de010400b835103ce027c0884017802e05340a284c30072025c1f9835b0782158c0578f3f08f607fc326840a815f3664258842b0b6e191c2f740ab81ce00940f582e5008502a61e08486812310247ea80ef056207a2046c2b10afd00e604880af015605140a680cb098600e41ad808d058e0fbc0d88473011a02a41dc4039829a025c20580af028a0234055814d0196195c16384070072181c23d4091815e02ac046814507de0d440a680e9016a0242057c295025102b604b83ca815708f411f8097058502a60ec82908123025c04880ad022a0f2a048c0af042e037404b80a1028602a404883ca815304f409c80b302460c0c04b8145025602341f783b90b1a161c05480c90da502a6050890709b2044c09d826907a60e4a048c143027a04e41c3812306060514095808d012e0e0c2648655015207ac28e80ab075e032436984d902761034203816701210326363891f08160a6409a40a9828a07641a880cb02da04b2023c04701ee26ca023c103154204bc0ae8aab01522acc0b18ab5008e2aa407d80bf8802128432984bd069e02fc0c184870ade032413481cf0a7e098a023c12f02c62ad4250815d155612f40ab892101ea259c0818aa105aa0bec24a84d707ae05ac52e8227014e0c7c3be871b14521b1c4ca804682d7040c054816b1d4a2ada0b5cab30d0a2a820b1c0a91566040c3458aa0815304bc0ae8aab02062a840b18a2902d62adc1ad80df015105ae0ae8aab034e04ba0b1c1571242040c55082fb01ea259c0978171154a1c84363871b035105760818aa102ba2adc0b183e9153a1a141478ab282c7040c5508157124203d44b386d30d8e1c845528171025d057625c81571242040c55080f512ce04bc260815d0da61b1c3908aa51ee603d44b386d30d8e1c8455283ed025d05760ab8921018a14ea0abc14f025d02a63408ab4802b00540544097802a025a0aac0151521054e00a84548297005422b4147802a11720a1c01515bd04fe00a8a7e827700545724139802a26f209ac015153d04be00a8aac825b00544fb412b802a25c2094c0151421049600a8a86824700545344121802a2a3a08bc0151625044e00a8af082230054580410d802a24c2081c01502a22ab207dc685156d03de00a8141155903d600a8149155902664ce868b1335024e04c808b8126022a06fc4a104bd036e18b86f48197005457580b5802a053c04b8b3b002a032c0a78097016a04f44c98b2f155a273c06d811d1591036e00a864f09d6043c3818b21151a17e418b89d30cee057416440cb802a053c0ab40b5816a053c20540b5802a053c04b408381062bca058c3ab1f3d027e09a813b013e117c1b48e40813f0dd44cc409b9fce16e204ccb4315e61a045a240938d1619f457b408b968e1a1457a408384522952040c0151289018e1b1806280fb1a044ec4073844e0be42cc86ee80df0524036c01502f5014e00a806c808f1c8455240398706173a019c46105ad006e2d8831700a50056019801500fa006c27d80b50071006e00d8299002a00cc04c401b802a01f401984f90a4a00e200ac07d0066011c2678127002a024c185801b059a1d3a00dc033002a01f455084cf0616024c07b80ca802b005400d8047024e01f426782cd002a006c03e84cf052e0b0a00ac07d0066052c00d81270029006e03e8033099e022c205809f05da006c1ee8525065208e40408995095614841f184f7077a064a00dc4cf00fa102c019809f098e011c0378329091a006c17d81130106148c141807309ee14840968314810701f4045803300f20744041401b80fa01bc194848d099e102c019809f098e011c045809b00e6036c00d870903da02c2039c4cf00fa102c019809f04fa176c7e681110652) (q (ReplayFast.packedGroup 6 0x8644b1806b1a2a044c04b812503c629d201cc3c51306004413c83c700ae030c4b18d9f1c42387c701856b0071030e02b83c5078e030c02b89830022192400b83c5078e078c24e83f51e5a0e5c081406982160f1c031804900560d741e083c500d2015c07680f90c96047e4ee801681f30f1402b83c7018503b61e283c701da030e7a085671b3e38840d282190186380a076c43102b21924325801703c6361c7108e1f1c4a388c2b5866f0a1603b2034c0f900d234545848d87020b05f400b40f99a3e33bc5b38b6309860e7406580f90432342c10181550242192c31340f9834a1b0c79f4069886201a467c40ed8a5e0faa035cd1f00d633ba034ccef1a3a2d845b2806919f901ae10c8d0b04062a0c09f864b1eda189c5424069882600ec2858159009a03b40a587450e863a7435d83f702660cf479480f900d201ac1d88105072a095c12d811f06021b32085c0750a2e042c4c1801101e20d2a085c075002e036425e8f731b0d01d603a81170212345203acd1700ae3862031c5130a72042a024c62f0a7201247bc8f3100c6015c31f8e22809314e4317802b034a012468580751a2a042401d85111a2e0f1c677855f0a26145468e8d21000e0f1468f400782b214c4027856b0dd61bcc0038fa080eb18bc7a040638c7e3482024c0570c5e18fc31c8f411c46389428a83348073013c298820304f500ae6f28d01005618bc01c8111022e015c6f380051bc22c241e3843d1ef2355c6cb8de900521a8473c81a5009e377201cc0391a0201246e640398072379c01581411a0237941bd8de1005e018c35387470272104c6e0403980561524321402b9a0237340248de51b8200ac076812f0222045c02b8de7000a378458483c70a2e355c6cb8069017600e42b281a500ea056c6ee40399a02379409781111bce015c6f08117000a2c246ab83c71b2e02ec6e08dcd1bda3d8409a81a5007209c46ee41359a02379409781111bce015c7bf8de0825f37346e08d01005601246f2812f06f637842098143026904be6808dc1005637340248de700c63ccc09741438e921aac031412f8ed204ba0a0c6431bca04542188143028234020a1cf611b9905066e6804906f6378429c8de51b82104c0a081431bd60cdc39387470c7e04d20a1c6491d9105066f2828b07c23c946f5413d87e2005a09dc4a1012504e61b18152826b0d8c0a3412f86c6155202bc36d00ad04b61b7805682570dac02b405b80b6015a094c3db00ad048e2288056823b0da402b411786e6015a08ac44b00ad044e221805682230ddc02b410f86ea015a03dc37100ad01061f28040809f013c03d409582ca0254153410d834e005a084c36500ad00561218015048d040e0b28fd3054d03ee303847081ef11bc23b80f589ae005a075c49f002d038e25f801681bb07942ca40418082291a04fc09f0702015a001c0031d7607641d188ee81b70f146a040978666015e02b8ad502a2053404b4057802e05c400b80dd01d201c406d8abd0102038c02b8b030d162c12071c0e3002e03ac0708b0681d703a407b831d01d629bc0e18a3881b70b5417b80db044e0c7c38d86c70e42020206dc0f714dd015e07880ef12f603dc00b80f500ae2af4074831d01d629bc49980810e421b1c38d80671546282c06d40f79d4a03d60718b0681e305c400b40ef8292005a071c0e301dd02764ee835b013903be3428b0281d3053c00b40d7868e253406b40cd9c361d34066827f1c59039e2508f6d1d3e174c159847881c70a844ff40dd829225ea06dc141029205c44bd814f0102271403887210d8a39cc37781a7054d035e2ee8f6c817b004c05e409780a6043200dc1b50035024602380d716861734593401780da025c06d8091002e011a048c09701220a6c205409184aa02440a682a281b70a84094409180a601c404b814d0121035e2e385cb1651033e04089e30af22862020c1c100820892059c653016501ee29886e880ef3adc03d807712dd032e24e8fb48193089c3428a988187080c54a40458cce3a7c0228468811f0bbc04740b5828204f403640b38caa024a057c2af0e5502ae2508546812304741e5407d80fa275a046c9d5010b1a2c4eb4015829e0052040c1170166053c0428b110156045c040804715b22c5c3428b1b011a2afc0488b0d0d160aac58c89c706320772046c1170102011c18981dd011902160388ad901562c5c0618b17022e0204023814913022b641418091161a12543458b1909420bb40bf80af02820d3474f83d70bb6271c53c80a7044e1df40648a40810309540408085022d02060238117029e02040558b168103020458881170282271c03882d10d0a01cc58d8ea514f1020608b8081016a02ac58b8117063a05244c082d105f60c7c38d86c7123e2c3404883d101871a1458d40b581562c5c08b80710452089c5208a79016a2c6c18b8273011902d63428b168167054408b40ad829e01c2055c2a1140d024656c8abf162e0244023868b1632045c0a089c70d0a060458d80bf1621024656c8b17098e02363458b18810305044e3407180e223ec0a0808080e302040a8892900e2252c0468685128d0236048894900de23cc038894b0ca224a417d808d01020a3c491855312820d5c49e86ad0b8202ac7e2890e8157092c0fe849504ca0424033409180e2252c340892880e324a404680810982) (ReplayFast.packedGroup 6 0x8202fc027078e0f141e080ad01c6004400180091c8e36b429c8059007602ec6b8809b000e03bc0098487003206e406f81a31306157407d802d8672001402f402987ce039a013c011004e049471e40278022000c00480f7004e032c6c38e53022e04e2013c04b1ca6045c72b40219bfe36f47308e131cc637240278e7b004d004600180091a5634fc5be851701e20d1c1a580b70022260c06680f51f69000e00480031a562df469c807b1a6600846a180ab0047018407183c11da5008669c807b1a6633fc0558ebb1a0e008467d4003825e043c08880e91c9e000c13c8e0f078e02ac1e28db71d76396c0378dfd06fa1bac37886e7005a3ccc33480290382004c6bc40038222043c7278cad0012033400180b7080202a2001c0cd0012000c6fe80b11af20f1c0558db700c2371c01480231cb904be2a4812e81eb0f0407a41678a6a01620b1c0871d3d057e07180f480ff01fc70e8e2b00ae346a0aece0d1cb2080c6da41598136152a00fc01f005d054e200815282af03ac07a41558a720162029c0e90491005e029801682a73dac00b4151871e005a04ec09d002d053e7e18016812b025400b40cb8196005a073c0e7002d035e06b8016829b3c8400b40bf817e005a0a5c18b002d037e06f801682930cbc00b4147864e005a0a2c34d002d0506184801682533db400b40d981b2005a079c3bb002d03b60bf801681c33f1400b40dd81c2005a066c4bd002d02de24e8016815b0fd400b40ab87da005a04dc4d5002d02462518016810f128400b407f80fe386c0968d1880ff04440958d1480fb0f14174406d80fa26fa035c38d002d01662b380050abd012e4c180111ea90116119819080831e3c0c24031802e03a40a8835b00da08ec147804b006201140498151016613541f680ef0986014c043824506ba0f141e083c700b201c46cc80a509b60444020405385e23f0c74f84370b6e11c2022c01702a203a4022805305160922029c06d002e0fb402284d500d601fc188828f1d5a0acc14182671f85011603f801700da0a3c26a835b09860a0c17883851d3e10fc30c84368063005c036828f02a202cc26a83ed01d208ec0358221012201140188092808b0a2c0294031862200c43ad81b505e20112048c221002e01b426a83ed01d20d6c0a884c30a5a00c403f82f11f863a7c21b85b7013501fe00b806d051e054411d80928083348c68f8ce10cde010203ac11100f6345a036c01702a2130c07684d680d7005c06c892f0c42005c200835d079a12740a880e909860f141e080b31b320a0c4ee8f6b016e3c5420b828b0392092402c4053809201c2025c28b0acd00f62b380050ad100e628f80dc803f04a4040400782a2005a002c5130a2a15640d681a5000e00141e3801f007200bc0608d0f1a8607dc69c863f078a086454a40398a32144c28a855900da012c05c80531eda00e46828d0913fa01aa01cc007003e00e40d2851509fa01fc0e586dd0dc239e43b88705007a0bac2be84e106be1974689403d803e00e40028007034a00f418e83c5045607ec27a406d803e001c060804a803f007c017c0e900e1007e00283c70a2614542ac801f19ee014c7b6850d00d633ca00fc039000a0f1c00385190a2614542ad8057005e014c09f8dbb1b3603cc32e81cb0dc21dc414d801f05d500e600283c7000e06940d685170a2614542ac801700720fd40368e431c160d046d6863f03ee0304146891c80db001400383c70ab2005c28a85130a2e00e47b6804b018236ac6d7865d00d718fc5a1404b800a00ee00b83f500e100e67b68d2d1a5619745a1863f1a4d001628c80ad0a2e00ec0028007034a144c01c8141002d00e671e8d251c0e03cc36e86e51cf23ccc8088e3f07a62bfc6d44007835a02b428b855b000e01d47134007878e0a6c00b83f50a3206b401581a50a2e144c28a855b0ab213f403580391c6238147168d191c3600bc01e806d1eda368c32e800707da2c72003c007078a38ba01ec55b07160fec00fc14101d20e2c0d281ad0ab60f1c1e2803d003e02ac00980cc807b050426a8141078e06940d683c504320f042ac855b016612fc07480970716146428b85130a2a052406683590026006414a84870382260c0d18391009602440a280571a2600f46a3414584321d346dd8d3d01822462025c02b007234647028e330096375a066c2190a32145c28982f50a5a00e40668d62828701a403841418282144c28a8f6c8283156c05685150ab23b9424e8141052a02420a0cd3500ae394209fccf500ae36da09dc09912e502b62ad85130a2e005c1eb89e1010204a40564139821e04946c38e56826b00441b04133825e34e4695812b1a7d04be0978e430222391a097c12d00ae395a092c11d022e390a01dc005109600ec69240ed9bf603b409d801681db184c23d406b80ea386c713811d1a31006e031822100d6006c024406b80d603b402941219ae633940888d748217015c0888d6e80d701ac11080c300c503e604b8d2681870f1c06140ed897e135c2508338818710bc146406b82a2014a034c48115e5018e7c589f8809309444fc4039809214e4031810b078e01a44c1827900220f0c1e083c5043200e46778d1f1a1633f4101806b0186048409286490866348a061cb6716c612741fa84870206100c2198d230c9218a41458a1280d733bc68f8d0b0406))) (q (q (ReplayFast.packedGroup 6 0x5a00ec0011335000e078800f0002013405882e5069201840408003168619742bc802714aa012c010899a803303c400f800f0002057c0488081013e3e7c090804b1335003e003801901b20f14079801901b20004200815501e202cc00e8431016e0f040658033056a041c049809d02c601e42ba80bb001e015c0888ba8803b0f04065819b02a500660788007000200a400c8ea50126131c00e822101060bc4012814f0b1617640b081ef00da2d140238553142e1674567401d80020074077899a803b000400c8ea515e6020405a803105aa1dbc0374019805203cc00f800100d203bc05a8019010201ec02f8af3005e014c54a4019800203cc00f80b5018a03bc05b815f00d2131c0ce8575005600744d889c9136a2544165806f13561b1c06e871b00ce006200ec00100560c3c06280ef00d212e40538a7b154e014c00e80991582037405d40a7800200ac06280ef00d2029c05d804b01ba25a400e896c814f12e4000802b061e03140778069002a026406e80530032007452f402b81de01a44e08081014e00aa062c0ef00d201b4579899b152a030e029802f0101010603d8081009601045a140c180ba0fa4532400d810e03b4035800c802f038c00b402f860a00ba020c041005d0126024802e80d301a401740bf865600ba02dc05b005d02560748094817b0324017407380e600ba041c083005d00ce0748032817703a418640af84a600ba053c345005d028e051802e814b0b7c0174099842a00ba047c483005d01fe07482a680f3038c0e44077864200ba038c0c5005d01be390802e80cb03a43c340638e0200ba02ec6ef005d016609b802e80af038c0cf4053814e00ba025c079005d004e074801280870354017403f81a200ba01ec0c1005d00de0748244806b089c017402b805e29b401580a706060782015c0e9005e050c0698a6c80470de4011400b860e002a012c08704110086048808e803703a403b8070801b038c04380bf021a3a94063803b0282005c006401581d2001c75282450a5a03bc0098ce11732358c32a813d002a04446af8d650046361c08f804a803303a41eb896d14ce050c4dd82c11249005607480130a5a09146b1805719c100060038015054200040a88338802b001c0008149010203a438a82a100e2006c015401182ba01940968042800b005403f8063005d00060748035051e0a840378007007e004405583c50002004c00c836109ce150c2f8855d000a077c072816306710006074803f078a00d414c828f0542001c1e3827900220004002805d067203a401a803f078e0f1400382a104f2004414782990002001403780ab00a60174010822101c21704015802480430e64150803c800b001c03f801b005d000607483c5078202ac0718007078e09e448a83a90042016415e82b5000a1e0c01b80cf0001016605b848702d2195419c402181d202ac1d48915078a001c1e38279084200840618053000a038405784dd042604d2010c007002a00bc00d8021014900fe07181570022027c01a803f075100d6150803480ab03a404c8070806b001c01a810d019a016201ac011051e03c405d835b01be0ed402980d701860032008c0e901e2001c32582a1002204a400180e301de192429c85630a3202f44c18055003200f433b86730ef202bc1e28035043502f615080f1000e192c00881290177043419c404b81e2012a05cc0b7125902b6071814b011502a6043815e813329641148af680f702644ba400d81d2003203ac007012501b64ea89bf0d0a276202fc08d137d017600a8317000900fe071814c806f38d40f5402b80e2001c14c828f01de27e402389f512aa0b443c5402181e21524015802116c601fc5b38023078a347c1e38cef0c9a0a3c4f580c31a16080c4f4402182220082015c0751a32043c713402180ba00dc010802a806f3464317828f006e10bc70d803f1c090086282805d0c5e0a3c323842f1bae38cc0108e0480bb34643178e3105320a3c2178dc51c0a00fc70d891500560974023405982960ce2028c13d04f1013604383a0807b001c19c403b807a059c2ae40358172090405e403185f60bf2016c007005303a40b2402799d635ec0888d7e804b254c4f689f30d5a2812010c52b0a9e3b9c02840118a2600942b180e100b90036122852d00fd0026004800d194e015c63c400d822204b4639400996ee2dc40958b68800b092410f80148007000c1988133004202b403880210a720f041e28059004e00a400385390042016401380b5015a03bc01683c500be0f1c67a8cff009a036c0018331002201b4053800504f2260c0818d0f003203fc080815b0a6233a40c6803501461bc2002c02d1a72002401083c1078a14e402c802700be2df467f80e3090e036c001835d08023664018800d0cde00141508562800b001428a8f831a86343c2088271158900b60138539004201641e383c5078202b400183310022038c004805700be00ec0778cad027e121c05d80071af2006400989830372037c203802c807700ec010405f8c921572013c09b0043000c0108d33021234e2010c00300ae0474727401181d602ac7b8400381e2000c0088cbd18fe145c08d40118022000c0048027015a0f041e3805f0046008406580b11b0e395c0ac8d7d1b9236f4731800d0176105431a864d127d008600480231d760f1c1e282790096) (ReplayFast.packedGroup 5 0x1400480f1000e007c005800f05f63a9404080af041600bc0298a24801f007c08c80130036003c7528037002a3582007cea5015d002e000800301660464009800f0036024c056800b0442012402a8ad9014a28c41aa86c51ce6241c01e80031216021c1458abb020217ec01483c11b3233b2005c0030232006c00f8af700ee0c1c040888b14620d5436286cb1ce61e4c38586b91216010c02d89f905162aec07e85fb0146002c378804f052a09d41258046801f0bec00780110102082c52c40118d0a000a007c0030d0a0152004c00502a2046400480f1002500261a8800100fe001c1708009020a020402c86c51ce60174049800f003229aa004c0f10b2d0016003801101e20014004801701022bd453580630d8a39cc02e835100fd005e0788005001d0046000800301e20014004801f000e02cc0088115024601fc007808115ea2b8453580d900a602fc11080a50171004600080f1000e007c00280090232049c040849900962bd403186c50d9639cc35c8731001e29ac0298071007e11941cd8155066204b401580651b69003e0008ea50125001600381510012046405480810096003c012858505e20044072803908b200040aa801700a201f40d78004802300040a78ce7002235b40aa802a80232e943298022801f000c012858505e20454091802d15c20d6c0e7400980220024178814501ba003c18e80c1001a0252008c0091d4a007400f8011006a030a00ec009001e0066752835100fe0174008c0030d162a5a007c6d30d8e01bc040400980060c74045800305aa0bec178800901021a14012814f01e61264025806f0aea16142c585d9003e1b1436586c7039e39cc398871b073e0c7c23280bd143612140b080a100890026001808701021a14012815f00d6012c0378b2b0aea0f5c3658097030d000e001802d0002001c57980010012003c05a808c801f00640558003000e003c09e8001009a02d44e5806d02263a9401d80111361002600c80ab00120202008c13d04f20f141e3801080130bec25c801d05aa002403786c50d8e39cc38d8485007a0c7a004c019015603bc1eb80070012003c09e804d0102008408980f8803b03bc00e401981520062010c00f00022c9a00cc003000201fc00380ef00f6024c0788ea5010202d402f80190d8a39cc02e8a948033012c0078001164e1c7c0318af88013000404980411d4a01a2001c351000205540778019013603c400c83c5000600240108013002e000401383c11b32157403a4027800e02ca00bc35b002d008607880810032000c00780010042009c04b8b268057042c0968d76804f338c0858d6c8043012c00e4017810e)) (q (ReplayFast.packedGroup 2 0x4055800880030014040804b00de1b1c38d800b137200140018001010a002406e80148017001416a800105ee0c7c752808e80030014003800100d900260038005000202a402f4005800603bc0028007001625cc342899f001a3a94016896500a601cc15282cf02620022005c001027500260a38088800b) (ReplayFast.packedGroup 0 0x16a001400389bf000a0004077894e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26593 : (runProg 6 (evenMask 217) (s26593,get4 s26593 0) p26593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s26593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4206,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1165,(R Z5379 u20 20),Z1165,Z1165⟩,⟨(R u109 Z2110 109),(R Z6238 u75 75),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3020,Z7559,Z3020,Z3020⟩⟩,⟨⟨Z276,Z4510,Z276,Z276⟩,⟨(R u92 Z1395 92),(R (R Z5568 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2324 109),Z6554,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3268 64)⟩,⟨⟨Z531,(R Z4786 u20 20),Z531,Z531⟩,⟨(R u29 Z1565 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),(R Z6794 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩,⟨⟨Z933,(R (R Z5161 u56 56) u120 120),Z933,Z933⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6016 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2760 u56 56),Z7029,(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4303 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,Z5422,Z1201,Z1201⟩,⟨Z2170,Z6378,Z2170,Z2170⟩,⟨Z3045,Z7648,Z3045,Z3045⟩⟩,⟨⟨Z300,Z4599,Z300,Z300⟩,⟨(R u92 (R u76 Z1459 76) 92),(R (R Z5604 u56 56) u120 120),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u109 Z2358 109),Z6620,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨Z696,(R (R Z4834 u56 56) u120 120),Z696,Z696⟩,⟨(R u80 Z1640 80),(R (R Z5843 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2556 113),(R Z6826 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3632⟩,⟨⟨(R u92 Z1020 92),(R Z5194 u20 20),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1950,Z6064,Z1950,Z1950⟩,⟨(R (R Z2811 u39 39) u56 56),Z7110,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩,(R Z3986 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4375,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1248,(R (R Z5477 u56 56) u120 120),Z1248,Z1248⟩,⟨Z2243,Z6432,Z2243,Z2243⟩,⟨Z3066,(R Z7748 u108 108),Z3066,Z3066⟩⟩,⟨⟨Z359,Z4670,Z359,Z359⟩,⟨(R u93 Z1493 93),Z5677,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6660,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4890 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1751,Z5868,Z1751,Z1751⟩,⟨(R u113 Z2614 113),(R Z6874 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3724⟩,⟨⟨Z1095,Z5265,Z1095,Z1095⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6120,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2946,(R Z7203 u74 74),Z2946,Z2946⟩,(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4454 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1330 u28 28),Z5526,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2299 45),Z6476,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3201,Z7833,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4718 u56 56) u120 120),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1510 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2495 49),(R Z6719 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5101,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5981 u68 68),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2676 u120 120),Z6974,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3774⟩,⟨⟨Z1137,(R Z5321 u20 20),Z1137,Z1137⟩,⟨(R (R Z2051 u39 39) u56 56),Z6164,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2985,Z7502,Z2985,Z2985⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4234,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1175,(R Z5402 u20 20),Z1175,Z1175⟩,⟨(R u109 Z2122 109),(R Z6256 u75 75),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3029,(R Z7590 u108 108),Z3029,Z3029⟩⟩,⟨⟨Z287,Z4534,Z287,Z287⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5573 u56 56) u120 120),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2329,Z6562,Z2329,Z2329⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4795 u20 20) u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1580 93),Z5786,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R Z6803 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3566⟩,⟨⟨(R Z959 u20 20),Z5173,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6024 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2777,(R Z7056 u75 75),Z2777,Z2777⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4318,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1215,(R (R Z5439 u56 56) u120 120),Z1215,Z1215⟩,⟨(R (R Z2185 u74 74) u108 108),Z6394,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3049,Z7661,Z3049,Z3049⟩⟩,⟨⟨Z321,Z4610,Z321,Z321⟩,⟨(R u29 Z1476 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),(R Z6632 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3357⟩,⟨⟨Z741,(R (R Z4855 u56 56) u120 120),Z741,Z741⟩,⟨(R u92 (R u80 Z1649 80) 92),(R (R Z5848 u56 56) u120 120),(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u49 Z2576 49),(R Z6842 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩,⟨⟨Z1028,(R (R Z5218 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1962,Z6078,Z1962,Z1962⟩,⟨(R u103 Z2829 103),Z7129,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4394,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1253 u120 120),(R (R Z5490 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2248,Z6440,Z2248,Z2248⟩,⟨(R u92 Z3087 92),Z7760,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z366,Z4683,Z366,Z366⟩,⟨(R u93 Z1497 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6676,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4899 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1760 u97 97),Z5915,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2628,Z6889,Z2628,Z2628⟩,Z3732⟩,⟨⟨Z1107,Z5282,Z1107,Z1107⟩,⟨(R u103 Z2013 103),Z6138,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2961,(R Z7278 u74 74),Z2961,Z2961⟩,Z4043⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1348 92),Z5537,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2312 45),Z6484,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3208 u128 128),Z7846,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z402 u68 68),Z4726,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u93 Z1531 93),Z5740,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z6726 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨(R Z906 u20 20),Z5124,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1831,(R Z5990 u68 68),Z1831,Z1831⟩,⟨(R Z2680 u120 120),Z6979,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3799⟩,⟨⟨Z1143,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1143,Z1143⟩,⟨(R Z2056 u56 56),(R Z6186 u74 74),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2990,Z7508,Z2990,Z2990⟩,Z4171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4246,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1184,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1184,Z1184⟩,⟨Z2150,(R Z6280 u75 75),Z2150,Z2150⟩,⟨Z3033,(R Z7614 u108 108),Z3033,Z3033⟩⟩,⟨⟨Z292,Z4542,Z292,Z292⟩,⟨(R u92 Z1450 92),Z5579,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2333 45),(R Z6604 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3317⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4810,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R Z6814 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨Z969,Z5180,Z969,Z969⟩,⟨Z1937,(R Z6038 u75 75),Z1937,Z1937⟩,⟨(R Z2781 u120 120),(R Z7062 u75 75),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4350,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5460 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,⟨(R u64 Z3053 64),(R Z7670 u108 108),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u103 Z335 103),Z4619,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1485 93),Z5645,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2381,(R Z6640 u108 108),Z2381,Z2381⟩,Z3382⟩,⟨⟨Z750,Z4863,Z750,Z750⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R Z6857 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩,⟨⟨Z1042,Z5232,Z1042,Z1042⟩,⟨Z1968,Z6086,Z1968,Z1968⟩,⟨(R u103 Z2833 103),(R Z7145 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4406 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),Z5500,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2256,Z6456,Z2256,Z2256⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7800 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4695 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u64 Z2452 64),Z6682,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5070,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5958 u68 68),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6905 u74 74),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3741⟩,⟨⟨Z1116,Z5305,Z1116,Z1116⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6148,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2972,(R Z7324 u75 75),Z2972,Z2972⟩,(R Z4126 u20 20)⟩⟩,⟨⟨⟨Z244,Z4478,Z244,Z244⟩,⟨Z1380,Z5548,Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z6540,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3237⟩,⟨⟨Z465,Z4758,Z465,Z465⟩,⟨(R u93 Z1535 93),Z5746,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R Z6740 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩,⟨⟨Z923,Z5143,Z923,Z923⟩,⟨Z1835,(R (R Z6002 u68 68) u108 108),Z1835,Z1835⟩,⟨(R u113 Z2719 113),Z6996,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3813⟩,⟨⟨Z1147,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1147,Z1147⟩,⟨(R u103 Z2061 103),(R Z6202 u74 74),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2995,(R Z7539 u108 108),Z2995,Z2995⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4278 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1197,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1197,Z1197⟩,⟨Z2157,Z6362,Z2157,Z2157⟩,⟨Z3041,Z7644,Z3041,Z3041⟩⟩,⟨⟨Z296,Z4551,Z296,Z296⟩,⟨(R u92 (R u76 Z1455 76) 92),(R (R Z5583 u56 56) u120 120),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u45 Z2338 45),Z6612,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3325⟩,⟨⟨Z671,Z4819,Z671,Z671⟩,⟨(R u93 Z1595 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),(R (R Z6822 u68 68) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z988,Z5186,Z988,Z988⟩,⟨Z1945,Z6054,Z1945,Z1945⟩,⟨(R Z2786 u120 120),Z7087,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z3911 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4362,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1233,(R (R Z5469 u56 56) u120 120),Z1233,Z1233⟩,⟨Z2212,(R Z6424 u108 108),Z2212,Z2212⟩,⟨(R u64 Z3058 64),(R Z7741 u108 108),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z353,(R (R Z4659 u56 56) u120 120),Z353,Z353⟩,⟨(R u93 Z1489 93),Z5658,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R Z6648 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3395⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4873,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1735,(R (R Z5863 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z6864 u68 68) u108 108),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3715⟩,⟨⟨(R u93 Z1077 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,(R Z6102 u74 74),Z1973,Z1973⟩,⟨(R u113 Z2927 113),(R Z7154 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4027⟩⟩,⟨⟨⟨Z148,Z4418,Z148,Z148⟩,⟨Z1316,(R (R Z5505 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2266 u12 12),(R Z6468 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7819 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z382,(R (R Z4710 u56 56) u120 120),Z382,Z382⟩,⟨(R u29 Z1505 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6692,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5093,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u99 Z1800 99),(R (R Z5966 u68 68) u75 75),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2669,Z6951,Z2669,Z2669⟩,Z3761⟩,⟨⟨Z1132,(R (R Z5309 u56 56) u120 120),Z1132,Z1132⟩,⟨Z2041,Z6156,Z2041,Z2041⟩,⟨Z2978,(R (R Z7381 u75 75) u108 108),Z2978,Z2978⟩,Z4138⟩⟩,⟨⟨⟨Z262,Z4502,Z262,Z262⟩,⟨(R u92 Z1388 92),(R (R Z5555 u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2320 109),Z6546,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z481 u12 12),Z4774,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1555 29),Z5750,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R (R Z6752 u68 68) u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩,⟨⟨Z928,Z5152,Z928,Z928⟩,⟨(R u99 Z1845 99),(R Z6008 u68 68),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2754,(R Z7017 u108 108),Z2754,Z2754⟩,Z3823⟩,⟨⟨Z1155,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1155,Z1155⟩,⟨Z2069,(R Z6216 u74 74),Z2069,Z2069⟩,⟨Z2999,Z7543,Z2999,Z2999⟩,(R Z4190 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4210,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,(R Z5380 u20 20),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R Z6242 u75 75),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3023,Z7568,Z3023,Z3023⟩⟩,⟨⟨Z277,Z4511,Z277,Z277⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5569,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2325 109),Z6556,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z533 u12 12),(R Z4789 u20 20),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1567 29),(R (R Z5783 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6798 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3546⟩,⟨⟨Z934,Z5162,Z934,Z934⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6018 u68 68),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2768,(R (R Z7037 u74 74) u75 75),Z2768,Z2768⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4310 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,Z5426,Z1203,Z1203⟩,⟨Z2179,Z6382,Z2179,Z2179⟩,⟨Z3046,Z7649,Z3046,Z3046⟩⟩,⟨⟨Z302,Z4602,Z302,Z302⟩,⟨(R u92 Z1461 92),(R (R Z5613 u56 56) u120 120),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u109 Z2359 109),Z6622,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3352⟩,⟨⟨(R u80 Z712 80),(R (R Z4845 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u92 Z1643 92),Z5845,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2557 113),(R Z6827 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩,⟨⟨Z1022,(R Z5203 u20 20),Z1022,Z1022⟩,⟨Z1951,Z6070,Z1951,Z1951⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z7111 u108 108),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩,Z3990⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4382,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1249 u120 120),Z5478,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2244,Z6434,Z2244,Z2244⟩,⟨(R u64 Z3069 64),(R Z7749 u108 108),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z360,Z4674,Z360,Z360⟩,⟨(R u93 Z1494 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6664,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3430⟩,⟨⟨(R u80 Z811 80),Z4893,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1756,(R (R Z5869 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6875 u68 68),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3725⟩,⟨⟨Z1096,Z5267,Z1096,Z1096⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6122,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2949,(R Z7207 u74 74),Z2949,Z2949⟩,Z4038⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4455 u56 56) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u92 Z1335 92),Z5527,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2300 45),Z6478,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3205 u128 128),Z7834,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4719 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1528 93),Z5735,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),(R Z6721 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5110,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z5982 u68 68),Z1818,Z1818⟩,⟨(R Z2677 u120 120),(R Z6975 u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3793⟩,⟨⟨Z1138,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1138,Z1138⟩,⟨(R Z2052 u39 39),(R Z6178 u74 74),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2986,Z7504,Z2986,Z2986⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4238 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1179,(R Z5403 u20 20),Z1179,Z1179⟩,⟨(R Z2133 u97 97),(R Z6262 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3030,Z7592,Z3030,Z3030⟩⟩,⟨⟨Z288,(R (R Z4537 u56 56) u120 120),Z288,Z288⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5574,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u45 Z2330 45),Z6564,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3277 64)⟩,⟨⟨Z618,Z4803,Z618,Z618⟩,⟨(R u93 Z1581 93),Z5797,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R Z6806 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3572⟩,⟨⟨(R Z960 u20 20),Z5175,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨Z2778,(R Z7058 u75 75),Z2778,Z2778⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5450 u56 56) u120 120),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R (R Z2186 u74 74) u108 108),Z6402,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3050,(R Z7667 u108 108),Z3050,Z3050⟩⟩,⟨⟨(R Z323 u39 39),Z4611,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1477 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R Z6634 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3359⟩,⟨⟨(R Z745 u16 16),Z4859,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5849 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6843 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3641⟩,⟨⟨(R u92 Z1030 92),Z5219,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1963,Z6080,Z1963,Z1963⟩,⟨(R u103 Z2830 103),(R Z7130 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4003⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4395,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2250,Z6442,Z2250,Z2250⟩,⟨(R u92 Z3093 92),Z7761,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z369,Z4687,Z369,Z369⟩,⟨(R u93 Z1498 93),Z5700,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6678,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3455⟩,⟨⟨(R u80 Z818 80),(R (R Z4900 u56 56) u120 120),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R Z1761 u97 97),Z5935,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2642,Z6893,Z2642,Z2642⟩,Z3733⟩,⟨⟨Z1108,(R (R Z5294 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6140,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2962,(R Z7285 u74 74),Z2962,Z2962⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4466,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1358 u74 74),(R (R Z5538 u56 56) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2313 109),Z6486,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,Z7849,Z3209,Z3209⟩⟩,⟨⟨Z406,Z4730,Z406,Z406⟩,⟨(R u93 Z1532 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z6728 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩,⟨⟨(R Z907 u20 20),(R (R Z5134 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1832,(R Z5992 u68 68),Z1832,Z1832⟩,⟨(R u49 Z2682 49),Z6980,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3800⟩,⟨⟨Z1144,(R Z5339 u20 20),Z1144,Z1144⟩,⟨(R u103 Z2057 103),(R Z6188 u74 74),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2991,Z7509,Z2991,Z2991⟩,(R (R Z4174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4250,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1193,(R Z5409 u20 20),Z1193,Z1193⟩,⟨Z2151,(R Z6286 u75 75),Z2151,Z2151⟩,⟨Z3035,Z7618,Z3035,Z3035⟩⟩,⟨⟨Z293,Z4546,Z293,Z293⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5580,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2334 45),Z6606,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3319⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4812,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1592 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z6815 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3594⟩,⟨⟨Z984,(R (R Z5183 u56 56) u120 120),Z984,Z984⟩,⟨Z1940,Z6046,Z1940,Z1940⟩,⟨(R Z2782 u120 120),(R Z7064 u75 75),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4354 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1228,Z5462,Z1228,Z1228⟩,⟨Z2199,Z6418,Z2199,Z2199⟩,⟨Z3054,(R Z7671 u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u103 Z336 103),Z4651,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1486 93),(R (R Z5647 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R Z6642 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3385⟩,⟨⟨(R u80 Z758 80),(R (R Z4864 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1723,(R (R Z5857 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z6858 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3679⟩,⟨⟨(R u29 Z1044 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,Z6088,Z1969,Z1969⟩,⟨(R Z2835 u120 120),Z7146,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4011⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4410,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,Z5502,Z1304,Z1304⟩,⟨Z2259,Z6462,Z2259,Z2259⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7803,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z377 u16 16),Z4698,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2457 u16 16),Z6683,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3462⟩,⟨⟨(R u80 Z823 80),(R Z5079 u20 20),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5960 u68 68),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R Z2652 u20 20),(R Z6911 u74 74),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3756⟩,⟨⟨Z1119,Z5306,Z1119,Z1119⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6150,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2973,(R Z7333 u75 75),Z2973,Z2973⟩,Z4130⟩⟩,⟨⟨⟨Z247,Z4486,Z247,Z247⟩,⟨(R Z1381 u28 28),Z5552,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2317 109),(R Z6542 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z466,(R (R Z4764 u56 56) u120 120),Z466,Z466⟩,⟨(R u93 Z1536 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),(R (R Z6741 u68 68) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506⟩,⟨⟨Z924,(R (R Z5144 u56 56) u120 120),Z924,Z924⟩,⟨Z1836,(R (R Z6003 u68 68) u108 108),Z1836,Z1836⟩,⟨Z2731,(R Z7009 u108 108),Z2731,Z2731⟩,Z3816⟩,⟨⟨Z1148,(R Z5354 u20 20),Z1148,Z1148⟩,⟨(R u103 Z2063 103),(R Z6204 u74 74),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2996,Z7540,Z2996,Z2996⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4286 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1198,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1198,Z1198⟩,⟨Z2158,Z6370,Z2158,Z2158⟩,⟨Z3042,(R Z7645 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z297,(R (R Z4574 u56 56) u120 120),Z297,Z297⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5585,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2339 45),Z6614,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3328⟩,⟨⟨(R Z692 u16 16),(R (R Z4822 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1604,(R (R Z5813 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2553 113),(R Z6823 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z1016,(R (R Z5187 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1946,Z6055,Z1946,Z1946⟩,⟨Z2787,(R Z7088 u108 108),Z2787,Z2787⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4366,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1238,Z5474,Z1238,Z1238⟩,⟨(R u99 Z2229 99),Z6426,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3060,Z7742,Z3060,Z3060⟩⟩,⟨⟨Z354,Z4662,Z354,Z354⟩,⟨(R u93 Z1490 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z6654,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3413⟩,⟨⟨(R u80 Z805 80),Z4875,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1736,(R (R Z5864 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z6865 u68 68) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3716⟩,⟨⟨(R u93 Z1082 93),Z5255,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,(R Z6106 u75 75),Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R Z7155 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4030⟩⟩,⟨⟨⟨Z154,Z4426,Z154,Z154⟩,⟨Z1324,Z5512,Z1324,Z1324⟩,⟨(R Z2267 u12 12),Z6470,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3158,(R Z7823 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z383,(R (R Z4711 u56 56) u120 120),Z383,Z383⟩,⟨(R u29 Z1506 29),Z5722,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),Z6696,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5096,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5974 u68 68),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2670,(R Z6952 u108 108),Z2670,Z2670⟩,Z3763⟩,⟨⟨Z1133,Z5311,Z1133,Z1133⟩,⟨Z2043,Z6158,Z2043,Z2043⟩,⟨Z2979,(R Z7390 u75 75),Z2979,Z2979⟩,Z4142⟩⟩,⟨⟨⟨Z263,Z4503,Z263,Z263⟩,⟨(R u92 Z1390 92),Z5556,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2321 109),Z6548,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩,⟨⟨(R Z483 u12 12),(R (R Z4780 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6759 u68 68) u74 74),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3536⟩,⟨⟨Z930,(R (R Z5153 u56 56) u120 120),Z930,Z930⟩,⟨(R u99 Z1847 99),(R Z6010 u68 68),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2756 u56 56),(R Z7019 u108 108),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3825⟩,⟨⟨Z1158,(R Z5373 u20 20),Z1158,Z1158⟩,⟨(R Z2082 u120 120),(R Z6218 u74 74),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3006,Z7544,Z3006,Z3006⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4218,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1169,(R Z5383 u20 20),Z1169,Z1169⟩,⟨(R u109 Z2116 109),(R Z6246 u75 75),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3026,(R Z7571 u108 108),Z3026,Z3026⟩⟩,⟨⟨Z285,Z4526,Z285,Z285⟩,⟨(R u92 Z1443 92),Z5570,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2326 109),Z6558,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z534 u12 12),(R Z4790 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1568 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R (R Z6799 u68 68) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩,⟨⟨(R Z957 u20 20),Z5164,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z1905 109),(R Z6020 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R Z7041 u74 74),Z2769,Z2769⟩,Z3855⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4311 u20 20),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1204,(R (R Z5427 u56 56) u120 120),Z1204,Z1204⟩,⟨(R Z2183 u108 108),Z6386,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3047,Z7650,Z3047,Z3047⟩⟩,⟨⟨Z305,(R (R Z4606 u56 56) u120 120),Z305,Z305⟩,⟨(R u29 Z1469 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),Z6624,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3353⟩,⟨⟨(R Z722 u74 74),Z4846,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5846,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2558 113),(R Z6840 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3635⟩,⟨⟨(R u92 Z1024 92),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1956,(R Z6074 u108 108),Z1956,Z1956⟩,⟨(R u103 Z2827 103),Z7112,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3994⟩⟩,⟨⟨⟨Z88,Z4386,Z88,Z88⟩,⟨(R Z1251 u120 120),Z5479,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2245,Z6436,Z2245,Z2245⟩,⟨Z3080,(R Z7750 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z363,(R (R Z4678 u56 56) u120 120),Z363,Z363⟩,⟨(R u93 Z1495 93),Z5692,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6666,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3451⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R (R Z4894 u56 56) u120 120),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1757,(R (R Z5870 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u113 Z2616 113),(R Z6876 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3726⟩,⟨⟨Z1101,(R (R Z5273 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6130,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2950,(R (R Z7231 u74 74) u108 108),Z2950,Z2950⟩,Z4039⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4458,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u92 Z1337 92),(R (R Z5528 u56 56) u120 120),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2303 45),Z6480,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3206 u128 128),Z7835,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z395,Z4722,Z395,Z395⟩,⟨(R u93 Z1529 93),Z5738,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R Z6723 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩,⟨⟨Z883,(R (R Z5111 u56 56) u120 120),Z883,Z883⟩,⟨Z1829,(R Z5983 u68 68),Z1829,Z1829⟩,⟨Z2678,Z6976,Z2678,Z2678⟩,Z3794⟩,⟨⟨Z1140,(R Z5330 u20 20),Z1140,Z1140⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6182 u74 74),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2988,(R Z7505 u108 108),Z2988,Z2988⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4239 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1180,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1180,Z1180⟩,⟨Z2136,(R Z6270 u75 75),Z2136,Z2136⟩,⟨Z3031,(R Z7612 u108 108),Z3031,Z3031⟩⟩,⟨⟨Z289,(R (R Z4538 u56 56) u120 120),Z289,Z289⟩,⟨(R u92 Z1448 92),(R (R Z5577 u56 56) u120 120),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2331 45),(R Z6602 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4804,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R (R Z6811 u68 68) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩,⟨⟨Z962,Z5176,Z962,Z962⟩,⟨Z1935,(R Z6034 u74 74),Z1935,Z1935⟩,⟨Z2779,(R Z7060 u75 75),Z2779,Z2779⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5455,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2187 u74 74),Z6404,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3051,(R Z7668 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u103 Z330 103),Z4615,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1483 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),(R Z6636 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3373⟩,⟨⟨(R Z747 u16 16),Z4861,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5850,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6845 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩,⟨⟨(R u92 Z1033 92),Z5230,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1966,Z6082,Z1966,Z1966⟩,⟨Z2831,Z7132,Z2831,Z2831⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4399,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z5496,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2253,Z6444,Z2253,Z2253⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7797 u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z372,Z4691,Z372,Z372⟩,⟨(R u93 Z1499 93),Z5701,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z6680,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5068,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1762 u97 97),(R Z5954 u68 68),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2649 u56 56),(R Z6894 u108 108),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3735⟩,⟨⟨Z1111,(R (R Z5299 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6142 u108 108),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2965,(R Z7308 u75 75),Z2965,Z2965⟩,Z4047⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4470,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1360,Z5539,Z1360,Z1360⟩,⟨(R u109 Z2314 109),Z6488,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3211⟩,⟨⟨(R u1 Z408 1),Z4731,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1533 93),Z5744,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R Z6729 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3501⟩,⟨⟨Z920,Z5135,Z920,Z920⟩,⟨Z1833,(R Z5998 u68 68),Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R Z6994 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3810⟩,⟨⟨Z1145,(R Z5343 u20 20),Z1145,Z1145⟩,⟨(R u103 Z2058 103),(R Z6194 u74 74),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2993,Z7510,Z2993,Z2993⟩,(R (R Z4175 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4254 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1195,(R Z5411 u20 20),Z1195,Z1195⟩,⟨Z2152,Z6350,Z2152,Z2152⟩,⟨Z3037,Z7625,Z3037,Z3037⟩⟩,⟨⟨Z294,Z4547,Z294,Z294⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5581 u56 56) u120 120),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2336 45),Z6608,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4816,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z5810,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),(R Z6819 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3595⟩,⟨⟨Z985,Z5184,Z985,Z985⟩,⟨Z1941,Z6050,Z1941,Z1941⟩,⟨(R Z2783 u120 120),(R Z7066 u75 75),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4358,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1229,Z5466,Z1229,Z1229⟩,⟨(R Z2210 u35 35),Z6420,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3055,Z7680,Z3055,Z3055⟩⟩,⟨⟨(R u103 Z346 103),Z4654,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1487 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R Z6644 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3392⟩,⟨⟨(R u80 Z759 80),Z4870,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1733,(R (R Z5858 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2602 113),(R Z6860 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3691⟩,⟨⟨(R u93 Z1070 93),Z5244,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,Z6090,Z1971,Z1971⟩,⟨(R u49 Z2895 49),(R Z7152 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4022⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4414,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1307,(R (R Z5503 u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2264 u12 12),Z6464,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7810,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z379 u16 16),Z4702,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2476 80),Z6684,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3463⟩,⟨⟨(R u80 Z827 80),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5962 u68 68) u74 74),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6920 u75 75),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3758⟩,⟨⟨Z1124,(R (R Z5307 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u103 Z2027 103),Z6152,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2975,(R Z7335 u75 75),Z2975,Z2975⟩,Z4134⟩⟩,⟨⟨⟨Z255,Z4494,Z255,Z255⟩,⟨(R Z1382 u28 28),Z5553,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2318 109),(R Z6543 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z478,Z4765,Z478,Z478⟩,⟨Z1553,(R (R Z5748 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2515 113),(R Z6743 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3527⟩,⟨⟨Z926,Z5145,Z926,Z926⟩,⟨Z1837,(R (R Z6004 u68 68) u108 108),Z1837,Z1837⟩,⟨Z2734,Z7010,Z2734,Z2734⟩,Z3818⟩,⟨⟨Z1149,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1149,Z1149⟩,⟨(R u103 Z2065 103),(R Z6210 u74 74),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2997,Z7541,Z2997,Z2997⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1199,Z5419,Z1199,Z1199⟩,⟨Z2159,Z6372,Z2159,Z2159⟩,⟨Z3043,Z7646,Z3043,Z3043⟩⟩,⟨⟨Z298,(R (R Z4575 u56 56) u120 120),Z298,Z298⟩,⟨(R u92 Z1457 92),(R (R Z5594 u56 56) u120 120),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2356 109),Z6616,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3333⟩,⟨⟨(R Z694 u16 16),Z4823,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,Z5814,Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R Z6824 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩,⟨⟨(R u92 Z1017 92),(R (R Z5188 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1947,Z6056,Z1947,Z1947⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z7100 u108 108),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,Z3979⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1239,Z5475,Z1239,Z1239⟩,⟨(R u99 Z2232 99),Z6428,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u64 Z3063 64),Z7743,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z356,Z4663,Z356,Z356⟩,⟨(R u93 Z1491 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6656,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4885 u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1737,(R (R Z5865 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2612 113),(R (R Z6866 u68 68) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3718⟩,⟨⟨(R u93 Z1083 93),Z5263,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z7158,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4031⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4434,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1327,(R (R Z5517 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2268 u12 12),Z6472,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 Z3169 64),(R Z7824 u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4714 u56 56) u120 120),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1507 29),Z5732,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),Z6704,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5098 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5978 u68 68),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2674,Z6959,Z2674,Z2674⟩,Z3767⟩,⟨⟨Z1134,(R Z5313 u20 20),Z1134,Z1134⟩,⟨Z2045,Z6160,Z2045,Z2045⟩,⟨Z2983,Z7489,Z2983,Z2983⟩,Z4146⟩⟩,⟨⟨⟨Z267,Z4506,Z267,Z267⟩,⟨(R u92 Z1391 92),Z5557,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2322 109),Z6550,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3265 64)⟩,⟨⟨Z524,(R Z4784 u20 20),Z524,Z524⟩,⟨(R u29 Z1557 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,(R (R Z6767 u68 68) u75 75),Z2522,Z2522⟩,Z3538⟩,⟨⟨Z931,Z5158,Z931,Z931⟩,⟨(R u99 Z1850 99),(R Z6012 u68 68),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2757 u56 56),Z7022,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3830⟩,⟨⟨Z1160,(R Z5375 u20 20),Z1160,Z1160⟩,⟨Z2083,(R Z6222 u74 74),Z2083,Z2083⟩,⟨Z3009,(R Z7547 u108 108),Z3009,Z3009⟩,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4226,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1172,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1172,Z1172⟩,⟨(R u109 Z2121 109),(R Z6254 u75 75),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3028,Z7589,Z3028,Z3028⟩⟩,⟨⟨Z286,Z4530,Z286,Z286⟩,⟨(R u92 Z1444 92),Z5572,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2328 109),Z6560,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z536 u12 12),(R Z4792 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1569 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),(R Z6801 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3550⟩,⟨⟨(R Z958 u20 20),Z5172,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6022 u68 68),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,(R Z7055 u75 75),Z2770,Z2770⟩,Z3857⟩⟩,⟨⟨⟨Z35,Z4314,Z35,Z35⟩,⟨Z1209,Z5434,Z1209,Z1209⟩,⟨(R (R Z2184 u74 74) u108 108),Z6390,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3048,(R Z7660 u108 108),Z3048,Z3048⟩⟩,⟨⟨Z308,(R (R Z4607 u56 56) u120 120),Z308,Z308⟩,⟨(R u29 Z1472 29),Z5622,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),(R Z6630 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3355⟩,⟨⟨Z724,Z4849,Z724,Z724⟩,⟨(R u80 Z1646 80),(R (R Z5847 u56 56) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2575,(R (R Z6841 u68 68) u108 108),Z2575,Z2575⟩,Z3637⟩,⟨⟨(R u92 Z1026 92),Z5217,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1957,(R Z6076 u108 108),Z1957,Z1957⟩,⟨Z2828,Z7116,Z2828,Z2828⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4387,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1252 u120 120),Z5480,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2247,Z6438,Z2247,Z2247⟩,⟨(R u92 Z3082 92),Z7754,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z365,(R (R Z4679 u56 56) u120 120),Z365,Z365⟩,⟨(R u93 Z1496 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6674,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3452⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4898 u56 56) u120 120),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1759 u97 97),(R (R Z5871 u56 56) u120 120),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6878 u68 68),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3729⟩,⟨⟨Z1102,(R (R Z5281 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6132,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2959,(R (R Z7273 u74 74) u108 108),Z2959,Z2959⟩,Z4042⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4459,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u92 Z1344 92),Z5529,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2304 45),Z6482,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3207 u128 128),Z7844,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z399 80),Z4723,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1530 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R (R Z6724 u68 68) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨(R Z904 u20 20),(R (R Z5123 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1830,(R Z5984 u68 68),Z1830,Z1830⟩,⟨(R Z2679 u120 120),Z6977,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3795⟩,⟨⟨Z1142,(R Z5334 u20 20),Z1142,Z1142⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6184 u74 74),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2989,Z7506,Z2989,Z2989⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4243,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R Z5405 u20 20),Z1181,Z1181⟩,⟨Z2145,(R Z6274 u75 75),Z2145,Z2145⟩,⟨Z3032,(R Z7613 u108 108),Z3032,Z3032⟩⟩,⟨⟨Z290,(R (R Z4539 u56 56) u120 120),Z290,Z290⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5578,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u45 Z2332 45),(R Z6603 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4809 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),Z5799,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R Z6813 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨Z967,(R (R Z5179 u56 56) u120 120),Z967,Z967⟩,⟨Z1936,(R Z6035 u74 74),Z1936,Z1936⟩,⟨Z2780,(R (R Z7061 u75 75) u108 108),Z2780,Z2780⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4342,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5459,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6410,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3052,(R Z7669 u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u103 Z333 103),Z4618,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1484 93),Z5644,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R Z6638 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3375⟩,⟨⟨(R Z748 u16 16),Z4862,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5853 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6856 u68 68) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3674⟩,⟨⟨(R Z1038 u68 68),(R (R Z5231 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1967,Z6084,Z1967,Z1967⟩,⟨(R u103 Z2832 103),Z7134,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4009⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4402,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2254,Z6454,Z2254,Z2254⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7798 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4694 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1500,(R (R Z5702 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2435,Z6681,Z2435,Z2435⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5069 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1763 u97 97),(R Z5956 u68 68),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6903 u74 74),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3739⟩,⟨⟨Z1114,(R (R Z5303 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u103 Z2019 103),Z6146,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2967,(R Z7312 u75 75),Z2967,Z2967⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4471,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1374,(R (R Z5547 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u109 Z2315 109),Z6538,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4752 u20 20),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1534 93),Z5745,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6736 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3503⟩,⟨⟨Z921,Z5139,Z921,Z921⟩,⟨Z1834,(R Z6000 u68 68),Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6995,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3811⟩,⟨⟨Z1146,(R Z5345 u20 20),Z1146,Z1146⟩,⟨(R u103 Z2060 103),(R Z6196 u74 74),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2994,Z7523,Z2994,Z2994⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4258 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1196,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1196,Z1196⟩,⟨Z2156,Z6354,Z2156,Z2156⟩,⟨Z3038,Z7630,Z3038,Z3038⟩⟩,⟨⟨Z295,Z4550,Z295,Z295⟩,⟨(R u92 Z1454 92),(R (R Z5582 u56 56) u120 120),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2337 45),Z6610,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3323⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4817,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),(R (R Z5811 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),(R Z6821 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨Z986,Z5185,Z986,Z986⟩,⟨Z1943,Z6053,Z1943,Z1943⟩,⟨(R Z2784 u120 120),Z7083,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4359,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1230,Z5468,Z1230,Z1230⟩,⟨(R Z2211 u35 35),(R Z6422 u108 108),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u64 Z3057 64),Z7685,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z347,(R (R Z4658 u56 56) u120 120),Z347,Z347⟩,⟨(R u93 Z1488 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R Z6646 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3393⟩,⟨⟨(R Z776 u75 75),(R (R Z4872 u56 56) u120 120),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1734,(R (R Z5859 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2603 113),(R (R Z6863 u68 68) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩,⟨⟨(R u93 Z1076 93),Z5253,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z6094,Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R Z7153 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4026⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4415,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1315,(R (R Z5504 u56 56) u120 120),Z1315,Z1315⟩,⟨(R Z2265 u12 12),(R Z6466 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7818 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z381 80),Z4706,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1504 29),Z5718,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6690,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3464⟩,⟨⟨Z830,Z5091,Z830,Z830⟩,⟨(R u99 Z1799 99),(R (R Z5964 u68 68) u74 74),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6947,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3759⟩,⟨⟨Z1131,(R (R Z5308 u56 56) u120 120),Z1131,Z1131⟩,⟨Z2030,Z6154,Z2030,Z2030⟩,⟨Z2976,(R (R Z7336 u75 75) u108 108),Z2976,Z2976⟩,Z4135⟩⟩,⟨⟨⟨Z261,(R (R Z4498 u56 56) u120 120),Z261,Z261⟩,⟨(R Z1383 u28 28),Z5554,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2319 109),(R Z6544 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z480 u12 12),Z4767,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R Z6745 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3528⟩,⟨⟨Z927,Z5150,Z927,Z927⟩,⟨Z1838,(R Z6006 u68 68),Z1838,Z1838⟩,⟨Z2742,(R Z7016 u108 108),Z2742,Z2742⟩,Z3821⟩,⟨⟨Z1154,(R Z5368 u20 20),Z1154,Z1154⟩,⟨Z2067,(R Z6214 u74 74),Z2067,Z2067⟩,⟨Z2998,Z7542,Z2998,Z2998⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4299 u20 20) u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1200,Z5421,Z1200,Z1200⟩,⟨Z2161,(R Z6374 u108 108),Z2161,Z2161⟩,⟨Z3044,Z7647,Z3044,Z3044⟩⟩,⟨⟨Z299,Z4594,Z299,Z299⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5603,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u109 Z2357 109),Z6618,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3335⟩,⟨⟨(R Z695 u16 16),Z4828,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5838,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2555 113),(R Z6825 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3620⟩,⟨⟨Z1019,(R (R Z5189 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1948,Z6062,Z1948,Z1948⟩,⟨(R (R Z2810 u39 39) u56 56),Z7108,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4374,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1241,Z5476,Z1241,Z1241⟩,⟨(R (R Z2238 u75 75) u108 108),Z6430,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u64 Z3064 64),Z7744,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z357,Z4667,Z357,Z357⟩,⟨(R u93 Z1492 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6658,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4886,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1749,Z5866,Z1749,Z1749⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6869 u68 68),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3719⟩,⟨⟨Z1091,(R (R Z5264 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1976,Z6118,Z1976,Z1976⟩,⟨Z2942,Z7165,Z2942,Z2942⟩,(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4450,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1328 u28 28),Z5518,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2297 45),Z6474,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,(R Z7825 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4715 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1508 29),Z5733,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),(R Z6713 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5099,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z5980 u68 68),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2675 u120 120),Z6972,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3769⟩,⟨⟨Z1135,(R Z5318 u20 20),Z1135,Z1135⟩,⟨Z2048,Z6162,Z2048,Z2048⟩,⟨Z2984,Z7493,Z2984,Z2984⟩,Z4147⟩⟩,⟨⟨⟨Z270,Z4507,Z270,Z270⟩,⟨(R u92 Z1393 92),Z5567,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2323 109),Z6552,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3267 64)⟩,⟨⟨Z525,(R Z4785 u20 20),Z525,Z525⟩,⟨(R u29 Z1564 29),Z5771,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),(R (R Z6774 u68 68) u75 75),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3540⟩,⟨⟨Z932,Z5159,Z932,Z932⟩,⟨Z1856,(R Z6014 u68 68),Z1856,Z1856⟩,⟨(R Z2758 u56 56),Z7024,(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3843⟩,⟨⟨Z1161,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1161,Z1161⟩,⟨(R u45 Z2084 45),(R Z6226 u74 74),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,Z7552,Z3018,Z3018⟩,Z4202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26593 ok26593)
