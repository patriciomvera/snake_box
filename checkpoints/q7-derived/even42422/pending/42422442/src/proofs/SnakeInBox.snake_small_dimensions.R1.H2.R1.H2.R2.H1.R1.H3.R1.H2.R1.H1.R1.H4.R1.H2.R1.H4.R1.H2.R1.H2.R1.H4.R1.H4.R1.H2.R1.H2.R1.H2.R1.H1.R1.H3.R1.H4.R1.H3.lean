import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s27419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 7895918115857467949080) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947084) (lf 1144013269854847028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 738665111048454152) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188989885655097350) (lf 1008895936929988632) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 31339638579221) (lf 9371909843336049639448) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 9298077857433082495048) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576181) (lf 891794095449096212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980732527781374738436) (lf 109955995164716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548443) (lf 123155772080156) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 1130537656284774412) (lf 778267) (lf 778267)) (node (lf 70927023743041) (lf 1071964470836330564) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 5972893717) (lf 13422362691) (lf 5972893717) (lf 5972893717)) (node (lf 8412634141899923931268) (lf 123151745286188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942040) (lf 1130522266879852612) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391789))) (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 1143997876691894296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040845511) (lf 918834384642506806) (lf 16040845511) (lf 16040845511)) (node (lf 16040960235) (lf 7969885227341442498568) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 107212853215260) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 86871887822876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415315) (lf 1135019264605814860) (lf 135804250415315) (lf 135804250415315)) (node (lf 13798700558169410289718) (lf 747687703466000420) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6641530511650192507012) (lf 10939269166) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074909) (lf 10603577374) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 1130533258775068692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 1107994367903793222) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 14228414548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166964805) (lf 1135024762163740716) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925351) (lf 1130538759688732742) (lf 1925351) (lf 1925351)) (lf 3277113))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 1908921) (lf 9371756720948718764056) (lf 1908921) (lf 1908921)) (node (lf 14430150867) (lf 9298167919530025418806) (lf 14430150867) (lf 14430150867)) (node (lf 130307833233612) (lf 9445795890026731372552) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 918820095354028164) (lf 89620801241118) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730988573316399126) (lf 7822230220953321111580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603545) (lf 139652339056726) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 9445795905419894161444) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 12080144436) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243487) (lf 109961766567966) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 90170356006948) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 1153052355081388112) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 1144037461594194016) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933703852041) (lf 112155286831150) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693637) (lf 1130534363923857512) (lf 7315693637) (lf 7315693637)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 83567380365336) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585063) (lf 109961363914776) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762974726248130400518164) (lf 1144030862041055296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926084153425) (lf 738668409583337486) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1155209) (lf 89620801781790) (lf 1155209) (lf 1155209)) (node (lf 35737953542169) (lf 109961632350236) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493385) (lf 1130504670667014152) (lf 123709622493385) (lf 123709622493385)) (node (lf 115457138711704186634616894) (lf 1107986671322398776) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7896026205551489900690) (lf 123156241842240) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1630403) (lf 1134993975838375966) (lf 1630403) (lf 1630403)) (node (lf 15101321375) (lf 1130511270958104632) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 9445840980998586548332) (lf 3211553) (lf 3211553))) (node (node (lf 2080612377) (lf 6715317487938654404632) (lf 2080612377) (lf 2080612377)) (node (lf 1044953874296242312) (lf 123152819290158) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449944167) (lf 1130537662861443182) (lf 7449944167) (lf 7449944167)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3195235) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 9297870665461944008728) (lf 1351717) (lf 1351717)) (node (lf 130306960629957) (lf 112162266251316) (lf 130306960629957) (lf 130306960629957)) (node (lf 9076870068535266164902) (lf 8707610875103090622472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268778631) (lf 13087473688) (lf 10268778631) (lf 10268778631)) (node (lf 33538930286629) (lf 10201464856) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834291348) (lf 13422690376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980628) (lf 9445795896623801139220) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108257235091) (lf 117653516083244) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564827) (lf 1134992876326748188) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1130522263255973902) (lf 1810643) (lf 1810643)) (node (lf 70926889394241) (lf 8560262135479863541828) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 5972893705) (lf 1008918477656555596) (lf 5972893705) (lf 5972893705)) (node (lf 12027664485213765386246) (lf 139646432968748) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843877) (lf 1130534361507938372) (lf 843877) (lf 843877)) (lf 3359023))) (node (node (node (lf 872488965) (lf 3342709) (lf 872488965) (lf 872488965)) (node (lf 1368229) (lf 918817891967942680) (lf 1368229) (lf 1368229)) (node (lf 130856783528134) (lf 100063074844726) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943787) (lf 972852292208951304) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 918841536836894748) (lf 13624500363) (lf 13624500363)) (node (lf 9002857884217955877012) (lf 918820090991181852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 9298122900026426048596) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365782) (lf 8560172045895129923620) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7822230220957683957892) (lf 548910) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107741) (lf 98966650126366) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 1153059503249293332) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 9076843028238220197958) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850651272) (lf 14362632278) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729796874311) (lf 1144037459110920236) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 138004547862608) (lf 1990891) (lf 1990891)) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 100065759117336) (lf 3154485291) (lf 3154485291)) (node (lf 8929188018558074372242) (lf 139650191573046) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 8707538819708075819020) (lf 1957999) (lf 1957999))) (node (node (lf 1215997189164187654) (lf 89620801388574) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802505322663) (lf 7527091322972686172188) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332377) (lf 138553498501216) (lf 53332287332377) (lf 53332287332377)) (node (lf 114852675792889672121417788) (lf 1098969576328790054) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118208171548823) (lf 954863182198366262) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325175) (lf 9298077834343338311710) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1130504672680280102) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 9076861052532334362712) (lf 3277079) (lf 3277079))) (node (node (lf 990895282651873420) (lf 1597552) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128106595147973) (lf 524334) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 1071986464089030764) (lf 6778560549) (lf 6778560549)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 810731500307120152) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 918817894384107544) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704470319301) (lf 1144031961552699456) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 1044913185855504398) (lf 1990771) (lf 1990771))) (node (node (lf 82814444134824463330082835) (lf 10603749406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416639157) (lf 918820093407363100) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905638600) (lf 1130522262853320712) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358953151) (lf 9076861034940148318264) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1253401) (lf 7516741696) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 918833285130780716) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 1130531062167699512) (lf 2089183) (lf 2089183)) (lf 3195173)) (node (node (lf 6509813785) (lf 8264843990133075312664) (lf 6509813785) (lf 6509813785)) (node (lf 1679563) (lf 16912449582) (lf 1679563) (lf 1679563)) (node (lf 7986864231) (lf 1153059509691744372) (lf 7986864231) (lf 7986864231)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 83567179038744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 990904631520952460) (lf 1008905280094470196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13282160193960349040712) (lf 9076626821371245559816) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1122437) (lf 1143997876692082712) (lf 1122437) (lf 1122437)) (node (lf 64324987297813) (lf 139648178307096) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 116561923440716) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 882787995705966614) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339658901) (lf 10939662380) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056347) (lf 9372080982320913285148) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1130485979774369812) (lf 1827027) (lf 1827027)) (node (lf 141304291885280) (lf 9003074065242245660740) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 101715094462613) (lf 112163273179212) (lf 101715094462613) (lf 101715094462613)) (node (lf 15503794375) (lf 963882476215304236) (lf 15503794375) (lf 15503794375)) (node (lf 843843) (lf 138001997496390) (lf 843843) (lf 843843)) (lf 3375413))) (node (node (node (lf 2483134469) (lf 3342711) (lf 2483134469) (lf 2483134469)) (node (lf 1908903) (lf 83570400280600) (lf 1908903) (lf 1908903)) (node (lf 130856783495310) (lf 109963377180726) (lf 130856783495310) (lf 130856783495310)) (node (lf 68727060930637) (lf 1098953083654373384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797112474035109892) (lf 107212853608476) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772796951) (lf 85769423519772) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976533143) (lf 9298167936022699835476) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050110474928310) (lf 1044925280483409956) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 47832447000599) (lf 98960543318068) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 918821190502973470) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1130512368188047382) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 1062968266563715152) (lf 3260681) (lf 3260681))) (node (node (lf 221195) (lf 123156241973344) (lf 221195) (lf 221195)) (node (lf 57729259986953) (lf 1008905279020367918) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 1130531064315183192) (lf 1990819) (lf 1990819)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 918817891968090136) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610181) (lf 1008918473160097856) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114718439) (lf 9076626823570268815372) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480967) (lf 918821190502998046) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925142) (lf 918820090991345692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438467608) (lf 17046683760) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224653501) (lf 882806687403638840) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 100615985488019) (lf 12214362166) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575929) (lf 8265105202209998159902) (lf 4362575929) (lf 4362575929)) (node (lf 8523620447) (lf 1130522264866586662) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 9076861061328427384936) (lf 3391773) (lf 3391773))) (node (node (lf 4228112399) (lf 16912769148) (lf 4228112399) (lf 4228112399)) (node (lf 128106595147913) (lf 1144026463994478638) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1108015258624950299) (lf 15638241445) (lf 15638241445)) (lf 3391821))) (node (node (node (lf 13355901063) (lf 107212584779800) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 954846691403137048) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237781) (lf 1144037459110920256) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 9445795893325266255886) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 1135014319085289502) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857240) (lf 8265096193911231774748) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905540248) (lf 1130534357481406472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445881521099733975230) (lf 891820483728162884) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1677910025) (lf 548928) (lf 1677910025) (lf 1677910025)) (node (lf 97926681115941660810297348) (lf 1135006070465789996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338137) (lf 1130537659237564472) (lf 6510338137) (lf 6510338137)) (lf 3326245)) (node (node (lf 6510092317) (lf 9371648634557661675544) (lf 6510092317) (lf 6510092317)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 7231790284410349322248) (lf 7986798631) (lf 7986798631)) (lf 3277145)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 1008889885857513496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062970472097415308) (lf 12080513076) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15638257865) (lf 8560172030501967134728) (lf 15638257865) (lf 15638257865))) (node (node (lf 1646729) (lf 107212853051420) (lf 1646729) (lf 1646729)) (node (lf 134702591025301) (lf 711654507326717980) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1008918474234003532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975162455) (lf 8781695096670051434518) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117110136316053) (lf 138549404860460) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362575917) (lf 86868935147550) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 137998642053140) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 1044943972181082182) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 1135019264605519939) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503777927) (lf 1008922871206674476) (lf 15503777927) (lf 15503777927)) (node (lf 1925349) (lf 1062958374113345606) (lf 1925349) (lf 1925349)) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 1908901) (lf 7379508360984463310872) (lf 1908901) (lf 1908901)) (node (lf 62128917192781) (lf 117659958689846) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 8707908112678497615880) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10537246853) (lf 1144003926019784732) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508503) (lf 963856087935991836) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 1008923971792142422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 1107975676206120996) (lf 2072827) (lf 2072827))) (node (node (lf 84023517438318590189256710) (lf 1008905283517022260) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523358271) (lf 86868935311390) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 1130534358420930582) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 1153049056546455632) (lf 3244301) (lf 3244301))) (node (node (lf 1269899) (lf 15033983072) (lf 1269899) (lf 1269899)) (node (lf 57730333745221) (lf 1008906378532012078) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 1130538760896692312) (lf 7852597349) (lf 7852597349)) (lf 3522881))) (node (node (node (lf 2617368583) (lf 734173610880778264) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856010252) (lf 83570400428056) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 102762974726248130400632900) (lf 963886874261880896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084202601) (lf 9445795892225754628108) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10671480967) (lf 963857187447791646) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 85769423683612) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 1130481580922486792) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445872513899808129212) (lf 1044936275599687736) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782210711) (lf 112155286855744) (lf 118209782210711) (lf 118209782210711)) (node (lf 581699) (lf 123155906297886) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 1130534359494672422) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 9076870070726705397868) (lf 3522845) (lf 3522845))) (node (node (lf 999886538786652302) (lf 1144052852273938499) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 972888033719779464) (lf 1144030862041055278) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547845) (lf 1153051255569743899) (lf 16443547845) (lf 16443547845)) (lf 3178833))) (node (node (node (lf 1188963496369373188) (lf 918817891968114712) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16308953267) (lf 8265105198911463276568) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 16912449600) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 9076626827968315326484) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 98960543219756) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558540946620442) (lf 963856089681149980) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 1130484879725854732) (lf 761931) (lf 761931)) (node (lf 70927023841393) (lf 9002902928456405270596) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 48929945346057) (lf 138551552344128) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111478853765) (lf 1135007169977434156) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194929471084095537232) (lf 891820486613844036) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3260711)) (node (node (lf 1297089473536032792) (lf 6715326495137909162008) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 44535388872717) (lf 954862082686713908) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 8559955857719852957704) (lf 15638257863) (lf 15638257863)) (lf 3440987))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 100344827939107644646129676) (lf 109963242962996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 8707601867903835865096) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188989885655097348) (lf 89620399128600) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 64325255864371) (lf 1008889886931681304) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 116561655005256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 1044916484390387732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980840614172431630340) (lf 112161125400620) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056381) (lf 9298167905236374257692) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1153059502712422412) (lf 680011) (lf 680011)) (node (lf 70927023611969) (lf 1098986069003206724) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 31337759285257) (lf 13423370312) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670170696942895236) (lf 7516717100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589668572) (lf 1130531062973005892) (lf 140752589668572) (lf 140752589668572)) (lf 3440941))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 12282290311) (lf 819738698689396760) (lf 12282290311) (lf 12282290311)) (node (lf 14966907023) (lf 954863182198341686) (lf 14966907023) (lf 14966907023)) (node (lf 15906726091) (lf 8560181037701221892104) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 900805692213452828) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 9297870667660967264284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 138552156323916) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 828752496758816804) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7822122132367603810436) (lf 112161125400622) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8389107765) (lf 1144001175226794014) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1130534358286712852) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8560262136579375169606) (lf 3449251) (lf 3449251))) (node (node (lf 972861642219094152) (lf 14227767363) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259987013) (lf 123152819290156) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 1153059506604736582) (lf 1990887) (lf 1990887)) (lf 3309881))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 1908873) (lf 7379517368183718068248) (lf 1908873) (lf 1908873)) (node (lf 16309199059) (lf 9371954895824997842998) (lf 16309199059) (lf 16309199059)) (node (lf 138554371817676) (lf 6789068428839538032652) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 1171471) (lf 810737553727979550) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 8264952078723155656732) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 15033303136) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926889558125) (lf 828753596270444582) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 118207768879251) (lf 1144013269854871604) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341871) (lf 8265060166213724373022) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 137999715794980) (lf 16980353237) (lf 16980353237)) (node (lf 3277077) (lf 1153056753127964752) (lf 3277077) (lf 3277077))) (node (node (lf 846763051944411276) (lf 1144037459110920259) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874249) (lf 116553870213166) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 1130537662458789992) (lf 7315693605) (lf 7315693605)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 107212584615960) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 9298059816646293913624) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530437) (lf 1008923970718318656) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577380161132323242088) (lf 6789149494732342476814) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9530605704) (lf 86868935335966) (lf 9530605704) (lf 9530605704)) (node (lf 1405154423445291032) (lf 7822338307344378200092) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622493337) (lf 1130511267736879112) (lf 123709622493337) (lf 123709622493337)) (node (lf 115457138711704186097745982) (lf 8707908139066776682552) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7896026202252887867526) (lf 123151745310784) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 138549069316126) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1130512370469748792) (lf 1827031) (lf 1827031)) (lf 3244321)) (node (node (lf 4362330141) (lf 702645109048705048) (lf 4362330141) (lf 4362330141)) (node (lf 1663051) (lf 15033172014) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1130538762373087342) (lf 7986815079) (lf 7986815079)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 9371657641756916432920) (lf 29140078338053) (lf 29140078338053)) (node (lf 121509793800333) (lf 9298077846437966217268) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 828737103596027912) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370119) (lf 1134996726496591896) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339638464533) (lf 1134990677303492632) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 138551887888456) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 738672807629848598) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626131) (lf 123156241842220) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 1144000075715706908) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130531059349127182) (lf 1810635) (lf 1810635)) (node (lf 70926084087873) (lf 8707836088069808390212) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 5973155865) (lf 1008918473160097859) (lf 5973155865) (lf 5973155865)) (node (lf 12027736542807803314182) (lf 918844280247222316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 942181) (lf 1130538759554515012) (lf 942181) (lf 942181)) (lf 3457327))) (node (node (node (lf 1409359877) (lf 3162487) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 954846689523777560) (lf 15637733541) (lf 15637733541)) (node (lf 122059348295822) (lf 12214337590) (lf 122059348295822) (lf 122059348295822)) (node (lf 1941613) (lf 1044909887320621064) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 963856087936163868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 954848888547016732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 9371909876321398472788) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280365750) (lf 891802891542118436) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7822230220957885309060) (lf 138549404860462) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685058205) (lf 7379517371482252951582) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 1130494776001740822) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 9076861042636729712710) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 917548) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925315) (lf 138004682096720) (lf 1925315) (lf 1925315)) (lf 3473723))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 128654337392778) (lf 9297978751853001097240) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 13422362688) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 738667310071709708) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1215997190170861574) (lf 86865915412510) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 135801968320663) (lf 7822239228152575868956) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 139653010145376) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852565098911132447113276) (lf 9003074048749571244070) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100615582834823) (lf 1008906383028650038) (lf 100615582834823) (lf 100615582834823)) (node (lf 17114325151) (lf 8265096195010743402526) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 1130511269750145062) (lf 16980353181) (lf 16980353181)) (node (lf 3293463) (lf 9445795934007196483672) (lf 3293463) (lf 3293463))) (node (node (lf 8117414155484147122316) (lf 138549404860528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 110514274869385) (lf 109958679560238) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709733) (lf 1130534364192292972) (lf 15906709733) (lf 15906709733)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 819744752580083736) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 112160387203096) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 123152819290176) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 1062927584633421838) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 112160655638556) (lf 101717107974297) (lf 101717107974297)) (node (lf 8265118743802991411352) (lf 1130531058946473992) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304358887647) (lf 9445795916415010439224) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 13745439023113) (lf 13087146048) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 1008905279020367916) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 1062950677531951160) (lf 1826975) (lf 1826975)) (lf 3227941)) (node (node (lf 6510092319) (lf 702645112269930520) (lf 6510092319) (lf 6510092319)) (node (lf 13758980235) (lf 17046683694) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 1153059509825962102) (lf 7449927751) (lf 7449927751)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 918817891967926296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062962225558880396) (lf 123157382692916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1621353597059760200) (lf 7305793433487435923464) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 110511187370117) (lf 734173611149213724) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337364) (lf 9372080980121890029592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 9298113888429124780108) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041811574325428) (lf 9076680872263355498518) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117108525703317) (lf 7516741676) (lf 117108525703317) (lf 117108525703317)) (node (lf 9224227824150015983770) (lf 86865713922078) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 1130494775867523092) (lf 1827019) (lf 1827019)) (node (lf 141304291885280) (lf 9076861041537218084932) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 119307280507029) (lf 13690830915) (lf 119307280507029) (lf 119307280507029)) (node (lf 13490512007) (lf 1008918473160097836) (lf 13490512007) (lf 13490512007)) (node (lf 843811) (lf 972886377069330459) (lf 843811) (lf 843811)) (lf 3391797))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 15637880999) (lf 10200924184) (lf 15637880999) (lf 15637880999)) (node (lf 1071978770662473870) (lf 112162400469046) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727060930605) (lf 1107960283043332104) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537246859) (lf 10940022812) (lf 10537246859) (lf 10537246859)) (node (lf 34638441930791) (lf 10469343260) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 14227996756) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 1062939679261327396) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47830836371475) (lf 918833290969448500) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592311) (lf 954849988058808350) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 1130531059885998102) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 1062977062656868432) (lf 3293449) (lf 3293449))) (node (node (lf 1286299) (lf 123158389456992) (lf 1286299) (lf 1286299)) (node (lf 48933703852101) (lf 12080021550) (lf 48933703852101) (lf 48933703852101)) (node (lf 8929278100447367282850) (lf 1062968269717995608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 954846689523925016) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933972254741) (lf 112157702848576) (lf 48933972254741) (lf 48933972254741)) (node (lf 139654017663206) (lf 9076842996352382992396) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1171591) (lf 918841536971112478) (lf 1171591) (lf 1171591)) (node (lf 9076626847213796245654) (lf 954848888547180572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210304249880) (lf 139654889193596) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445872513900345131228) (lf 8707746009480191049784) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118208171532435) (lf 1135007169977540662) (lf 118208171532435) (lf 118208171532435)) (node (lf 8657575993) (lf 117658348077086) (lf 8657575993) (lf 8657575993)) (node (lf 6510338079) (lf 1130531060959739942) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 9445795942803289505896) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572064459407374) (lf 16912449603) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668906181) (lf 963886874261880878) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 1108015261108060268) (lf 16443613413) (lf 16443613413)) (lf 3440973))) (node (node (node (lf 13356032135) (lf 900803493189935128) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 116558433779736) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 917568) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 738671708118220820) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1144003926154002462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 116558702215196) (lf 499763) (lf 499763)) (node (lf 1008925627771322520) (lf 1130537656016338952) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445881521099197104318) (lf 7969885260326791331908) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3825410071) (lf 1597504) (lf 3825410071) (lf 3825410071)) (node (lf 117111747322053) (lf 100059853537324) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338129) (lf 1130538758749208632) (lf 6510338129) (lf 6510338129)) (lf 3162407)) (node (node (lf 6510092313) (lf 711652306961285144) (lf 6510092313) (lf 6510092313)) (node (lf 44535388921925) (lf 100067638165556) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 7305577260705321746440) (lf 6912794663) (lf 6912794663)) (lf 3342681)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 83570400264216) (lf 1368103) (lf 1368103)) (node (lf 16040681671) (lf 1135006070466281524) (lf 16040681671) (lf 16040681671)) (node (lf 15638241481) (lf 8707745983091911983112) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490135177) (lf 89620667023388) (lf 13490135177) (lf 13490135177)) (node (lf 134702859460773) (lf 7526983236581629083676) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215052822) (lf 123158993305676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975031351) (lf 9003074039953478221846) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626117) (lf 138551552344108) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 10603560990) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 1130522263658627092) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 1062958370958999622) (lf 3195139) (lf 3195139))) (node (node (lf 119307280490633) (lf 1135019269370642508) (lf 119307280490633) (lf 119307280490633)) (node (lf 8486466154191170060422) (lf 1008923970718318636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 1130533262130511942) (lf 1990885) (lf 1990885)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 15637880997) (lf 8264952076524132401176) (lf 15637880997) (lf 15637880997)) (node (lf 1513262256791060552) (lf 9298122883533751631926) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104127590605) (lf 9076842994153359736840) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472325) (lf 89620801224734) (lf 13758472325) (lf 13758472325)) (node (lf 65424633258023) (lf 1008892084880785436) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 123159664394326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1153011673150914596) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546404981246148614) (lf 1008905279020490804) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309039) (lf 10603724830) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1130537656955863062) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 1099008059235991632) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 1135030262339436640) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 12214255662) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 1153059507812696152) (lf 7047258181) (lf 7047258181)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 711652308504789016) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 10201071640) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762089264516544363790356) (lf 1008922871206674496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 6124994650483552600078) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9597722761) (lf 1008895937332641822) (lf 9597722761) (lf 9597722761)) (node (lf 35737953558581) (lf 10469507100) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 1130484879457419272) (lf 123709622509769) (lf 123709622509769)) (node (lf 9335178535360133824700) (lf 1062950674377605176) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782145159) (lf 112163272884288) (lf 118209782145159) (lf 118209782145159)) (node (lf 614467) (lf 9298167906335885885470) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 1130537658029604902) (lf 15101321431) (lf 15101321431)) (node (lf 3359007) (lf 9445804952201567518828) (lf 3359007) (lf 3359007))) (node (node (lf 999903581552459926) (lf 5829873772398985314328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1044945627757707400) (lf 1008923970718318638) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547813) (lf 1153051257381847148) (lf 16443547813) (lf 16443547813)) (lf 3244369))) (node (node (node (lf 9740205143286557491204) (lf 918841536568459288) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929043885775664726162) (lf 963853890657894424) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 17046683712) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 7305793440084505690132) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46731190542357) (lf 10939269164) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 117658213859356) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 1130512367516958732) (lf 761883) (lf 761883)) (node (lf 70927023841377) (lf 972885277557784644) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 48932092846103) (lf 139648916504640) (lf 48932092846103) (lf 48932092846103)) (node (lf 117111747289221) (lf 112155286831148) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345490649) (lf 1130512371275055172) (lf 141302345490649) (lf 141302345490649)) (lf 3309863)) (node (node (lf 303139) (lf 711652308303462424) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 1008905279020466228) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 6124994647185017716744) (lf 15638257831) (lf 15638257831)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 711652311524687896) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 8265060178308352278580) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 7305658325498614562824) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268778631) (lf 10939990040) (lf 10268778631) (lf 10268778631)) (node (lf 29140480991253) (lf 123155503644696) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 117661166649416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 1062930883168305172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321931657363) (lf 112163272884268) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564851) (lf 9371954881531346681884) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 882783600545136654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889525345) (lf 1107993268392165444) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 48929945329673) (lf 954875276826345539) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412670172895966150788) (lf 524332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589668568) (lf 1062957274601717828) (lf 140752589668568) (lf 140752589668568)) (lf 3457325))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 83567179055128) (lf 15503515783) (lf 15503515783)) (node (lf 16040648847) (lf 963870381587300406) (lf 16040648847) (lf 16040648847)) (node (lf 15906726059) (lf 8707754990291166740488) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 918823944650850332) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 819740897712635932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 139651667968076) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310323383) (lf 7305793448880598712356) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822230220957885309074) (lf 123156241842222) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094009373) (lf 810734798640676894) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 1130537656821645332) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 8707836089169320017990) (lf 3482023) (lf 3482023))) (node (node (lf 972878684850667668) (lf 1135023662652096579) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 40136939708425) (lf 15033172012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 138004279394384) (lf 1892547) (lf 1892547)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 15637880969) (lf 7527091320773662916632) (lf 15637880969) (lf 15637880969)) (node (lf 14295916691) (lf 12214730806) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413930598604) (lf 7231790286609372577804) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 25840603750411) (lf 810734798842003486) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669479) (lf 98966515908636) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 1135030259722092640) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672658419772) (lf 1044926379995037734) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87421443301511) (lf 100066497396790) (lf 87421443301511) (lf 87421443301511)) (node (lf 8523341855) (lf 918821192918990878) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1062939682415673380) (lf 14832803997) (lf 14832803997)) (node (lf 3326229) (lf 8707908156658962727000) (lf 3326229) (lf 3326229))) (node (node (lf 990878240020267148) (lf 1335408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745161) (lf 117653516058670) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564549) (lf 1130538761970434152) (lf 7852564549) (lf 7852564549)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 89620398587928) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 7822338305145354944536) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134704738771155) (lf 117655261069376) (lf 134704738771155) (lf 134704738771155)) (node (lf 13577380161132323242064) (lf 9076545759876487626766) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1204243) (lf 107212987826206) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331224) (lf 7896125283639350624284) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 119311307448473) (lf 1130512367248523272) (lf 119311307448473) (lf 119311307448473)) (node (lf 115457101795695841518534718) (lf 8781695115361749106744) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7896026205551489900678) (lf 123158389325888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1728707) (lf 139648580960286) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 138001057972280) (lf 17114587351) (lf 17114587351)) (lf 3277089)) (node (node (lf 6509813789) (lf 7526974227183351070744) (lf 6509813789) (lf 6509813789)) (node (lf 7181279307) (lf 1135030259721961518) (lf 7181279307) (lf 7181279307)) (node (lf 7047274567) (lf 1153059509289091182) (lf 7047274567) (lf 7047274567)) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 83565971079192) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886822541) (lf 116560312827956) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454243913) (lf 7969822176946659196936) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13490004103) (lf 1135014318682636312) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864357) (lf 1143997876692451352) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 139651399532616) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 7305658333195195957270) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108525670547) (lf 123151745310764) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466523) (lf 138548935098396) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 1062934733740933134) (lf 2056413) (lf 2056413)) (node (lf 141304359002337) (lf 8707908145663846449220) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 48932092846089) (lf 1008918479804039244) (lf 48932092846089) (lf 48932092846089)) (node (lf 98531217821732469624815622) (lf 13422362668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827459) (lf 1153029265336860699) (lf 827459) (lf 827459)) (lf 3506479))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 1515687) (lf 963853888912736280) (lf 1515687) (lf 1515687)) (node (lf 130855441318030) (lf 1144014369366474806) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722712109) (lf 1062924286098538504) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1155085) (lf 1008895937198424092) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 963856087935975452) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1008922872280514644) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050111280234678) (lf 8560181053094384680996) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1237015) (lf 819754099167117364) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 8264961087021922041886) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1130504671606538262) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 9445795924111591833670) (lf 3211529) (lf 3211529))) (node (node (lf 237595) (lf 1135024762163740739) (lf 237595) (lf 237595)) (node (lf 57730333745223) (lf 16912449580) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925283) (lf 138005084799056) (lf 1925283) (lf 1925283)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 9371765728147973521432) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369477) (lf 954875276826345536) (lf 48933972369477) (lf 48933972369477)) (node (lf 13503584176538450182190) (lf 8707610877302113878028) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10671480971) (lf 107212987432990) (lf 10671480971) (lf 10671480971)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565912) (lf 9372081019704308629600) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141304224719085) (lf 9076861025044543668262) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118207768879239) (lf 1008906378532118582) (lf 118207768879239) (lf 118207768879239)) (node (lf 139650796011678) (lf 954849989938020382) (lf 139650796011678) (lf 139650796011678)) (node (lf 1826911) (lf 1130512369261789222) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 9445840970003470270552) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 138546787516483) (lf 1302559) (lf 1302559)) (node (lf 128107668906183) (lf 1008918473160097838) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 1099008061853302892) (lf 16443580645) (lf 16443580645)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 89620398735384) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 9298077831044803428376) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 15033172032) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852679219) (lf 8781695092272004923406) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 1134996726899245086) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 9298077833243826683932) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905638552) (lf 1062934733338279944) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304358887615) (lf 9445831945212029468728) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31337759301653) (lf 524323) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412128261) (lf 98963563118636) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587295) (lf 1130533261190987832) (lf 17114587295) (lf 17114587295)) (lf 3260709)) (node (node (lf 4362313753) (lf 85772107743256) (lf 4362313753) (lf 4362313753)) (node (lf 1925323) (lf 1144052852273938478) (lf 1925323) (lf 1925323)) (node (lf 7449927719) (lf 8707493781512778776584) (lf 7449927719) (lf 7449927719)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 954846689523761176) (lf 12148056197) (lf 12148056197)) (node (lf 1062970472097464460) (lf 9298167918430513791028) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1621357445551800392) (lf 882780299124572168) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1253513) (lf 878288799225069596) (lf 1253513) (lf 1253513)) (node (lf 134702322573477) (lf 711654505984540700) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151174) (lf 117661435084876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1062931982679932950) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 13087146028) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548349) (lf 918821190502809630) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 1130504671472320532) (lf 2056415) (lf 2056415)) (node (lf 17249059040) (lf 9445795923012080205892) (lf 17249059040) (lf 17249059040))) (node (node (lf 119307280507017) (lf 13691805772) (lf 119307280507017) (lf 119307280507017)) (node (lf 118210990497927) (lf 13690830892) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 1130522267014070342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 1515685) (lf 1134990677302951960) (lf 1515685) (lf 1515685)) (node (lf 53331750395977) (lf 116560447045686) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 8560262102494514708488) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758472331) (lf 10469531676) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 1134992876326191132) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 138552693194836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 1071946878650286116) (lf 1024123) (lf 1024123))) (node (node (lf 47832447049751) (lf 918833285130903604) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 963857187447767070) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 1062934734277804054) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 1071984262045827152) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 15033720928) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 100059853537326) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 1130533263338471512) (lf 1876069) (lf 1876069)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 734172511369134104) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 963853888912883736) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327403610133) (lf 13690830912) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946281) (lf 9003074034455920082956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302671) (lf 954852741804097566) (lf 1302671) (lf 1302671)) (node (lf 9076653869361651826838) (lf 963856087936139292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 129752774959212) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345131196) (lf 891813886658396216) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985488007) (lf 109955995164736) (lf 100615985488007) (lf 100615985488007)) (node (lf 11806492703664705601592) (lf 9371909846634584522782) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8523604055) (lf 1062940781927301158) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 9076870068527682142312) (lf 3473693) (lf 3473693))) (node (node (lf 105014031999119) (lf 17046986878) (lf 105014031999119) (lf 105014031999119)) (node (lf 119310502109321) (lf 1008922871206674478) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 1108015258960576620) (lf 15906676933) (lf 15906676933)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 900803493190197272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 9298113859841822457880) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 138546787516480) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 828743700665794580) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 10939121708) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 9371900838335818137628) (lf 516123) (lf 516123)) (node (lf 778333) (lf 1130538755527983112) (lf 778333) (lf 778333)) (node (lf 9408965512754617893054) (lf 8560181070686570725444) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5972893719) (lf 138549404860480) (lf 5972893719) (lf 5972893719)) (node (lf 112713432342661) (lf 1008906378532012076) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510288977) (lf 1153059505665212472) (lf 6510288977) (lf 6510288977)) (lf 3211559)) (node (node (lf 1297071879068287000) (lf 711652307095502872) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 51132727140421) (lf 9371765743541136310324) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040927463) (lf 666607517010395144) (lf 16040927463) (lf 16040927463)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 10200907800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624729743) (lf 138550545711156) (lf 13624729743) (lf 13624729743)) (node (lf 128108541542600) (lf 9002893888271801679880) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739467) (lf 89620667170844) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 8264852999531353325596) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038389123694614) (lf 9298167931624653324364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386390102) (lf 9076861016248450646038) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525670533) (lf 139648916504620) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389140541) (lf 1134993975837818910) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 1130531059751780372) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 1071965570347958342) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007061) (lf 1144026463994478659) (lf 119309428007061) (lf 119309428007061)) (node (lf 1646665) (lf 117655261069356) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 1130534361642156102) (lf 1876163) (lf 1876163)) (lf 3178809))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 15637717129) (lf 98966247473176) (lf 15637717129) (lf 15637717129)) (node (lf 1513271052884082760) (lf 1008906379606097974) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1135037413930598604) (lf 9003074032256896827400) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13758603405) (lf 86865915248670) (lf 13758603405) (lf 13758603405)) (node (lf 65424633159703) (lf 85769423536156) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 14362214486) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 9003074047650059616292) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546408279848181766) (lf 98966986162228) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309023) (lf 1144001175226941470) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 1130538756467507222) (lf 16980386013) (lf 16980386013)) (node (lf 3244303) (lf 1108015258624950352) (lf 3244303) (lf 3244303))) (node (node (lf 1946329101) (lf 1135030259721961539) (lf 1946329101) (lf 1946329101)) (node (lf 57729259970569) (lf 1135007169977434158) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 1062977065811017832) (lf 7047258149) (lf 7047258149)) (lf 3195205))) (node (node (node (lf 2617434119) (lf 878288798956634136) (lf 2617434119) (lf 2617434119)) (node (lf 61026049810471) (lf 1134990677303099416) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 116555749425216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084186217) (lf 6789077437138304417806) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171597) (lf 1008893184392585246) (lf 1171597) (lf 1171597)) (node (lf 31339772813337) (lf 1134992876326354972) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 1130485978969063432) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 1071957873766563896) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 116553870237760) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 680003) (lf 9371954882630858309662) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 1130538757541249062) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 9076897092324469669996) (lf 3408159) (lf 3408159))) (node (node (lf 999903581552459918) (lf 702645107706527768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8560262138234951729288) (lf 14362001454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 1153051255569866860) (lf 15369543845) (lf 15369543845)) (lf 3375445))) (node (node (node (lf 1188989884648439812) (lf 954846689523949592) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1482805) (lf 117657945423896) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1144052852273938496) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 882786896194338836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 4496818220) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548467) (lf 9371909845535072895004) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 1130531059214909452) (lf 778323) (lf 778323)) (node (lf 70927023841345) (lf 1044942872669454404) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1677893641) (lf 918844286085726280) (lf 1677893641) (lf 1677893641)) (node (lf 8412670172896167502018) (lf 116553870213164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474265) (lf 138001863278660) (lf 141302345474265) (lf 141302345474265)) (lf 3326247)) (node (node (lf 319523) (lf 7526983234382605828120) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947140) (lf 98963563216948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 7305586267904576503816) (lf 16577847527) (lf 16577847527)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 918833287546896436) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 747672310303211528) (lf 15503777959) (lf 15503777959))) (node (node (lf 1122439) (lf 10201096216) (lf 1122439) (lf 1122439)) (node (lf 64324987412517) (lf 9371954879332323426328) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 123158724870216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 9076861015148939018260) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190675) (lf 116553870237740) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564843) (lf 10469900316) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 137998239399950) (lf 1827037) (lf 1827037)) (node (lf 70926889525313) (lf 1153029265336959044) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 3825410057) (lf 963882476215304259) (lf 3825410057) (lf 3825410057)) (node (lf 1630279) (lf 138546787123244) (lf 1630279) (lf 1630279)) (node (lf 140752589652184) (lf 1130533261996294212) (lf 140752589652184) (lf 140752589652184)) (lf 3506477))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 900803493190025240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845455) (lf 1008906378532094006) (lf 16040845455) (lf 16040845455)) (node (lf 16040943819) (lf 9002902895471056437256) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 918820090991370268) (lf 13624270987) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 85766202294300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 117661971955796) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310192311) (lf 882795692287361060) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7822230218758660702340) (lf 123151745310766) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107757) (lf 8264952079822667284510) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 1130538756333289492) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 8707908146763358076998) (lf 3514795) (lf 3514795))) (node (node (lf 972878684850667656) (lf 1144030862041055299) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933703852103) (lf 1135030259721961516) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892515) (lf 129752774836304) (lf 1892515) (lf 1892515)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279761125512) (lf 7896026202248525037592) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14430134419) (lf 138550679928886) (lf 14430134419) (lf 14430134419)) (node (lf 138554371768524) (lf 9445399575458545303564) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1215988393071165446) (lf 819744752982736926) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 135802102669463) (lf 819740898383806492) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 1144037459111051360) (lf 53332287332425) (lf 53332287332425)) (node (lf 114852675792889672658288700) (lf 1062940778772955174) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100615985504407) (lf 900819991971561526) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292319) (lf 112160789856286) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 1153059504323035172) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 9003074076237361938520) (lf 3162391) (lf 3162391))) (node (node (lf 990895282651873428) (lf 917571) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 119310502125765) (lf 123151745286190) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564517) (lf 1153059508886437992) (lf 7852564517) (lf 7852564517)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 810737553325326360) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 7896125281440327368728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311307530389) (lf 14362001472) (lf 119311307530389) (lf 119311307530389)) (node (lf 13577380161132323209296) (lf 9076626824669780443150) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937314840) (lf 8265060165114212745244) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123709622395033) (lf 137997836746760) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304358953199) (lf 8781713129760258621496) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7896026205551422750854) (lf 10939662400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 116553870065708) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 1130522266074546232) (lf 14967038111) (lf 14967038111)) (lf 3178789)) (node (node (lf 4362330137) (lf 7895909108658213191704) (lf 4362330137) (lf 4362330137)) (node (lf 5167996939) (lf 1144037459110920238) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 1130538762775740532) (lf 7047274535) (lf 7047274535)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 819738698689380376) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1062970472097464516) (lf 117659824472116) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1621357445551800420) (lf 8707691939896383438856) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10268778629) (lf 1144003925751349272) (lf 10268778629) (lf 10268778629)) (node (lf 64325255864341) (lf 138548666662936) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 8265096220299510841420) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 828744800177422358) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86321931657349) (lf 123158389325868) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056371) (lf 139648446742556) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 1153059502846640142) (lf 1810587) (lf 1810587)) (node (lf 17249059068) (lf 8781713136357328388164) (lf 17249059068) (lf 17249059068))) (node (node (lf 84122774184073) (lf 112161125695564) (lf 84122774184073) (lf 84122774184073)) (node (lf 14430052551) (lf 1135017065582231596) (lf 14430052551) (lf 14430052551)) (node (lf 827427) (lf 1153059506470518852) (lf 827427) (lf 827427)) (lf 3195187))) (node (node (node (lf 4630585349) (lf 3277175) (lf 4630585349) (lf 4630585349)) (node (lf 1368201) (lf 1008889885857529880) (lf 1368201) (lf 1368201)) (node (lf 130856783528078) (lf 7896107283534492270646) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792478765) (lf 1071931485487497224) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217805837) (lf 1008913529384468508) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 1008892084880769052) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 123159530176596) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 972867685371740196) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836387863) (lf 98966985769012) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 100066161770526) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 1130511268676403222) (lf 8389369941) (lf 8389369941)) (node (lf 3227913) (lf 1044953867785797712) (lf 3227913) (lf 3227913))) (node (node (lf 253979) (lf 1144031961552699459) (lf 253979) (lf 253979)) (node (lf 48933166964745) (lf 17046683692) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990851) (lf 140754333728848) (lf 1990851) (lf 1990851)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 900803493190172696) (lf 33538124849165) (lf 33538124849165)) (node (lf 46734814781461) (lf 963882476215304256) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718443) (lf 8707691942095406694412) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171595) (lf 918823944785068062) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651925158) (lf 100066027552796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 16912449648) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304224719069) (lf 9445795906519405789222) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118209782161559) (lf 12215148598) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592313) (lf 116558836432926) (lf 4362592313) (lf 4362592313)) (node (lf 6510338135) (lf 137999850012710) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 9003074085033454960744) (lf 3375389) (lf 3375389))) (node (node (lf 2080563215) (lf 138551552344176) (lf 2080563215) (lf 2080563215)) (node (lf 119310502125705) (lf 13690830894) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241477) (lf 1130537662727225452) (lf 15638241477) (lf 15638241477)) (lf 3375437))) (node (node (node (lf 11208417415) (lf 83567380529176) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 9371864807339775852568) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007239381) (lf 1135030259721961536) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986896947) (lf 9076861011850404134926) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 1134993975838007326) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 7896161312436369653788) (lf 12416622745) (lf 12416622745)) (node (lf 977398781112287384) (lf 1130533257969762312) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099734106334) (lf 9445840952411284226104) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48929945346069) (lf 1335360) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 12080021548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 6509797401) (lf 9297861658262689251352) (lf 6509797401) (lf 6509797401)) (node (lf 1663115) (lf 7896026217641687826484) (lf 1663115) (lf 1663115)) (node (lf 7986798663) (lf 6789068426640514777096) (lf 7986798663) (lf 7986798663)) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 963853888912719896) (lf 15369412773) (lf 15369412773)) (node (lf 8707854107422429315212) (lf 9371954894725486215220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1621357445551784008) (lf 7969876220142187741192) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 13490135177) (lf 89620667007004) (lf 13490135177) (lf 13490135177)) (node (lf 134702322573461) (lf 711654506118758428) (lf 134702322573461) (lf 134702322573461)) (node (lf 103366625961301253300994070) (lf 9298122895628379537484) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260759) (lf 1098960780235767830) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117108257235077) (lf 1335340) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575925) (lf 1008893184392396830) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1130512368053829652) (lf 1826971) (lf 1826971)) (node (lf 17249042656) (lf 972886377069412422) (lf 17249042656) (lf 17249042656))) (node (node (lf 119309428007063) (lf 1135019267223158860) (lf 119309428007063) (lf 119309428007063)) (node (lf 14430036103) (lf 1135019264605519916) (lf 14430036103) (lf 14430036103)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581)) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 1351817) (lf 1143997876691910680) (lf 1351817) (lf 1351817)) (node (lf 62127843418185) (lf 8265105215404137693238) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792233005) (lf 8707836055084459556872) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 1135014318951071772) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 918820090991198236) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 139652204838996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 1098968476817162276) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 963869282075697204) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592287) (lf 1008893184392560670) (lf 4362592287) (lf 4362592287)) (node (lf 8389369885) (lf 1130533258909286422) (lf 8389369885) (lf 8389369885)) (node (lf 3195149) (lf 1108013059601662032) (lf 3195149) (lf 3195149))) (node (node (lf 1269907) (lf 15033172035) (lf 1269907) (lf 1269907)) (node (lf 44535120437257) (lf 954863182198259758) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 1130534362850115672) (lf 7315726437) (lf 7315726437)) (lf 3473729))) (node (node (node (lf 1543626759) (lf 878287699444989976) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059404) (lf 1008889885857677336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135043605) (lf 1144026463994478656) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 9076861010750892507148) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480971) (lf 954849988058832926) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 1008892084880932892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 1130480481410842632) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513900345000124) (lf 9076689898154307928120) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171532423) (lf 112161125400640) (lf 118208171532423) (lf 118208171532423)) (node (lf 565315) (lf 1008893185466564638) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 1130533259983028262) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 9445804950002544263272) (lf 3490077) (lf 3490077))) (node (node (lf 855771350710796430) (lf 17046683715) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1044953874296258756) (lf 14227767342) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676901) (lf 1130538762238869612) (lf 15906676901) (lf 15906676901)) (lf 3490125))) (node (node (node (lf 1122313) (lf 918823944382414872) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 9371900836136794882072) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 139646433361984) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 7969822183543728963604) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122323) (lf 98966985670700) (lf 46732801122323) (lf 46732801122323)) (node (lf 417835) (lf 8265105201110486532124) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1153059502443986952) (lf 761939) (lf 761939)) (node (lf 2105473) (lf 8707755023276515573828) (lf 2105473) (lf 2105473))) (node (node (lf 31337759301641) (lf 138546787147840) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377215173) (lf 12214255660) (lf 125908377215173) (lf 125908377215173)) (node (lf 8657838169) (lf 891820483057057819) (lf 8657838169) (lf 8657838169)) (lf 3227943)) (node (node (lf 1297089471254331416) (lf 6641539518842936737816) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 59928820162629) (lf 918833285130879028) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 7969660047360073564168) (lf 16577798375) (lf 16577798375)) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1134990677302935576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040681615) (lf 139650057355316) (lf 16040681615) (lf 16040681615)) (node (lf 7449976939) (lf 891787498379329544) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 85766403784732) (lf 2885804043) (lf 2885804043)) (node (lf 134702322458773) (lf 711654510547943452) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 13691125836) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798732086116386390070) (lf 9445795897723312766998) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 117110136348821) (lf 139646432993324) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 1008893184392413214) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 1062934734143586324) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 1098987168514834502) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007049) (lf 1008922871206674499) (lf 119309428007049) (lf 119309428007049)) (node (lf 44535120453701) (lf 14362001452) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876131) (lf 1130537660177088582) (lf 1876131) (lf 1876131)) (lf 3211577))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 1515657) (lf 9297969744653746339864) (lf 1515657) (lf 1515657)) (node (lf 5839167571) (lf 123157516910646) (lf 5839167571) (lf 5839167571)) (node (lf 138554371817700) (lf 9076861008551869251592) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 112710479093893) (lf 107212987269150) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 10469359644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1135024762163953750) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 9076861023945032040484) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301523) (lf 12080930868) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341879) (lf 8265042151815214858270) (lf 8523341879) (lf 8523341879)) (node (lf 15101304989) (lf 1153059503383511062) (lf 15101304989) (lf 15101304989)) (node (lf 3424531) (lf 1153051255569743952) (lf 3424531) (lf 3424531))) (node (node (lf 85837127663780156267462668) (lf 1135030264486920288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333810761) (lf 1144014369366392878) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852630117) (lf 1130533264412213352) (lf 7852630117) (lf 7852630117)) (lf 3227973))) (node (node (node (lf 4764917767) (lf 89620398571544) (lf 4764917767) (lf 4764917767)) (node (lf 34637770711055) (lf 1143997876692058136) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974708232082422267924) (lf 14227767360) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695761) (lf 9076473702282449567758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171593) (lf 1008913529518686238) (lf 1171593) (lf 1171593)) (node (lf 35737953558553) (lf 1144000075715313692) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 1130494775062216712) (lf 119311441666201) (lf 119311441666201)) (node (lf 115457138711704186634747966) (lf 1098979471933440056) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7895918115861830975622) (lf 117653516083264) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1614019) (lf 10604118046) (lf 1614019) (lf 1614019)) (node (lf 17114603743) (lf 1153059504457252902) (lf 17114603743) (lf 17114603743)) (node (lf 3490079) (lf 9445831973799331790956) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140077751713934) (lf 6641530511643681980440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1044953874296258696) (lf 1144031961552699438) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1892455) (lf 1153059509154873452) (lf 1892455) (lf 1892455)) (lf 3391829))) (node (node (node (lf 9740205143286557491204) (lf 963853888912908312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339638579237) (lf 9298122867041077215256) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 112163608428616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724904574675183108148) (lf 8560172037099036901396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801187861) (lf 13086752812) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 1008892085954936860) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 1062934733606715404) (lf 778315) (lf 778315)) (node (lf 70927023743073) (lf 1062957271447371844) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 3825410069) (lf 13423108168) (lf 3825410069) (lf 3825410069)) (node (lf 7822338331541218279556) (lf 117653516058668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709958095064) (lf 972885277557686299) (lf 123709958095064) (lf 123709958095064)) (lf 3375405)) (node (node (lf 417827) (lf 7822131139562495524888) (lf 417827) (lf 417827)) (node (lf 100344237589254090412032012) (lf 12080119860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 675614716265152520) (lf 16040911047) (lf 16040911047)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p27419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aba865ceab1d5e08c475080550312431a850ceab1d5e015475c85ef0f8a20d439590a0a1931f2c856821ea18f0204862c73521871ec43e690228bdf0d642f7848d071943068488eb700ca3a840318e8b001a005c15a8173216a41ec7398773033611d441a81270f3a42fe13e82e2a17b0d2c85dc56d03b542e633586a0a16f20543095089a1121df285ac2b5051e3fb483d50b3801a006c2ec90b188e60e0a857c4770532049a836c1fd02e60ad409b906d044142b63fe877aa15717f437390a9a066429e2d48652a05b16dc30944a780de3a840388eab0be6018c70083af009a062481644a3894e128c29050a59ff6203a851c02f1d4e0f4c757839d21430624040509f8c7e16a4344509d86ae17142288370a1370a3c081500386c20f2c80150998bc61a84171866904fa1a3a84bc6710bb216ca84ac45306e1424e0b98ea2a123176423990049ef30d7c7bc508f80a204ec002807ea11b05c403f508b857a41ea844c7b1102e183a843c39d078e184c2dd8ea6a10b00b40148e4aa10717bc249838ca103417c02a907f902a01fc83ec7fd0e650b56301806707350b4e169830505a93fc60fd8ff0a0f707f4838507983fa0adc110900f0c2941de3bb9075905a1cf2839c4ab073541c62f3805d044141be0fe80e702da0ad4110813b20db1de4155c81b0e910a9e15582fd054d41ae2b1838f096941a629c855b0afd120e08985450905419e2ae858282cb0c7418b831916e105860b2801702c1419641a882b0d3d1a4e1f4842a824303ac090468d8a7213842bf46478d26166c34646438c8e1664321506384ae41864208785904a1e1282fc5e50c2541761248268a0b7177410c446b88d6148282cc6210ca5415e33885d90d15415618082fb0ac20772829c5871fe5414606b8024a09f0d1c113504d81d6057a825c5970b32194a76ec5d5081a191a76cced91dba195476d4f6f84d21adc7b750418f62205a3c0d0410f013e862ea8fa0a093179c03090478c261c6638c880ea08b03ac09350438ac61482358c6710d1d1ab635685a30d61410641e884a9f2b06d47ca8520a07f080c81ec605044d40ee29d8ff28b0f0d7c29c853b070916162c385070b0940e629f8ff2a06f214c3d7c2f90f761eba15fc2bf206b21343cdc8330f3540ce2fe86e70d5507260d981c8a06315842bf502f8dce1c52816c38b20160202806c055201940ae15b8220a0531cac38cc719204f1f141c55025803216ca811c5f307170d641c550218dda194a413c35900c20e323b6c76d1036209a80fc2030c0216ca80ec1fd02e20af403c901b844240667ba872aa02f03c42518448a02b1574215501380fa1da63b49011906e1cb2807cf75101d1f667fd87d8a01b0d641c5807d20171f1441a872aa0131164803c83f0fc320cc3f0500586be0f54801c03f070540062d986bd0cee148273cc3d30c39394672881bd1cf13ffe19a83549ffb0c74362436f86ae0dba722c031007239127fdc8350f893fe6287851f082108460fd82108d8b1ad43624ff780d601cc21546738d7a19ca7fac3570b760ed41b74ff38aba15fa339c6730a413fc614585bd006a084a7f7c5bb0772184a7f6c2e30ee620d43ce4feb8d0e1b5a7f4c0eb02453f9e2b6834b0de53dee1a38f7a8d4f15041b984108acb1aec2b286a70de13f9619386370d91076e0da81da9fc7149426385789ecf14cc3188f668db31b646388c6b0df231ba36cc6d9198e1bf466246d98e021c1c666412b8d721b5c36c86710ba616ca092c125001e04aa7f0c04906fd1c76005871d0e353f7e7b287fe9fbb173c1be4fdb8b7a08427ecc39b1faf053c5304fd589520e6a32cc5e10cb218527e9c6a10b16184a236c46d0a413f462a084149f9f01240934fcd809211f4093429b8bb2012c14d82188f3f3ef43cf4fcb906a203a7e4c0eb02c51bd635d86f48f43206c3d04fc786be080402580249f8b175420483849f8715042904fc19f7a20427dfc5dd00960e023e0c7fd0f813ef641b87688ee319c435747218e421dc27ddc1b901551fc640d87f09f7314ec7dbc3e908213ed600e81669f6704740868024822f042408b8024838f15140e34fb18a8212023ccc2030c0e089a39cc82d0e711d0e40d87428e531ca43cc4faf8a7a0cb47d6c6b90db13eae41b87bc8fcf21243f34fa9907a1e023f6c7e7109220e23f5c8070fd91c8e39187ea9f4706cc7d14fa78f821ff43b74fa38a963e8a7d2c7bd106e20427d1c32f03913e86310863e9f3f207c33247958f2a20cc41f4f9d8bee1872423c5970d55208e2fe86aa903f211c424881e8e4b1c944114f8b864a3e2a7cdcf6510713e66102820706253e061998f808ea320f43a84f979f120d525c7c31d06322e3a7cac0f103b53e4e3da8793907a1e4a7c8c36306ca14827c7c43f09313e3631982569f1714dc31986c89f1320ec3da4f87889214827c2c32b02223d8a7c1c1c9038a0cac0934f8184da0afa7bfc2ed034d3df608c81a89ef706d40a381da9ef317641c14f778ece3dd641a87729ee7214c7b8c3550f731ca43dc4f6f9ede1b8a044c2ed0112052c0d34f6f909e1e2e412878a8f1321243c44f6d81d600927b5c1b503b93da610a82469ecf19943648821107720f441d475b90921d6a3afc8070ebd3d9642488468e4f1c9c3ab41c78366044c0e34f638366071a04dc09b0351) (q (ReplayFast.packedGroup 6 0x3a9c017807f0e5a1ccc41b87fd0f7a1dec3d18668a14717e4851502f8bf2350c1e684a90c3a166c2e685cb0d521abc75b8eb306921b9c1668ebb05fa1b0c36a8c8a8e8f17a48028ea688ab061422a84ce80f73ac4004824100f507d685c8eb6827319c4354407b84863a8c755804d1c02431c03d8eaf04623a8409c8e8b094e3aba09cc48f220501ee751804d00f601bc75090d3030e431203dd0d31d460134745813900f63a8209cc177221d01ee7518e8b02ee434c1ac804d001a005c0358e61039e01ec39687350e5e04e441b87b1105a1ef43e687630e8e420c03b81231d723ad40dd81f503ee0d4c2b78a27a05e3aea439c5cb0c4219023a3c5e921b104e62fd8359009a1cb439a872b106e1ec441a87bd0e361f343a390831d7204e41e98ea710e6122c888844b06e216241c548738e6a1ec43e6838986b20e2209cce7301ce01ac73085fb009a21cc51c800b0ce2088c3578a270916031409c50c79d56013486b806f1d4238040b490c6a2070d6488150d7a1ae3aaa888ce7322223adc2e2845706e144462e686710d1e1a243578271065a0a82887c07f2032443286bd0d7034d440e2f991032219435e74581691c023a8c02690d300fe1ccc3fe877b21ae443615a90daa187018486190daa1e341dc0644489810619ac35090f10ef912162428509091143d603090f4a217018404190c3a1861df251cce731d463adc153828f147100260048e0104863ac2884c1811ce5441e1af8382a20b05fc7395103a15a0e32850d0db01060ab48508eb8a20315140e250ff906a1d1a87ec2b5044143ee2068384a1ab0d7c02290d48bd311d423b85e91d4d43e614c90f788ee1a3a87ac5ef215a020a879c3e9085d020e0fe8082a1c70adc15a90e31d71439e24586aca1c317e41b083cd20e543761ac82bd2106436c856d0ad0f9543562068380a19b102c20385208cd3063402981fd0bee0884171859104fa19a475390a38b9e439a850c4ad02c53f561b085f7079a3f5203bc5eb071500267588077001139e629e8ff28bd3171475b45c1880a14822c6c0550bdd01de2da858f0b1216342e08eaf0bd216242da858d0b823abc2c782311d42014c03b872d0e6620dc3fe87bd0ef60884156824121c23a8c259901b1d1517062fc85bf879a18722c6c5891d5616342fb90dd21411636755858d0b8242822c6ceab0b7e1704757858d1d4e0d7c02a85b51cf201f40139085081a428c1c04e798b1240a22c6c055005e171403e858d1d6d17062c490dc8b7f16d42c785891d6616fc2e08eb71d4e0d7c73c85f907920e6c8668eaf21aa17a675c85e900a6435a2f4c0770e661ff43bd82311d42088415b85e8a1ab17e41af83c9073612cc745805104623a8480d85e8a19b122c1e4835f08e6434425584a907063f747398e8b1d7201141f4805121aa05ac07384150e56151c29d88350c8e13cc3a382ef02760ae47514e799d661704753835f0b7e3adc2da8d411d5639e42d185f721420f4c23990d107063f74344868f1ce601142a3832d1c96072c0de8ae09cf3015475985c11d4e16fc75b85b51cf23abc7ec87350f621f342f78eb90b1b19c42c64fd9831202022c6c58d0b121cd439987b10ffa1f343bd838d219a122c2478fd91d4143c63d88830901320dc4048594a1df20d441550ed88fa0a6434750eb82fa39ca862d0c500f543a62bb8ebaa05707f402980838be240aa040c0810002020a873c3c90c3943961ab802f06e13f260c88fc8a1a30d7c86850df8be64032865c6710d9a1a227ecc6af05963a2a004ceb1219608c475080090bd3090475140778bf20d846a18d41010201f40bc8185004e00bc8428e8b1ce63a9c1e485cf07060e041cd844108f6101c2588520801317a40048eaf00a60634040872d106e1ef439987fd0ef61e8c03b8e8b1fb20adc75c84b321c13f660c6805303fa08844a882e3186217c413e83c91d7219a4753407780123abc029818d01021cb441b87bd0e661ff439588350e8e1e8c39a87b10fe60ad403b45e980123abc029818d01021cb441b87bd0e661ff43bd87a303fa17e415690df04420b8c74585910be209f475c8fd90cd217a2871c4b31d1543862fc836107361abc1e486711d4e433c75b5011a0221ef27ecc3611fb107060e08128a1bf0ab40048eaf031a0144040872d0e6a1ccc39588370f621ff441a87bd0fe61e8c3a3807785ca0b8c13e8076a19f00bc84e407780a23abc0c682d900ee433c75383570cd23ae424884d103d604f2867c12d07921ac60d38a608cd300bc1b8909d08963adc2e686b08bd30f2475340098bf20d841e6839b095612a47458eb900a2435439687350e661cac41b87b10ffa20d43de88310ef61e8c3a380091d4207f42f882bd044100262fc8361079a0e6c2548eb909563a2c00482b90bd1002600485e984663a8a004c5f906c20f341cd84ab1d1601442548eb90916434c0bb82e3027a04ec13e800901ce39cc86c86690d4217a475a8425039e3982334c6690cd63adc2e6868ea1973ac475590cf21954376869900ca1a3012486850db83fa17cc11050d9889611d41b88ea6a19f433c86bc2311d41433e02a90cf21a7009c017802b21a54356040807d02d6009c01790d39ce63a9c23a835f0b9e43461e98382a03707f40bb82b520360202867d0c500f943361ac81fd0be608841c682ad0916) (ReplayFast.packedGroup 6 0x1dec309908b0b723ae41628eb69fa708b405542c580120b1475085e70e6a1ccc3d887fd0f9a1dec83d82ad0ee2180c755835922350b1630282c50ee102ae004860b0156091a34fd0fb0ee51976017907f1fdd189640a84d38ffa1ccc04040ab82663abc7008ea3031a0204004865d1d72178c30581331fa6425c03883610c0e0e6c1f082031a86350439a87b1102e20c4309902d0b1616d42dc8eb31d6e1a7c75a86591d761b3476e84d301d6012423e80251f8a0fbc31184230c7e189405544d39c0204cc75780091d4606347e98361212e01c4303839b0c160f8432e87350f623ae42f18831102e184c2c5902d1d661a7c2dc8eb71d6a196475d86cd1dba16d43f98d431a8206a4269807106c2038c211841d01aa188c0af800f1f891a7e1018621044e194c15686dd0d3d188e339852101e21122269c6cd089611e4234837309a618f42b786230e2615a4290509782663abc7008ea300123a2c028871b1d72197475085e720351c6e248871a8cbb04cc7008eaf1d46063404080090c1604cc7e9807306c2181c1cd83e104063abc7008ea3031a1cd43d88817212e16242f086171d6a40f432e90c8a17f03bc29050978e661ff43d187350f62205c0048613205a16d42dc8eb31d6e19c484b86211d6a196475d86cd0d5e42fc345465d80121a8c373864f1d76407c32e85d51d65432685386a888d711ec235463980920024309902d0b6a16e47598eb70ce211f484b83850c721a227e9c1331d5e3804751818d1d56015489280808267380400490eb0266122c25484ab1d723a2c38d8ea321620b243d887350e9a3f4a858c2bd0bd13f4e0b8908e8e370ae40bb82c90f62447a164c5e31fa504ce70081330592014c2f4c22d1d410b2609990eb1c02002486c8e8b0e360b2475c85e30bd24382843c1fd04c6087a2f4c071032e00247e482ad05863a840fe82210efa1ec440b8613210e17a427742c98e3643ac86c8e8b00e204cc70082c721920b2238dd0eb21b23a2c0388133032e0d8400487350e661c6c3d887fd1d42205c3bd81fd0bce08841568163001e184c84385b50b7216ec75b90b11d4d0dc61ab8370a1b3380486c81710591436687580090e6a1ccc3d887fd102e1dec38d8ea10bce422c83d8eb9055a180c3b88eb7144f16e4309471b845a04ce75181331c02061c164c0811c0104ce87583611c02002439a81330f6201340298051102e3a847458607073644a41644133a1d60d8400487350e661ec43fe88170ef604cc038871b1d72178c04190871d42181c1cd471b8012180c75890870bce44a4750459383fa0882099c7330ffa1dec39a87b1102e43ac1b080091d16077c75080730c0e04cc1cd82c9a1b23ae20efc1fd0bce43f2099d0eb0c063a2c70081770e661ff43d187350f62205c396883706c200246a0807307360f1c8438ea70b22164c2f0802f1d6a109421087991cc20ab416482e503be1c6c5138a33140e29f409980c50015289e2738353144d43ee41a872b010143ae75590eb1c02015489187cb0ffa205487d908500f9448e7008055224543ee004911320be3adc2dd8ea708e6011487d50eba24e3aaa864cfc921d501de0fe807704c64322894c06f04060b2c81e50fb86be00242f2905f205a16d487d8eb2a17f0ab485f51279c020154892c7350f621f34891c009224317941c54fd3902e20c47e9511f8e6a1d348474669809200920b7c051223a19a40b74fcd9fde184c75385b91d6e0a647e6511d8056061403f511b891e0e3288cc07107353e1e29d839b002e0fa42ae8f86a22f002403990b31d4242d475b5115814a1482889c5b920bd43b633885d921d94386739802b02fa01fa86cc5e3210d410639a90410c21431e820873482df039c0b7813a8013436400450b980e24382233c4670a4140be21185209d630d8403884b30735207602e906e8dab20bc40d877901050026758824300111b0e23e8382891301241c1838108f610c2004d02f1d42380402990c71d621224038806d1d1642e42e78ea7005e002475c85f1203900260048eb10b9e3a9c1dd8eaf0b963acc2e68eb70b363a8c745902f1d420ad47308053218e17e46a18d4109521abc35486dd0ad20d2416681df05fa207475a86e71d761b5436181cf16c520760fe85ed04c6187c110881d0c9942e68638eb10bf242e40044489a05e3a847518e011d62431c2fc836100120e741cd848b21c6444c75b84891d723f5475783bb21463a9a244c0530be21222889d0c700120e7475885f92223173430e510f83060a3c7f6443187d21482216c42d0a2610c27f6c2b71fda020a863d0c721b309047584819905a2062863ceab00123ac48638eaf075e4362881c1bd13d9431e75890c721b3090c70050c79d56002475883a51d4e1e9486350d388e613ba40ec77d0f6220723d2c5cf0f49431e755902f1d423ac475190d300c239cc0c190c70bee3ae486bd0a10105434675b82a7051e28f2863ceab1d6200241d28ea70b9e42e61ce861ca1431dcc41a872b00f120a63be867f0f6220a284dc061214140be1188eb08f4b11d4868474590921e9417c46698e92206c398407b857211cc03d8eb70e8a19ac3d888310d4101ee225847508e639cc75b80e721350026758800900f60904038806700e638040268ea11d463a2c0bb82b5203616242f885ed1d723ad48178eaf2146))) (q (q (ReplayFast.packedGroup 6 0x392c0de82c7220227b2163c07b007e0d7c163838288ab00242f29026844f00dc7f78fa5044d0b1e04c807a82033a8c73980091d5601ec08083a31d4e424475b82c7032a3a2c16490b51d410b26117807a858f39cc751807b00123aac1d18ea721224342162c083030b403c309410180f604047458195030a3a9c755800903ab16ec2f29046830b01ec84883d5147104067398ea31d5601ec080816f845e3a82099d0a50c210406004807b03be42d43be8eb70f62424440b8ea70b76417a055c0c9013a392a03dce01001202ac1ce83bd07620f147538eab1d5e0d7c03d804d00a601447508e8b0c0e41ca03dce01001202ac1de8ea706be0f1475783b11d560e746a18d4100f604040ce847500923f841c1859b0b2e176475b8133091612a42558eb91d16178c858866b0d4220bc40d877920f617a2099cf8709d5040603d8e01001202ac1de8ea706be0f1475783b11d560e746a08e730202065c2558071045a0e6c75085df0b2e17fc75a81330efa1ec440b90d31d6e16e430786551d66435472584ef220205f4881413386be01c41cd85ff1d6a07f42cb85df1a86088410f82ad04c6058c0b08e61001e15ac0ea841d07020e0c2a08f9482033804739802b00f6002405583c51d5e0ec47558e8b01ce05ac080848b09523ae4858813b0e92206c39880788203002470080ab078a3abc1d88eab077a3a9c1ce81011d7205bc039813282df002470080ab07623aac1ce83bd1d4e0f1475781011d720d7c1cd860702673a84850908a82034284004835f0c060e6c0398ea10bce07f40368e61001a350c6a08221043e0ab413186ad0d5e3ad42b4859b0cee106c236838280f7380400480ab077a3a9c1af83c51d5e0ec4755839d00f611d402483830b2e040474584ab22310406700800901560ef4753835f078a3abc03d8475073a01241c185d91d6e3f841d88eab1d46350c6a081770202122c25284a9093e3ae42f182b90cd61a844158831106a1ec43ce874d07d20b8c09d852104fa03942a48128820338047518177001202ac1de8ea706be0f14757807b08ea0e7402483830b2e0ec4755839b00da01cc7308ea10bce077c3b988350e56073c03c800520d901ee055839d1c0200241de8ea707623aac1e28eaf1d460d7c739802b030601ec25580710736180c3038eb921ae3a8203dcea31c0239cc0c1802b015600241de8ea707623aac1e28eaf1d16039c080848b09523ae42f182b900f604ec3a6874b0f621ff441887a30d4219ac75b85d921310406055839d001238041d88eab1d4639cc0c183bd1d4e0f147578e8b222e0d7c305839b0c0e091a078c83d0fbd02ae70082c51d42014c00482c51d42179c0808361015604cc7578e0102de39cc0788e8b095e12c40c28ea7058e20543fe87331fb1061600481890cb903c60b78e731c0204cc75780f1058a3a8400485e702f2197475381850c2640b42da85b91d663adc32c908500fe1ccc3fe877b211643b475c41859c0204cc75781790c4905be70081331d5e02ac08082c51d4200242f3848b030a447439a87b10fe6205c41884d10c2618542b7858b02de3a2c2598eb90d3a1b7437f87151d7505be70081331d5e02ac1628ea10012061488e87350f62122c3f984551d6e1ccc3fe877b09a2422c75c816f21d10b1611680f082df05e43388009005644740b780e70e5a1cd415688370f6240cc3de8741102e3ad42f082271d4e0b1475985b70caa1842162c5d921961b34225905704fa040a113c3570b764252080c0ab091604cc7578e010012182c75583df06b2179402a838d0f961f143fe8835102a1cac889911d1d6e39cc82f8fef0b6a3a9c1af80490d8503c6055848b02663abc70080091d4606340788101009a014c0288ea11d16080c30384b31d72089c15682c90f621cd404041019d4603c41b081331d5e38040c680090156040416284af096612c475c85e30cba3a9c31282c7809200246a18d410c2640b42da85b91d663adc23e83851f8a1702162c0ab02663abc75180f11c0206341c786b082033a8c07881331d5e380400480ab091639cc88e87350e661ec43fe877b020212cc0388eb901060b2475082ad0f310406055848b02663abc7008ea3001239cc88e87330ffa1dec0788e8b0e36077c0b78eb91d420ab41018073207903c60998eaf1c02063400480ab0916182c75583df06b2179402a838d0cba1f2c3e28ea70ffa20d440a872b0c2640b403f85b51d66435484240ab82663abc700800901560b141638eb90bc603c40c880eb020201c41168fc91d420ab40fe805304421df43d888171f99040600482c71d7204cc757860b1d560f7c2468c8481e302ac700822d1d42014c0048e0102663abc7398185058e3ae42f1865d1d4e447439a87b1102e184c2da902d1d6616e475b86590b1e1ccc3fe877b01560b142538eab045a3a8411082ad0e5a20dc3a08e4b1c0239cc0158d431a8206f4038836101c60354211841d02ce003c07280f1020214842258fc48cb300242068edd0c821b3431085ef9d76196475a44a780aa17bc805911c858f0b1405581331d5e0b1c3b88e73094e3f223b8c0ab058a0b1c0998eaf1c0200247e98eab0c061dc41168eb71d4216e42f380530c26431c88e4fd380aa449488e42c59d1638040998eaf02f202ac0288fd31d42020400485e70e6a1ccc3d887fd102e) (ReplayFast.packedGroup 6 0x14fc19581c88ff314fc0e247f79fe6157409d47f58a72419a3f9c55d0d251f7e2b5834b1ed51f6e52b8a0303c627a23ebc15f02c60d1c2b58f6a8fab181c17247d18bf20b923e5c0c50e391ac67f9855d0d61188e7c8862289130d7c24447c580a240723dec5e720f11eee1d890808f631ad47b342c58bce0b1203bc5eb00ed1eb60298fec8f570c9c7c647a9833a42ba3d3c3ad22251e8e029910e8f33018486e478f86b2420a3bec06122191dce0fd8fda8ee31ad47f247658d723faa365c6b50d95083e0fd820e842707ec10941bf835a06fa3b1c2db1f01074e0d781d2843b07f410e438d86b20e3210fc1fd043d1b7e35b86de8dcb1adc37246e18d6e1b823acc6b51f151b1e35a86c68d931ad436446e38d6e1b8a3abc7bb0eb11bbe40386ee8e9b201c402474b900e1f5a39ac7b10e69002e3fe800a8e931ff43e54747904a1f52074c83301d11b6e41e86da8da720f43694741907a1f42378c8490de11cfe40d882e8e7b206c3b24737905a1f6a399c82d0ec509be41b826e8e3f20dc39b4595901a1652379c80b0b2914163fc85048de31fd428246ef8ff6141236dc7f70a090be63d482f88daf1eac17c46d38f4e0be2137c78f04dd03a639f80e880171c7c00546cd8d9a174c84f469d8b5218fa32cc1b3220117be29f90308bd31354834458d80c2436a2b2c3af0b1913ce100905a89d70d9480b44cf80c2408a266c0351c8912861af8fe08537080414d424b86be3f72079c1b701e50816102824a88db1aec37744498d761bc21cdc6bb0de5070e0d981c2838b06cc0e241cb8366072a10cc20104310dfe1af837e870b0d7c1c243818d721b5a1bec6b90da50b961b0839a84f7081c13d42d586ca11220ecc1b503b1075e0da81d685931ae436d422786be0e020fac35f06f907763018eb082df0d242b2413d8d763f9a080c0730f31035e1af8fbe8157098c03dc1fd21e2087a002c07b000a3aac080805b08d9002609f8024800b0b2406b80ab0cb200142598eb909563abc258848b1d4201ec871800900b211b205bc3b9044d0026004813d0bce350403d8d43058a020c1dc877d1d4e1ec405b883103e902ae32c807b000a035c0318361073617fc75a82d51d723a84236805904c6020c3bb882d0e7a02ac03d413d9a8201ec0048d430b7216ec75b80b71d4d035e1b0807b000a018c6a0813d1d42080c303816f007603ac0c78025071e4134827856b01ae0772110c6d10e2505be03d83cf1d5e04f4750800907963a9c1ce8e73044e001400485e322523ae2055c0e1015504f61ce807b079e3abc1e58ea702de0014031838f027a03ac8268163068e15ac6a080d503b906162f381fd030a088209ec39d001201ec1e58ea70bce0f3c09e8eae82f70a5c189416f8012179c002807b031e04f61138e728277142c21740b7807e0d842ec9003070211e42348430800b01ec11784eb00f63a2c750805d0202019c1b080090bce3a8c0b782b5073a41ec3ba877d0ee61de441b87b1106a206c39b87f30f3a1d242678eaf02f60ee417282e31d4e09f401f84a120de04f409d8e7301ca001400381eb03c61334225837f200604a41f8859f0162009405b8e4a89430d84250807a899f3a2c7508ea3056a002483d877910361d2402e810100f6048c1699093099e066c73980e70bde04da267cea11d460ad4524416f82de3abc745810106c201ec0048ea302f60b2475081fd0bce0ad4838877d0f621fcc40b8fef0c263a9c2da83cb2006112c26784a18916124416a8eb882df3a2c0b7807b0202048c75c84a1001217a41c1c5e3030a422a0b7c00900f604040918eb90bc6128475182c502dd048e1e7836109520b52080c10107063abc884807b0d3a3a2c004810102d2350401d80eb09e616d42dc85b70b763adc7598ea708fa0d7c09183851f8a10347c144f38d3a3a2c075807b00c6002475583831d5e0eb4279810102d2197238dc5070d63142c215465d8bca19747e5905e8d3b0e0c75781750201163e2ea90d4870713ac0808eab00123a8c2c7839d07463a9c882807b007e0d7c751816908ea0e0c1bf859f0baa1a74358458f89e63a8c0808eab0b1e4412361c75705f2201c3d646b182e63a2a31cc27d024d128603d80090b7216ec75b90911d4d0b1e3d8877c820304040048eab0bca0d6403d84a11d5e0eb41638199031e3a8c745848f071a1f2c3fe877b0592077c75045ef839e11b2163c0091d56128475783ad0202182c2798a6107ae13ac442888900120eb475190f51d720b1c00483ad0bca417c889902d0c7216d475b8eb30bfa11f486585ee8cbb07f41ac87730f8a08841c682ad0916058a279c16f00f51286275807b020200ec0cd8eab0cba0e7400483a31d4e11d480285d509e60b2475084ef0ab6122c1af8fe10a76167c34e8e8b1a86350475182b503be29243bc82d3103612843a490c10a4204ec1f580e500491a7601d80630cef03ac7f48025017a15241f584148cbb0b24750858f0cb313ac751458f8b1e01ec0cd80090bca184c40788350ee6077c745806301d6426a2e0c7c9105a1cf4063458f80f600242da85bb0e8d13ae11f807a894f0fa420a410180f608fc080446d81be3982163c455001104067558101058e025403d44558bca1c62163ceaf0012179473983ad044e3a9c6a08455106a203c3099113205a16d475b8eb30cb2)) (q (ReplayFast.packedGroup 6 0x178402b8e3f1ece013402980551d9a02047958f3d0cb611c4789874309560f1c3ea4f67894a015c71f80c91cae3b76014807c9d57129402b8e3f0192395c0148051211a18562528f5901563d442f0907d102a3cf432d86149d47012c8834e4b87163caa595c0290bc2196c531d04100f920c602b82c31c7d129602b8e3f01560b0c7a84423894a127c29040c981563d4402b8e3f01920b0e1e18f3c8193015c71f80c9009e3b72064c2c301563d442118ebf0b7a03247ac85e100ae38fc25a807e858702ac7a884231d7e16f47ac85e1058620c425ad07d216d0b0e25a8f2b00ae38fc02880531d3a3b340c382c31dd120c6064805700fa38fa211c0c900ae38fc06e8e6f009e01f402b8e3f009e02ac7a88f590e563dd41148ecd04c61062064c4b51e5602ac7a88f5900ae38fc6eb8dd30002009c001802d005e00ac75f8f131d0e108c73782291d9a098c06490770831108e2ee80a100da3f1c077841d0846083c2358eaa896b3d640558f510bc2015c71f838700aa0e2c80687c9004e00b4017802b0e6e3afc7898e870bba3cf432d8479087a20c42dc83f107be3d7423b8384896305ac03f44af88ea1282244c2351ef23ba223cc5e11d450986024883c84bb015c71f83c1076e12d47a4420f883a40ba081c28d1f7d02ae7ac8f830206395c12082311dd23b342f6820f04ba39bc04e80aa84bb0e7402b8e3f16563cac03687d109163cf41db83c11e263d243d290b91ece3a1a107c20f1e79093e2e4836e841f3d641188ecd0bda090477482391d7e015c71f81031cae00a47c18dd11bae374c6ea8f8b1c963e1c03e901b1cde3cac396872b1d3a01b47d58fbd1eea42e43e88f8d043e164c7a484b1095e1074789825d04c20abc0c685210b9e148c2448e870516083c109824f0b8e1ebc7ae884508f21b2c12585470352298a7dfc5c704253e2e1ce80571c7e040c72b80291f063d6403e872d1f563e347c58f129f1b17244194f8b87923cac2f5c5eb1f0f00a4806479f8f3e0b8a7c1c0571c7e014c7c0c2311d993dde07581da8e8706247a441039eb2015c71f8f3d047209041188ebf1dd23b3401685ed1eee0e741db83ab07823c4c7958f49008a173c3d2910721723a1c2258e9d0306039c1458a4302061d0c3bc4f779eb208c476680571c7e08e475f802d1eed3de602b81871c7d3dde7258edd81ba39ba725c5ed00a6098c03e9019043d350e1dd8f4897973c4c1db8f3c967f0f241134b2b80ae38fc1d58f3c826704cc1c54a5786de3e943084a4380ba0ad42c948898fc214121c4c389102120ae0a180f28ed7205430b47398882410a390c0390b92114c14587c30e42084a229c45306e119de2fa861c82eb40dc36f4057911205d402b8e87048608fc11b8f511dd23afc2f38ff11f822f2a0cdc835165505d679e80571d0e037c7378243047e08dc7a88ee91d7e179c2de8ff1006a1dac7de87391022038472b860f037a027421b80b080af037c737803b00ae3d240cd81751e560d8403383cf01c2090c117823f046e3cf472b8f511d9a3ba475f80590b7a00c441583b51e2620f423a8f5d200a0dfc146859f0cee084c76e8e9c905705d4795806700ae3d241e7823f1dd208bc76682431ea23cf406f8e6f10563d6441684ab1d3a05cc521417582ea222225ac7a51e2505d606f8e6f1e7a016c02b8f490336090c11f8237010e3d447748ebf075216f452b8e9d01d6197202bc0571d3a063c0ba8f2b097a3cf41d384b4911308bc76645c184623d4225acf2b01be39bc0708e57045e3b3472588070ac612d20bac0df1cde038479e8e570aea05d4121822f047e08dc7a88ecd1dd23afc1df80590bce062c2de80311796293c0c2881105b60e267de821282eb3cf41ce83cb07a23c4c4448f5080af3cf40ba8f510aea037c73781cf025a12f40708e57013a015c795806707a21f442b184b9106a142428c8ff3082a2cfc6a183b31e25015e02b83a7091e17041c4417582ea0efc521c12d045e08fc04a80991d9a0b4c77482b514853d9e40e8e9c9dbb3ddc0ef4ebb82220cac2a48f62979708dc75f85bd0c2518e601c83710426112c31c42c38586040220cc5e7043d104e209850b083120c62f283a907161f247fd8737101e2f2a238c8310065119e2388466826f039c0b681369d731e1436b4eb781d63f3a75ac271054114462888519085d3ace28b851f08553ac623e83849d5f0e1c21646298c52028e05182049d5b14e47f947d987ee3fd221dc4cf0fb210ea755c40b07093aa617f81c89d4f01740ef47bf8f7e1cdc2ba843a870716ec1c14ea59d42185a751c38b0cb604ca750c80f1d173fec2674e738b76184a730c53b081d392e02c809d099e430c3e482ad20ea05840e680c6903716ec0c240338066206a722c5c506e1380623a9106979710f430883f11795350e01f85cf044d35060e789f8979716d41134a57856a430a51cc27301e504e62fb813891130fe4019881b08761cdc3df46178c2e162430a48498ac2076241ec47d1ef120de03387d0906b15ac0ec483387f20dba418cfa5105d205e40b8ead076a3a92417c5bb0c2120b62ff82e49057196c1318bca8197087c83b80ca904b42b42c6481b87f23fd240bc3a9073e3aa2406c5d5044d202e07587d6900f144428c842a900b0bec16747fd8166009239ec5611ed51cee39e873a8ff7) (ReplayFast.packedGroup 6 0x39bc027802f00fa1cb47d582c306e2113439787330e563dd41ab829501ea07f46e88dd5043e096c17c81f703f203141a880e8894b179c7f741df852a049402b8e3f1cde013c0018f13005e01f43968fab03263d2484e8f5d058619d412e80eb08761cac7ba840b1d9a375c6e9858d1e560d8403880e3038301040e081291f321ff20cdcee9024a015c71f8e6f009e000c789802f00fa1cac7ba840b1d9a3a743be82b503be3cac7a8819b1dd2102c7668e9d056a015c71f8177087639bc0eb8d4088773ba402b8e3f1cde102c766843b030e12942cc8e9d056a073c41a89f88b33049402b8e3f00063c4c017840b1d9a166486f8f2a8b3310ec02b8e3f1dd2061c252829501d60494737804f00063c4c017807d0e621fc40388163091612ac7a482f909a1129602b8e3f08760494737804f00063c4c017807d0e563dd414a840b1d9a02ac15682d3068e0d242c9858d01d6177c2f38f2b1ea201c40af8653071e166430e443b9dd2049402b8e3f1cde013c0018f13005e01f43958f7508163b3421d8e9d05a61df415a81df1e563d440cdc1cf034e0f340cd443b82d23ba409280571c7e39bc02780031e2600bc03e872f0e661cac7ba872d1f560a542058ecd015603ac0c98f49213a3d74161825d0cea0be421081f903ee0d4c0e68f6108761bb415685931036177c7a886530b9a11ee2d4868e88430a540dd8421025110ee05581f906a61f2c7b04161852a03ac09280571c7e39bc02780031e2600bc03e872b1ff6102c766815d02c201c42458f2b0be60e3212ec2c3024a015c71f8e6f009e000c789802f00fa1cb47de829504fa0972210c0571c7e000c789802f024a39bc027807d0e5a3eac1b78fbd052a011c0208ebf1cae02bc10842f98aea3cf2161c0031e2617242dd8ebf04723d42074c2f901d21c7212ec213053e3afa092c0571c7e2f2c001c29508163b3402b8e3f1cde013c6e88dd5024a09747a487a51ea2000c75f802d0586101e2de802d0bce013c396872b1f7a3dd43b982130832164c136831f04b6097c14dc7450efe095a001c40b1d9a0a54024825d1e921e947a885e708ea015c71f8e6f009e17742f08673220e0fc4795839d1e7a133c3e487cd201a10ec83a87350006031c0f4808084bb0a542038f511e7a097414d440780ae38fc1e2829b8536015c7ec8e3e8537015c71f907d102a0a6c7a883c508f50a6e3958ffb024a395c14a804908163b340558dd71ba6173c79e825d099e3cac1e48b3f220e101c210846a824b0a54024840b1d9a39bc02b8e3f05363d442f38721107a3d742dc81251e920f14252412585363d4414a80490e4220f47ae85b900ae38fc737809d0052013c23a910706fe17741f88ebf024a1cb4161412580ae38fc014871f1f7a02c4081821303763ba413e819d02491c8602b8e3f05363d44737839d019241f440a847b88163b342f382950092184c2da85bd0b723afc229cf5d053e086214dc0571c7e00a414a840b1d9a1e947a4829b1e5617cc1d7900c8537173c14a8049167e0fa414a85cf00920f24883847b167e02b420a429588163b3402b8e3f1cde013c743802b10623ba40c180790e5a04dc7d58e9d052a16242f985e71e563d4485c8f490536428c789429b80560eec22942959cde015c71f804f08163b34743802b10623ba40c18079026e3a743958ffb052a3d4414d8f131e7a0edc2678f2b21723d2439082e784723afa14dce8700ae38fc0158e6f10623ba4027818300f20a547a885cf015617d43958ffb0ed50a564188ee900ae38fc737804f1d0e00ac0c180790e621e843968fbd1fe23afc6a18f130096177414a82e704fa086214ac0571c7e39bc74388311dd2102c766804f0056060c03c872b1eea164c3968fbd1fe23afc6a18f131e7a0f0c2ee804b055e087c12f825b20fa205405586491ba2375c6e98dd50c2e184c33085b91ec23d7410c829b052a3804056862906260d4437686d70da61e1442582530dbe2eba700c05701c5350e4188ee900ae38fc743802b1cde013c0c1807920fa20541de8e728f971bb41a641378e5643fc7ba872d03fa290c15a80e70b2208743e5813690633a1c1208f5108163b342f380571c7e00ac737804f106201f483e88150c2616f411a8ebe94c7177475142c3858601f23b4c769042518e62e486388ceb015c71f802f089611dc6a1837084f719d413d476b8c3a015c71f804f07920e7472541c1808207023a1c7e909291b3e022837e8ce70f1c70045e18bba012c1c245c180fa41f43b544238b7a298a205c5c11cde015c71f840b0586015c71f804f04523afc016807c883700bc03f440b881608a475f440b80ae38fc16180ab00ae38fc737804f0c0216f4016872d1f7a084c13e822d1dd2040c7ae8ff11d0e1784795810100e60d8483e88150c16375c6e9842108363aac32983490892108c7a4818d0c2e1d0c41683e1009217642358385203e19cc20580e2884711dc32386cf0a42108c33980ee9d5716a42cc90f70b3216a4055841b084241f440a860b00ae38fc6eb8dd31e92063430b8743105a0f84024846b070a1a442a3852101df03bc16a47439e7a1cc43f8872d1f56122c1c784d108723fd41308f128bc31cac7fd80570bc238fa30ac5a90b321a3a2f0c3b12241129625a80c98052013c03e40ab8c2a3aac74e84a50192395c7ac80ab1ea2)))) (q (q (q (ReplayFast.packedGroup 6 0x3e0677e8e2b074a3c6212ccc4b04b22d040f38a609ef30cac056825c8ddf1ad438386ee9ea314bc33e86cb200e11723b5c43f092d0e06197838088bb10fc260845c84b32d0412c876a9c7f152c71f4ee98a963e0a645c3191c9531fe2ed8218971f152c7c54b8d8a060fcc22d483f822619623b9c32b1dd11dc629385a90ee10ace05680e284b3312c5a08773056632345a082b304b214fc19b855f1f0e15fc2718c8b171e3de464442598a7e1b5c7e2835306a232342af8f870afe12f42718c03171a32146458c89190618cc297843f0cfa1b2441f88410fc21e1422e80f5051609640e246ef8dde1b22240c11309010ace1598c8509ba40e2159cb411f020acc641811309c63f2a159c48b1f8a300c2ac8337035e10fc15986950d3630c47a88c7f017a3e8c12e87f919160bf417d86fd0a5e2f2c1688839025a063c3ad81d31f93030c0714f5192fe260c7e28c030a7e40e425e8f5119163e8c7c180b3017204140c9802504460b4a7a8c52d0ab21adc29f81af0dfa19f45e58839107e3d9437887e11e7a0f8c22e864901ea15742148f63085e0bf417d806d1ea10ace4bf89831f8a300c29f82b319163e8c7c19039017a02cc05c810518fe009425e852d087e1adc7e486e11f9b1bdc8334fc99096213436d872307c612541c38fc885671bf429782b317953f2e7c0809503513f262ae80d308553e065a08f810ee63f1629f8f849f7f21343704f8b82223e0a7c0cb411f163e027cfc0bd1f453e2e29e87730f9a3e0a7c3c53d0abe1c342c14f83865e3d8a12cc0ad017a096431b8c7e9f032d043b98c4b191214fc7f9816505b2138c64583371ef32e34383863306aa1ed441d86c90a5e320a7b6c19d0ff13d9e05e81c49ec319f41494f5d872e1a4a7acc2490c6a02bc12b4f518faa0b3a6a1cd43107d3d263258f3d868a15643714f2b84fe1d12789c09501c53bb61f78fba9dd304440e14ecd8872166275fc32505ce19f43ab88451c8911ee2e9847b0c813aae2d190a69d4714cc3644e9d84920a6a746d0350dc91e363a2877f04a91d7e3af878c9d0f14fc8334e73880213fc2bc4e6f90821e147254e578bb6175c1644e4b8492095a722c6370a661b2a71fc32f1f59381629987709c030fa42074dfd865e071a6fdc67d08a5375e07a845a9bab025417781a89ba3191c7764d438fc2117241bc3ef106d350619c86e097970c8c33e86c689330a5424c4b098c961ec24fcc53b0afd214637b8584907b192c3714837819e3eea418c5130829206e2c2857f0abe1c3a3f8c4110fd7175488346ef8dde210a3e6c19d1fe51f2e1aa8f890d910a2614483fc8f93157c386858088a70c8c22986c68f3f176411347738ee6312a3cac44501e51dce0f18ae08ed7321c0f58c4a8e4317f4854471f888212da376c53d20cd1b5e26e8ff28ceb192c2cc45a990861d342bc45999f3e1b8a268c5611ef51226830825488cb1e2c13344578d3632f2229c7950525113608f8f62887718dc5844427852a1b92210c7e108b11066232852088171a6c37042f984da1d12173c31f0a5a02bc07f81be8587138c29c858085673e6c37042958fd62142144c74b1085097e23b864684bb14fc0e4421d843a0974030805f1bf5097610e8e0500ba37f210ec05100a6015474641f980a60ebc2f9807f20160e32092c3d1106d02ae081828d0f3d015e2e685cf1e21009e0348f6c800708740fc80030156015c71f8dd71ba6109c20f8125004e00b4017802b1d7e3c4c74385d108d6441a092c25d0156000c2128f2b00ae38fc79e83ab024a01f212ec0ab0006109479580571c7e3cf41d5825f03f108760fc839d043a0f24795825d04bf1cac7fd84cf1f0109761ce812500ae38fc03e81f900ae38fc01682e6843f17cc10f421d873a015c71f8f13005e07e41208ee9000608c476681250156015c71f84251e56133c3e687351ef201fa092c0ab0006015c0928e3e83f3000c05580571c7e07e4092c055024907e600180ab024a3d442f280571c7e0ec410e8027005e3c4c0158e870716015c71f8f51076217943a4881503f23afc2ee8f51144e114a10ec0571c7e3d441d885e503f23afc81480571c7e122403f41df8b7a00b4396872b1f7a3dd43b9821308320c7c12481de83f3015c71f8f5103f23cac1d881618bca05820fcc003084a02aa0efc5e700a610642c9826d067609a43c586d68337157c2244161805a4032092c4251e5503a622b8e44818b179c3094003824a015c71f8e6f009e000c789802f00fa41f440a80e9018a39cc7a840c584820312074c0c508163b342f382411ea1031609280571c7e39bc02780031e2600bc03e872b1eea1cb47de8fab06ae0a5407a840b1d9a07f46e88dd71ba63754774843b018a0ab416982cf04ee164c2c6821d03be04b413582710b12179c795825b04be0dc47a8836100e2112c85c81271e920704023844d1cae3afc04e8213051203a2062c43b033603140b08f6b0ad60582062c295033603ac0968ee9024a015c71f8e6f009e000c789802f00fa1cb47d5840b1d9a05a40c98f49213a3d74161825d0cea10840ef82b3055e031409280571c7e39bc02780031e2600bc03e872f0e661cb47d5909d1eba0b0c14a80eb0cea0974210840b1d9a1cc43f885f31e5601c479e857503ee13440e6848b02cd03162058ecd00063c4c09280571c7e) (ReplayFast.packedGroup 6 0x1f0e1958f628ceb0d0c33a44078e02101a108c3a9042118462f38610814f06cc05344f989f22e323dfc3af202d11e61d4847888e30ed423841d587460752267c5d9099d1e3e1a1883c8813153c20447398b724072115c5c7045500f602a803c8e6b0c8c7a8448188821202137c0311f1907fe0ff826e82db05b485a440b867e102a38ec55d21e519ce29d84a6843f018410f40578b96015a334c52f179503a61dd90ce806f00dc0744661864e3912226c545089918e629e87c887e70124339405f80be1e3a14bc5d707e503b614b80ec850b176414243818a960e022c8c0730fa913ce02584f28b13158427185808ae73d8c0e480a11f65102e2aa840a8a2f157c1a48448899f07d42a48f8288d702f441f42bb9eca1b8c36f850105761d12227c0d501c5108e2b580d51ed5102625f8f8e880f0ce433a44058ada0d2c22443f9809211ac3f543f58a9207221f9c04304310f4620284090a4109ee01685bd0f7503b6076827a87173eac7de8638850b0124758424f807217241b8423d8a820fa439c423b80c603ac0c7816283bf01c40ee81de84570a44109421180c211e20fdc2350549077e255900483a3114464141ab856a061209bc1e318a103de2e4803901ed01de03080768037006c81240f786de3e9c10840e783e207ac4ed40db83ca278a04fc09f03c607ac457409f914207944b2407b919a22540f888de806700cc6d3406b831201fa032c5f10f8900f61d2838a806700cc67f80e1006633fc032804506be01ac686803d1a8a33540d58ced005a013c03d809f1aaa039c03e8407214636f204fc1b70372080c039802480cb00f46a28d850b9200e41ab850f0a3e103c0358d0d03f600cc67f8cd5035606cc0dc80e119da0edc027807d00ca1cb43978fab1f7a1ccc060824f06e2084c02083f507e60c7c68f844f050a03f407f80f70e3a027c14d825703a21dfc0fb85730de101962e480392026084201ec03319fe147c0db81b30a1e06e4021803d1f8e019201ec03d00f7147c28b842b00d700cc06e8cfe80cb103c060403d80e2019c676804d1a6a019401e8d55047236f42f3901b046a35aa032c03d1aaa0194026806b19da0eac1e183b7078241046cc8dbd1b0a36cc69a806d0f4a343468f802b04763fb409b8d6a80d701940338d99075208f46de4065806633fc0218201036e06e47e380db004900f60db81b900d601ec6768065007a3f1c06dc3611b0a0e7c6cc407b80d606dc0dc83ab076e36646c280731f8d01ae28f85171fee00cc67f80430402147c0db8517037200941b0842b006633fc0dc8043036e3f1c100802506c206d406d825904560f6a019c06b099e00cc1148d54806701ac01982391b7900ce1e88ced0052014c03e872b1ff63dd43968fab00d601ec686851f0a1e02b420a81b7037206d430585e70066164c6c28fc701ae178403680691b320f7c69a838d09ca04d40988a0680d70f44676802900f633540d58d4507f236f41e185bd00d635540298b2b03be01f2035cd4507a233b41fc8dbd078601ec68681b70372080c035822d1ad6061c040872d1f563ef40198ff11b0a347c1af866887f30fe41188d5487f335141fc8d850846133e1e880e781ce33b2211c3d119da014c01481b500fa1cac7fd82590792133c6cc43f987a233b401483b71f1a1f0c11887351aaa014c03e43d180f6037c686403d836e06e401e407b8b12147c28780ad082a01ec6768517018610ac2118d8507f20e741e883cf1b7a36cc3df80328b13147c28780ad082a01ec6768517018610ac2118d8507f2019c1b081b70372162404880248b1325f412183b51b79108e033803f20520f2c2cf822680f7108c6b5807b005206dc0d980e7045208c40648d451b7a1cb42de8fab1f7a084c7c681031fe209f46c28dcd1a3e012423e8128884708b403dc0e70192406403d40e787560f0c1db8d991b7a428c6c2407b813a013c6aa807b1b92162469a81fd00520324396872b1f563ef47fd84cf1b32108c2c9907b0b2236f438e80e70482347c6b5866104723512330c51f0a1e02b420a8f8d0206361402b8049167d108e01482ad056a0af46b58003048236f411a8d45084619848558dda8b133554014804f20820324396872b1f563fec2678d990b123dd42c982ad203d16262c485e70be236f46e981dd079220cc6c2504187560f0c1e08d991b7a42e46d9501f8e563fec0db81b5099e3664038901f02cd01ee13185ed00f5108e1e185e7084540f60f28b308c2316dc30850358a6e0ca4364503390da078446447b78f0a1eda2f5c3ab0bd5123e0bc848f03f140be1b084289ea303f47a85029836e06e41af803f004900f6100803d0049409e5c08aa703ca2c4a811c5cb0c82168430e4fe5808e3f9280fc38f04b140762f18612a02f01540c6807ea01f236c0f18960a01b1684322500b983a1bf460f5005836e0c2418681b502be059c0cb82ce891b12340fc4ff58caa183a7f6c05102d601e27f5d0c700f91d962a1832d0ec9189e35f86270a41029e2a280a70142148418181c89fd33e8c0208ee89fcf054c0ab80249fcb0a7c63f4fe186be0d8c20746858d021a142d94159868e159c0ac81da9fbb153c2a88c689fb7168c2cb868e9fa70d1c0a381d69f9f159c0a481d89f97159c0a481da9f170d1c0aa81d69f0717641309107017e072a240c4d90901)) (q (ReplayFast.packedGroup 6 0x1db63b6821285230a4473a512d9db60d4c79f50b794d2286c05789eaa06f09b4842468385b60d5231dc63b0d060b226e4c6b7049240dc3c74d438cd219f46a14d998e0637223dfc02d0f7d2e1e18d8b86867b0cf485b4d6b85de3662419c1091ad516262948832845714e42c44035806a08aa827c02d00091976030865c8ddf0c7437746298c52413a895c1ef154144a6255910e977f0ce419a8333177d449e2b580d521e5449670b83b51c69448e1518261054121660f98858a1ab07ac86a5121885e0fbc060511f87d209d288cc56f2231447615282fb05a12e1e1928b86a237005400680c09057041c4155119813e23340f8889496ab15442a9854f16a9445e23982a4a227158c25b510f80e20b92886c6070b6544262a58ee9053e4402351c40d0d4544163da8354a1e343b470b90f11c69440e2cb82e4a2030cb416450ff860a3daa87ec30505f60a8a87dc54b05912e1e1948b86a1ef0ef477d50eda1da3c241d28f22a1e30e8c71050ed87620ef4779482b888e20aa875c0d703ea12842ec82a6842b085402482a69f1f1a6c6334ca986360c645594ae395c629d42628ca895c7132425f8a7e8a5714ac293852515c509d62a3840e84e709cc18782751f1d43a62a4840ea1c708041018246a0ef41dc06040bb81760092864c27106920b32415c273105540362cb900c88df07940f58ada883311bc20c503da19223240f2889c990701046414b8b97162cea54dcf171e5e0ec471440e781ce40f456840e783d607c454d40db81ce036c07389fb03de2a62870d0c91676437e0f28adaa19307ac5c5c1f11541039e0f980e681b707a406d48df8baa07d2351c5d511bd09e61a486a304f10fee1fd8b8a956b0c6c18c831d156929ce8648a7d097e29ca828d05118cd437618c831d1231436e59d81e914b543662d185970d11435e5a984bf169d0fd605e83f4a1ab07a443650d190763812867cc5f098e312a45fc8d3117e381447850cb8a52149c2928c92a0a312fc62f4671854a19c4686d0511a19432626284c9194d431e2a78494803b005400e50c181aa3f3a85bc557026a074a3c0ce4b0f021e3a84bc3350ab21c0435b831704921e3c42588531f52425c3dc82a904fe0d5285ac347084542c606a87dea15f1e3c7cd87c8a15b3e6c36450ab84da425a854c1c70d1d1a2e2ed868a89031514240412b869606cc35d832f1f3204aa853c10f038542960d681af1539174e2e98690a13f1524087909e9ee73dcc20550a3863a0b6c33487af9f123ffa3aac13520f50a060d68755050206fa372c33f0dc9093618f824d051a09fc3d750a1815a3e8a840d08118250a4e18b8292a13f02fc0e2509b97620b6c5dc5099863a1b22731c0d91cc60092800c6032001425e124831f0da51b2e19186caa12b3f9412350839dd23fa40934e8d90761b14143cfa90da60a1c12a4c9984920c9c35a8fa90da609fc6c24b8d971a32745d3863519892e3664c86311719326664c8ba2867701840ea42f986760be2352c5690b661a9432886f488a731b48418c3e84f309e4167413b8a0e04ea15fc33f0dca1a6c09882be85830cfc74682c081fb19f429780fd08a51b962aa86e4a1270564631508d86461f22842c13120f5420e16d8c12a10331b41708a849d7317e42d9428185160a0475c82528eab0c7c3a787550e8a1e1483fc2f704fe094a83dc33f0d360afc20547af8f5e21143624f6181fe3d8283cc5cd0d1541de0218041054141ce2898f6a85530c6412a41fb83f60aa2838c5bd04253bbe3568eee8d0f0cb4343854305911fbe3ab87ee99db33b46364c998c6e32627d8c5d10b9a0a9a1b9c3731f6141be83086c4a0db175c31f46e58d361b92834c5a10c7d05560aa8151004904f641e8c6c8257152c0d98e3f0256188409e48478ce2211c344505b888e148282bc2bb0f6537362b58f911b99414615085db0549413e1f6842ea09b01c40b142bb86861e2415d4d99822a3662823d01f18d9410e1a1864b04d141062a0840ea05f180c35550298ad63dea812c2af0e89181630286aaa03f3724665501b8ada3e427fbc5f51fed40662a58ee905320b22731c145106904ae35c8405027a15b42fe812a8c03180432944498ad20e6c224864f0d49396e73182b91cb5405e1c8842ca0270e8c70f500590723d942054ff78bee1bd20bac2af02e93fb61c7856308513f1e425840a9f4f17dc3554f8f85aa14820bac33b056e096c0ba4f8d873a184a7c1c36708b53d462aa878e9d6313047c74ea38a92129a41ec83d199139163b6867e9bb709cc07582a09ba70c6c18c8aae9b9b03647b54dc98e02330a6dec62b04ad36ce2b48651044a1bd42fb82469b4f1edc645412b9f2204aa6ccc215054d20c6283883085770aec1334009828a00226c2c633049209526b5c13f0f29036606c90509aab15a41cd448389b211042414d45895a13b269ac7850ea9347e2b68f7a9a1b1a241524cff8216046c0124ced987e0b7c5424cd5866a0cdc58f4c83820e00925e5c90b121e16ca4d9c9b1136616ca5c6c633172520ce299853715cd1a963528832967f0cdc1998b2c96570cd41998bb893c714cc4c4497d8b36165c357496586c640ba46fc0450709007600e8162890b0dcc2728484907b1c1c66148338d4616ca2b9c5450ae51f563c28c8a889b0cac22647c98c623a8a3e2c74b0f0d) (ReplayFast.packedGroup 6 0x14542868201200217fc0d58de30caa000a0d5d1310bfe0d9c0d58dcb1ab216dc02982c5073a0f1453182ab227611cc69187a31bc106ae32a865b1b5104ce11b8ce10266358489881ab1ac617e42ff8d691ade12c489885f91ad20e3440988150e6e41f421e8d67078a3f6221ed1310bf235a42ee804b078e089c1f88d65078610f21c6d1310bf235a430b83c31ac906ae0d582391ad106ae0998d61226208dc6708d4900a60ec42ef828f1ada115481641339a9206ac6b182391ad216ec11b8ce1074a17cc0298133051e35b432f8d6483571afc35e820106c206ac6b485d11d7106ae6a4805d046e33841c68d730be20d841de81ab0bfe35bc247882f096319541478d6c891f0ef401780531fd506ae11b8ce1005e1afc35e82010b66175c10b8d6d035620447d587d91ac90e3635e86bb02f312cc02fc6030d51017611b86bd06161aec18782cd047201746708d491ad234b402985e7096235cc2c5848f1ac2017c40a838d20fa358c20d860302f21acc2548d6680bf1af435d882f051e208c02f8d6c871b179c029880f102a3dd47fd907d0b1a0e34098841a891f44c42fe8d6f0a2a08041af850d0d7e147418885dd2002358c11b8ce1047235a4338848f1ae119c62dc82111ac9123e279851504020d7c28686bf0a3a0c442ee90011ac60c0c35c830f1fca3454015848f1ace11cc338458b877a0ec46b08d630c0644c2258c23700ba33846a480531a5a08e46b48303061e422c3bd8f7520fa203c258839d078a0ef41d88d671ac2358c89d84f3222e298a258c7391ae23f9468a802b096106ae35e86b9077a1ce43458d7080bf19546b7405d847206ac02e805f1aa634cc029902b02ee1dec83e858b1b0600bc03f83b71b49162e11c8d5302ee13cc13e87ac82db11cc344405f83560c3c18582cd00be0a3c0b68d2b1aae0ae432a8c4482db0a3c2f1805d00a640ac3bd8f7520fa203c7fa8d3702ee1eb413e84f30836361a02fc1ab00ba0c3c18582cd00be0a3c2c585b71a6e05b46ab458b8bc6183c4078f750b160f0c815869f1ab1162e2c580530589162e69582b91889017e2f1828f0cf6355c6958d590b6e197c02881770d3e184c40788151ff641f402f841b0b151a7e1de83b10b17162c6a6467b851e178c02980831eea203c0b68d391a6e40b432f83bd0762162c698428f8d7e1ae4836416d80a6020c3bd907d02ee02040bb87ad04fa014c041877b20fa106c1ce83c3078a0ec4155828f0b163624531913b08e6348c0b68de08b1717fc8988d7c851f1a5428a851b097635ec531844b08ea11cc14742ab9b2a36046db85ff2261017611c823719d6337c66e85e7055601743048cf10bfe33943cc849319b60eb4674405da1163dd440787790e7e017415b85e7046e1ef4307839d0b1616ec2dc86a119c633cc2488a6308e633a2304c6bf0d7219548368cee855708dc8988ce307060ed467341ab84720c3c18582cd046e1af435d82ab035640bc67a41ab86c21afc28e86bd0622145428686bb040206ac6a98d2b1aba01440bb8603200244c435985db1a9612a46ad841b1aa21a7c39641ab80a606ac3018dc51a7a3a9c0bb877b20fa106c6c58081073a0f145318db908ea11cc33d441b877a106a0d5c05306c21afc35e86bb040244c42d985b50bb618243e381ab0d6612a440e41ab835634f240ec6bd0a2a1aec28d86ab09711f1e30486bd0d7634cc6e28d831b8605dc359802f00fe12a43968db10d3f3eac07446098d7a1aec3048dc51b061acc1dd84a91b61182635e86bb078a0ef46c58d8109521aca155c239061e0c2c16682370d7a1aec304913105563494688867f18761acc6a0848b0d3e0ec41de8d7a8d3f08dc66d8ce48557087435e86bb05561aac67a42ab8f8e0aac34f47c78d7a1aec3558d3c85570ad40bb82ab0efa3a9c6cb42ab8d7a1aec3bc877b055641f4847807f091600bc3598d8a8d3f1af435d91348c1308dc10e8239061e0c2c16686bb0bbe18246a98cdf1a5635346ae83b10d3e1cac7fd90e707191a7e0bb83b1010111e623c8d4e8c1308dc11c86090bfa371467a8d3d1b420ec475381770d3d182611b821d04720c3c18582cd0d76182440e82b519ba34cc3568d310762165c2ef86bd0a2a1ae428d848b096e0e343e387491f5620545138d3b0d1211cc2258d2f0b76439240ec5df047208dc28a851b0b261de43bd82ab20fa1d2489b848b096e44fc6cb8d3119ca20740bb8d17211e0e741de913d1af544fe11b838d073a336c1d88d330cfe20745318d1d88ea347266dc39d046e33ac66e83a3103a338c66d913d88ea298a7fac5b71fe93e9e6c783a519ed349667a8da1074a362a688ccdf1a9a0e946a54c3b987633a46ca83a51b0130ee61d8ce3075e35ea61dc3a1077633925f7c6bd0d763e9a414c4770d1119ee693816d1bcd0a3e6a0867b1a5635346898d5b0572124c1478bee8cf70adc33d8d3b1a2234c42dc828f0cd620a42c6467b9d4e1de439f867b0926367c0b68d168cf70adc35c881d18762fbc350867b1a4944ee2ee83f28fb7036c3ed9139a272079c0f08ad6a2732cdc0f68a9ca26f1aec35651358d563572899c60309661aca898c6bf0d7a08041af85dd0b6535062f285e71a9919fe6cb8d83074a33aa2e2c7031a81114622885c50cfd44be29d90669f87076c12c4e7587d23f0a413c5f3104d))) (q (q (ReplayFast.packedGroup 6 0xee41d98f18830b090c0c242c786c20d7c1638ef5077e3bc2163c3ad074e3bf2162c18506be0b1c12182c4858f0d841af8ef3030a090c79183b51e2d0b161628efb07463cba162c3a9073e3c22155d0ed075e0f141dd8ef4851f0e841d68e18830b0614147429f8772388a147c36106be0a3c70b8e21073e38a2147c36106be0a3c1d583b71de50a3e1b0835f1df60e9478b42298a763f82108c55d12c907e62ae8520830b06141b0835f03f107ee1de901283f307e470983a71c2907e61d983a11c3d06161dd818483ab0d841b1856b01aa10aa0e8c995087227220d5c6bb0abe3e420c2c36106be0f041d78ef0809f0f0c2dd802f06de404402741838b2e168432041798b8e00e43b68450809f013c1e1807c82db0c9c31985290d91027e29c857e80f7027c03d413380720dc2062d09d1f4a3fba03bc6310c662e52030c51506163f0a01ecffb0079017e35f86bd06c2443202ec47f03a100a611482350051012e35e86bb0095015635e86bb205d012e30184a90d5100ae2dd83bd21c900a611c804b005604cc02e86bf0d7a1aec10080292262360c1ab805506c216cc2da85d70bb636fc6e1805f09661aa202fcd5303fa0c2c35c830f059e37142f882b7205619ac1638c4716ee18bc2ca4055847200ac01491311aa608dc6cb867f00be1af435d86a90d56122c15680548053012c01582391aa6014c099805d0d76177c02f86030bfa365c6e080610d5a0ab42c9877b20fa01dc67e80291b2e08dc03e8079073a19fc1d7818314c634746d840779b82365c06e8d0b00ee0eac6d24061891612b46d8818d075e07e403b80291a16037467e405f805608e46a9813306160c3c1678dc5056e0a3c6df86b9188a311c3198b7680ab2094413404b805608dc11c8cea806f1afc35e83611d7100ae099805d046e00ac01b8cdf19c6179c2dd833b19ca012c000805919b201543078609084a33c202ac5e710223eac11b80550bfe33c43048ce7046e11c406e8cd680ab0d8435f86bd040216cc2eb8cef0fb2339a025c237067633942f386bd0d76012c4078f750106164c67a82ad2265012e11b833b19ca01c42dd85e7094a33a4255804b19ea0b14307839d0c1220b4678404b8d7a1aec02f4037805600dc02a81d50762179403083b100aa115201bc02b0266017410080371a96014c025902b1eea203c06283c31af903162f38061a05a0a3c6c3404b9af61af435d8d8b009612cc30181dd0b6a1acc1ce82ad030900de02e813300c200dc1de85bb02f241f440a80c502d905e602e813300c200dc0b68053030e106a0b6c6bd0d7635340bc8d5c806f0ef42dd830b061e1a542f182cf0c2620444078fab1eea40ac6a68d5b00e203a401b8d511a2612ac064c0eb0326058a030c3bd0b761af435c85db00c2178c3098811101e20547d58f7520fa4394815844b0d220a7c6898183010101862ed83bd0b761afc28e86bd0622145428686b9040203241b085b32002177c3098811102a3eac83e90e500c2112c14f869081930ef42dd86bd0d72353406288111f564394225868880c3357469380530306106a025c6bf0a3a0c4428a850d1b1635ec1b09000805704cc0d580610096084402e802b01d605b40fd80c90b6e16e41478dce819300a41d880c50f7620540b4818d20fa197406480691a110846015847d055507ee0fd91310d7216dc2dc8d011b9e103480641fb826606ac030804b005605b41d8904882db01548988d511fca356c2dc87a7101e3fec2b28d5d0bfa11e46ac402b83f6344c015828f02d907ee0fd83b100aa0e1c898860b046e0f7c86283b100560d9c68d8d190b1e43d46908d270b6e17f41088d228557177435e86b90d1107ee0c681831a3505b66a88d57031a16dc3dd404b835601841d880550bba1af435c804b03f605b46ad41fba262177c38c8a26809701840d591310bba017435e86b9055617f40b68303061e012c0fd4367805200ac67c404b876244c42ef85dd009603ac0c98475070a0d9c6d58dad00ee16e468380690cb90d9e1d88e8b101e289c6f0865b0bd61844680840d1b9d0aae0d58061076244c42ef813305560d9c6f38ea1144d0d9e2ee86bd0d7205b2155c3b1221501860d585dd046e04cc35e86b919be0aac0b69131046e0c0c1878cf30b720184531847503f50186030839d058a339c67a82110bfa33c2155c237226233a41d690f519ea17f467886091d4906ae89885dd06be08dc09986bf0a3a0c4428a830b0a1a0c3c10081ab19be339480085ff059e33d467882b70c1231120d5d13102661ae40d582ab06ce35346cd8053201a10346c88cfb078600a42e04367855604cc0d585dd06be1afc28e83110a2a1434100900106ce0a3c6ab80031b6a014c1e287bc86cf0c0c187838c855704cc0d58303061e0d9c155838da2760f1c531847303f707ec27942aba26214542ee820106be143435f851d062240042db85df071a0aac3078d51102a0f140c684d2871b44c42ef8db9078a0634312902c86cf16dc09981ab2262177c02e8d4d00a60aac6d08367101e20547ba907d0b260ab41c68d95078a0634040438d8d7612b43564367a262177c2db82ab1b4217f47fa8d9c8557422481541aba2620d9c14781ab1a9a366c02985b70caa36742fe8da1058a0e741e28a63055611d42398d170f46367a0d5d1310bba0d7c35f851d0622) (ReplayFast.packedGroup 6 0x6340398deb006e37a4151828d0cd6300c49f87ad02f20ebc6af8d8f1b46173c02f4037802601cc6f5812319ee35d402a8dbb031a00a46a3802d0d7e1af42e6807b0b6600dc2fd8da3091a357a03dc0731bd6048c67b8d7500aa36ec0c6802b0052351c1018d5f056e1eb44a3828b077634a41308d8e80e700ac5f74055805601545f78dea80ab004c6ba84150056048c01486bf0d7a0c0c187807b0546300c5f9893f056e0ae46af8d3f0bf644a42d98da30b9e3e9a015c12319ee00ac6e38055040601cc6d1805f0052351c6ba802d055a020c0558de90bb2363c1de85910a2a0c2c7eb8fc2810701540398da30c0e048c67b8d7502ee063469f91291b7500ae02a820300e6368c02f8607005635d40148d47024633dc016830b061e17342e78de91b1e040c3b787c101d236ec7ea912905a101ce02a80730462371a039c0291a8e048c67b8d75030e09ea02ac2ad1aea00a46a3812319ee00b418586bb061e357c16782cd03ba368c2c687750ef63ef483e81030f7e37a46dd825f095a084c09c85bd1b8d00ae6ba80291a8e048c67b802d06161aec187802b055a01540398d5f059a056c0388da30b1a1dd43bd8fbd20fa040c3df8de91b7604e412f90711b8d01ce111802a80ab0c2c18782cf00de0b42015cd75024633dc35f86bd0a2a146c015807300de368c69f80551bd612ec15c8493185e08947d383b10036173c6e340558d7a1aec302402b810637ac01580551b4500ae6af8d750a3a14541c385f300561dec5218d3f00d210aa015cd5f0be6020c6f58d750052351c0918cf7005a1af435d907d0f821efc6dd802b1bd2040c3b38f75043e290c69f8069095a343c35982630bfa3792015c6b90d76211c8598bef0896363c0158dc68107357c0268d750052351c0918cf7005a0adc04187750ef63ef43a481031bd210f40388da3082e430a21ecd750052351c0918cf7005a357c02680830ef641f469f817700f1105e67b85651f4e42cc6dd407b80521af418186b9061e01ea20ac0291a8e1af435c827d051a41e46f4407b8b9a01ec83c425f8052351c35c827d051a0a2c6f4825f1a51103e6e3822f877e36ba0c7c5970d51048e6ba830b061e048c1218dc7031e37ac1178d5f059e0adc618418f831e08bc6af418f8052351c2de85e70c2620444078fbd1eea3fc47538d291a7e03ac03181dd031e19746d141239b5e08bc1218d5f1aea00a46a3830306160c3c6e383a9077e0ed46d18dbb1b1e048c8488deb059e37a415182b7051a2fca1fdc3b31b5d0fe66c78ddf0052351c28e850d1a06105c12883fa87af14fc0d986bb017a10341f48569074710541fc8fb683ab07548138aaf03c62c5a1b8c6b90d761c3a05dc817000902d600980b501750d9600980b90ff904de76d8f3b1c5a3a143d18ec681cf039c5a1813715cd0796557863515fd07560ea81e503d62a9a0eaca9503e22c4a009c013137207544b981eb11d50d8e6eb8ee886c31f843e9435f8a7e3f3219dc55f08d90c063879066858f0ca40df42c58aa21e3a114c6fb1c0908461a18dc883a30ea41e18e128027004c10841ab8dee160a0c2c6f70dd901ee41482a0804342b479e401383560f5c0c2801321620b1c19d8f87004208a416384e704b201ec21b88a911a6078c4ad407b916225ac0f188e4804316ac2ce863d0a760dc2009c3d7002626e42b490b100424462009c717137216ac2ce80130c7e0742009c3d7030a004c03d41d183560d8c1af90e903a106ae1eb86bb030a12f41b1835f09a612a41b281ab137201ec24781b31c7e0b147c8854d060202f420b430188f214a42bc8801107611f423f88be858b38fc23c848f0a9211f424388ea835716942ce836106be0b1c2af81ab0676139c30e82590b0614ec1628f1b1dfe0e8c79941ab8a7a06ac1808fac86cb42c41eb4013869615b40ed8471036a1aec1b189b9081e123c2a2846706ca150421e80128953134c1eb81850dd613cc2be84a9216201ea279c6bb08e23e440d980331fc20b14386807a89a70f5c2d5859d0c7e134c238864106c60d7c27989b9082202f488c44f39f0e0f5a269c5ab0b3a129432042c5858a273c48d8635133512c610c8246881f10142b6843d1a890cee19d840f112906ae29e81aa87af16942d5865286cb0d8c1af836508ce10641eb44a98dd6008438b44a58a8e18fa247c9730e162722243c55308ff07ac3b888fe88fb256c0f588d288f323c40f5897888e70ec470a443d880a3dec21e4471836a11c2228c3f508a111c635d901a88ab15a438a44518c8238fa0e5c32f039510f62d285af0d5e1aac20dc34b1f9510362a48f6687af150c243438d86463e5c33440218d7206cc2a58f90802716ac2ce80130042106c1c683d7037a03043228e59081a07bc4318637111910364df8637121d0f5e2068856871b106c2d5859d071a22dc32288990c6e3a221c6c41b002600841eb80c103de0e34723441b931a22a40f7887a881f0cec46681ed10b9103645781f311410f5e48780130042263406080af1c8d0e36057886286e316ac2ce836306be18fc207436f8aa217121b3cfdf0af10cee19d887103c2228219dc1e703c6215a0c2c1850b4a167430e836106be0f641218184858f06cc29f81aa858b0b144c8863712290b163188633120906160c2836106be0f5c4c14185858a0d840c282c70742)) (q (ReplayFast.packedGroup 6 0x226c49081f105162492224c2fb084505762b1815c888714fc38b440f881e25ba0aec01900460e3c7f68519097641ac26f815c871325bc24784d312de0e2422484930dba169c2cf853d0886073428d449386320c6c44b4443892616342c58573088516362d386dd0b3e146e1a9834d012a146a2c5c6b706620d1c2b9848710ca21ac1aa864b0492415a2b9c5ad0b4e1b7432985648a3b139c81844938b5a169c36e865311061594470438992de0bec249851d11720e240f185728a3b14f42d6859f0a3915ce2d685a70ca6223c47985658b4e006406a847d2182139c2a1c2e50859124e0c5834b09251476386855f1f5a048c320451b85da438c30e84e71fe5140e136875489e7152c164859f0b62406485482f0887b139c2c24353887a0d4c44981e710a910f6819889c830310f40c0886c89a725bc4e2870b030a26d2228c5ad0b3e1142149c2db04da0a4a25cc4db1fe512a64a782db127d127e23184ea893b259c490864b12f5124e45c81f1138112461f480230b623ee42ae903b07a210a4231849f05a9123e45981f11369121e44282df129d0a2e243848f051613742ad85a70b62124426881490d5612e4284903089230d4c459448f91660a2c20d8352851722cc0f188e721620a2a246c43704b1121e224888488fb03543fb43f38ac2076a145c8b305160fcc0f6888487e713441a9c1e311cd0a2e459828b06a627544e889a9129e102c425883b206a0fcc48b428b93aa0a2c23e89a90816253a23fc4e705c911f614588530f720ce4459831b06a911e6271903088e314ec818446981aa1f5a224c1ed1165110e42f81ed112d10f60c0885503e2220207ec26d01f9109e2a886e2882f1adc124864b057510563868380881f274438389c48397152c0e542d185a224b44a282e110d50fee36182e687f3118c86643f38c6627121c5c38b12322444318890287170e2c4e58635132d0e2e31b8633131d062e81e900f115906060c081f303de22720c0c8ad03da25820bfc17f030206240c58dee82ff0e2c706817f1bed0e2e0c3817d1ced0e264bd81ed11710e0e31b8f5e86eb40ec7f9853f11490dc64888e05131d0b5e16b83711d020edc73d4371874a0eac73e42d79be637c41cf8df485a30b4416e82db10d90b4643382df125d0a660d986b9065e3e62145c6fd13a109ee03480710e3509be1478e1284bf158c1c78692843f0054006821e848b1ad429786da84670ffc281845a845f1584091422581aa20d210fc561001203440ec4013819a004a0e0c2870d9506462a3863b0d7206d42b58e7508860fa421786930322056c23482c883230fa4217869302b641020c6c38f222505e62b0873d0026076a01ac3b70069024e081866b0ece43bc350408b8126022c01240418142010400941779ed605ae17d81c882c314f42b0832f1ec609747f4873d03b60284009415b8c4217fc02f415586721554213849c82671aec1a58f94817f0dd405f8410824b10fc2a78496824714ec2c141178ad20fb4327842e808b01143518385004f176416440138026009a07bc013190503a60098cfe81b3004c0aa40c58026398a004c013001102de00986a48157004c22440838026036203fc0130ae501ee0098fe680e7004c08b406b80261a12033c0131f65018600981c080bf004c2d940258026009202ec03f00ce0f2c1729003047a089a01ec03d0e55015623a81931d6d014621f804f8a5e350a025c02d00a201fa01bc03700962da43188b6c809718dc3198c06806f302c5b88635183500d613790111db9006e1b8801a805743443da401b8056006c1208dc68037006c6d1805f19ee0ec401481611a8d006e00980371bd600ac35f86bd06160c3c0258dbb009e00d46e385f92172173c3d28d3f0466006c2d98d29048a357c16b87d1002233dc15e910702d613644354035805600d46d783c3047e33da01ac51506163f0c0258dbb00aa013c01b8deb0052351c89484ab0b2e434c1f98de91a521ce47e0803480ab00ac28a830b032e3f0a027cdaf00be33dc02a80291a8e363c2e48039006e37ac015822d0482357c6e385f100ba0fc40278a571a1e196c2128de480bb00dc6f5802b045a357c2f882411b8e01546c7804b1b761ae402e83f71bbe403489483831a7d01760148d470b9200e435c80f71902295c31986431bbd01566c780551b8e0ed46d740559b1e015467b83b71b5d0156122802a809700dc6f5851506160c3c28d84bd0096363c02a8d3f097212442c88d5f05ae0af461783b90776371c0928cf680ab012c6c783fb002600dc6f5804b00aa371c2fc86bf0d7a01744bf85b280bb363c25e850d0a36173402e8de880ab00a46a38d8f0b9200e401586bd0d72178c1dc80c5016e3fbc6f48d2910220a6407581911f560e2c09980410896174c1fc404b809617e46e3822f006e012c30385f91abe018402f8cf6809700dc02580550056017c67b8061045a357a030c0291a8e37ac6e385bd203a00b440a907d00a601aa02fc23f00550156207804b802600ac35f86bd0b9e16cc4bf824500a900de28a830b03ba3f0c0258dbb006e015667b83c11b5d00de0158037048a371a01bc04b1b7608bc0ee8060805700dc6e3802b024633dc6ba80291a8e01546d181010052091a02ac5bd005a0ec413d905f18620b741c440379aea00a46a3812319ee0c0c18780551b76) (ReplayFast.packedGroup 6 0x16f4126893880cb00642cf85ad0c7a0e2c008801f1dd616e41ba405d91da232445d85b311861714422824d1ee100ae2cf85ad0c7a080c1c58ecf1bb237742e981b31f3209740e483310a46151401185af12de17442e7802b118e236c46a80bb21461dcc461402ba1ba17442e785bd03d64264124802b0b1e252a011c38b0b3e16b431e85a70ca63d6c24e85cf037a192c4e081eb11e5007e2d685a70b3e080c0e680d52162108c32982fb08a218f41c58ecf1ce23d6c02c85ed04c6032a00cc0110b5a169c2cf82030032035485884230ca60e2431f838b091e3b3c73882631eb50066008818b20ce14f414580648023007c2d685a70022037405e80192042176c38e856b0315006600f8011017a037421185d708fe0d4a008c5a70b5a081c810830900ba007c2a384a71f6e1ae41f4801909220044353823d05ca1154214401187d2167c00880230b62441c7f682d508aa0f42103c05d003e151c25386d11f6e1ae42cf801105323e640da85d706a640ec27384e3220d0176103805d12cd081e00f859f0b5a18fc0ae859c80bb007c2cf85ad0c7e057445988fb12ea18cc02e903482bb02f4751405d8b3e16b431f801f00ba24644ba90dd02ba19cc38990b10ba1017642287b910821c942cf85ad0c7e007c02e82030402081c47d88f521ba3ffc16c82470c16198c324864b123a15a485890f30b7a037433942078b3e16b431f801f064e0574339871682bb21043c280ad017a392c247401f92de007c0ae8716837b16b42d3859f0b6223840f589b282bb017400f815d037a171486e853f1fe6088417d832b040e0d543da883b0486089a103c5a70b3e080c00c8023040e080416c84a9048e0b3c166861d095a139c0af42438a7e3fcc2ae90dd0716169c2cf883b048602b43fc82d10c3a438c16c83750f9216e447642d18022008c34684e7024d090e41d8fa921ba090a110c05d003e0574387853f1fe61aec0de85c521ba0e2c0d985ad0b4e09747cc80ad01ba4084216822121c60b641aa87b51f5220ec113824384861f2448c8c8b1255090e4818c8b1245089e1b889ca8443169c2cf85be837b16b42d380d521621c4c329847c82bb007c0ae80d500ca0a2c3ef871282bb007c16880658b82159200fc01f0e1a019406e80d50b6d019600f870d00ca42c40c54065803e0a6437485a70b5a408419781b30b5e42c411085730e1a017410182011f4613cc0568247085a44441e6815d034e01942de84870b9e0c647ff87b51f52322c05d89b10c6a262205dd0d510b1019646490d512c1007e110805d003e15cc2d385ad05324084197859f040616c4100871504ba40e477480dd21f210b412383cd2221007e2d685a7003e194c03283890bad019606a847c803f1c541c485ad0b4e194c35c822100ba14f41218f99065a007c00880c10b4e167c1018019004616c410083531fe61b5c27384e30d52187411382e504b204a487182d7017613340cb89a10796000c45981bd1c9a37b40328e48879722cc07f88f7126618d449e42438aba169c00c851f08523fcc2ca8352844316b42cf864080bb16b42cf82430c82110c12180e101be16b42cf822100ba12947db42218b5a169c2168693204214542b4855d04423e6202ec5a70b3e01741e5801a8487038406f85a70b3e090c25384130a1a143c02e871a8487090c221c1b5036617ea168c28b0315090e12186b905a23e640708fa307110b460708fa305f6108c2fd42438716169417d84230bf60bec07080df0b4e004400c80230656110c0e2870f013202540938243085a0b942f487168487025411f8203040e1b9c16782d11db6108c2cf82030022081c3738099047e090c04a82cf044e09641688ed3076a3b8a2d2c0e101be16b42d385e5039204ec81085a48bcb037c2d685a70bca3e6481085fb0fbe11f438945fb812a0d4a2f2c30b0036108c04b83528bbf408421645dd92ce258421c895682bb0064011815d02cd11fe2ae85a7003240ec34984dd08fd176e06e85ad0b4e004400f902121e60302202c5ad0b4e15ac202865321e5175e211818a8ba7167c2d686410d720e2c6ef45d1937607ac47645cf918207ac49245c5866a0cdc46045c191f62274057895680570cdc0f58355131200ac4dd45bd917607ac4854565924223ec4ba895704920c9c31b90631c0911f61128019004610b42b2847d09561f5a2dcc5ad0b4e167c2d881eb03c6079c2de8bcb112e16e442f4375919e07ac0f181e7131222cc43b8f6d06e916f618c833703d6078c0f383550f6a20ec70289bb1166222c2dcc53f0f9a1fe22dbcfa3031512261938e050c6e12222d9c8cf1c0a22ea2d7c6bb06923e622d5c52913c51696286850f1f3114e629485a90cd111e629c84788b3b0a2c38b45958dae11fa2c7d025107116362a382c88b173ba420a84770c7115ce19790fa82d707640eb850702d5058e007800d02c515b607f8050824b12fc09241338ada04ca05fc549017d0a3e1d7828e83f70ed40fd42c585ba40da143c6ff0589058614c816082db1c140b64251863e0a1a126c25104990a06192828082eb098c0ba42bb8d6e0aea28dc1b51b990c360d7909684e70c3413940b7869202da28cc3291ec112ee179907e89270c9c6c240ab869202aa0dcc23d1d6606e40db8397016a00941bd8ff8831b110426b818c802742ec00987de891f))))) (q (q (q (ReplayFast.packedGroup 6 0x75c0bb8145094a002227bcfd305ea0334012404f86ba235c02788c489e7153c26684d383d625da266c1af03d625741b28930891f14bc24741338a92004c2aa8557138623743ef83e9213e04cc04143658d6a0d5c1ae835b0a5e19f41b2439b86ae0d741ad85250735089e266888682a30bd41a3854503ae3dac0a885130302089c25442f581a23e2a14cc54f06ba0d6486382990e460bd47df44cf934a1bec4d344cd891a12de0f98970895b18dc20144a980ce1962252c513044d05e60688178893b0cbc2a580450396012414283850baa15ca246c013136d0fae85e8fa31dd201043ef43d186ae0d741ad83d085330d741ac829887a314b41b0c3ff06c2116a144c35706b614cc1448e048027004c4b842459fee18720bcc0cd00ce10320aac6f7225d004e0aa89930a7605e44eb855f0afe05e44eb8013116a42c4246401382f2275c2af8155132614ec2c186f71f0e274c25e835d081a0fd407a82fb0656250402789a308d60474252801311d105e60aa89930a760d7424e84bd048a02f42068f9f07ea03d44e982fb06561bf44a0804f07a2268c08e8475094a104447483eb02f1091624e84bd0d6e0d5c1ae835906b622d40d6824509ba0f444d585310aaa14143f0872308b6116424b849501ea03fc33c812d0d2a1a6c4a0895104e20bac88e44a583ce221a24ec1552076264a248c2fb04b905560aa89c6891f0d5c1ae86690cfa4022246c1e311d10a6614c874288fb04b4112445f86fe07d4006910286fb07d446f85d906f90e6e444845a848b0e6c45a415582aa117c122852d0a7a079c7f9888707a3138c4d1424582aa06bc122855908be1adc1ab835d06b61bc43e7847d07fe02b47d183d088bf05541e882450dba10563878e86848b11f41c589d308fa117c24682450b16275a122c9d7065e09141ab84150e1a133c783448d93ae117c2af86f71c7e18ac1c0867908fa123429f835706ba0d6c29683fd0fa61f8422c84bd0b0112362c589a287170d5c1ad838a88fb05540e682450919117e1e8815588be22d423e8fa311d205841a3834b1fd202cc112812d00f60552243c105018911fe15d877e88fb274c474856108be09141ab835b0c621c1c299831d0f9221043a383fd080610dc05688a3003f14fc00f445f91d242c4112812d216a07b40aa90c1110d108631a8e4a848b0914474845f091610844e38971044a42d4096815593ae24a4325815488bf10844e3897108be148c29d853f0a7a11f4202c4db01aa101223ec35706b626bc4c388ab135a1c04318831b0f9221040f6874710fe100c04b80ad089d117e25c89aa88ab136c25c84518b0a110e29e870e88430914209d0b111d1103e26d8405871e1ac20aac35d06b225444d5869b02a90e2e18e85330c621c1c1c543cb848208fc1f0439b83da221a1c5c2890f910dd6702863710821d1c20143538ac214fc2c14245848a14f41a9437190de25746fe889e848b09140f0838a848b274c1cd8245207615741ba84050d6a09140d7835d06b615fc34685230a7e1bc41e5883912d20dc444f4405848a16142a685570afe14242858405048a15342bf850b0a12155c2ac8585112226bc1c7906b1fda12dc0a78720880b0f344af43cb930a229c19486b506ba0d6c29786f110720f2a1e8c1e311690f367f686e720d50f2e4e387c913250e6e0f1838b848a3fcc29f88b48713025c0714375848a21421b8c63120690d4e7f9824589ce221c26d84bd06ae0d741a980f11356079c12283710712275c1ba889f0a6203ec22d437583ce0d5c1ae81bb082a19e41ba84588713155c0f381af06ba0d6c35b86db03c20dd629689591f3e227a1b8c4e11345091626d84e106a626ac2ab81e7134606bc1ae835b048a25da1a9c4db06a6155c4d543538fd212f41a989aa86cb1084282435386ba0d6409784968613159c38f42d188be13dc23042cf8db20b3c384870319a50b3e36c8c790df631ea14cc35b06ba1b6a145c667103e3cf212dc25b05ba0b7c5ff425b947a0b6c52d42438a7a0b22113c1811d523eea110c1050301087e6098caf0cfa3322025c56101b2076a01ec5f3007a012a103c31906a901ce0a38fd3034203340688072840718ac37b8e3e840309b46fd41bd878602020dcce450425004600881b8802700440094041802201020c8c0110321062e008821e81170044045415b8022056a0bcc01102f106060088364816b004405a40f7802203da074c01101d1036600880d8818b004406240098022002205bc011016d032e008851a8157004405540838022020a03fc01100fd01ee008807a80e70044039406b802201aa033c01100cd017e008805e804b004401240bb8386071417d850703b5027e29f857e80cb0d0c7b7405d89c6027a011c32b07e90066124904280230044269840f00230044032802300ba0062032c011003216b42cf863f02ba017689785a70b6206040c590c12052035485886b3080900ae05e85490ad6007e06a81768033004400c801f00470cbc228401f8022006400f8e870b5a167c101863d07163b3c01180ad01ba159473890dd0ba2173c2de825b04ae16ac3c288412131008e0088019003e00ac18a82fb1d0e008c2b4839b00ba19244b3895712ea17743d8405d8022006400f859f0b5a18f41c58ddd1bb208047608e5900560c54195805d1d0e17140f580650ba2) (q (ReplayFast.packedGroup 6 0x26744688985083612fc4c340bb8aea15dc2b885290d6a0d5c1ae835b01760d2c0eb86f10f9e0ffc05681c483af15dc2ba80bb035e075c483891f117a12fc20d8908838b1dcc0e28358869714a405d86b506ae0d741ad883910821bc43a383ff015a247c41f81af117a0d2c7e5836286b320fc4834229809e08a41ac4363935612fc4d1435993560d641b884bf0df615d41ba81eb06c5075e0e3883f117a0bf417d80b90166075a1b1c6fb06c60e6e4c288d1071f11240e3436381760d8c489437592b202ec47e4371898a221a1acc9ab098612fc26280bd06e20d640f5895d107e21ba1b8c3f505f602f41b2887d10ea05e483986a686cb103405e854906c90d661ac883f10b50d9684f810509490d6646c84bf11ad08a608e86fb0aa214a435a81b306ba0d6c11481c7107e120c17d8315060602b433c8fcb0d8e20e437881af047a0dd2114c11d009e268c26784bd06120a2437d85510a521ad41ae835b0de208a2184c11110561dcc0c0814d010a068a144c1af11d108a641c81c58cd2250208ec4b7110d043626489a2814f159c220810d023a04cc053807b004a0e5418441338ace11042a281b303b23dac0bb807b0616445205dc6370511013e02788b506e2123409989ab096e0e6c05d88610736103405d88790a521bec2a886b706ae0d741ac835b045218dc3b88839108210d4378874710ea06bc201838f038a02b46c98d7701aa0f5407140bb881a14a437d85510d6e0d741ad80bb038a06bc0f586f110720d9418a86c911fa18dc4ac43658df602ec0e2852906b60d742a886b7035e1b6c4258f3d0c921bc43ff8579107210347b1850b132608a421a8fed1201071620685290df607141b281c2838b103419581c5118a123c46b40bb82923f2c7e780bb060a0bec269439b8df6154436e86b701ea13cc02484f5090e123c25681af09ee0444082839b118913de434885b044e159c04181d91ed6055c03d830703023bb227ac545021a044c27a44f381ea13cc24385450902043408e84f590de07ac42d838b8ace020c0ec838b02ed13ce360801306ae12b43888d8c890f257443e81eb021e041446b839b81063f3a099c04f1356274c099848d116a25c40f581f3099a216a099c97106e2123445a804f03d604cc4d6848711b104ce2a886b706ae133c4778ee91bfa3e7c07a88d7093a23441cd8d7f026610d426f8258899f05247e58fcf060a0bec26780bb09a73d8c05c850901e6020a267c10f020a020a266c56707a112b61ae835b0a5e22241ab835d0a5e116a24ac1eb11d1104e6fe888687a3152c06a81d902ee3fa41c5c0b300f50dc64eb848d082607ac4b841c58a8a14a40e28365815a0dd21b1c43907150a663d78e04844f111c0a9810b147104ce293835706b604cc85083fe82670d5c1ae87d30fc20d8a027c8b5009e089c00981331bfa071c41f82fd05f602e405981d705320d944cc852713790d9600985290a66262a14cc0ad00260d5c1ae835b053226f44c588dd121a1ad40d785570c6e1bc43e78402853302b41ae835b0a9e0a640d789d30d6a07ac37887cf0999052e0a0814b03010a6626988ee83af20cc041800903ad04ce113804f06ca04cc7748fe9020a0dc424a83d111ae0fac27b89a712921adc4ae869b0e060a621e8cee91f4603d4056848711a20f4421c88e2890f3ba47d180b31fd2121a24acee9020a03d47f4801306ae0d741ac899f11ba116c1f584f70fba270c4a687e70aaa1a6c24a437180260dc44cf852d131504ce00984ad0a4613d427d90cb1f0a04cc4de44ad80260d5c1ae8359095a03d40878105099e23bc4de89a5010613dc22d87df12a61f744ec87e70d36431a267c4ad020a043c07a835706ba1ad4267845b0fba1f8c3f287e70e8e1ca428280ad0026134c26684f3131514160888105021e03d4009850511ba24ec27b867d129a0a4c4b14505820a043c1ac8125025a23a40b5c08302d5133e009899f11ae020c27b87df1292133c4d3869b053112b6009835d06b212b44cf89a511ae26142a784d3017625740968709120e125c3f68e04895b004c25689bd1316141427989628a0b004c1ab835d0ee624ec33e890d08b31164803866089e7004c1ab835b015a243431b892708061f1464544ad89e623bc28280b9016612b2282c449038513ce2a7835d06b2134c3b984f30fd2125c09680bb11962314384848e89e70d5c1ae80f11076116433e8935126223e43848e0489a702b405c80b306ea12b6004822486eb0d5c1ad88cb117a2344384837486cb013c11384f306ca0dc6292852713090d96113804f09e60d940b484ad0fba134c1ab835d1dd203d422d81eb06e112b627983650aae06bc1ae835906b61f9c37884970a0a12b40f589588a0b3e8c26944ad895a3ba426944ad815a03d411084ad093a14141e889a48a0b10e44e644ad86ae0d6425644f386ca155c0d7801306ae0d741ac835b137a267c4c58fa31dd21274296822101ea116c3ee87e70de2125c256cd79039e01b468243658aae06bc009835706ba0d6c35a83651f0a1dcc29180ad0de21f3c26681eb121a12b44c544cd86ae0d6c47e84ad12b10d962ab81af099a04ce009899f06ca24ea027c2270026152423580bd1f0a3e8c206909f020a129402788dd137a04cc4cf893b035e0d92027c0f509e6274c4658709009d12960e482fb0106) (ReplayFast.packedGroup 6 0x9be87882ab04dd054652d8701152104c60958a5f151a1c1c549412b82561be43808a5c8257296437e8a8a823f04ac85880cb82a203f401d855102620f4406581f303de313c6108ad1098a0b141438ee917ee10fc08f8c4c819703f409881f303de07a456880cb16610f4638184f48263154407e803b07a207cc0f781e9189e2cc456890b51842102c16281310d3621345fb8723089a3ac462643d18dfe134a143c40b02620a1a0a8c0fd194904ae2c580fd83e603f437b83d109360544095859e893703f42b7849b0dfe07bc27d449b83de2b620a8c4b701f9036606a8225027610b400e87c300e203a203fc1310d363ac2033c2f502a2033403f84a900ce0bf405c818101b21e5224cc2970b79100606e8fa281fb07cc28280fc86970e1c24d40fd83e603f2065c3470d72152c7f480cb1dd10a1e34d849881fb149c01d8577050e3f746348c77098a10e42bc880110061d0439285b90ad603541128b890c6a1dc407e8c7d0c923e8c77480ad10160d2c20045b98b720a1e2bb8527007615442e285cb0872173426285790ffe3d94143840b176917365e28439050e192c427872501fa2dfa2e5cc4518ca102c34d82c5026221345fe8723089a3ac462e45c5a16a0f422dece05173915de63d85c5098a153c2bb852703de2b6421c85790ffe3d9420585bc8b8b00ec0f78ad48b833e3c61545bf9fd2411477445bda16a2b1a2dcc1e9167916de2058b2e8a2b145462a45b38e162a222d8c63518e916be0f58a5a8b4b16943848b108b5b2c6431b8b608b571dc45b145a7983a38145b745a595ba1bec56f459f8ade12b46cc870b19a1167621c87708b1f18d42c74595815a39ba2c7c4390b021e1c725458b83d22d1a2c0c5270e9a1d2c739457783d244aa21dc6350875159e1a186b72155159650d8e05151515163188635143d14a6318863516391496318863516f1147e825867689af0c6418e8b9686d71be4857426180920982020c4d70081097e383825e83af003c0eb42978e0e0daa0adceab02b5010e0218296827b12dc09e424d8d6a09320bac6b702e9146e06180648a2b1c2c64f450f866a0cdc590450d866a0ce419b8b2286db0cd419c8bd086d718c484c400b86da0dac00544f78a4e149453243fb85be2dda14cc24907f503f631a8664807703f40f981eb0076281a0e1c635080d00ee14c80d50846089417d830702a6055c0c08eed038600ec03d429981fa07cc0f889ec844f0c647ff416b863a0a6201dc03b01c504ce2a28567026602e40bb411b8ace089c08d80b90166020c03d81d88237159c113811b02d601ec041843287f70c940d6826d07f503f607e815921b50f460f48b3a81fb15bc1e8856309ee296c0f781e909f6143459e8c2d059e31f406a8423044a0bec0a98157030205dc0e184330a8a03a463080fd1801143652d850583d242c459d44f787a215bc52d81ef03d213dc27dcadf21621f6a08dc32b0236070a1e8c6dd0ade0f443888a5b03de07a456d84f7899a2cea1e8ca5b0ac61b742b781ef03d22b6c59d80d5084608941e882fb060e054c0ab82cf03023bb40e180e90952096c23982f11ba113d662986ff18ad10ce7b58307086605da0e5c219008e010c0e5415ba096056a05dc0bb0c390a46146829084c3203413082c889e7186c1c244d38df63282267c7eb1f6d132e255871a8993189c32944c3878a0ee470a44b7896e1c2c3848cce896f31cc3828c78895b31ec37f8c72894b0ccc19a8bba890f121c5b144959e72195479f448f836e416a01fc03f0092068a246c049025112167158e2f0caa38b212dc48504b630aa243c41b169d0f7612385e107b9121612d848394920b845f9447397fe31e433e8c5e88c712043cf848288933e040fd84731de1111e2238a4d05b6290202fc0bb00bd111e16f82e117e910ce2858fba86cf05341b3441b8cfa2ca2209c4351fc50d9e0a1802481fb0b7407e4127850e10e41b34017802e0034093440395021324655429798fe0a5c2b940cb8ad63ddc06543ff87de03a21eac59b0d390e6e387912e86af0ce41ab43958eb20dd683087aa86e7192c0324013981e19f4653400b8016004a1b8c6310c662e421b2c0f30049004e00986f286c7004c404400b8026002a1aece0108c639d21adc6730fd63ee21acc6cf09421fe2128c83b0d6a42647fe84fb04a10d5e19a8bde86970f8c0388432851302bc727425f8eb23e2410340a1815e322a025c3470096028439e4229863a1c1c3d841d78302429a009c013091a07c44b8410d815a18ac253404f815e392a009c013009e26da05fc54903660fa42b1825f017e148406780d3088e0092053cf9305250106220825f07d20dcc02086a6809f22d4053804f021a25c20e2c39507b104361b1810d099e125208ec1811f4502ee2e685cb0ae5029e05d89d3009e02ec08e84bd1bfa221c265898103d23ba405388e8823b274c4d584c5082502ee05d811c821b043444340bb845214a435a804f06ba0d6c2b880bb03ae20e437881af069607141b28288869714a41ad835d0d6a013c2b8822903ae20e437881af0176112c1a541d7817615dc29481d7038e044c18a86c70cf2120c1ab895912be1214261895486af075c22580bb03d60d2e235839a83af02ec2bb897103d6071475d834b0cd2075c4a1434b86ca235a0ebc4bf0cd224dc20d88c4838b))) (q (q (ReplayFast.packedGroup 6 0x42640b58249107242d43a28f65187a0ac42058e9f029232e2050c0a3005a1b740f28713059e007c3218b8d012a390417b8ab516b20cac299829710723d94814840708160fdc1a880a108090d468608b9a86572ad45818be5174e02bc0508781188215347bd42f7971a190c0dd81f70e661cbc04084371e7d028e01686dd03ca0b3c00f80a317c233145c6832b1745085e069802481471b7438982cf0d6e190c5c680a303c606bc10b40a38ab2078c17b8095035e0ce435b82ed1dd60d4423080a308a60dac5d844618ee604440a581a088a72f945d38c1505361e0217bcb0315760c741b542c18ab20d0c09a869b0dca0b0442782f708c907960f28c6c880f2ee47a8840688430ce47b941e5805a079400f43cd83c62c020f2c1e5079a108466140a18c961c0405044219ba62d641f68b0117c61c043258421174a0286124847f014110863808b750c6a02bc3c08555080f430461b4405a1822f6a050c63501410fde8608af687db42d45ac43818f660d520f2c6dd208e078c36e81e507022bfa0f2c1e30ab2073404a83cd1ba62aec0ea81e5079f192c124878100ca02b47e443cd8dba0e066fe8b8f0e2a017a016c02d18d90a2e57f81e316ad010e29987ca805b010c00f8643171a00b46668cc7059e1c4c5d48dd917ce0c743e488410f0a20e435a8335049205ac72584930e8a02b4057827f160a1dcc60b402d805a0a2c0168ba317c2010c6628b8d003e04f4195c1af04920cd429986b5063205ac84c848903c620e44208aff0e8a1e1413f8c8b05363042174c085004900b60218b8d0c8600b400f429b815a1dca016c83d0e2e09ec0164229a1622d62016cddd1bb200b410bcb2b0536114c10b822885370bbc775835117c633245d28b010a6642642ca8772845330545b5845302d62ec210bcbe301570c5c7ff87b510761f245d390ab188100b604a8e411bba37641768eeb06a20d3c05183491aaa02ac32485b50452085c760802d04261dbc83e8081086e44b2114cc1516d62ec41148249086e1224040802d0ed1028e6648ba517c614cc14b824901450a2e8588b5684f742c413d40439986010c8588cca8087010c13dc1e316b1010e6658b59066e007c0218b010a963e8c7c28dfd015a114c13d8be305362dac31a828a85370c5c7ff87b51f5210845d2404380862c02145cda7040d0a2608381150049010e7d18ee90086088213dc6f700bd088e2a58f851bfa017e71f847b0701010e06980850a963e14021834905da088c08b8db304f2017c123426b8d3629220abc22501aa09ec09d882d0e35054631b81031c0904c68028e0482071f5442040a38912013e7958838808b12e426d85090a160f342c2401f950a011402786c10ac2028c5348a59143628c431b90b1026215944208785191602b400f90b681472a14022804f0d82028c5288a11144a0c9c8588a5f02620dac5848555086e29542028a4e81472a14022804f039a0c743838151142628a43198249216229bc32580a3148a0aec3bf87b31072322c24982270eb21b1401881f702063ef43b04151950a011402790b1143a0c7438387c9108a1ee4360870f216a108c11280d520ce1fd42c28bbf060a0bec09d871b04f6081c75584ab05b2096c0648d0c809f2a240278a6a814728a40ac834714ce1cf42aa851a809f296c027849b02a1013e14d8a8f143a28cc18c853d216a089406a804f04d6108c17d85611f0e3fcc05182430d7206d454882890bd2128c0a984ab02ae0fbc1f6842d004a412c75586010cee1a3c04880e31ed202b416c81c885131ab400e816309de000c060868707a2096c178828884d712e400e81630182026407141c989f6392a051c18320b210bc21683ef0956443c1e7816300df0304071404f8a7a3fcc06a8225216a3e1c2b081b5099a3fa4774823b101603ac038806f100e10ac21683ed2096132432085f50ae61ea484a4045808a29aa010c64b004101160228a8514662a2452d8533052e21043c2831d0d821514051812b13e6013c4ed412b83c627b2051ca07035e1b042a28a1d0a7e1c1c18e8533052e21143dc8fff10821e1419a8e4b092602b412681c9065628f2022ca85146629ac26980451516297450f8a09025615140f183190ab20c344f787811ef228fa022c6ed140e1bdc282832d0a7a1b747f980a3097a0d3417480450c56090c343867915123d2432586351096284450a80f103c614b44ee8fa31dd2042c88480e101ea088c12384610c160fdc14540458ab2141429e826b065a011454440a38a0a028c544829b8c6a2872051c559065a14f4051826b943628447a4864b080e078c427843713ba1c9412c844d0216127433180990726182c1ed40a38aba06bc35c83430d6e09240228a5909ea0c640d98fa3015a037414d826b062618a40514045849214f47f984bd0aba15647a4864b0cea212c426884f00ca10dc7d487230e4a030c0e782590cc61a3404c84db0c16038c056804519160f6c5298a55070e1daa282ca8914b628745038a3d0c6a0c3227dc7b7044d13d652c81e313d5134e548849b9f0e2a3a1ffca230d3628b21e8c9e10d36279a162ca4b0d3629fa085c32b0f86042c0c081c881d310bc21683ef072603a2035c681021606cc35c806b05aa0fb4290408d9dfa3cbc1dd8e2a80d706cc35c806b0d02042c1c8861905aa0f6c290808d07fd) (ReplayFast.packedGroup 6 0x51c10b800901b1051e011805f01b307c455f40a39fa60bac0a382f50145017e85880d900be2e3c0e181f68417070465241c3971e15440e081f1160e2bac0e18ab283ef07c4587405f8b3e017c0f881f7023e2a420fbcf9f161d017e2b781f10e2a1d940fb8f9f0236017c08f8a7d14e613b452486ad0d363d320fbc1f313d9070e21c81c281b307cc0f880d90e061c242d28009152503660f880d900122c3c06c800903e22acc0f880d903ee002455a820b0aa200240f890c1205208d45758131159d08d6572836b15f1082e06c81c1a18207020fbc0091619070606a856b044a04fc0a2823481b307cc54881f103e6070406c89dd0236113450b8a15216a08940fb8a0e81b3093c12a844d007607cc85a8225025a082c32480d8841700ec1248319066a109c425884d109e214c41d87230f161ee470282671ffe2914533820b14c9095601d81f103e6279470288391eca0dbc85a83d0849f092418c81f103e600ac06a856b21e642d432489e1057620e40b689ea838327bc08d844d14ea29fc85a822514960b1409681c080133e143b980b901660022079c0f3022a03cc0a4808f034508d634980b521e60e244164217823e28ca105c2b7081107de09681d98d3607062058295081106c62d4829683330c7c1a0805482f3023c0cc8364805b00b4636416f86461ad474641338f0a21043ac40b187d215047e88fa11f6d013e19186b510760702016c04f16d602c4099802d00562ec40c88c15063a30445618759107207b451d90b1182e42d41a840b1805a013c59381e3158602f415483f5081a28ec17f8105021e0254039c837042e038a027c1911992013c099802d00e60b6c0588179005605ba0bcd0b516e905be1a782db062e05bc02a81ad216a2b320b7d0b5213502c685a8c3c80e700ac5d2831700e602c419a8fff046a1ed2058cabb04be07b419c8b2b145e347c5f340738d6a0c5c5f08aff066a3ffc12481ad03da0e343d98745150632b413680731879013e099802d03b2013c6618ba505c200b40dd8cd5062e0fc4319816f0cd221043c28be300aa124c64581af0362082c0fb873b016105be1708cd5062e05e402a81af169611ac5014055849218cc35a8054809f076466a8317071a0d540b787b502f2013c11ac633049209420bccb1f17aa079c0bc41d999aa1ad418b90a503aa07641458633046a078c55d824900ab015413f824d1d3908d685286b5163e2a7412485370502093402a41d999aa0c5c1c6835502de1ed4319825f06f609420bcc46b145d013e58b804f173105be5ab8cad03b2078c541846b15fd04ce0c8813c817f152405f40ab82f204ca02ac6b50f1a0a0c8378254809f079c2358a18805b01540c8802d059e013c1f5816f216a0aa2027c05503220b3c389802d0c862e346ee8dd901560b845c08c51178e31c46378235063e38141248343009d02ae0c88b8d059e02ac5c98c9d18a2135c5e6836d067a09240b8c2510f6902ae0c88b8d059e00b40b8824f199a33146378be5067242d4055424f832200b45c68171059e0c8c29983b30d9220e442287b9067a2e045e38c6b18e2105c6134171859e093c0b843b3864614cc3648839108a3d943dc833d178e31ac6388f512125093e19185330d9220e44228f650f720cf45e38c6b18e23d2459b423597020fb4628417d83b605f2101c00f001a059a02ad0b100a9076e0ed84c30119076e1d983bf0782386202ac19103b600b40b480550e2e04f484082411dd607640b886311686079c62841d998d6079c5ab41899c562a6c1d68e1e82fb4494714417198de079c5ad405583222e34016816903b6015438b813d21023baa0b7c1d904062fea02ac191171a00b40b481db045a08d411f8717027a0bc47608f531d9e3904156816f0bce014c0c4817d02e2164c7a58e891d3e1dd427884ed00aa3eac1ce844b049e3c521f6cbc718de092424443eb982a2dac6028bb102d62fea0edc1910c85058e06e87de8243058c09041d985be0b845f841c589be071207bc14105b903ce7e7882b0105002600485090a0e076c0ec830501a2020c07b80f28703023c004407f8aaa01fa13bc0950341042613b81090f290aa61548bfa86f7092455d432b812e13940d442dd812a3dfa114c3251eb106460c88c6c84070b74613419199862e9419581910406374c595822903da2c14566837b0e020b7c1c043cd81aa15ac879815b0d250dee5828abb159a1c0420b432ba16a0caa158c37b08210aa60f38b26821b0aa40868252832308a4158802d16b22a140da85470d720fa421180d50ad6430411290f305f6148409f8eab03220b521a8cf65082e101a19ec3551ffe0ce45f34229856208a2195c2b116b10ace04a82b285ef0cf43af905c8563080c1e640bf8ac602f40d983e9017e0e8a101c32f07ea080c64d425785be1082101cba507e200b412b82f7203e0c641f8802d02d20ac46768203199630fc5ac8421099a32ea17bc3f1005a0bdc858913885ef080c1f58b5880bf152c03382f50216017a158c20307d9095e0f68b0083930c640e4420387e2079c01641cb865e152c72b81ca83cb09243cb87930f0a1ed412b8203044d028e066809505120682039c09505da01ca050c31d05b60944882402d993631b4051802d0dba079438982cf003e02845ab8be1198a14cc18e83390d6e190c5c68ba31bb2)) (q (ReplayFast.packedGroup 6 0x18dc05042958196017c4fb40218df200820d8c5330361099e19a8266850f155414342018a5e0802140c48b0b81093e18b82fe846700ec14041db8b3e411a0e3c5410529071627b801e8373034c127411f82d2047a01ec3a50079069637c8b088303171c0dc4143897a076a058c56907d2150414a82970161050610181a0824b3d945b285b716a502e60758166810b050c0428b848117317c1b48c4a810b050c0458307024a05b42b781c50d820c2431b8141017202143238473034902e612c81810172433a0c0ce0510821d1c421874d0c6e0d4421a87710b02154c056883f166505060928143038a0c240c086370d82022c2b786430e2e050411e8c72838b050c0e28c788173044c32c80b908c5071618482330286022c18381251bfa3ba47d181c501ea02b40e382588613050c0458c548467022c0a18c5518f205b40a183071bfa3e8c056905117fe0c7c639858f1791071e1198c5e8303153c2a98b3482f318dc2d8414383d6050c184408582261204042865906f202cc1b3414f829e3dfa0a1c1eb060e0cf40928143010a2d3c1a7816d060e0cf40a180850c8e04941a581790c6e022c0e3414382da0494183833d06960d3c0bc86370116050c0a68181107e191c5a781c782da15bc20d81a58c861c5c7af4179869e04945b140858226136422081c70cb206940d182fd016602140bc4351886a149c1b4841309fe0ff21a7c1eb060e3ba47d1833d015a03d46fe834b011604940e28b4f04662d020e2cee91f4608840428dfd093a0712119c527086a0da42638233100215e427f84fd06c108ce3a080f104650cfe33e8ca2814f029c17f433d83d60c1c19e81130cb202b419f834b024a0d3c5b1434b811604940f58b46867f0c1c6fe833d83d604940458b4721ae2d4c19e808b024a05b42b7833f08720d2a1a7c15116410d2e323864316c21c5c5a6841b07050cfe092854f0b550cf609283071f4602b418c8b5f0b1e2c8217fc3330d0509de31b8cbe828315d479f408b860e01ce1fa82ff081a041484f80bd08d620dc039808b04ed04260a08108865714440ad8806864305040124309824a2c6a173c2e71a6a08a2183c12521c10aee09481b7217d0a6613682db20f50a4e8148c30824b42c41498125216a30aa092c29303e204941c790b5159d0a4e09290c1071e0a6414981f118cd0a4e1498ad485330a6415d86b7067e102c4258307035a017c13683210da62f241248b84860f0a64092838f15b50aee63d829985321a6c205884d0f36017c23e8762853307c4092838f161d0a4e0f88afa846b0c5c0ec4125818a04920f2c249062e0b6c0f2822705261ed433c8fa91b7a15ca092d0b1024a0a640f882352182316211ac29903e2049463081ad02da2fe485a8bc3184608d47e34299824a2bd48608aef15a605b45608aab063e42d456581d985b61082092c1c10a5604940f881d905761adc02f8423218242d41988c4f16fe2f1414c8c24857707648608c6883b306b42a784bf087e31ec35b805f01fe42d4112812d03b230845b982e70e9e1d4c3a886f10fc2200427c857883870aec5874125a16a07042958125084643041988afd15ca2ab455c81c315f1049602f854f097e03542118225066204b458781250f661ffc2bc81d9154a0c2421c831f188a2b641838abc824b3d943f38427024a19247574309863e2adc5688ac9060f0b6c7ff42eb897e14e211acb7d0ace308a065c27d019505b613e80cb04fa017c0b682eb089a1dcc1848ebb171e190c0b68b1b168e15bc38b80ad04fa0c1c70286371086160421c8b3902a208d2183cb61060e18d479f4309897a0c2486b430796c210e45a442f582320caa175c16d17150ba654f81f116710b16101911b1f6a030215dc69b159d0aae08f8a0682db09f406581eb08de1dcc15580ad04fa2e1411a816d18e50aae15581eb18f10a560db844505290aae0f581e908de2e3c52d429d973a0dc45d0411185d604420bdc29d02f5075e0eb8402853f27fc25f8a00851f047c52d426fa1e209bc155828f053d0ac61d58f2285533e6c1b7426b84d62a42065c05f019506c638484390361032e06585af140d032e0f981e90ade032c07e8b30852f15041f480d3019e02d41588024852b1aec2b48430851716cc52d41f794a207dc52f428396be1c2c59d40b1816210ba047c08f05d105b6124837502d90a0608f8a6684ef15240ae80bd099d008631983270041095686c9110849f158c7ae423d8e0a1672088c1110ee6052c13b423580be2c840f58bc88197008c3ed405f80be032c5e442178b4e3022065c0cb00be2ffa065d0b100be032c63d80a3001206d42b784ad0e2a15ac21190c1044a070418282fb06161ab42e0821702323d0c2ba81471e9a065c152907707de106210bc55106861b844268723044a04b421182fb060a0704860856f20a23d342748193032e065415085e10472085c1a583da842f0d0c6328c4f03862dfa0c6c6ff0385032e02f818d0196296a0fbca110686070c52c40cb8196008c56d418d80be07bc52d4041847a006c020818c83af131425f8a7681b31924893405f81b2017c0f88145958a031606a856b0846089417d813f028a06040eb84330189051e2118307044a113c41b838081b342c402f814701b1070e2a8864b0c6a3b320a3c1f100be00ac0f989de81b3032c51e405f80be) (ReplayFast.packedGroup 6 0x5c57841f3802e2aea0f8c017178d07be00b8afe83cb005c6614113802e2d6a084c01718e1023e41f81130212138c059814b011e068a031c07100c60f6a055cbff015630720ecc4e10bc107162ad822501aa132c2c141b18ac2055c0d841c38dee0a1a0d8c58321621c3a0d6c4370c6a190c77f4199802e2c020c6c53f0f850616050802a821b005c5a88b5d1ea22c7a050c01703620194580827b002e064416781e316b202840e08c9a8143005c0c88cc9015e05445f1406580ca3e1c03281b1216202840f281ad0632143c0f18b2116c62d7c38381c481432b145868b07157e18cc3838335049202841288acf0f6a13441138aa1010b06bc0cc4065836201946608afb181e06b40f18b5309a230e45ee85670f6a093c3808cbc80cb06c408684d1031a02140328c1f17d631246688185049e1bdc115822f196e0b9c652418597d633443da8fa90452082a032c1ad09a2070c0c28555046a13440c58c451776192c3c7824900ca212c0618fa9109208a409f8c33016a3c4a0e1c555094a0c645d98c1917e60924380864b0f1e0844210884f055e1192042c319161e2b145678085160d063608684d103620c640c68479038606b40ec8c1f19a62fac6248cb704920b6c13682f903e507660d8810d09a2070c23c81d90ac207bc37b843d02ae160a0f7c56109a207bc4fc84bd046a311c2b68c3483df1344112812d053230cc6238ebf18690766268900b183a2fcc09881c11811070e18c8b0f158a2c3456786fd03b104360d881c3021a06b418c850f03de2ca45b28b210aaa09245af87010f1e08441b9884b10a6030c7d487b9040e0acc25d41ef8362070c0f1810d961e2b145508abf035e155419c853d06320924583830d0e021e3c10886351096214c5758fa90f72043413f8206838706c40e181e5035a0c6428780d903c62d8c5af8b21038b015412f41c383622c3c5628b0d15422afc0d786fd0672157402e8af3071a066458341b1802e070c0d88b0104f6332a0d8c1ef038606c40e281b7175a42c438384d1094a1c3c624822b05b60e3465b41c583862c1c0e281f083e71e4428c41f183c62d7a0f7c1c3158a307c0f190b11651070e00b802d16de06c45cf8ab3175a070c0f18b1a83871bf426881c283d72d8c0f4c1e3161907960f18b2883b7005c7c3819083af2d4c0f18afa83632dbc00b8191036e06c40e2d0b1175d06c626881b1173e070e11a8b76836f05f458d41b18e022eaa0bec1e31565050e31a8b30811b05f40a181b1011a0edc78441b1878643da0b6c017190d047e74c81cf1cd9029e18b80a681a314bc06840d981b2047c38386fd19a1047e63986f918f503666678cd30e0231e2066c0171749032e00b8b5881571c1c60c408585b61c04210405f8c6618c45bd4041802e2f8a01dc017199100ae6368017819a00ec0f881eb03e6070c00b8085067200ac4ed80410f663d9406c8426808300ec0f8802b03e6070c0f589db00be279c02089df02b22784066824e8057033400b802b019a005c1fa8303081a017c0e1803b03e607ac0d8408580be033400b81c3007607cc0f581f1023e27c45058a810196008c20680ab02b22a4c52080f514ee2934223820080bf03340e1803b03e607ac02f8a06807700ec0f7808480772b6c066803b0386436a020c0cd02d9004602081b706220a5c00841b1817e2802065c0cd0195047e0d8811f03e607bc0f48adb00562cea0d8c08503d642c40d84085819a021452d41c3819a02120d8c0cd010a281a052c0a50c4506960e18afa81a30da4068418d8d6e1ad4669412783263ec2066c0cd024e1c2c38181f103d60ba48588b0a824f033486f812682d70d0417b4127850615bc07ed0b103b5036e1408c7a807f080c01f40cd896e3e7c06686f7096e3e7c11140d18cfa1162066c51501fa0a2a02fc05f216209f4245808505e1032e7cf8016807700ac00bc085002e07ac147401781b6021401d811f052a005c06590b113fa28044fd829f13ea28142a78317069d032e00b808501b60aac3ef8163019a03442544017810a047c14a80db007605ac0e2801713fa0a7c4fa8a0b16aa049a00bc0850076047c00b80cb14ce42d418340cb810a07dc18b803b023e032c0c685750ae2075c57181a505d629ea0c6c085023e00ec11290b5025a08cc17f82a90612153c11e40cb945628b45188a35097e153c0d84017810a032c01d8ee9002e0354405822482d7021408f829501b607dc0b589fd13e627d45058a050a1a06320b5c08503ee047c2b7806703ca08cc135830706460bfc5df87130c86092431b816b02a237641268488864728845088235141d0c1e5378a51046a2912135c11f04d628da06dc307010a047c01d834b067a036a175c03b15c60c8c08f82eb097e29c41b58a2a869f06c45048fa3015a163c4f94127824e2812175c11f14ca0bac53642ff85fe2a4a154ca7b14b22a3414c8c4484d7047c1548a2883cb02140fb80670076047c7d18ee9015a03d41358a2d142e0794523426b810a019c065803b023e15bc13541f7823e07dc512434b94aa07c44f3433d810a047c065803b05e315bc85a826b8e2a0bc412d826b1ddd0c265108a1714220a645074307810a42c406d42ff943e292c52e831903b10aa601d811f144a28d450683ff05523812119c03b023e28b452a8a1714fe08cc1ab8a470492)))) (q (q (q (ReplayFast.packedGroup 6 0x300c1ac81ac8027087c0558a3d08e600b424381af18323074606852f0a761b5c05080bd07ea103440d80130366427c1818b6f09ce10fc2ab81b10c661bbc2bd83e3074502ae239802d03ce121a016cb6f005a28f4055847318323074606852f045e2fcc0ac80132162307460f8c190df200b451e8c0d098210fc14390b517e5051609a8e92805b05140dd802d08e5088e60c8ccf0cfa32ca108c2bd1cb902a60548312827b064409e418983120a9413c82b11c4107ee6228525186507e666884571889063e2cd818e83df14f40c84149a11a19a464841318a760fa40fc407780ee2eb431a8ca282371ae40fd40fd8bda421a013c1f511be009a079c0d50859010e14984950cae196c7a940018be20002008c0170056046c004801103da07ba008c00921820932004c0090422005c1b080fd00220804011811b216a42c412f8283055e04c4084401181fa00241b08211064e07c43ac8839216242d40848417055d00261b087070022010400480cd0eb207b441c8f65008609447a890b1049d010e1b080cd0c66010418e870700121d6442087851c9602b406280d5071100260cc801706c2008c22680090a5e14cc1544009802e002407983610e0e010419a90b5008618cc008831d0d9208bc41c82f71eca3d4485882aa80870c740c88ab30466002401180f3060e088c16f804281e7052411e401181e60d84113801702361c1c0f68159056608bc2978589002207da079c361044e18cc00b80f302361c1c18e823d05d214dc19a82350f95089e00b80f305e2005c08d81ed156505c619a824902e2089a079c0c509be03ca1b0c19100750d7676c835d1dce197c772435d9db20d7432d8ee286bb195c76c42b1854a0ea471a42a5831209e41df83a71c4509e61e183c1056107ee35d80d9003506260c48a9b078a0ebc78c40b784f202da0e8c2a5089207ec0e84357872e0e4c277435183ce0d3e0f68aa083b337c46fa83b51bf1035e0ec80d686731bdc37680d886372cec18bc1e115b501162ae804503150b3e022845485932bec63381e316a50a9622482a5076e0e7c71142a59c320eac77a42939eb63d5c32f8f4084eb2d1c0f18aea8383028423941b18a76048c41885130fe106560f38c728317139c14c40d1999e07945838a89030a0344271903881a330645d5853f196610fc40d84bd09ce32240688073193d06167e281498046007a062c13f0292064485a8423216208940e080c521820c1417d82cf0e260c1c321818503163d2c6ea8115047604641bf8e4107763c520c5c193032e06541508e4101ae3c541de83a51ea642e4796416d8d9a35aa0a4d0b1218207040c58561036a108c06a822504ea03140a3805d02ae0c1417d830b0326065c2c180a503620524164818320b2150a0a4cfdb0c2a0b942ef40db8b82036c634413fa162312c85a8c8d0e02052409f8a6118620b7c642842105e6421209fc293054a05b40a48c4b044a04fc0c5811d01420cb429e8c8d0e02006c2b081b515c2321418d842105b2108c0e08ff3028e0174182819301490526112814914c205b4152853d044a054c19c831718950ce67f4838a862f07b457042a582da1c3c0e281b085331614221857e84eb055c7f9422f8c660c9c19982df0f95020e0c585610a7e0884087808302ed070e15281c304ea42c41178bd914562f0c5e98299216a2eda14cc70106720b7c20588530f72081c5b3422fa1620a6411786f7062d0a66152801f179242c413a8beb0e0242d4112812d17ba2eec0f68299157e11345d94317836a0f3418b434b8ac21a3213ac1c30bd22f5a0e1c2a514662f240e18274838b07142c2427583da2afa0e1c1c321622f7474384cd0e1d070e85882a503861b0413a839b003d09d65f58bc903861c1c1a741ad86d206b20e1c43f1792112c152835704ea122c2b090b502ae0d2c818858317da2ef451a84bd038509d6152856106a2007c51a83e908e20f3406a842b078e09d21a8c48b089615840da842301aa089417d830b06a22f445f6853b07d2056c311858c86af2f245f582a507e2007c1a8c701069f130421f8287216a2eea1a5c53d09de40c2152c561036a13440c590b1069e112c2118225038243040a380c5060a0bec185834b02ae3fcc0648197014a01945e440a5a0ee0294152434f88f22f5a1a5c51d09ce114219ec70f0b09056e1f4855d0fe6056c217432380660d7218bc55d0d1a40ec1f48fd12082006c1fc43118b2e41a2187caa90c662bb2186c529162a18cc5a442ff8b5a2d12135cab108762ba2014c30f00520a8211ac235005605a417f81e7216a032a089c11304d50b9e18e87ca8227044c0f182e6812706640f180ca80030adc33580930d42000436a43098abe161c2bf402da182028200bc0170059064600b8190803f005c00f421f802e087a183c01717190bfe00b8cec85f3005c59f42f7802e30da178c01714310bae00b8b1e85d3005c51742e7802e2c0a159c01715990abe00b8c268557005c62142a9802e323a14fc01716950a5600b8c5a851f005c5ea428b802e32c2141c01718c50a0600b8a9c84ff005c5a1427b802e2cb2136c017166d09ae00b8c6e84bf005c6284251802e29e2127c017150d093600b8a82847b005c4f44235802e2a12119c01716e908ae00b8b168447005c5c94211802e2e02105c0171731080600b8ad683ef) (ReplayFast.packedGroup 6 0x3ec03f87ef037d006e85880090ac204440914019a16200242b080310032048c37b801b021900c600c90b1001e2c1c04880090bde0d4c29f870f00623fa41978fa31dd20384059808301d601ec826815a80630564268806709dd00b67708e11054a3b5a00cd0b100120d2c0078561053211542738b070a7e0d4c048870f1f3e05842df8ee9093a042c0358062801f42c40074011992a324465180511811003e018800908460c2c086801f216a03540e1804b0ac20ce4008801900b2003c0ab8c49194a0b7c31a81ed03922c3c0568176801f002411280310022003c016904b1d56158414c84230616043406a81b50696026406084eb070a14fc313807d0ca501665d780198022002419c803108460c2c086801f216a012c0e1864b00320fec02c8b9f04ae0bcc15f4059a16a00645bb401180121154008401980120ce42b082990062108c185810d003e42d402581c3039a0c6400382df090630cc31a81ed00322b3c008844d09dd0066004809908aa0f3c2aa8c38800f0c64124864b0d6e0cd410387b30f6a3d943c484171f521b7c3c7801904ce17c4280805903fa164c36987750eee19bc83a80c7000e02740ff81c904a608343168362805b00242b0829908460c2c08690b501aa0894018802d085a1c3c25580712172202c774816f0182007427780e30d0e08fc12d835c8123002442483f301ba1242025c04b216203040628011801208940a980110bd2108c185810d05f603542b082990e1e12ac2be80f30856009c28f83ef01220742062c04b21620304062800908460c2c08682fb060a42d406a822515b60074071823f046e08ec15080db0d5a096c72840c18012108c185810d216a03541128099081e038c018801d801e0074060416f8012108c185810d01aa08942b081b50c86060c19590590a7a148421687f707de44a425580310132003c037404ba16200242f783530a7e15843878ee91fd23e8c2008f9f065e058404180e1009602cc424807b01d641340ad834b210612741ed806b8472090403590fc82b713bc130847703a2408c121413d84d62acc31a830e80bf31e402f8b830c6605e464f413b98923e1c62341199e623c6c8948e94822711d47dc41118e1e1ae4086c55d036a035441a83e921e604c40ad903b1cc23aac24f410982aa09241ca41039e0a3c841498e3281cf389c1418e30819b25f47ce40cb83da007a051c4e7013d00c6004856103160312010c2490c963cf4425883b1f5206bc1a186b7064e00840b784930f561b4c362852f006219b40c040938bfe10941728041a236038a01dce2f1e6a0ac478e402d8276419a015c585001100a607f81b0802f1c3c0914009802e00a400481110146024c0154009805600b40f280090196007a014c03b00520104136402980760d84016813d002e00a4020827f045609ec70282df1082007c0f282eb0f0a08a40a8829b0501010600481e4805300ec1b080290a5e00b409e81e506c20644004830d05f20b9a01dc017027a00a401680cd008200ac0c8803b06320644183852f03c602c40f380ad003e1dcc0cc402d805a0792058c1030d9102ae177809501c6030c06980cf04d209941448649043637540d084292172091a016c02b005a0024049402d8046005a014c01703ca00240738029052a008c0fb402983ca002400b8191089a044c016813d03ca039c00b844d03aa09240048191005208041368537072a008405680b1021100a60f2813d01ce005c22681d50c6600240c880ab012a0bbc08c82f50352068401484d90332078c3ac8839038e3d9408641c78a8215a40e38323052e0c44887869283ab00240ea40e783ca002409e801703220c1c105844d005a075400481910226002419385890d9221043c280e704520662105c00903220a2c105828f052a0a7c15481f702a2079c0568773003d083e1948327156507de0fb81e3053d077e0d081a903a20b1427581df041e038a065c1e701950bfe26e806485ef39e419e42e9905a0ba2178cc7718ca306459c850318510ba606787f681030e74040413f877604fa16bc3bd027d0af61dc813e856f0edc09f42b5876a04fa159c3c1027d0ac61d8813e855f0ebc09f42ab875a04fa152c3ab027d0a4e1d2813e850f0e8409f4283873e04fa13cc3c5027d09be1e1813e84bf0efc09f424b8c1a04fa0e2c3d30495020e0828082802307140084029860600a20e1c1c3001107be0f7910081fb016407e87771032098c2f6861f0c9901ae0f7806a80ab0c9c02a42598a661262128c15b223d084612882111cbe0ad47334211856e0842128ce5b1cc9093e6ed82a11d6a43fc0b3424b803e138c125424d861a0bfa099c133092502460488087004905fe0d4817f003d023604683e1027d08f659d870116c908d621b813e846730641708c7281f3306407c8b06845f0284639422783da31ca0d8c13f03621f4416b415f8dda064203ec391202e17d40e8400f801a003c234815e805f00bc2dd83bd096a01f210fc4c118bd06261ef8189027d07461ed81d1027d07ce137813e83e30da409f41718c6605c20ecc387202904fe12c813f191106c60ec81b11cfa0f0c73f41b1877a0edc74141ad94c6448a055c0090fb500b600b844d03e207940f9800903c60baa009c21f08e600b424380ab147a004c0d681e3158906b65b7853f18123064606881b09ce)) (q (ReplayFast.packedGroup 6 0xb6400781fb049a00dc00a801a803b0d7c004401586660d543d987b50fce20ec00a401b993e034413b8b9c802b005414e83710c6a325a00ac557026a125c0a4843f196900160049039003e001402280091cf20024002855b00020b6400f800f0bd21b5c2c285230dee02743218299012a09041778015011a191c25086cf0346038c0ee84250dea0cc400d848708e60b9c0f4401b9e763d3c12f8f46802b006c00a82ab056238da00ace2504f23c92002c001003e001400a401b9c723d141578f26802b002404a8241011a0624756845e80273fcc00440058002007c00783cb002600fc0024013803e000417780a10012025c12083cb045a16d41bb85d90baa25f47f9853d0382019402f8f3b1c7a3b2c0de80030be241f440a8f8c800b414c00440018012007c007809500020014273809b034e03ac1018167002a01a481c806e800b000400f80950012001400e801b030a3a1c04a859100120074007801b005a00e4021819301ea14fc2718079023612f42bd802501c608841cc8013039602ec12340138dee1c3c36e8012807325f406684b08027016402880e3015a003c00981fb049a011c1088039039e3a3a009c0590c86000c00980831db50166323864300be11cc03e4051988a088c0538c18802705943218009008e004c008813b16ee2eec29980b08027191c16d82b900263a6a023c1fb05b600da021c53f03423ba47b181dd221e0bec2ae8e870bfe1bd4387402d8406043c0d0401d801e069c0bf80710171006e04a8009001e00b4321801d008e157400680930fa20b94301833b0036036402181f8808f190c02f80090aba003404982e50c060cec06d8002803b003c004809509c601e408d85910af615f400e402d801e002404a84e300f2046c2c8853d02be15ec00ec00d0fa20b9412385a303be011c012807a801b0034069807a800b000400f8087000a01440af80090a7a003c04a84e300f2046c2bd870d03a20d34356823920460074019800301b6028419681ef0d0244442d0802d0342041c076817b05aa0264102402d801e016200ec0090e1a1bdc00784e300f200b40508009001e138c03c81d120460cb40f78679003a03d40d08059858a376c07180d302cd00b635686f7014a036c0d78103005a016464f8bc1189e2dec6108ad118ae195c0b582c1064a05d202cc23518e5007600484e3097a003c02c801d03c62d3c0f882d1024a1f7202ccb4703c600c2028c005001e007c0048001012a021c271807903a208e406680630af615f4028809503a2095438782390c86019c37a90fd03820162033c643006602540e882550dee08e408d86490cee166c0338d6b054e041c16a852107de107c03740678c86003c0e080af1e75018e0e886430012138c01e80d90abe066c236830505f617d488882a305fe070402f805980b23cea01ec643001e01447208f2d05263c52002c009030a14fc007801f0002025404384e300f212f40e882390462033481180a90abe3e1c2c182550dee030407a8193000a01641118039846a0042002c0050072018c0358067051a3a3c7058ed51da200f476140c1801214fc2af85830dee07447c382552046003c7b182fb0dea19240578005020604dc0fd805f006e0a4416d8ede815f0744811860b00b2088c2438473046a06bc19b8b95015e00dc319833f192502be11a80830cc62084651801319322f3a054c0090a7e02a477483008153007c0048087012a003c00084e300f207441188193020a02a420a8008815304742008074810f000400f80950012003c0d3817f01d6059c03486b08003007c00484dd1cf2007c00484dd0b0a007c00484dd1d5a007c3878643012a02a400484dd034e05340bf848b015e03042508091020200040438e371c360af471c4087810e3c2c13c8f0c810f0b5c09f8f4480030e1c001812d047209542fc80010232021c71640c1803e01160228008816717841e48246815f05fc81f84b301220f741ec861b00920c22048c4a1012102a600484dd20720024054853d013902a636b8008814b2c4c0a18b38813b003c028409981521482048c0911c4a38dc1438e1a8123024478582af1ded024609f82931e49021e09f8efe8003020c0438e091c06000471e4087856e0acc78540839c1e0adc769407fa072002200dc6430036000a032c00900ca190c0e0864700be3d3a03ecf111c7a0adc79d407b81c6024c890402580da033c20e8289004a041415d407986fe12840a0406b8b86172477f4039800a413c01c8e1480cf087410987670ede3dd483e80791bfe381c70f877d1c15018e74b8e311e3e3b2401e8f0280b3016477c82a51c39016615b80e680a3017c00dc01b0499012e58d81e3170900c6575801d956618d4583401b83c604f200cc1a702fe0234075848c801f006c00e801f0032003c113401da18242d4004801d003600642b0803121620a6427380ca8063003c00d8c9f001200741a580190ac22e0c6148c6518ba0c9405790b1193e14d414c8c7709ce00c400f401da16a089400d804b003e00740078c9f003206ec02c8051024208cc07c81ed1c8602bc5c14059803a08fc2274051803a113c004856101be08dc043823b20aa093a025c147003b046c00d80190376003c0048561036a03740b1911b109241547b58299060a0d1c064801d00ba065c02581570149012e0dd822e8063) (ReplayFast.packedGroup 6 0x1d6458d40178012000429d800d0abe160c37b8f870026003c00284e300222d3c36b84bd05fe2c9459a8a990ada31e2008c00d000201cc00e801103c62afa008c01d0012005c7c381e9003a05f400e8009002e3e1c00d801103c600863198ca90012001437b800d09c6139c000801f015a02c42978af2803f0d6c0b68672803b0024000800d002e3e1c63c801b000a00442bd86f7170a2f2456d824907d20d043ac8109026620e405682090f1202aa00dc00d00221bdc004800509c6000429d86d7097a0bfc63c8c6718be2b6c2b68bfe802f0044004800d000214ec36b801d0036319c0008009001a0014008857b002e1bdc27184bd0aae31ec5c28c5f17922b6c5ff843f04921e3c29880ff06e6212c06180f11f06094200dc0090036001200ec0050012003417f8011003715ec00cc00d05de00040048017065a001427184e70a761b5c1f48273035a3ee406e8250802300248978000801b296c00c80110036003450e8a33151e2a2431980208037006400480010a762a442af8a33151e06ac008812b143a00440048185147a2a240428170803300047cf812b0021004e0028001001206cc1fa840d1f3e0c0c2ae83e9017e0574098846707aa03ba008c00f140d0036000815500110016004903b0001000e6398b850c6a3152000c0010012007c04a82ed003600140c282710006139c27190eb001a074411882392046004c008870f065a07bc150813903260b4a008c0091f5e0042009c4e70abe43241a481270489004606c803c801b0024273809500360bb42c8800d1ed21644004801105ca157403d8603019e0c84169401180da0102006c0090fa21574006400380020014004818504fa007c04a82ed0112375416e8f7d0512045400880130a0e14f414c8643013a1b7400c800307c2033c118861b022e02da001c01f05da0ab41c28285079202cc2da82cb000600740408e0f1c7238f417185e30cd641943ce401d8e6241f43d0881505c63b8c2f18f8c80330f6427981888023002404a801b0112375414482e905da3df400884a103e6408c04840118022003c01881e300962d1c31a8b5e802300246ea8089051203d404a802b0dee3fcc06785230a7a038c02f8c79015a083c36488430e4e0b1c56d4005801200442c280010012004400f80950036001474380a0800b002400f84e70002001400885170abe0b0c17680951f0e016400e81c501ae06841658246802300240008005003e025400d870d0c86004402f801909ce138c323847300b23cec71e81c504de3d3a00cc009000a1c3400f8001012a006c00883490abe1aec176808901ee05fc00c801d812a002402e84a100b1006604a800902fe190c02f80330d1a027c323847300c200640948f3b1c7a3954118823900923b2c75e8f1100a600d200dc4dd029d004600480050abe007c05080a300120004002870d003e028404786470366190c37b83490abe1aec1768095001e00741188ff7048a009425e802703420b3407a810505fa097406e806100ea0e1c00d8011005208d41118057056e38f2014c6471e76121c73581cf0231006e00f80a1037601dc00d40278326052c3fc40258012009c00f401d8012007c05090390012007c00080a1011e0d6429f81bb000a1c34321855f0d760bb404a81d10b22010c1238193021e086416980250b2e1b9c172804d003a00a47868f33056e38e2014c6dd001e093400d811f0cae3b1407e8e68803b002400f80010142023c1ac81bb0c86025400e801b0cbe092c32a8485005e3c0200ec647003a3c447878eff0cb6088a00ec2b505ae38b2002c01f00020bb404a8009000a00a427384e309ba0bfc1ac801d006e1c3c0e881cb0b22091a01bc009003e000401480051d0e0bfa00ec009003e0004014800505fe14fc27184e709ba0bb41189023003a0c02014c005012a00240a78027a0720282002c00505ee002200ec0270bee3f6c00e40278c3a44440c7801d84860bf440240058012139c26e8004802b2ffc6338b8518aa31cc63d8bc90aae18d418f83ce800b003c59d800518ce2e1462a8c7318f62f242ab8635046a19d2002c33900110006004801f00020b6400284e709c613740cf819d002a0074013824105de076c004853d001e1ab406d802903ea1b3c46f845f06fa412c00186f705e200dc71d8e531e523d542f58f36806f197c32a803a805300240e8815f0af600345ff8adb0052317a013c00909ba138c0cb84e7001e02840eb80090a7a0cb40138ca905b2003c7c3803716ca2cbc21086f702bd00de35681e315d62bcc56781a503e2051200ec015003e0004002800f003a017c01b80390c6e06da01cc05f001e07aa01bc01f000a000400a801d00be003c13a401d801213742718197003a00dc00782ef0c8607043238e9b059204d4615403785de028200ec2ef003900b60078b3a803b003c00484e3169e0bfc63c8a9916622c4c75f8b24802b007c0008005033a067c00484e309ce003c0c28ee90c8e09043218015003a121c79d8f4f04de38f200ec015000a007c00484e709ba00040ce8ee9030a067c3fc84e306b2007402c853f1ec60c5405681bb05b20cdc1aa87b5107600dc0168216806f327c0688259197d00b60a48be903922eb200ac005003e002427384dd000206747748185033e138c1ac824103a200741c380590a7e3d8c18a81bb097a))) (q (q (ReplayFast.packedGroup 5 0x14007801503ce2d4a00ac009059e00242f482d9002a003c000800900321fec1a8401985b243ac000800f003206545af401981c2000400781e7169e2d1c0f88018802f0b640028001001e00246338c731676156c00b801518aa078456d853f089a06343fd809f097212bc070808b003308d40c38e14802b00242ad853b07d206e400a84db09aa44bc08d848f016a3ee4253835b0d9a085200bcc731792002400b81551792005c5ff8001001e2cec5c2808518f23e7c18d401797fe0024000800f16762e140028c6702d231540f08adb0a7e3a1c2f484b90dee022c11a8359010a31e40b985bf1d21005681d80088027000418b802c801708d477f4005801e001459d8001069e002c007800516762c6c18c8b5f00123e7c7d18f87168e03845b2823d0c6a15541e78b208017003c0028b1b16762d7c000800916c61c1c319800b168e14cc0f68aa10a1e2c84173815105c2004605687fb1651002e007800516be2d8c0078b1b16761c1c000800b1542008c59482e102e22c82005c00f167607b400040058002003c006831b0012004429d8005001a2e140058c790c66000401180bd081a206c5ff87350226317a008c005001a2e140058c790c660c9c000812f0aae06bc007800918aa190c2998011063611345ff8bc906d60d041248c7b009e157c743875d0d1a1bdc0e982350f6201541318edb045a3b1a008c005001a2e140058c790c660004007800918be1cd45ff80110ff60c6a008c00d18be000410f800b18f200145c28633064e1ad40978557035e002405680dd0032004a005c00d000204bc2ab81af02d2002429e801115b63e7c7d18f8708023ba462a800301c231ec07a86b7002a087c24e8c5f087e14b4005810b002e1f7422d845d011619e42ae903906ae03a40f7887307b50066296843f0efe005e3f386f1092e0f8c0ec400b80222b6c7cf8c5518be14b421f8001043e0d1435b8ee901ea3e8c056896d025e155c0d7816917fe420c00b80e50efe1e0c3ad87e70de21f840e98eb1092e0f941f3845b0d2e1a6402d800a802b0034004801115b63e1c7d180e11f3e122c22683390029005e5c2831f0027392c5e4401183c20002006c1e7000100160ca8001801e002400280111f0e00046398b5f03c60342000c00900020034002853b0dae32f2008c00d00220024000853b0dae004c050855d0031004663980058012003c002800d0022005c2ae80131676006417f40178026003c0048005001a138c0088b4f09ce000429d855f1f0e160c37b801707d2007c05680dd01c20bbc21786930ca244a40d080f500362a8c5598a9900422a5a00dc531170e06fc3ab884516c6) (ReplayFast.packedGroup 2 0x4c03f84db09aa0f5c62a864306b2022c005400d801e00040048e870635001e003800d001e2d7a003c00d0022003c11e800680230054000800f0012079c0f68f8716362a845b187070c662c840e481710021001e00a8001001e079c5908b1b000e2d9200ac001002e0b84007801503ce2ca200ac0170002)) (q (ReplayFast.packedGroup 1 0x3c59d834100120014633807f09b600240078b3b18f615646398e8706721c3c7cf800318aa08d42cc400b98e62e140028c67001200343868c790c66) (ReplayFast.packedGroup 0 0x2003c0038bc900160c6c6398c7b0c96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27419 : (runProg 6 (evenMask 217) (s27419,get4 s27419 0) p27419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h72 h80 h84 h88 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u120 := (R u88 (R u84 (R u72 Z1246 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1948,(R Z5607 u96 96),Z1948,Z1948⟩,⟨(R u113 Z2614 113),(R Z6798 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4102,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1310,Z5046,Z1310,Z1310⟩,⟨Z2184,Z5759,Z2184,Z2184⟩,⟨Z2979,(R Z7257 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z481,(R Z4331 u86 86),Z481,Z481⟩,⟨(R u93 Z1487 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),Z6092,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3273,(R Z7744 u104 104),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4579 u60 60) u124 124),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1761,(R (R Z5459 u86 86) u96 96),Z1761,Z1761⟩,⟨(R Z2484 u80 80),Z6544,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z960 u20 20),(R Z4965 u86 86),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z2020 103),(R Z5654 u96 96),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2708 113),Z6849,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4148 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R (R Z5070 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2218,(R Z5812 u120 120),Z2218,Z2218⟩,⟨(R Z3023 u60 60),(R Z7493 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z506,(R (R Z4378 u87 87) u96 96),Z506,Z506⟩,⟨(R u29 Z1506 29),(R (R (R Z5232 u60 60) u87 87) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),Z6216,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R Z7774 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4662 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1820,(R Z5497 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2511 113),Z6596,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4990,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u109 Z2110 109),Z5700,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2783 u86 86) u120 120),Z6877,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4198 u87 87),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1386,Z5120,Z1386,Z1386⟩,⟨Z2246,(R (R Z5861 u60 60) u124 124),Z2246,Z2246⟩,⟨Z3158,Z7560,Z3158,Z3158⟩⟩,⟨⟨Z541,(R (R Z4459 u60 60) u124 124),Z541,Z541⟩,⟨(R u29 Z1567 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),(R Z6370 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3413,(R Z7814 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z714,Z4706,Z714,Z714⟩,⟨Z1836,(R (R Z5533 u87 87) u96 96),Z1836,Z1836⟩,⟨(R u49 Z2528 49),Z6660,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4063 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1166,(R (R Z5018 u60 60) u124 124),Z1166,Z1166⟩,⟨Z2162,(R Z5737 u96 96),Z2162,Z2162⟩,⟨Z2857,(R Z7087 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4238 u120 120),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1425,(R (R Z5154 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2279,Z5988,Z2279,Z2279⟩,⟨Z3234,(R Z7710 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z561,(R Z4534 u96 96),Z561,Z561⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5308 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2412 109),Z6496,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3470,Z7848,Z3470,Z3470⟩⟩,⟨⟨(R u16 Z778 16),Z4909,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1870 u104 104),(R (R Z5577 u87 87) u120 120),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3767,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,Z4935,Z883,Z883⟩,⟨Z1967,(R (R Z5622 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2626,Z6813,Z2626,Z2626⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4112 u60 60) u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1318,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1318,Z1318⟩,⟨Z2188,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2188,Z2188⟩,⟨(R Z2993 u124 124),Z7286,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z489,(R Z4347 u86 86),Z489,Z489⟩,⟨(R u93 Z1491 93),(R Z5188 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6144,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3280,Z7748,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z583 16),Z4602,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1787 u39 39),(R (R Z5463 u86 86) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2490 49),Z6556,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z4970 u87 87),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5659 u96 96) u120 120),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2720 113),(R Z6856 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1358,(R Z5093 u86 86),Z1358,Z1358⟩,⟨Z2223,Z5841,Z2223,Z2223⟩,⟨(R Z3046 u124 124),Z7525,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z510,(R (R (R Z4411 u60 60) u87 87) u124 124),Z510,Z510⟩,⟨(R u29 Z1510 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),Z6232,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,Z7785,Z3339,Z3339⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4682 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1824,(R Z5502 u86 86),Z1824,Z1824⟩,⟨(R u113 Z2515 113),(R Z6612 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R (R Z4999 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2133,(R (R Z5706 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2787,Z6927,Z2787,Z2787⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4210 u96 96),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1404,Z5129,Z1404,Z1404⟩,⟨Z2255,(R (R Z5866 u60 60) u124 124),Z2255,Z2255⟩,⟨Z3182,(R Z7609 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z545,Z4487,Z545,Z545⟩,⟨(R u93 Z1592 93),Z5283,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z6408,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3427,Z7825,Z3427,Z3427⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4712 u60 60) u120 120) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1847,(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z6674,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4071,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),(R Z5025 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2170,(R Z5742 u96 96),Z2170,Z2170⟩,⟨Z2893,(R Z7146 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z429,(R (R Z4243 u60 60) u124 124),Z429,Z429⟩,⟨(R u84 Z1441 84),(R Z5161 u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2289 u124 124),Z6004,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3244,Z7725,Z3244,Z3244⟩⟩,⟨⟨Z565,(R (R Z4539 u96 96) u120 120),Z565,Z565⟩,⟨Z1723,(R Z5434 u86 86),Z1723,Z1723⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6512,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3489⟩,⟨⟨(R u16 Z784 16),Z4916,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5584 u60 60) u87 87) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2586 49),Z6708,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R (R Z4955 u86 86) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1972 u104 104),(R Z5643 u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2651 u20 20),Z6837,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4119,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1327,(R (R Z5055 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2199,(R (R Z5799 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2997,(R Z7354 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z497,(R (R Z4354 u86 86) u120 120),Z497,Z497⟩,⟨(R u93 Z1498 93),Z5192,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z6172,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7760,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z594,(R Z4608 u120 120),Z594,Z594⟩,⟨(R u103 Z1797 103),(R Z5475 u86 86),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2497 49),(R Z6572 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3857,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4975 u87 87) u120 120),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5669 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2748,(R Z6860 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R Z269 u8 8),(R Z4176 u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1363,(R (R Z5098 u86 86) u120 120),Z1363,Z1363⟩,⟨Z2233,Z5845,Z2233,Z2233⟩,⟨(R Z3050 u124 124),(R Z7540 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z522,(R Z4427 u96 96),Z522,Z522⟩,⟨Z1553,(R Z5259 u96 96),Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z6260,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3355,(R Z7798 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4694 u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1828,(R Z5516 u87 87),Z1828,Z1828⟩,⟨(R u113 Z2519 113),Z6632,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,(R Z5003 u96 96),Z1114,Z1114⟩,⟨Z2150,(R Z5720 u96 96),Z2150,Z2150⟩,⟨(R u103 Z2830 103),Z6990,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z331 72),Z4219,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1409,(R Z5139 u96 96),Z1409,Z1409⟩,⟨(R Z2267 u60 60),(R (R (R Z5870 u60 60) u120 120) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3199,(R Z7689 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z550,(R (R Z4503 u60 60) u124 124),Z550,Z550⟩,⟨(R u16 Z1618 16),Z5298,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u45 Z2385 45),Z6424,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,Z7835,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4722 u60 60) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1854,(R Z5558 u87 87),Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z6681,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4080 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R Z5038 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2175,(R Z5746 u96 96),Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z7166,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4248,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1462 u96 96) u124 124),Z5173,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R Z2293 u124 124),Z6016,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3260,(R Z7733 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z570 16),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1736,(R Z5441 u86 86),Z1736,Z1736⟩,⟨(R u16 Z2442 16),Z6524,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3496⟩,⟨⟨(R u16 Z793 16),Z4920,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6754,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z934 u86 86),(R Z4961 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1976 u104 104),(R (R (R Z5647 u60 60) u120 120) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u84 Z2664 84),Z6842,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z4132 u86 86),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1349,(R Z5062 u96 96),Z1349,Z1349⟩,⟨Z2212,(R Z5807 u120 120),Z2212,Z2212⟩,⟨Z3016,Z7384,Z3016,Z3016⟩⟩,⟨⟨Z501,(R Z4362 u86 86),Z501,Z501⟩,⟨(R u29 Z1502 29),(R (R Z5218 u86 86) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R Z6204 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,(R Z7770 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z605,Z4615,Z605,Z605⟩,⟨(R u103 Z1810 103),(R Z5489 u86 86),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2507 113),Z6582,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4981,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2044,(R (R Z5695 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2768,Z6869,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z284 72),Z4186,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1370,(R Z5109 u87 87),Z1370,Z1370⟩,⟨Z2238,(R Z5853 u120 120),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7544 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z534,Z4450,Z534,Z534⟩,⟨(R u29 Z1557 29),(R (R Z5264 u96 96) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),Z6280,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3375,(R Z7807 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4700 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1832,(R Z5527 u87 87),Z1832,Z1832⟩,⟨(R u49 Z2524 49),Z6648,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4054,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1121 u24 24),(R (R Z5008 u96 96) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2157,(R Z5732 u96 96),Z2157,Z2157⟩,⟨Z2845,Z7030,Z2845,Z2845⟩⟩,⟨⟨(R u103 Z344 103),Z4231,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1413,(R (R Z5144 u96 96) u120 120),Z1413,Z1413⟩,⟨Z2272,Z5960,Z2272,Z2272⟩,⟨Z3208,(R Z7706 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z557,(R Z4519 u96 96),Z557,Z557⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5304 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),Z6436,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3458,Z7844,Z3458,Z3458⟩⟩,⟨⟨(R Z772 u80 80),Z4731,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1866 u104 104),(R Z5571 u87 87),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2556 113),Z6685,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4087,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1293 93),Z5042,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2179,Z2179⟩,⟨Z2946,Z7246,Z2946,Z2946⟩⟩,⟨⟨Z471,(R Z4319 u86 86),Z471,Z471⟩,⟨(R u29 Z1483 29),(R Z5179 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z6036,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3266,Z7738,Z3266,Z3266⟩⟩,⟨⟨Z574,(R Z4548 u96 96),Z574,Z574⟩,⟨Z1753,(R Z5452 u86 86),Z1753,Z1753⟩,⟨Z2456,Z6535,Z2456,Z2456⟩,Z3503⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4925,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1937,(R Z5601 u96 96),Z1937,Z1937⟩,⟨(R u113 Z2604 113),Z6758,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1949,(R (R Z5614 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2615 113),Z6801,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4106 u120 120),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1311,(R Z5047 u120 120),Z1311,Z1311⟩,⟨Z2185,(R (R Z5771 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2989,(R Z7266 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z483,(R Z4334 u86 86),Z483,Z483⟩,⟨(R u93 Z1488 93),Z5185,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6100,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3274,(R Z7745 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z579,(R (R Z4580 u60 60) u124 124),Z579,Z579⟩,⟨Z1762,(R (R (R Z5460 u86 86) u96 96) u120 120),Z1762,Z1762⟩,⟨(R (R Z2485 u80 80) u104 104),Z6548,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z970 84),(R Z4967 u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z2021 103),(R Z5656 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2713 113),Z6850,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4151,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z5071,Z1355,Z1355⟩,⟨Z2219,(R (R Z5814 u60 60) u124 124),Z2219,Z2219⟩,⟨Z3038,(R Z7514 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z507,(R Z4386 u87 87),Z507,Z507⟩,⟨(R u29 Z1507 29),(R Z5234 u87 87),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z6220,Z2329,Z2329⟩,⟨Z3333,Z7776,Z3333,Z3333⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4663 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1821,(R (R Z5499 u86 86) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2512 113),Z6600,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4992,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z2115 109),Z5701,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2784 u86 86) u120 120),Z6906,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z300,Z4202,Z300,Z300⟩,⟨Z1394,Z5122,Z1394,Z1394⟩,⟨Z2247,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2247,Z2247⟩,⟨Z3169,(R Z7580 u104 104),Z3169,Z3169⟩⟩,⟨⟨Z542,Z4467,Z542,Z542⟩,⟨(R u29 Z1568 29),Z5280,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2361 109),(R Z6372 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3417,(R Z7817 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z718 u80 80),Z4707,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1837,(R (R Z5535 u87 87) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z6664,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4064 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z5019,Z1167,Z1167⟩,⟨Z2164,(R Z5738 u96 96),Z2164,Z2164⟩,⟨(R Z2862 u24 24),Z7096,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z4239 u120 120),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5158,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2281,Z5992,Z2281,Z2281⟩,⟨Z3235,Z7718,Z3235,Z3235⟩⟩,⟨⟨Z562,(R Z4535 u96 96),Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5310 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6500,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3471⟩,⟨⟨(R u16 Z780 16),(R Z4910 u96 96),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1871,(R (R (R Z5578 u60 60) u87 87) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2577 49),Z6696,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z900,Z4936,Z900,Z900⟩,⟨Z1968,Z5623,Z1968,Z1968⟩,⟨Z2628,(R Z6831 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z176,Z4114,Z176,Z176⟩,⟨Z1321,(R Z5052 u120 120),Z1321,Z1321⟩,⟨Z2189,(R (R Z5786 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R Z7312 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z491,(R Z4350 u86 86),Z491,Z491⟩,⟨(R u93 Z1492 93),(R Z5189 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6148,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3284,Z7749,Z3284,Z3284⟩⟩,⟨⟨(R u16 Z584 16),Z4603,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1788 u39 39),(R Z5464 u86 86),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2492 49),Z6564,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3850,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),(R Z4972 u87 87),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z5660 u60 60) u96 96) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2734,(R Z6857 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z244,Z4167,Z244,Z244⟩,⟨Z1359,(R Z5095 u86 86),Z1359,Z1359⟩,⟨Z2224,Z5842,Z2224,Z2224⟩,⟨(R Z3047 u124 124),(R Z7531 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z511,(R Z4414 u87 87),Z511,Z511⟩,⟨(R u93 Z1532 93),Z5248,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6244,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,Z7789,Z3351,Z3351⟩⟩,⟨⟨Z618,(R (R Z4683 u60 60) u124 124),Z618,Z618⟩,⟨Z1825,(R (R (R (R Z5503 u60 60) u86 86) u120 120) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2516 113),(R Z6616 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5000,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2136,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2136,Z2136⟩,⟨Z2796,(R Z6951 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4211 u96 96),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1406,Z5131,Z1406,Z1406⟩,⟨Z2260,(R (R Z5867 u60 60) u124 124),Z2260,Z2260⟩,⟨Z3183,Z7624,Z3183,Z3183⟩⟩,⟨⟨Z546,Z4494,Z546,Z546⟩,⟨(R u93 Z1595 93),Z5293,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2365 109),Z6412,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3428,Z7826,Z3428,Z3428⟩⟩,⟨⟨Z722,(R Z4714 u120 120),Z722,Z722⟩,⟨Z1848,(R (R Z5547 u87 87) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R (R Z5026 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2171,(R (R Z5743 u96 96) u120 120),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R Z7147 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4244 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,(R (R Z5162 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2290,Z6008,Z2290,Z2290⟩,⟨Z3245,Z7726,Z3245,Z3245⟩⟩,⟨⟨Z567,(R (R Z4540 u96 96) u120 120),Z567,Z567⟩,⟨Z1729,(R Z5438 u86 86),Z1729,Z1729⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6514,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3491⟩,⟨⟨(R u16 Z787 16),(R Z4917 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u109 Z1906 109),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6712,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R Z4957 u86 86),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1973 u104 104),(R (R Z5644 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6839,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z182,Z4122,Z182,Z182⟩,⟨Z1330,Z5056,Z1330,Z1330⟩,⟨Z2209,Z5800,Z2209,Z2209⟩,⟨(R Z2998 u124 124),Z7360,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z498,(R (R Z4355 u86 86) u120 120),Z498,Z498⟩,⟨(R u93 Z1499 93),(R (R Z5211 u86 86) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z6184,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7761,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z595,(R (R Z4611 u60 60) u124 124),Z595,Z595⟩,⟨(R u103 Z1798 103),(R Z5476 u86 86),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2498 49),Z6573,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1024 84),(R (R (R Z4976 u60 60) u87 87) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z2029 103),(R (R Z5677 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2749,(R Z6861 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4178 u60 60) u124 124),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1365,(R (R (R Z5099 u60 60) u86 86) u124 124),Z1365,Z1365⟩,⟨Z2235,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2235,Z2235⟩,⟨Z3051,(R Z7541 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z525,Z4434,Z525,Z525⟩,⟨(R u29 Z1554 29),(R Z5261 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2337 45),Z6272,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R Z7803 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4696 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1829,(R (R (R Z5518 u60 60) u87 87) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2521 113),Z6634,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R Z5005 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2151,(R (R Z5721 u96 96) u120 120),Z2151,Z2151⟩,⟨(R (R Z2835 u87 87) u120 120),Z7025,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4220,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1410,(R Z5141 u96 96),Z1410,Z1410⟩,⟨(R Z2268 u60 60),(R (R Z5872 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3205,Z7692,Z3205,Z3205⟩⟩,⟨⟨Z551,Z4507,Z551,Z551⟩,⟨(R u16 Z1625 16),(R (R Z5300 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2386 45),Z6428,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3454,Z7836,Z3454,Z3454⟩⟩,⟨⟨Z750,(R (R Z4723 u60 60) u124 124),Z750,Z750⟩,⟨Z1858,(R Z5566 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z6682,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,(R (R (R (R Z5747 u60 60) u96 96) u120 120) u124 124),Z2176,Z2176⟩,⟨(R u113 Z2927 113),(R Z7207 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4250,Z455,Z455⟩,⟨(R u29 Z1469 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2294 u124 124),Z6020,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3261,Z7734,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1749,(R (R Z5443 u86 86) u96 96),Z1749,Z1749⟩,⟨(R u16 Z2444 16),Z6528,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3498⟩,⟨⟨(R u16 Z796 16),(R Z4922 u86 86),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1925,(R (R Z5595 u60 60) u124 124),Z1925,Z1925⟩,⟨(R u49 Z2591 49),Z6755,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R (R Z4962 u86 86) u120 120),Z936,Z936⟩,⟨(R u103 Z2015 103),(R Z5648 u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u84 Z2670 84),Z6843,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4134 u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1351,Z5064,Z1351,Z1351⟩,⟨Z2214,(R (R Z5808 u60 60) u124 124),Z2214,Z2214⟩,⟨Z3018,Z7389,Z3018,Z3018⟩⟩,⟨⟨Z502,(R Z4364 u86 86),Z502,Z502⟩,⟨(R u29 Z1503 29),(R (R (R Z5219 u60 60) u86 86) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z6208,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z7771 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z606,Z4616,Z606,Z606⟩,⟨Z1815,(R Z5494 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2508 113),Z6584,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1030 84),Z4986,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5696,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2777,Z6872,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z286 72),(R Z4194 u86 86),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1375,(R Z5110 u87 87),Z1375,Z1375⟩,⟨Z2241,(R (R Z5854 u60 60) u124 124),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7545 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z536,Z4451,Z536,Z536⟩,⟨(R u29 Z1564 29),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6284,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3376,(R Z7809 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z671,Z4702,Z671,Z671⟩,⟨Z1833,(R (R (R Z5529 u60 60) u87 87) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z6652,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4055,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R (R (R Z5009 u60 60) u96 96) u124 124),Z1160,Z1160⟩,⟨Z2158,(R Z5733 u96 96),Z2158,Z2158⟩,⟨Z2846,Z7055,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z380 72),Z4234,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1414,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1414,Z1414⟩,⟨Z2273,Z5964,Z2273,Z2273⟩,⟨Z3209,(R Z7707 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z558,(R Z4520 u96 96),Z558,Z558⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5305,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z6440,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3460,Z7845,Z3460,Z3460⟩⟩,⟨⟨(R Z773 u80 80),Z4904,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1867 u104 104),(R Z5572 u87 87),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2557 113),Z6686,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4088,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1304,(R Z5043 u120 120),Z1304,Z1304⟩,⟨Z2180,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2180,Z2180⟩,⟨Z2953,Z7248,Z2953,Z2953⟩⟩,⟨⟨Z472,(R (R Z4326 u86 86) u96 96),Z472,Z472⟩,⟨(R u93 Z1484 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),Z6068,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3267,(R Z7741 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z575,(R Z4550 u96 96),Z575,Z575⟩,⟨Z1756,(R (R Z5455 u86 86) u96 96),Z1756,Z1756⟩,⟨Z2467,Z6536,Z2467,Z2467⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4926 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,(R Z5603 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6766,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4933 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,Z5620,Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z6809,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4110 u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1315,(R (R Z5048 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2186,(R (R Z5776 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2990,(R Z7267 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z486,(R Z4336 u86 86),Z486,Z486⟩,⟨(R u93 Z1489 93),Z5186,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z6131,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3278,(R Z7746 u104 104),Z3278,Z3278⟩⟩,⟨⟨Z580,Z4595,Z580,Z580⟩,⟨Z1763,(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),Z1763,Z1763⟩,⟨(R (R Z2486 u80 80) u104 104),Z6550,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z972 84),(R (R Z4968 u87 87) u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u103 Z2022 103),(R Z5657 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2714 113),Z6851,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4154,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R Z5090 u86 86),Z1356,Z1356⟩,⟨Z2220,(R (R Z5815 u60 60) u124 124),Z2220,Z2220⟩,⟨Z3043,Z7522,Z3043,Z3043⟩⟩,⟨⟨Z508,(R Z4402 u87 87),Z508,Z508⟩,⟨(R u29 Z1508 29),(R Z5236 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z6224,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,Z7777,Z3335,Z3335⟩⟩,⟨⟨(R Z614 u80 80),Z4667,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1822,(R (R (R Z5500 u60 60) u86 86) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2513 113),(R Z6608 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1035 84),Z4993,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z2116 109),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2785 u86 86),Z6907,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z314,Z4203,Z314,Z314⟩,⟨Z1395,(R (R Z5124 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2249,(R Z5864 u120 120),Z2249,Z2249⟩,⟨Z3180,(R Z7606 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z543,(R Z4470 u96 96),Z543,Z543⟩,⟨(R u29 Z1569 29),(R Z5281 u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2362 109),Z6382,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3420,Z7818,Z3420,Z3420⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1838,(R (R Z5536 u87 87) u96 96),Z1838,Z1838⟩,⟨(R u49 Z2530 49),Z6668,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4066 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),Z5022,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2165,(R (R Z5739 u96 96) u120 120),Z2165,Z2165⟩,⟨(R Z2864 u24 24),Z7105,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z406,(R Z4240 u120 120),Z406,Z406⟩,⟨(R (R Z1438 u20 20) u60 60),Z5159,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2283,Z5996,Z2283,Z2283⟩,⟨Z3237,Z7719,Z3237,Z3237⟩⟩,⟨⟨Z563,(R Z4536 u96 96),Z563,Z563⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5311 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),(R Z6504 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3472⟩,⟨⟨(R u16 Z781 16),Z4912,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u45 Z1879 45),(R Z5579 u87 87),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2578 49),Z6700,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,(R (R Z4952 u86 86) u87 87),Z901,Z901⟩,⟨Z1969,(R (R Z5635 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2634,Z6832,Z2634,Z2634⟩⟩,⟨⟨(R u84 Z177 84),Z4116,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1322,(R Z5053 u120 120),Z1322,Z1322⟩,⟨Z2197,(R (R Z5787 u60 60) u124 124),Z2197,Z2197⟩,⟨(R Z2995 u124 124),Z7323,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z492,(R Z4351 u86 86),Z492,Z492⟩,⟨(R u93 Z1494 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6150,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3293,Z7754,Z3293,Z3293⟩⟩,⟨⟨Z585,Z4604,Z585,Z585⟩,⟨Z1789,(R (R (R Z5470 u60 60) u86 86) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2493 49),Z6565,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z4973 u87 87),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5662 u96 96),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2738,(R Z6858 u104 104),Z2738,Z2738⟩⟩,⟨⟨Z247,Z4170,Z247,Z247⟩,⟨Z1360,(R Z5096 u86 86),Z1360,Z1360⟩,⟨Z2225,(R Z5843 u120 120),Z2225,Z2225⟩,⟨(R Z3048 u124 124),Z7533,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z512,Z4422,Z512,Z512⟩,⟨(R u93 Z1533 93),Z5253,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6252,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z7790,Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4687,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1826,(R (R (R Z5506 u60 60) u86 86) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2517 113),(R Z6620 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1101,Z5001,Z1101,Z1101⟩,⟨Z2138,(R Z5718 u96 96),Z2138,Z2138⟩,⟨(R Z2813 u39 39),Z6966,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4212 u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨(R Z2265 u60 60),Z5868,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3195,Z7625,Z3195,Z3195⟩⟩,⟨⟨Z547,Z4495,Z547,Z547⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5294 u120 120),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2382,Z6416,Z2382,Z2382⟩,⟨Z3430,Z7832,Z3430,Z3430⟩⟩,⟨⟨Z724,(R Z4715 u120 120),Z724,Z724⟩,⟨Z1852,(R Z5554 u87 87),Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z6678,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4078 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z5027,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2173,(R (R (R Z5744 u60 60) u96 96) u124 124),Z2173,Z2173⟩,⟨(R u49 Z2902 49),Z7159,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4246,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1447 84),Z5163,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2291 u124 124),Z6010,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3246,Z7731,Z3246,Z3246⟩⟩,⟨⟨Z568,(R (R (R Z4541 u60 60) u96 96) u124 124),Z568,Z568⟩,⟨Z1730,(R (R Z5439 u86 86) u120 120),Z1730,Z1730⟩,⟨(R u109 Z2424 109),Z6516,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3493⟩,⟨⟨(R u16 Z789 16),(R (R Z4918 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5586 u87 87),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2588 49),Z6726,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z923 84),(R Z4959 u86 86),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1974 u104 104),Z5645,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6840 u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4124,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1342,(R Z5058 u86 86),Z1342,Z1342⟩,⟨Z2210,(R (R Z5804 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2999,(R Z7372 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z499,(R (R Z4356 u86 86) u120 120),Z499,Z499⟩,⟨Z1500,(R Z5213 u86 86),Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6192,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7762,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z600,(R (R Z4612 u60 60) u124 124),Z600,Z600⟩,⟨Z1800,(R (R (R Z5478 u60 60) u86 86) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2505 49),Z6576,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z4977 u87 87),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z2041,(R (R Z5690 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2750,Z6863,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4179 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1368,(R Z5100 u86 86),Z1368,Z1368⟩,⟨Z2236,(R (R Z5850 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7542 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z531,Z4435,Z531,Z531⟩,⟨(R u29 Z1555 29),(R Z5262 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),Z6274,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R Z7804 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4698 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1830,(R (R Z5521 u87 87) u96 96),Z1830,Z1830⟩,⟨Z2522,Z6636,Z2522,Z2522⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4050,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),(R Z5006 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2152,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2152,Z2152⟩,⟨Z2841,Z7028,Z2841,Z2841⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4226,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1411,(R Z5142 u96 96),Z1411,Z1411⟩,⟨Z2269,Z5935,Z2269,Z2269⟩,⟨Z3206,(R Z7697 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z555,(R Z4515 u96 96),Z555,Z555⟩,⟨(R Z1628 u24 24),Z5302,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2394 45),Z6430,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3455,Z7838,Z3455,Z3455⟩⟩,⟨⟨Z767,(R (R Z4726 u60 60) u124 124),Z767,Z767⟩,⟨Z1859,(R Z5567 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z6683,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3675⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,⟨(R u93 Z1287 93),Z5040,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,(R (R Z5748 u96 96) u120 120),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R Z7240 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R (R Z4314 u86 86) u87 87),Z459,Z459⟩,⟨(R u29 Z1475 29),Z5177,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z6024,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3263,Z7735,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z572 16),(R Z4546 u96 96),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1751,(R Z5449 u86 86),Z1751,Z1751⟩,⟨(R u16 Z2453 16),Z6532,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3500⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4923 u87 87),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1935,Z5597,Z1935,Z1935⟩,⟨(R u113 Z2602 113),(R Z6756 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z957 u20 20),(R (R (R Z4963 u60 60) u86 86) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z2016 103),(R (R Z5650 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6845,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4146 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,Z5068,Z1352,Z1352⟩,⟨Z2215,Z5809,Z2215,Z2215⟩,⟨(R Z3020 u60 60),Z7390,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z503,(R Z4366 u86 86),Z503,Z503⟩,⟨(R u29 Z1504 29),(R Z5220 u86 86),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6212,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,(R Z7772 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z607,Z4619,Z607,Z607⟩,⟨Z1818,(R (R Z5495 u86 86) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1031 84),(R (R Z4988 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5698 u120 120),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2781 u120 120),Z6875,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4195 u86 86),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1380,(R (R Z5111 u87 87) u120 120),Z1380,Z1380⟩,⟨Z2242,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7558,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z537,(R Z4454 u120 120),Z537,Z537⟩,⟨(R u29 Z1565 29),(R Z5267 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),Z6288,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3385,(R Z7810 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z682 16),Z4703,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1834,(R Z5530 u87 87),Z1834,Z1834⟩,⟨(R u49 Z2526 49),Z6654,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1161,(R Z5010 u96 96),Z1161,Z1161⟩,⟨Z2159,(R (R Z5734 u96 96) u120 120),Z2159,Z2159⟩,⟨Z2851,Z7057,Z2851,Z2851⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4235,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1416,(R Z5146 u96 96),Z1416,Z1416⟩,⟨Z2275,Z5968,Z2275,Z2275⟩,⟨Z3211,(R Z7708 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z559,(R Z4527 u96 96),Z559,Z559⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5306,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6444,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3462,Z7846,Z3462,Z3462⟩⟩,⟨⟨(R Z774 u80 80),(R Z4906 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1868,(R (R (R Z5574 u60 60) u87 87) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2558 113),Z6687,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4095,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1307,(R (R Z5044 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2182,(R Z5752 u96 96),Z2182,Z2182⟩,⟨Z2965,(R Z7249 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z475,(R (R Z4327 u86 86) u96 96),Z475,Z475⟩,⟨(R u93 Z1485 93),Z5182,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),Z6080,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3268,(R Z7742 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u16 Z576 16),Z4554,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1759,(R (R Z5457 u86 86) u96 96),Z1759,Z1759⟩,⟨Z2473,(R Z6540 u104 104),Z2473,Z2473⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4928,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1945,(R (R Z5604 u96 96) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6770,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4934 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1957,(R Z5621 u120 120),Z1957,Z1957⟩,⟨(R u113 Z2617 113),(R Z6810 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z4111 u60 60) u124 124),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1316,Z5050,Z1316,Z1316⟩,⟨Z2187,(R (R Z5780 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2991,Z7285,Z2991,Z2991⟩⟩,⟨⟨Z488,(R Z4343 u86 86),Z488,Z488⟩,⟨(R u93 Z1490 93),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z6140 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3279,(R Z7747 u104 104),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z582 16),Z4599,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1765,(R (R Z5462 u86 86) u96 96),Z1765,Z1765⟩,⟨(R (R Z2487 u80 80) u104 104),Z6552,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3533⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R Z988 u87 87),(R Z4969 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u103 Z2023 103),(R Z5658 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2719 113),Z6853,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1357,(R (R Z5091 u86 86) u96 96),Z1357,Z1357⟩,⟨Z2222,(R (R Z5840 u60 60) u124 124),Z2222,Z2222⟩,⟨Z3044,(R Z7523 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z509,(R Z4403 u87 87),Z509,Z509⟩,⟨(R u29 Z1509 29),Z5242,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z6228,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,Z7782,Z3337,Z3337⟩⟩,⟨⟨(R Z616 u80 80),Z4671,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1823,(R Z5501 u86 86),Z1823,Z1823⟩,⟨(R u113 Z2514 113),(R Z6610 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1039 84),Z4996,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z2122 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2786 u86 86) u120 120),Z6916,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4206,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1396,(R Z5127 u96 96),Z1396,Z1396⟩,⟨Z2253,(R Z5865 u120 120),Z2253,Z2253⟩,⟨Z3181,(R Z7607 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z544,Z4474,Z544,Z544⟩,⟨(R u93 Z1591 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),Z6400,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3422,Z7824,Z3422,Z3422⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4711 u60 60) u120 120) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1846,(R (R Z5537 u87 87) u96 96),Z1846,Z1846⟩,⟨(R u49 Z2531 49),Z6672,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),Z5023,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2166,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2166,Z2166⟩,⟨(R Z2865 u24 24),Z7126,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4242 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5160,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2286,(R Z6000 u104 104),Z2286,Z2286⟩,⟨Z3242,Z7723,Z3242,Z3242⟩⟩,⟨⟨Z564,(R (R Z4538 u96 96) u120 120),Z564,Z564⟩,⟨Z1712,(R (R Z5424 u86 86) u87 87),Z1712,Z1712⟩,⟨(R u109 Z2421 109),Z6508,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3488⟩,⟨⟨(R u16 Z783 16),Z4915,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u45 Z1880 45),(R Z5580 u87 87),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2579 49),Z6704,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),(R Z4954 u86 86),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1971 u104 104),(R (R Z5640 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6834,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z178 72),Z4118,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1323,(R (R Z5054 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2198,Z5797,Z2198,Z2198⟩,⟨(R Z2996 u124 124),(R Z7345 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z496,(R Z4352 u86 86),Z496,Z496⟩,⟨(R u93 Z1495 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6168,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7759,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z593,(R Z4606 u120 120),Z593,Z593⟩,⟨(R u103 Z1796 103),(R Z5471 u86 86),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2494 49),Z6568,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R Z4974 u87 87),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5666,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2743,(R Z6859 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z267,Z4172,Z267,Z267⟩,⟨Z1362,(R Z5097 u86 86),Z1362,Z1362⟩,⟨Z2230,(R (R Z5844 u60 60) u124 124),Z2230,Z2230⟩,⟨(R Z3049 u124 124),(R Z7539 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z519,(R Z4426 u96 96),Z519,Z519⟩,⟨(R u93 Z1536 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2335 45),Z6256,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3353,(R Z7797 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4691,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1827,(R (R (R Z5507 u60 60) u86 86) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2518 113),(R Z6628 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,(R Z5002 u96 96),Z1112,Z1112⟩,⟨Z2145,(R Z5719 u96 96),Z2145,Z2145⟩,⟨(R u103 Z2827 103),Z6987,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4218,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1408,(R (R Z5135 u60 60) u124 124),Z1408,Z1408⟩,⟨(R Z2266 u60 60),(R (R (R Z5869 u60 60) u120 120) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3196,Z7626,Z3196,Z3196⟩⟩,⟨⟨Z548,(R (R Z4502 u60 60) u124 124),Z548,Z548⟩,⟨(R u16 Z1612 16),(R (R Z5295 u60 60) u124 124),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u45 Z2383 45),(R Z6420 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3451,Z7834,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z729 16),(R Z4716 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1853,(R (R (R Z5556 u60 60) u87 87) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z6680,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4079 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1278,Z5028,Z1278,Z1278⟩,⟨Z2174,(R Z5745 u96 96),Z2174,Z2174⟩,⟨(R u49 Z2908 49),Z7165,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4247,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1453 84),Z5172,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2292 u124 124),Z6012,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3258,Z7732,Z3258,Z3258⟩⟩,⟨⟨Z569,(R (R (R Z4542 u60 60) u96 96) u124 124),Z569,Z569⟩,⟨Z1735,(R (R (R Z5440 u60 60) u86 86) u124 124),Z1735,Z1735⟩,⟨Z2435,Z6520,Z2435,Z2435⟩,Z3495⟩,⟨⟨(R u16 Z790 16),Z4919,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5592,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2589 49),Z6753,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z924 84),(R Z4960 u86 86),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1975,Z5646,Z1975,Z1975⟩,⟨(R (R Z2654 u20 20) u60 60),Z6841,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4130 u86 86),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1343,(R Z5059 u87 87),Z1343,Z1343⟩,⟨Z2211,Z5805,Z2211,Z2211⟩,⟨Z3011,(R Z7374 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z500,(R (R (R Z4358 u60 60) u86 86) u124 124),Z500,Z500⟩,⟨(R u29 Z1501 29),(R Z5217 u86 86),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6200,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7769 u104 104),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z601,Z4614,Z601,Z601⟩,⟨(R u103 Z1809 103),(R Z5479 u86 86),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z4978 u87 87),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2042,Z5693,Z2042,Z2042⟩,⟨Z2754,Z6864,Z2754,Z2754⟩⟩,⟨⟨Z282,Z4184,Z282,Z282⟩,⟨Z1369,(R Z5106 u87 87),Z1369,Z1369⟩,⟨Z2237,(R (R Z5851 u60 60) u124 124),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7543 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z533,Z4447,Z533,Z533⟩,⟨(R u29 Z1556 29),(R Z5263 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2339 45),Z6276,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3373,(R Z7806 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4699 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1831,(R Z5525 u87 87),Z1831,Z1831⟩,⟨(R u49 Z2523 49),Z6640,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4052,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1119 u24 24),(R Z5007 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2156,(R Z5724 u96 96),Z2156,Z2156⟩,⟨Z2843,Z7029,Z2843,Z2843⟩⟩,⟨⟨(R u103 Z341 103),Z4227,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1412,(R Z5143 u96 96),Z1412,Z1412⟩,⟨Z2270,Z5956,Z2270,Z2270⟩,⟨Z3207,Z7703,Z3207,Z3207⟩⟩,⟨⟨Z556,(R Z4518 u96 96),Z556,Z556⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5303 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),Z6432,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3456,Z7839,Z3456,Z3456⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4727 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1865 u104 104),(R (R (R Z5569 u60 60) u87 87) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2555 113),Z6684,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3677⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,⟨(R u93 Z1292 93),Z5041,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,(R (R Z5749 u96 96) u120 120),Z2178,Z2178⟩,⟨(R u113 Z2933 113),Z7241,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z469,(R Z4318 u86 86),Z469,Z469⟩,⟨(R u29 Z1477 29),Z5178,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6028,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3264,Z7736,Z3264,Z3264⟩⟩,⟨⟨Z573,(R Z4547 u96 96),Z573,Z573⟩,⟨Z1752,(R (R (R Z5451 u60 60) u86 86) u124 124),Z1752,Z1752⟩,⟨(R u16 Z2454 16),Z6533,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3501⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4924,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1936,(R Z5599 u96 96),Z1936,Z1936⟩,⟨(R u113 Z2603 113),Z6757,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z959 u20 20),(R Z4964 u86 86),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z2019 103),(R (R Z5651 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2682 49),(R Z6848 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4147 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1353,(R Z5069 u120 120),Z1353,Z1353⟩,⟨Z2217,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2217,Z2217⟩,⟨(R Z3021 u60 60),Z7391,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z504,(R Z4367 u86 86),Z504,Z504⟩,⟨(R u29 Z1505 29),(R Z5230 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6214,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R Z7773 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z611,Z4655,Z611,Z611⟩,⟨Z1819,(R (R (R Z5496 u60 60) u86 86) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2510 113),Z6592,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4989,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u45 Z2084 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2782 u86 86) u120 120),Z6876,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z291,(R Z4196 u86 86),Z291,Z291⟩,⟨Z1383,(R (R (R Z5112 u60 60) u87 87) u124 124),Z1383,Z1383⟩,⟨Z2243,(R Z5858 u120 120),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7559,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z539,(R (R Z4458 u60 60) u124 124),Z539,Z539⟩,⟨(R u29 Z1566 29),Z5272,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2359 109),Z6292,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3405,(R Z7811 u104 104),Z3405,Z3405⟩⟩,⟨⟨Z696,Z4704,Z696,Z696⟩,⟨Z1835,(R Z5531 u87 87),Z1835,Z1835⟩,⟨(R u49 Z2527 49),Z6656,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4062 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1165,(R Z5011 u96 96),Z1165,Z1165⟩,⟨Z2160,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2160,Z2160⟩,⟨Z2852,Z7066,Z2852,Z2852⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4236,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1419,(R Z5147 u96 96),Z1419,Z1419⟩,⟨Z2277,Z5980,Z2277,Z2277⟩,⟨Z3233,(R Z7709 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z560,(R Z4531 u96 96),Z560,Z560⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2411 109),Z6448,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3465,Z7847,Z3465,Z3465⟩⟩,⟨⟨Z776,Z4908,Z776,Z776⟩,⟨(R Z1869 u104 104),(R Z5576 u87 87),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2575,Z6688,Z2575,Z2575⟩,Z3708⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4099,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1309,Z5045,Z1309,Z1309⟩,⟨Z2183,(R (R Z5758 u60 60) u124 124),Z2183,Z2183⟩,⟨(R Z2970 u60 60),Z7251,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z478,(R (R Z4328 u86 86) u96 96),Z478,Z478⟩,⟨(R u93 Z1486 93),(R Z5183 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z6082,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3272,(R Z7743 u104 104),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4578 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1760,(R (R Z5458 u86 86) u96 96),Z1760,Z1760⟩,⟨(R (R Z2483 u80 80) u104 104),Z6541,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4930,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1946,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2613 113),(R Z6771 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27419 ok27419)
