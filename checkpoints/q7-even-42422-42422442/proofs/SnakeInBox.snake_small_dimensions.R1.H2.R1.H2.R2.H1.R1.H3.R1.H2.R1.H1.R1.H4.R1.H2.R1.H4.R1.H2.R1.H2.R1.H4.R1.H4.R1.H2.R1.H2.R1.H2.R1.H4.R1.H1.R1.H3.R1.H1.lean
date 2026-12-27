import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s29620 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1085498367650955440) (lf 129755660517446) (lf 57349)) (node (lf 103914386137229) (lf 963849490866397200) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 819747501359153176) (lf 1564843) (lf 1564843)) (node (lf 103366625961301253300994070) (lf 11007123492) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 13356032135) (lf 135255501242552) (lf 972886382975057990) (lf 13356032135)) (node (lf 101716168335497) (lf 131952335356016) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115941660810297348) (lf 1080958479038808108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810525) (lf 7969732104954111623176) (lf 1810525) (lf 1810525))) (node (node (lf 87420906365067) (lf 3195173) (lf 9003074076237361938520) (lf 87420906365067)) (node (lf 131403384971407) (lf 963877534318641198) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311039013001) (lf 8855256897381701435422) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564517) (lf 882802293383659532) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230220957885309074) (lf 3473749) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 711654512695427088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 7379562416274619760686) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722466349) (lf 7674674279463350894614) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 1204363) (lf 1675403390463148084) (lf 15570305128) (lf 1204363)) (node (lf 104464276209806) (lf 878297595049787416) (lf 104464276209806) (lf 104464276209806)) (node (lf 12684992669) (lf 7379508360984463310872) (lf 12684992669) (lf 12684992669)) (node (lf 1108004270018969750) (lf 91269868027942) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 92919001325701) (lf 16510730430) (lf 8707746009480191049784) (lf 92919001325701)) (node (lf 3154485291) (lf 918841536971112478) (lf 3154485291) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 1080962877085319220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6376054815) (lf 8781478916191355863048) (lf 6376054815) (lf 6376054815))) (node (node (lf 1187857) (lf 3457327) (lf 1187857) (lf 1187857)) (node (lf 132503030849681) (lf 864791188510081078) (lf 132503030849681) (lf 132503030849681)) (node (lf 1663115) (lf 1008900885806055468) (lf 1663115) (lf 1663115)) (node (lf 7047274535) (lf 108861181181966) (lf 7047274535) (lf 7047274535))) (node (node (lf 118207768879251) (lf 3440993) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418967) (lf 900812294115098640) (lf 135801968418967) (lf 135801968418967)) (node (lf 16175079633) (lf 8855301945472603127860) (lf 16175079633) (lf 16175079633)) (node (lf 132507057627309) (lf 101166076067876) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 4630814725) (lf 2023543) (lf 882795695508586532) (lf 4630814725)) (node (lf 99517145063557) (lf 107212988186654) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564855) (lf 8855301930079440338968) (lf 1564855) (lf 1564855)) (node (lf 14564384981) (lf 8559919828922833928200) (lf 14564384981) (lf 14564384981))) (node (node (lf 11476787339) (lf 3211529) (lf 8707755023276515573828) (lf 11476787339)) (node (lf 97318390292645) (lf 100066832965686) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 963880281889751112) (lf 57729796874311) (lf 57729796874311)) (node (lf 843877) (lf 8560226073697495678984) (lf 843877) (lf 843877))) (node (node (lf 114908697043081) (lf 3350935) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 963877535526600768) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 1008906383364194358) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 11812372500) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759301653) (lf 3309933) (lf 31337759301653) (lf 31337759301653)) (node (lf 1405158271937314840) (lf 7379562399781945344016) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981)) (node (lf 1958123) (lf 135251071254566) (lf 1958123) (lf 1958123)))) (node (node (node (lf 4764803079) (lf 16577781975) (lf 936839990548758566) (lf 4764803079)) (node (lf 100617059377319) (lf 109962102800456) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624272048) (lf 1008893188419354654) (lf 106115624272048) (lf 106115624272048)) (node (lf 778333) (lf 90169080578056) (lf 778333) (lf 778333))) (node (node (lf 95118293082253) (lf 3277077) (lf 1098986069808808004) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 918841537910636588) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502125765) (lf 7084324430306089467934) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 82472767504396) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840614172431630340) (lf 3227975) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 963886874261880899) (lf 64325524299813) (lf 64325524299813)) (node (lf 16040730827) (lf 7084360466799689891884) (lf 16040730827) (lf 16040730827)) (node (lf 16175145129) (lf 936830094944108564) (lf 16175145129) (lf 16175145129))) (node (node (lf 119309428007063) (lf 3187075) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416524441) (lf 819740904289386520) (lf 12416524441) (lf 12416524441)) (node (lf 119311307415701) (lf 8855446073854818779212) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577380161132323242064) (lf 127555697705016) (lf 13577380161132323242064) (lf 13577380161132323242064))))) (node (node (node (node (lf 286739) (lf 7852679219) (lf 13288603718) (lf 286739)) (node (lf 990895282651873428) (lf 1008913528579162128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 855787295240175770) (lf 1008898685709058072) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 135804250415315) (lf 12349300792) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 40133315338247) (lf 16443613405) (lf 114361021497424) (lf 40133315338247)) (node (lf 97318121808009) (lf 774708756708950046) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 918829991964803118) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305045) (lf 7305658325498614562824) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731956871) (lf 3326245) (lf 1099008060041363564) (lf 9731956871)) (node (lf 8781442908838841073806) (lf 819754099167117364) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7969930299079227113608) (lf 7896071241543333707806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 891789700623810572) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 864776900026302480) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 8855301942174068244526) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429720636300764741676) (lf 8707745990788493377558) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1597587) (lf 16443662517) (lf 15972958318) (lf 1597587)) (node (lf 1368227) (lf 864774695835664408) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 8264952076524132401176) (lf 4362592311) (lf 4362592311)) (node (lf 48934106603593) (lf 891820488761327684) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 110512261243017) (lf 3195139) (lf 7969885253729721565240) (lf 110512261243017)) (node (lf 11611234443) (lf 963857187447791646) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 954863187030343734) (lf 15503794375) (lf 15503794375)) (node (lf 106390194929471084095537232) (lf 7969876220142187741192) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 44531361882121) (lf 3359031) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766673) (lf 963877534855512118) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132727140421) (lf 1008901985317683246) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986798663) (lf 129751902421006) (lf 7986798663) (lf 7986798663))) (node (node (lf 118207768879239) (lf 3539297) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 7895981161854204739600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579089) (lf 8855401024664405458996) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855504637150434525356) (lf 118758262374436) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 13221568645) (lf 13798700558169410289718) (lf 8707836070477622345764) (lf 13221568645)) (node (lf 125906229436549) (lf 94568469520428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 8265105198911463276568) (lf 1581121) (lf 1581121)) (node (lf 14564384969) (lf 7231790284410349322248) (lf 14564384969) (lf 14564384969))) (node (node (lf 42334217674763) (lf 3326217) (lf 8560226106682844512324) (lf 42334217674763)) (node (lf 130303739125901) (lf 116559508168788) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259986953) (lf 963882480913006668) (lf 57729259986953) (lf 57729259986953)) (node (lf 942183) (lf 8560262102494514708488) (lf 942183) (lf 942183))) (node (node (lf 7674638247921714299016) (lf 3473729) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308936883) (lf 954873083104755784) (lf 16308936883) (lf 16308936883)) (node (lf 114912724033677) (lf 1008911880922333248) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040712) (lf 114359142055956) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 48932092846103) (lf 3482023) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416639157) (lf 7527172381168909221904) (lf 12416639157) (lf 12416639157)) (node (lf 64327135043605) (lf 7822338327135587500096) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958063) (lf 13288996934) (lf 1958063) (lf 1958063)))) (node (node (node (lf 2617434119) (lf 16577896633) (lf 882806693846089784) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 112160655638595) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 109962438344776) (lf 581699) (lf 581699)) (node (lf 1007711) (lf 107761266884616) (lf 1007711) (lf 1007711))) (node (node (lf 112710479093893) (lf 3293463) (lf 936857582734803014) (lf 112710479093893)) (node (lf 61026049777679) (lf 1008913530458210348) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 8855211861385427648542) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 11812306956) (lf 1990851) (lf 1990851))) (node (node (lf 99516339626131) (lf 3375437) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 1080980466318344259) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040730767) (lf 7896071249239915102252) (lf 16040730767) (lf 16040730767)) (node (lf 1925227) (lf 11812388886) (lf 1925227) (lf 1925227))) (node (node (lf 119309428007049) (lf 878285499884830736) (lf 119309428007049) (lf 119309428007049)) (node (lf 499739) (lf 963856092365504536) (lf 499739) (lf 499739)) (node (lf 134704470204565) (lf 85221279006728) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 12349079608) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 1138821) (lf 16443662515) (lf 134154378182736) (lf 1138821)) (node (lf 10551816850382935736334) (lf 89620667891736) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 7527046284777389129752) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415255) (lf 16375832692) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 9740205138888510980100) (lf 16376365244) (lf 1098997068146311256) (lf 9740205138888510980100)) (node (lf 128104447385737) (lf 819741998096760862) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172896167502018) (lf 1080959578550435886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804045) (lf 972874285662797832) (lf 14832804045) (lf 14832804045))) (node (node (lf 96217938911371) (lf 3260711) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783085) (lf 954870335466537012) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560262142083443753096) (lf 8855337962174994251806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 81373390077966) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832447000599) (lf 3277145) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 1008892088102420496) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716465226405969936) (lf 8855401021365870575662) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057873069) (lf 8560226081394077073430) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1409359877) (lf 2007253) (lf 882802294994272292) (lf 1409359877)) (node (lf 29140078338053) (lf 954846689523949592) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 7896026202248525037592) (lf 4228309023) (lf 4228309023)) (node (lf 53332287332425) (lf 108860242092102) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 8560226100085774745656) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 1080953531370700830) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503777927) (lf 900825489059938368) (lf 15503777927) (lf 15503777927)) (node (lf 12987084341976450662480) (lf 882780302345797640) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 1225023080250834952) (lf 3178809) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 132503030800529) (lf 1080971125167358006) (lf 132503030800529) (lf 132503030800529)) (node (lf 59928551661581) (lf 954862088324022324) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 792724803412082702) (lf 16577798375) (lf 16577798375))) (node (node (lf 6715326495144419672198) (lf 3178857) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 7084360451406527102992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167571) (lf 7896107283534492270646) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143666995246) (lf 11006902308) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 11074183301) (lf 2023655) (lf 7674728331454972461094) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 98966516031540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441222253865320504) (lf 783713207050420254) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 123709622493337) (lf 9002677715489687502856) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 81000834017446539126980612) (lf 3162383) (lf 8560262135479863541828) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 123156577935456) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745221) (lf 1008922875233304660) (lf 57730333745221) (lf 57730333745221)) (node (lf 106994141370981130044981282) (lf 8707908112678497615880) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013707411) (lf 3178821) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 954875276826345539) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 1008916278968844360) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404841) (lf 9933160468) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 48932092846089) (lf 3277173) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639145) (lf 8855391997673941401616) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 8265096213702441074752) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946257) (lf 15973351534) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 10134560903) (lf 16443580633) (lf 1044936280431722552) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 116561320050772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 783720903631814700) (lf 1630403) (lf 1630403)) (node (lf 104576584825608356753915930) (lf 127552476479496) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7527046280383705464964) (lf 3522841) (lf 9003074066341757288518) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 878301994572759086) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 8855220868584682405918) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 118756651761676) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525703317) (lf 3490125) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 1080981565829988419) (lf 101716973625493) (lf 101716973625493)) (node (lf 130855844004038) (lf 6715425586424339398702) (lf 130855844004038) (lf 130855844004038)) (node (lf 15906726091) (lf 114359276273686) (lf 15906726091) (lf 15906726091))) (node (node (lf 7969822186296669536392) (lf 92369916657680) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1007679) (lf 6641539518842936737816) (lf 1007679) (lf 1007679)) (node (lf 9003002017000365523092) (lf 10403037198) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 127556503011396) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 1138823) (lf 1108019665060905138) (lf 134154915053656) (lf 1138823)) (node (lf 105014031999119) (lf 711652308504789016) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581245) (lf 7527055291976643887128) (lf 1581245) (lf 1581245)) (node (lf 135804116066455) (lf 1048603) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 84122371432583) (lf 2015470) (lf 7305793459875714990136) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 878307491057238046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 918833290499686452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832738461) (lf 7674674271766769500168) (lf 14832738461) (lf 14832738461))) (node (node (lf 10671480967) (lf 3457325) (lf 10671480967) (lf 10671480967)) (node (lf 97318524493969) (lf 1008905279020490804) (lf 97318524493969) (lf 97318524493969)) (node (lf 1679563) (lf 8265105202209998159902) (lf 1679563) (lf 1679563)) (node (lf 1892455) (lf 91268994875406) (lf 1892455) (lf 1892455))) (node (node (lf 84022336846697872777953286) (lf 3539291) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 7084261372214724771856) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948557) (lf 8855256909476329340980) (lf 16174948557) (lf 16174948557)) (node (lf 132507057823949) (lf 8781623039076013375510) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 2483134469) (lf 16443416757) (lf 7305793448880598712356) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1080947480969371672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 7527136356769936703512) (lf 12953575583) (lf 12953575583)) (node (lf 12691792317210438467608) (lf 134150821511284) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1006739467) (lf 3449251) (lf 972878683172438072) (lf 1006739467)) (node (lf 59926403915789) (lf 95668787241006) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 1008911880117026880) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709823844560) (lf 9002902895471056437256) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 97316511015049) (lf 3391803) (lf 97316511015049) (lf 97316511015049)) (node (lf 8855234388183685070992) (lf 954868685058244672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 100344827939107644646129676) (lf 864791195288076342) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 891790800135438350) (lf 16040911047) (lf 16040911047))) (node (node (lf 7896026205551489900678) (lf 3342697) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558553) (lf 7084369458605781860368) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295916691) (lf 8265105215404137693238) (lf 14295916691) (lf 14295916691)) (node (lf 16175194343) (lf 108862791794726) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1105927) (lf 16577781943) (lf 882796795020214310) (lf 1105927)) (node (lf 10847144912193109418018) (lf 105563585773603) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 869299194305118384) (lf 900806797362266142) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101272265) (lf 7305586267904576503816) (lf 15101272265) (lf 15101272265))) (node (node (lf 112710479093899) (lf 3457297) (lf 972885280242204740) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 131954482937968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852041) (lf 1080987066341130336) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876131) (lf 1098953084459974664) (lf 1876131) (lf 1876131))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1080976071694614604) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707800064226900869260) (lf 1008923975550238806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388457) (lf 7674737328758622568468) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 101715094462613) (lf 3277175) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622761) (lf 92369446961176) (lf 12416622761) (lf 12416622761)) (node (lf 117112149942421) (lf 8855355999663247949896) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084186217) (lf 107764488110136) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 11208351879) (lf 135256306680024) (lf 936856486444400708) (lf 11208351879)) (node (lf 128104447402149) (lf 123156242333792) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 918828892453175340) (lf 46734412161093) (lf 46734412161093)) (node (lf 1728715) (lf 135249057988616) (lf 1728715) (lf 1728715))) (node (node (lf 1171471) (lf 3473695) (lf 8707836094666878156880) (lf 1171471)) (node (lf 131403519221927) (lf 900815593925050414) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906181) (lf 7084369466302363254814) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852630117) (lf 135249326424076) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108525670533) (lf 3244369) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460757) (lf 6641512492847125954576) (lf 134702859460757) (lf 134702859460757)) (node (lf 130855441318030) (lf 7896017207143898185774) (lf 130855441318030) (lf 130855441318030)) (node (lf 1071986469458493610) (lf 10067378198) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1286299) (lf 900827137522073616) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 7895918115857467949080) (lf 1548467) (lf 1548467)) (node (lf 48934106488855) (lf 81372451397652) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506789224625) (lf 13154385988) (lf 132506789224625) (lf 132506789224625)))))) (node (node (node (node (node (lf 155653) (lf 1085497268139327664) (lf 130855172161606) (lf 155653)) (node (lf 121506572181645) (lf 963877532305375248) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564827) (lf 864783497632940056) (lf 1564827) (lf 1564827)) (node (lf 103367511432038939215151126) (lf 1441819) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 7305658333200028598407) (lf 134155989614776) (lf 1098987172541661254) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 131951865233475) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 810743600907714606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510321749) (lf 8707601867903835865096) (lf 6510321749) (lf 6510321749))) (node (node (lf 96216999387275) (lf 3227941) (lf 1062968267906056280) (lf 96216999387275)) (node (lf 131403384938639) (lf 1008901984982138926) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 7379562407478526738462) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 972874285931233292) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230218758660702340) (lf 3539285) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 783712106733486096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 7527136368864564609070) (lf 62128917192781) (lf 62128917192781)) (node (lf 59930162339885) (lf 828744803398647830) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 1335435) (lf 13724904574675183108148) (lf 135255768875116) (lf 1335435)) (node (lf 303139) (lf 878300893584719896) (lf 303139) (lf 303139)) (node (lf 1548461) (lf 7527082313574408159256) (lf 1548461) (lf 1548461)) (node (lf 1108003719927611542) (lf 101166881374235) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 110511187370117) (lf 70926084087873) (lf 8781532985775163473976) (lf 110511187370117)) (node (lf 3154468875) (lf 954852741804097566) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 864791194482769974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 828737106817253384) (lf 1843297) (lf 1843297))) (node (node (lf 9346855575561) (lf 3506479) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766697) (lf 878307492667850806) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679437) (lf 810743601713020974) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 114358739402766) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301511) (lf 3473761) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015642742935) (lf 918826692624613392) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206673) (lf 7896107282434980642868) (lf 15101206673) (lf 15101206673)) (node (lf 15906676941) (lf 107763145932836) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 9463472261) (lf 65427854778423) (lf 7969885242734605287460) (lf 9463472261)) (node (lf 125905424130181) (lf 11275624604) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 7527172385566955733016) (lf 12819226783) (lf 12819226783)) (node (lf 119311441764505) (lf 81372987424776) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13624270987) (lf 3227913) (lf 9002902928456405270596) (lf 13624270987)) (node (lf 130304007577771) (lf 105564391891008) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 1008916278163537992) (lf 44535120453641) (lf 44535120453641)) (node (lf 876645) (lf 8707800026287440527368) (lf 876645) (lf 876645))) (node (node (lf 114910844559501) (lf 3375425) (lf 114910844559501) (lf 114910844559501)) (node (lf 7717953587) (lf 1008911880586788928) (lf 7717953587) (lf 7717953587)) (node (lf 130305886871693) (lf 1080963977402253366) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 101165002326036) (lf 1908841) (lf 1908841))) (node (node (lf 48929945346069) (lf 3162479) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 7527136352371890192400) (lf 106115288719541) (lf 106115288719541)) (node (lf 64327403610181) (lf 7896107289032050409536) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943791) (lf 11141120038) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1543626759) (lf 16577650871) (lf 8707836071577133973542) (lf 1543626759)) (node (lf 100616656707719) (lf 109961632350275) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115490054320) (lf 1080950782457413662) (lf 106115490054320) (lf 106115490054320)) (node (lf 761939) (lf 91268592222216) (lf 761939) (lf 761939))) (node (node (lf 112710479126669) (lf 3162391) (lf 7969930297422576746566) (lf 112710479126669)) (node (lf 1433647) (lf 963864884029186092) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 7527046288075924013086) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 675616918509633548) (lf 1990891) (lf 1990891))) (node (node (lf 86321931657363) (lf 3260743) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 963886881576763476) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415695) (lf 8264952087519248678956) (lf 14027415695) (lf 14027415695)) (node (lf 132506789159081) (lf 972858891963138068) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (node (lf 516157) (lf 864776900563173400) (lf 516157) (lf 516157)) (node (lf 134704738771093) (lf 8855401042256591503444) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577380161132323209296) (lf 129754720993336) (lf 13577380161132323209296) (lf 13577380161132323209296))))) (node (node (node (node (lf 548883) (lf 111830139851395719213236274) (lf 118761215164496) (lf 548883)) (node (lf 990895282651873420) (lf 1080953530431176720) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 6641602569237720039448) (lf 1548349) (lf 1548349)) (node (lf 119311441748119) (lf 13154607172) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 40133852274697) (lf 16443613373) (lf 1044953872617767000) (lf 40133852274697)) (node (lf 128104984289445) (lf 878297595452440606) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 954858788983832622) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305037) (lf 747672313524437000) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938927759) (lf 3162407) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 864790095440904244) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 8855301933377975222302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 7969930265536739541004) (lf 15638241445) (lf 15638241445))) (node (node (lf 30238247673875) (lf 3490135) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772796967) (lf 918820095554846736) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750363153) (lf 8855337970971087274030) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429734148748914294828) (lf 882787998927192086) (lf 13429734148748914294828) (lf 13429734148748914294828)))) (node (node (node (lf 7158066364012550996100) (lf 16443662549) (lf 135256305746036) (lf 7158066364012550996100)) (node (lf 1400995) (lf 878307490654584856) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 8855247886883911794712) (lf 4362592303) (lf 4362592303)) (node (lf 48934106603545) (lf 972885277557686299) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 8707755016679445807160) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 963877533244899358) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 963870386285101110) (lf 13490512007) (lf 13490512007)) (node (lf 12986944728738600517712) (lf 8560172030501967134728) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1224988445433233416) (lf 3408183) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 132503030833297) (lf 1008906383028650038) (lf 132503030833297) (lf 132503030833297)) (node (lf 59928820162629) (lf 819754099502661684) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 130851414065166) (lf 7986798631) (lf 7986798631))) (node (node (lf 118209782161559) (lf 3162467) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 6641611572038928285712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353737) (lf 7527136373262611120182) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10000375941) (lf 2023667) (lf 8781623046772594769956) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 95668451639342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 8855401009271242670104) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 119311441666201) (lf 7305577260705321746440) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 42332338626565) (lf 3195149) (lf 8707800059272789360708) (lf 42332338626565)) (node (lf 103915728511141) (lf 116561320149076) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852101) (lf 1008918477186793548) (lf 48933703852101) (lf 48933703852101)) (node (lf 843843) (lf 8707836055084459556872) (lf 843843) (lf 843843))) (node (node (lf 936845489248256136) (lf 3506497) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282388627) (lf 954873085252239432) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 918844286421270600) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621353597059760200) (lf 127553281785876) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 31337759285257) (lf 3539315) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 8265042144118633463824) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632900) (lf 7896125303430559924288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 13960085584) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4764917767) (lf 16577798361) (lf 891813893100847160) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 112163273539660) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 116559508111444) (lf 614467) (lf 614467)) (node (lf 778267) (lf 108860778528776) (lf 778267) (lf 778267))) (node (node (lf 112711552966797) (lf 3326231) (lf 8707836089169320017990) (lf 112711552966797)) (node (lf 11142112669538808283150) (lf 810743601377476654) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614601) (lf 6641611579735509680158) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 101164465455116) (lf 1990819) (lf 1990819))) (node (node (lf 117108525670547) (lf 3391821) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573461) (lf 1080980471888609364) (lf 134702322573461) (lf 134702322573461)) (node (lf 13624729743) (lf 8265096202707324796972) (lf 13624729743) (lf 13624729743)) (node (lf 7449976939) (lf 101165136543766) (lf 7449976939) (lf 7449976939))) (node (node (lf 828746454143238280) (lf 89620667826192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1007677) (lf 1008892088639291416) (lf 1007677) (lf 1007677)) (node (lf 9003002018649834406084) (lf 10403020812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 108864805060676) (lf 132507192107185) (lf 132507192107185))))) (node (node (node (node (lf 1204357) (lf 16577880275) (lf 135253889826896) (lf 1204357)) (node (lf 10551960965571011592206) (lf 85772108062744) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 6641611576436974796824) (lf 12953559221) (lf 12953559221)) (node (lf 135804116164807) (lf 16509747227) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 9740205143286557491204) (lf 15839494332) (lf 118759068008536) (lf 9740205143286557491204)) (node (lf 101716705222793) (lf 878301993499017246) (lf 101716705222793) (lf 101716705222793)) (node (lf 7822338331541218279556) (lf 819754098697355316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810645) (lf 96766151098376) (lf 1810645) (lf 1810645))) (node (node (lf 10671480971) (lf 3309863) (lf 10671480971) (lf 10671480971)) (node (lf 97318524526737) (lf 963869287243235380) (lf 97318524526737) (lf 97318524526737)) (node (lf 1663051) (lf 7896125284738862252062) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 82472901722126) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650327059) (lf 3359067) (lf 30238650327059) (lf 30238650327059)) (node (lf 30239992635415) (lf 1080949682140479504) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716473473078722576) (lf 7527091336166825705524) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906726093) (lf 8707800033984021921814) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 2483101701) (lf 2007221) (lf 891809494249029668) (lf 2483101701)) (node (lf 55528894341157) (lf 954870333587488792) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 8264961083723387158552) (lf 4228243487) (lf 4228243487)) (node (lf 53332287332377) (lf 114359612211280) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 7379454317793767399558) (lf 3293443) (lf 936849886153408568) (lf 7379454317793767399558)) (node (lf 1417261) (lf 1080950779504255006) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 918839887569453120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12987084341976316444752) (lf 7674737322161552801800) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 79724190736521) (lf 3211577) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607889) (lf 900825483422752832) (lf 132504104607889) (lf 132504104607889)) (node (lf 100344827939109294114947140) (lf 963869287578779700) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 828759097989333006) (lf 15638257863) (lf 15638257863))) (node (node (lf 7895918115861830975622) (lf 3211625) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 7527082309176361648144) (lf 1515577) (lf 1515577)) (node (lf 7718215763) (lf 8855337975369133785142) (lf 7718215763) (lf 7718215763)) (node (lf 16175194347) (lf 11812519974) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 13221666949) (lf 2023639) (lf 7969876236634862157862) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 100066498150454) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441222253865304120) (lf 810734804814692382) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 14564368585) (lf 666607520231620616) (lf 14564368585) (lf 14564368585))) (node (node (lf 86321394720907) (lf 3244303) (lf 8707836088069808390212) (lf 86321394720907)) (node (lf 130304812916909) (lf 123156577386563) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166948361) (lf 1080980469271363668) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892581) (lf 9003074032256896827400) (lf 1892581) (lf 1892581))) (node (node (lf 14161191059) (lf 3195205) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 963882476215304259) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306960629901) (lf 1080973873006903368) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257865) (lf 7674674278363839266836) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573028832560988180) (lf 3342709) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 8265105194513416765456) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771155) (lf 8265105220901695832128) (lf 134704738771155) (lf 134704738771155)) (node (lf 70926084202601) (lf 16376004724) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 11208302727) (lf 16443580601) (lf 1062950678941237304) (lf 11208302727)) (node (lf 97318121824421) (lf 117658213859395) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663171) (lf 810742501396086828) (lf 1663171) (lf 1663171)) (node (lf 1810643) (lf 129751499767816) (lf 1810643) (lf 1810643))) (node (node (lf 7527046286980976582794) (lf 3359007) (lf 1062958372301406278) (lf 7527046286980976582794)) (node (lf 131403519221931) (lf 864786796906020910) (lf 131403519221931) (lf 131403519221931)) (node (lf 119311039013061) (lf 7084360459103108497438) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 127552744914956) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516071190661) (lf 3539277) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 1080981571400237142) (lf 134702591025317) (lf 134702591025317)) (node (lf 114362766901390) (lf 7084360467899201519662) (lf 114362766901390) (lf 114362766901390)) (node (lf 15906726059) (lf 118757322850326) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878684850667656) (lf 878301992559493136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 7084261376612771282968) (lf 417835) (lf 417835)) (node (lf 9003002018649834291348) (lf 10403086356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507057856721) (lf 129755526299716) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 1204359) (lf 2007157) (lf 135254426697816) (lf 1204359)) (node (lf 855771350710796430) (lf 878288798956634136) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 7895990173451506008088) (lf 12685058221) (lf 12685058221)) (node (lf 1108004270019068102) (lf 1269888) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 110510650499207) (lf 16510730430) (lf 7674728341350577111096) (lf 110510650499207)) (node (lf 8560118009301034123428) (lf 900809546275553310) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 954862087518715956) (lf 1630279) (lf 1630279)) (node (lf 1810589) (lf 7969822176946659196936) (lf 1810589) (lf 1810589))) (node (node (lf 11745222791) (lf 3506477) (lf 11745222791) (lf 11745222791)) (node (lf 132503030849705) (lf 1008913530995081268) (lf 132503030849705) (lf 132503030849705)) (node (lf 15772262603) (lf 8855401012569777553438) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 11812323342) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517546404981246148614) (lf 3318163) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 7526983229984559317008) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432081) (lf 7527136372163099492404) (lf 14027432081) (lf 14027432081)) (node (lf 132507057823917) (lf 972859991474765846) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 4630618117) (lf 16443547861) (lf 7969876235535350530084) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 1080971123154092056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581247) (lf 7822284261949826400280) (lf 1581247) (lf 1581247)) (node (lf 12691792317210304249880) (lf 76974940848136) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 9597722763) (lf 3482023) (lf 7674737355146901635140) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 107214062026798) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259987013) (lf 1080969474155085888) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101296856) (lf 9076689871766028861448) (lf 15101296856) (lf 15101296856))) (node (node (lf 114908697059465) (lf 3440955) (lf 114908697059465) (lf 114908697059465)) (node (lf 8855301943827497320592) (lf 954868679756505152) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912724082885) (lf 900819992307105846) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 82473304375316) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026205551422750854) (lf 3359083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542169) (lf 7527091316375616405520) (lf 35737953542169) (lf 35737953542169)) (node (lf 16309215443) (lf 8855401025763917086774) (lf 16309215443) (lf 16309215443)) (node (lf 1974511) (lf 114360350015526) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1006706695) (lf 16577650871) (lf 8707755006783841157158) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 105564056289344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 918821195871780894) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101272217) (lf 7674521149379438624776) (lf 15101272217) (lf 15101272217))) (node (node (lf 86321394720901) (lf 3522833) (lf 9003074065242245660740) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 783720904101576748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 963862689837924382) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1080976068271767619) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 1080987067146436704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241481) (lf 8560181044298291658772) (lf 15638241481) (lf 15638241481))) (node (node (lf 119307280507029) (lf 3309943) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622745) (lf 774704908015599640) (lf 12416622745) (lf 12416622745)) (node (lf 121510599237829) (lf 8855392028460266979400) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129722695761) (lf 108863999754296) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13355835527) (lf 135256306679992) (lf 972885283463430212) (lf 13355835527)) (node (lf 101716705222823) (lf 123155772080195) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115943860034904130) (lf 954857689472204844) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1728667) (lf 9127854088) (lf 1728667) (lf 1728667))) (node (node (lf 25840603766799) (lf 3490079) (lf 9002983999846767853648) (lf 25840603766799)) (node (lf 105015240155279) (lf 918829992434565166) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502109321) (lf 7379517371482252951582) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693637) (lf 9396289548) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136348821) (lf 3375445) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 7084234350616960499728) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 8855247898978539700270) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 882802294054748182) (lf 1941613) (lf 1941613))) (node (node (lf 1302683) (lf 918813493921603600) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 8264852997332330070040) (lf 1548459) (lf 1548459)) (node (lf 65426915254295) (lf 10403102742) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587536) (lf 114362497499206) (lf 1085498367919587536) (lf 1085498367919587536)))))) (node (node (node (node (node (lf 286727) (lf 1990771) (lf 134153707094086) (lf 286727)) (node (lf 846763051944411276) (lf 1008895936393117712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 900812294651969560) (lf 1466539) (lf 1466539)) (node (lf 103367511432038939215052822) (lf 1441947) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 1122313) (lf 1007731) (lf 108863463358534) (lf 1122313)) (node (lf 128104447402121) (lf 131954482839664) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747322053) (lf 819750800162471982) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321741) (lf 8781388844198808289288) (lf 6510321741) (lf 6510321741))) (node (node (lf 9731956875) (lf 3260709) (lf 9003083083436616695896) (lf 9731956875)) (node (lf 7010555477762724118670) (lf 1008901980485607470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906121) (lf 7527136360068471586846) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709733) (lf 96766419533836) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230220957683957892) (lf 3359063) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 810733704497758224) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 7822284274044454305838) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016382146554406048989228) (lf 7674728322658879438870) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 1597579) (lf 1675403389523623988) (lf 15838740588) (lf 1597579)) (node (lf 319523) (lf 819738699561877528) (lf 319523) (lf 319523)) (node (lf 1548445) (lf 7822230218754297856024) (lf 1548445) (lf 1548445)) (node (lf 1777753) (lf 101166881923128) (lf 1777753) (lf 1777753))) (node (node (lf 92919001391241) (lf 3162371) (lf 882806690624864312) (lf 92919001391241)) (node (lf 7181033515) (lf 954849988058832926) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504384708614) (lf 900819991501799478) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 70925010329681) (lf 7305793433487435923464) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 44531361898509) (lf 3391797) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390276241) (lf 954863182198366262) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535388921925) (lf 819750800967778350) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927751) (lf 118756785979406) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985504407) (lf 3490145) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 1008898685172187152) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948497) (lf 7896125296833490157620) (lf 16174948497) (lf 16174948497)) (node (lf 15906676909) (lf 108862657576996) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 10000343173) (lf 1684411689229664342) (lf 8707755005684329529380) (lf 10000343173)) (node (lf 99517413499013) (lf 11275567171) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564847) (lf 7896125281440327368728) (lf 1564847) (lf 1564847)) (node (lf 15101272279) (lf 6051198663690790535176) (lf 15101272279) (lf 15101272279))) (node (node (lf 7453250302387237781643) (lf 3260681) (lf 891820486949388356) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 109962438402120) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745223) (lf 1080973872201597000) (lf 57730333745223) (lf 57730333745223)) (node (lf 942181) (lf 9002947931467330224136) (lf 942181) (lf 942181))) (node (node (lf 114910844559497) (lf 3408193) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282405043) (lf 1008911876090257472) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301381) (lf 900825489865244736) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960349040712) (lf 107762072190996) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 31337759301641) (lf 3285391) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974313) (lf 7822284257551779889168) (lf 101717107974313) (lf 101717107974313)) (node (lf 48933972254741) (lf 8265042170506912530496) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958119) (lf 12349472824) (lf 1958119) (lf 1958119)))) (node (node (node (lf 2617368583) (lf 16577896681) (lf 8781623047872106397734) (lf 2617368583)) (node (lf 127005875314855) (lf 109964250284104) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 98967322066996) (lf 1597507) (lf 1597507)) (node (lf 1007709) (lf 11812274184) (lf 1007709) (lf 1007709))) (node (node (lf 112711552868493) (lf 3211543) (lf 8560226107782356140102) (lf 112711552868493)) (node (lf 34637770711055) (lf 1008900885470511148) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514274869385) (lf 7822194193255813709854) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315))) (node (node (lf 99516071190675) (lf 3293511) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 1008922871206674499) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730823) (lf 8855256905078282829868) (lf 16040730823) (lf 16040730823)) (node (lf 15638012073) (lf 90170020102166) (lf 15638012073) (lf 15638012073))) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (node (lf 499763) (lf 900805697582202904) (lf 499763) (lf 499763)) (node (lf 134705007206597) (lf 10402988040) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577380161132188991568) (lf 134152767569976) (lf 13577380161132188991568) (lf 13577380161132188991568))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577896691) (lf 127557308317776) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 1080943082922860560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 7084324427007554584600) (lf 4362575925) (lf 4362575925)) (node (lf 135804250415303) (lf 13154345028) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 9739988966106397196292) (lf 16376496348) (lf 1062968271127281752) (lf 9739988966106397196292)) (node (lf 101716168319113) (lf 810737553727979550) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747289221) (lf 963865988238589998) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843421) (lf 828759097586679816) (lf 1843421) (lf 1843421))) (node (node (lf 10671497359) (lf 3211559) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715618958) (lf 878307492533633076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262138234951729288) (lf 7527172388865490616350) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 972854493916626956) (lf 16443613413) (lf 16443613413))) (node (node (lf 30238650343447) (lf 3539287) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 954848892573876240) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843385361) (lf 7822338317239982850094) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177963) (lf 891795198181949462) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 1089541) (lf 16443662517) (lf 16375611508) (lf 1089541)) (node (lf 1466531) (lf 918841536568459288) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 7084369463003828371480) (lf 4362592287) (lf 4362592287)) (node (lf 53332287348809) (lf 972885282054144068) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 7379382255801213173892) (lf 3227907) (lf 891813889879621688) (lf 7379382255801213173892)) (node (lf 11745452171) (lf 1008895937332641822) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 1008906382558887990) (lf 15503909063) (lf 15503909063)) (node (lf 12987084341976450695256) (lf 8707745983091911983112) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1225023080250851340) (lf 3424567) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 106114751733905) (lf 1008906378532118582) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535388872717) (lf 864790095776448564) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 135249460641806) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532435) (lf 3195235) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 6715398548333900709904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609772716176) (lf 7896071254737473241142) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856929839) (lf 129753378816036) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 11074117765) (lf 16577880279) (lf 972867688056160292) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 95667981148206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705601592) (lf 92369581211678) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 14564384921) (lf 7674512142180183867400) (lf 14564384921) (lf 14564384921))) (node (node (lf 42334217707533) (lf 3244301) (lf 9002947964452679057476) (lf 42334217707533)) (node (lf 97318390243469) (lf 117659019796566) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 1080976071224852556) (lf 57729796874309) (lf 57729796874309)) (node (lf 942187) (lf 9002983960264349253640) (lf 942187) (lf 942187))) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 963880284506996808) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 954873083440300104) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621357445551800392) (lf 134150351650836) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 48929945329673) (lf 3178869) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 8855337954478412857360) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762089264516544363790356) (lf 8855355995265201438784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 14496956504) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4765048839) (lf 16577798329) (lf 936849889374634040) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 116559172567124) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 123156577878112) (lf 680003) (lf 680003)) (node (lf 680011) (lf 114358336749576) (lf 680011) (lf 680011))) (node (node (lf 6346382602072256233604) (lf 3424537) (lf 9002983994349209714758) (lf 6346382602072256233604)) (node (lf 11142328850567594852366) (lf 878300895061114926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668906183) (lf 7084333437505344225310) (lf 128107668906183) (lf 128107668906183)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321931657349) (lf 3440973) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 1008923970718318659) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681615) (lf 8265105209906579554348) (lf 16040681615) (lf 16040681615)) (node (lf 109412288176133265261412394) (lf 107762206408726) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 972861642219094152) (lf 85771571191824) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516139) (lf 1080949682677350424) (lf 516139) (lf 516139)) (node (lf 9003002018649834406036) (lf 96766419492876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 114362363281476) (lf 132507192074449) (lf 132507192074449))))) (node (node (node (node (lf 1335429) (lf 16577880243) (lf 13959692368) (lf 1335429)) (node (lf 10551960982613777399830) (lf 107212853936152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 7084333434206809341976) (lf 12953559213) (lf 12953559213)) (node (lf 118211661586583) (lf 16510050422) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9740205143287027277830) (lf 134156258083004) (lf 134152230797428) (lf 9740205143287027277830)) (node (lf 128105521225897) (lf 864780749256523806) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412634141899923931268) (lf 864790094971142196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832803997) (lf 7231952413996934955016) (lf 14832803997) (lf 14832803997))) (node (node (lf 11745222795) (lf 3326247) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849709) (lf 963877534721294388) (lf 132503030849709) (lf 132503030849709)) (node (lf 7181279307) (lf 8855355976573503766558) (lf 7181279307) (lf 7181279307)) (node (lf 16443547813) (lf 792716007318929422) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836371475) (lf 3391835) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 756691608480759824) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 7822239241346715402292) (lf 14027432137) (lf 14027432137)) (node (lf 15906726061) (lf 936831194455736342) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 4630585349) (lf 16443547861) (lf 972874287541846052) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 963877532842246168) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 8855256894083166552088) (lf 12953575607) (lf 12953575607)) (node (lf 53332287234073) (lf 118757658722392) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7379454317793767399556) (lf 3326211) (lf 8707836081472738623544) (lf 7379454317793767399556)) (node (lf 59926403964965) (lf 1080971123556745246) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 954868684588482624) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 7969885227341442498568) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 97316511015053) (lf 3277113) (lf 97316511015053) (lf 97316511015053)) (node (lf 7084346957107568115856) (lf 918839882200670272) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 100344237589254090412032012) (lf 1008905283852566580) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 1107982274886811662) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551489900690) (lf 3260777) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 7896017190651223769104) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430150867) (lf 7896125297933001785398) (lf 14430150867) (lf 14430150867)) (node (lf 16175194347) (lf 101166210285606) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 13221798021) (lf 2023607) (lf 8707745999584586399782) (lf 13221798021)) (node (lf 1368103) (lf 100066027659318) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 819742004069449758) (lf 106115691389105) (lf 106115691389105)) (node (lf 119311307448473) (lf 82472499068936) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 95117487743115) (lf 3375377) (lf 8781623064364780814404) (lf 95117487743115)) (node (lf 130304007577741) (lf 123158389915744) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 1008923974744932438) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 9003083039456151584776) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3227973) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 963882483530252364) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 1008918477992099916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257833) (lf 7674728321559367811092) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573028832560988168) (lf 3211639) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288703145) (lf 8855401004873196158992) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311307530389) (lf 8855401031261475225664) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 16510222454) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 13355786375) (lf 16443449529) (lf 1071957878195994680) (lf 13355786375)) (node (lf 101716168335525) (lf 117660831678550) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728707) (lf 819749700650844204) (lf 1728707) (lf 1728707)) (node (lf 1810635) (lf 130851011411976) (lf 1810635) (lf 1810635))) (node (node (lf 7527046286980775231620) (lf 3408159) (lf 1098987169320435782) (lf 7527046286980775231620)) (node (lf 105015240155303) (lf 864786790463569966) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035269) (lf 7896017198347805163550) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 129751768203276) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108257235077) (lf 3178833) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025301) (lf 702645114417381392) (lf 134702591025301) (lf 134702591025301)) (node (lf 130855844003982) (lf 7527082325669036064814) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040943819) (lf 127553416003606) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850651272) (lf 864780748316999696) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558540946620442) (lf 7526983234382605828120) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1761367) (lf 81372450611220) (lf 1761367) (lf 1761367)) (node (lf 132507057856689) (lf 134153572876356) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 1335431) (lf 64329148440629) (lf 14496563288) (lf 1335431)) (node (lf 87421510402190) (lf 92369916723224) (lf 87421510402190) (lf 87421510402190)) (node (lf 12685058205) (lf 8855220865286147522584) (lf 12685058205) (lf 12685058205)) (node (lf 972895731106496662) (lf 1048699) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 92919001325703) (lf 2015422) (lf 7969876246530466807864) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 918823944785068062) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 47833655336967) (lf 963869286773473332) (lf 47833655336967) (lf 47833655336967)) (node (lf 6510338135) (lf 8560117987306438590472) (lf 6510338135) (lf 6510338135))) (node (node (lf 11745353871) (lf 3522861) (lf 11745353871) (lf 11745353871)) (node (lf 106114751783057) (lf 1080962877555081268) (lf 106114751783057) (lf 106114751783057)) (node (lf 13758980235) (lf 810742502201393196) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 101164599672846) (lf 7986815079) (lf 7986815079))) (node (node (lf 87421443301523) (lf 3375457) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 819747500822282256) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206729) (lf 7822284277342989189172) (lf 15101206729) (lf 15101206729)) (node (lf 16175177933) (lf 91270471270436) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 2483200005) (lf 16443547829) (lf 8707745998485074772004) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 89620802142238) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 7896071238244798824472) (lf 12819292335) (lf 12819292335)) (node (lf 123709622509781) (lf 7231754255613330292744) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 11476770955) (lf 3547567) (lf 7969885260326791331908) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 98967322124340) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 40136939708425) (lf 918844285615964232) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101296848) (lf 891787501600555016) (lf 15101296848) (lf 15101296848))) (node (node (lf 114910844559503) (lf 3473723) (lf 114910844559503) (lf 114910844559503)) (node (lf 8855301943827497287824) (lf 954870336271843392) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 114912724082829) (lf 918834390816620598) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 7674521155976508391444) (lf 16577781959) (lf 16577781959))) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (node (lf 1405154423445291032) (lf 7896026197850478526480) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14430134419) (lf 8855446061760190873654) (lf 14430134419) (lf 14430134419)) (node (lf 16175194287) (lf 118758396592166) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1543577607) (lf 16577880279) (lf 891803994274971686) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 105563585798208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624304824) (lf 954849992890810398) (lf 106115624304824) (lf 106115624304824)) (node (lf 14564270233) (lf 8559964864919107715080) (lf 14564270233) (lf 14564270233))) (node (node (lf 95117487743109) (lf 3195157) (lf 1062957272789778500) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 810742501865848876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745161) (lf 1008898686111711262) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887))) (node (node (lf 46730922074131) (lf 3162439) (lf 46730922074131) (lf 46730922074131)) (node (lf 64325255864357) (lf 1080976073842098252) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 6641611587432091074604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638241449) (lf 891794098670321684) (lf 15638241449) (lf 15638241449))) (node (node (lf 101715094462601) (lf 3342711) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526441) (lf 783712107270357016) (lf 12953526441) (lf 12953526441)) (node (lf 121510599237781) (lf 8855392030659290234956) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084186193) (lf 114361557975096) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 11208417415) (lf 135256306548920) (lf 1098986073030033476) (lf 11208417415)) (node (lf 97318121824393) (lf 123158389817440) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926090784102505085681668) (lf 963864888726962220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1663131) (lf 7231862342004387381256) (lf 1663131) (lf 1663131))) (node (node (lf 25840603750411) (lf 3522847) (lf 972891877311971408) (lf 25840603750411)) (node (lf 131404458762415) (lf 954858789453594670) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595131529) (lf 7527091324072197799966) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 738667313292935180) (lf 7315693605) (lf 7315693605))) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 7379382255796850196496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 7084369475098456277038) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722712141) (lf 96767090622486) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1269907) (lf 954852740864573456) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 8855148807692109463576) (lf 1548443) (lf 1548443)) (node (lf 65426780905495) (lf 10067337238) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587504) (lf 118760544075846) (lf 1085498367919587504) (lf 1085498367919587504)))))) (node (node (node (node (node (lf 548871) (lf 7986913395) (lf 135253218738246) (lf 548871)) (node (lf 990878240020267148) (lf 1008885487811190800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 963862689435271192) (lf 1466523) (lf 1466523)) (node (lf 119311441748167) (lf 1441915) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 13745036271623) (lf 1007723) (lf 972891880533196880) (lf 13745036271623)) (node (lf 101716705222821) (lf 92369916772382) (lf 101716705222821) (lf 101716705222821)) (node (lf 125907840344261) (lf 864786796436258862) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 738665114269679624) (lf 6241820749) (lf 6241820749))) (node (node (lf 96216999387271) (lf 3309861) (lf 1098997064925085784) (lf 96216999387271)) (node (lf 8781505959783715651750) (lf 1080959579020197934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769540) (lf 7822284265248361283614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 7969885229540465754124) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309060) (lf 3408215) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 819740903752515600) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843418129) (lf 7896071250339426730030) (lf 62127843418129) (lf 62127843418129)) (node (lf 13429734148749316948012) (lf 8560172038198548529174) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 1335443) (lf 2007283) (lf 135255903092846) (lf 1335443)) (node (lf 1351843) (lf 878301993096364056) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 7896017195049270280216) (lf 1564735) (lf 1564735)) (node (lf 53332287348821) (lf 11812429952) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110511187435657) (lf 3187075) (lf 7674737348549831868472) (lf 110511187435657)) (node (lf 11745468587) (lf 963859941058854942) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 918834390011314230) (lf 14430052551) (lf 14430052551)) (node (lf 70925010280529) (lf 7674728314962298044424) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 44531361898505) (lf 3473717) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030833321) (lf 954870335600754742) (lf 132503030833321) (lf 132503030833321)) (node (lf 42336231399437) (lf 963865989043896366) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 127552879132686) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171548823) (lf 3514795) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 6641602564839673528336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579145) (lf 8855355988668131672116) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906480301) (lf 114360215797796) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 11074084997) (lf 1684411689229664310) (lf 891802894763343908) (lf 11074084997)) (node (lf 125906229502117) (lf 94568940011564) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564831) (lf 8855355973274968883224) (lf 1564831) (lf 1564831)) (node (lf 123709622509721) (lf 6789068426640514777096) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1155085) (lf 3293449) (lf 7969930296323065118788) (lf 1155085)) (node (lf 130303739125925) (lf 109962437656643) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166964745) (lf 954875281658249292) (lf 48933166964745) (lf 48933166964745)) (node (lf 827427) (lf 936823497874341896) (lf 827427) (lf 827427))) (node (node (lf 936828446616682632) (lf 3440961) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 1080969474624847936) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323589) (lf 918839888374759488) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621357445551800420) (lf 108861583835156) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 48929945346057) (lf 3457393) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 7896071233846752313360) (lf 101717107974297) (lf 101717107974297)) (node (lf 64327403610133) (lf 8855337980866691924032) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911023) (lf 13154779204) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4764852231) (lf 16577896665) (lf 972868787567788070) (lf 4764852231)) (node (lf 100617059360903) (lf 112161126056012) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 105564391833664) (lf 565315) (lf 565315)) (node (lf 778315) (lf 101164197019656) (lf 778315) (lf 778315))) (node (node (lf 95118293049477) (lf 3277079) (lf 8707800060372300988486) (lf 95118293049477)) (node (lf 61027123585063) (lf 1008900880973979692) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013063) (lf 8264916051025648255006) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283))) (node (node (lf 117108257235091) (lf 3342663) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 1008922877850550356) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027382927) (lf 7379562415175108132908) (lf 14027382927) (lf 14027382927)) (node (lf 8855486620552901755048) (lf 91269531746326) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (node (lf 499755) (lf 918820096091717656) (lf 499755) (lf 499755)) (node (lf 121510330671253) (lf 972862740790706184) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 135252279214136) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 1106053) (lf 16443662547) (lf 130855843250256) (lf 1106053)) (node (lf 1302559) (lf 1080971122617221136) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 7379472332187444281368) (lf 4362575917) (lf 4362575917)) (node (lf 119311441649815) (lf 13288562758) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 79791760533807327459983364) (lf 16376496316) (lf 1071975470382039128) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 878300893987373086) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840311429) (lf 1008901984512376878) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101304989) (lf 882802293115224072) (lf 15101304989) (lf 15101304989))) (node (node (lf 11745239183) (lf 3227943) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 954862087988478004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769480) (lf 7896107270340352737310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 1098955283483230220) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836387863) (lf 3211609) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 963856091828633616) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192721) (lf 8855392014166615818286) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057873101) (lf 7969930271034297679894) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 872488965) (lf 2007269) (lf 16509829238) (lf 872488965)) (node (lf 1351717) (lf 954852741401444376) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 7527091320773662916632) (lf 4228309039) (lf 4228309039)) (node (lf 53332287348761) (lf 972886381565771846) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7379454313395251101828) (lf 3260675) (lf 7969930289725995352120) (lf 7379454313395251101828)) (node (lf 15772016811) (lf 1008893184392585246) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 1080963976596946998) (lf 14430036103) (lf 14430036103)) (node (lf 12987084341976450695248) (lf 9002893888271801679880) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1225023080250851336) (lf 3506487) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 132504104607913) (lf 1080963977066709046) (lf 132504104607913) (lf 132504104607913)) (node (lf 59928820162573) (lf 900818892795478068) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 9530507278) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782210711) (lf 3309923) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 7895990169053459496976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728595) (lf 8855301946572114755638) (lf 1728595) (lf 1728595)) (node (lf 62129856897071) (lf 135250937036836) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 13221601413) (lf 16577880247) (lf 96768164364326) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 98966986522676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441222253865320508) (lf 774706007795662878) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15101272277) (lf 8559955857719852957704) (lf 15101272277) (lf 15101272277))) (node (node (lf 9887797105876965343236) (lf 3293453) (lf 936856483223175236) (lf 9887797105876965343236)) (node (lf 130304007577765) (lf 117660831776854) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 963886878959517780) (lf 44535120437257) (lf 44535120437257)) (node (lf 942147) (lf 972852294893371400) (lf 942147) (lf 942147))) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 1080973874818842696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 963880282695057480) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621357445551784008) (lf 135249863294996) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 48932092846101) (lf 3195253) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526455) (lf 8855355968876922372112) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632852) (lf 7896161332227578953792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084202605) (lf 15570698344) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 9597689991) (lf 16577667257) (lf 972878686393663544) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 116558702215235) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 131952670900336) (lf 1614019) (lf 1614019)) (node (lf 1007691) (lf 118756383326216) (lf 1007691) (lf 1007691))) (node (node (lf 7526974222789667537028) (lf 3490073) (lf 972886379753832518) (lf 7526974222789667537028)) (node (lf 97318524510375) (lf 819750800632234030) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502125705) (lf 7379481342685233922078) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069))) (node (node (lf 99516339658901) (lf 3457357) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 1008923977362178134) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040648847) (lf 8855401020266358947884) (lf 16040648847) (lf 16040648847)) (node (lf 16040960235) (lf 108861718052886) (lf 16040960235) (lf 16040960235))) (node (node (lf 972878684850667668) (lf 107212853870608) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516123) (lf 6420178589958019465240) (lf 516123) (lf 516123)) (node (lf 9002984002601856041108) (lf 85221547442188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074417) (lf 118760409858116) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 1597573) (lf 16309182643) (lf 127557845188696) (lf 1597573)) (node (lf 10551960982613777399822) (lf 734173610880778264) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 7379481339386699038744) (lf 12953559197) (lf 12953559197)) (node (lf 135804116164759) (lf 16509788278) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 9740205143287027277828) (lf 16577847487) (lf 135251742425206) (lf 9740205143287027277828)) (node (lf 128104984289417) (lf 864777994370547742) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670170696942895236) (lf 900818891990171700) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810637) (lf 7305739390291907379208) (lf 1810637) (lf 1810637))) (node (node (lf 96217938911367) (lf 3391789) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783081) (lf 1008905283517022260) (lf 106114751783081) (lf 106114751783081)) (node (lf 5167996939) (lf 8855392005370522796062) (lf 5167996939) (lf 5167996939)) (node (lf 15369543845) (lf 90169483231246) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447049751) (lf 3440987) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 6420178585559972954128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206733) (lf 8264961099116549947444) (lf 15101206733) (lf 15101206733)) (node (lf 16175177957) (lf 8707836062781040951318) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1409392645) (lf 16443547829) (lf 96768030146596) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 1008889885857701912) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 7379562404179991855128) (lf 12953575599) (lf 12953575599)) (node (lf 12691760790363645214744) (lf 118755846742104) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1138699) (lf 3350935) (lf 8781623057767711047736) (lf 1138699)) (node (lf 59927477723173) (lf 94569275613228) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453701) (lf 963875883843240000) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709823844560) (lf 8560181037701221892104) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 114908697059469) (lf 3359035) (lf 114908697059469) (lf 114908697059469)) (node (lf 8855301943827497320616) (lf 918841539252813888) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 100344827939109294114947084) (lf 1080962877890625588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 96766553751566) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026202252887867526) (lf 3309929) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 8855247882485865283600) (lf 31339772813337) (lf 31339772813337)) (node (lf 16309199059) (lf 8855355989767643299894) (lf 16309199059) (lf 16309199059)) (node (lf 16175194343) (lf 107763280150566) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 7231862348606289805445) (lf 16577781975) (lf 8781532975879558823974) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 107214598799414) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557171377) (lf 864778000343236638) (lf 106115557171377) (lf 106115557171377)) (node (lf 14564368537) (lf 7231799291609604079624) (lf 14564368537) (lf 14564368537))) (node (node (lf 112709673787531) (lf 3408145) (lf 9002983993249698086980) (lf 112709673787531)) (node (lf 130303739076749) (lf 131952670957680) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 1080981568782991446) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876163) (lf 1071931486695702536) (lf 1876163) (lf 1876163))) (node (node (lf 14161207443) (lf 3260741) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 1008918473160097859) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 1008922876038611028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145189) (lf 882786899415564308) (lf 16175145189) (lf 16175145189))) (node (node (lf 84122774184073) (lf 3252619) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 711654513232298008) (lf 12953526453) (lf 12953526453)) (node (lf 134704470319301) (lf 7822338331533634011208) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084202577) (lf 1441920) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 10134610055) (lf 15638143161) (lf 101166881964088) (lf 10134610055)) (node (lf 92919941079177) (lf 123155772080163) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 864785696924631084) (lf 1613893) (lf 1613893)) (node (lf 1810587) (lf 134149546344456) (lf 1810587) (lf 1810587))) (node (node (lf 7527046286980976582788) (lf 3440927) (lf 8560262142076933308496) (lf 7527046286980976582788)) (node (lf 97318524477583) (lf 878307492130979886) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455598217) (lf 8855247890182446678046) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 134149814779916) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 756688309945827344) (lf 103915996881045) (lf 103915996881045)) (node (lf 130855843971214) (lf 7822230230848925761582) (lf 130855843971214) (lf 130855843971214)) (node (lf 16040943787) (lf 135249997512726) (lf 16040943787) (lf 16040943787))) (node (node (lf 253979) (lf 878307490117713936) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 7822131139562495524888) (lf 1564861) (lf 1564861)) (node (lf 65426915254343) (lf 85222084313108) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057660081) (lf 135253084520516) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 1597575) (lf 1675403390463279156) (lf 135255500439656) (lf 1597575)) (node (lf 104464276209814) (lf 107213659242520) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548469) (lf 6715425574329711493144) (lf 1548469) (lf 1548469)) (node (lf 1108004270019068054) (lf 90170356400164) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 110511187370119) (lf 1949886) (lf 8560172056890246201400) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 918821190502998046) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027664485213765386246) (lf 1008905283047260212) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510338079) (lf 8707691939896383438856) (lf 6510338079) (lf 6510338079))) (node (node (lf 6420178585566483398790) (lf 3359023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132504104607919) (lf 864791194952532022) (lf 132504104607919) (lf 132504104607919)) (node (lf 1925323) (lf 900814494748966956) (lf 1925323) (lf 1925323)) (node (lf 7047274567) (lf 107761669537806) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615582834835) (lf 3408225) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 864783497096069136) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027399313) (lf 7896071253637961613364) (lf 14027399313) (lf 14027399313)) (node (lf 16175177901) (lf 11812503588) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 4630683653) (lf 16443416757) (lf 8781532974780047196196) (lf 4630683653)) (node (lf 99517413531813) (lf 86871888125982) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 8265006119719660945432) (lf 12819292319) (lf 12819292319)) (node (lf 119311441764553) (lf 7969624018563054534664) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 13624254603) (lf 3178761) (lf 8560181070686570725444) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 100066833752118) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852103) (lf 954873082634993736) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101264080) (lf 7969930263337716285448) (lf 15101264080) (lf 15101264080))) (node (node (lf 97316510998665) (lf 3522875) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855301943827363070096) (lf 963875879145463872) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 130305886871749) (lf 963870387090407478) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 91269397528596) (lf 16577781927) (lf 16577781927))) (node (node (lf 13745439023113) (lf 3244397) (lf 13745439023113) (lf 13745439023113)) (node (lf 1405158271937331224) (lf 8855256889685120040976) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8929188018558074372242) (lf 7527172407557188288576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 127554489745446) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 2617319431) (lf 16577880247) (lf 7969930279830390702118) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 107215269888064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624304816) (lf 963857192145567774) (lf 106115624304816) (lf 106115624304816)) (node (lf 8265118743802991411352) (lf 675614719486377992) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 112709673787525) (lf 3227925) (lf 9003083072441500418116) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 918828892922937388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 1080956280149770270) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 666609719254876172) (lf 1892547) (lf 1892547))) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 963886879429279828) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415751) (lf 7084333445201925619756) (lf 14027415751) (lf 14027415751)) (node (lf 16175145161) (lf 8560226080294565445652) (lf 16175145161) (lf 16175145161))) (node (node (lf 119307280507017) (lf 3449251) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526425) (lf 810733705034629144) (lf 12953526425) (lf 12953526425)) (node (lf 134704738771141) (lf 8855401037858544992332) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084153425) (lf 118759604551736) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 13355901063) (lf 1108019664322756792) (lf 107763951730756) (lf 13355901063)) (node (lf 128104984289447) (lf 131951865233443) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 1008900885000749100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 120960373571738) (lf 7305649318299359805448) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9961448974183116652550) (lf 3178789) (lf 1098992666878574672) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 963865988708352046) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668971721) (lf 8264961087021922041886) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564549) (lf 747674512547692556) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 8264825971336519286800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843418185) (lf 8855256906177794457646) (lf 62127843418185) (lf 62127843418185)) (node (lf 59930564993069) (lf 7305739397988488773654) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1269899) (lf 954842291477438480) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 810740302104395800) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215151174) (lf 85222218530838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919390896) (lf 127556637229126) (lf 1085498367919390896) (lf 1085498367919390896)))))))
set_option maxRecDepth 524288 in
private def p29620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fa305c1570c1616fa8e7c5d12381473604889019202472e4f188c0a393447c4d851c788d2128404891c592ba278445f497f93be25fa8e1c11f0ae5470623784fb237f012424b51bd8dda204c33f48a5801a23fc4f088a4a377088c4ac823c88ff119c23f51b993c225728dbc6770cfa155a8dac223047146ce03880aca363119c37a84cd08fd46be28c8556a35b203c33f51ab86b61bdc01e823aa3531bd4268874aa34f0ef48d2c90b13c224c28d1c83f1121464e0a7817e81ef111c44f40f381e6004407b51918b0a04b2893c43f224d45d680786aca2c3218c44e515f83ee10c40c68214a2ab10ec484482b907620ac37650118d5e403e2279001934a269c4a54fbb83f6087a7b3c43b113a1cdc20c868d11261dbc0c34f2b8d2620c444a4f258876227a791c6031e2322e447b44638d2e224a230c51f0f82227c2008778830f2244449880d0e1a1bb20c0c1810026061a146c227008e1c541b9828d04a102d623183f708c102ce05a800f016526d603880b2926b014c24948ab918222a600688ab115114f605f853d01e12426425889c91db277c47648b1888a2282440c70909210a0e38582790ecd0226114839f050609ba002c05d00be018402d81210112021c0948f6711023fec7908f6f1f923ee402c82f7045222c438c873f0e76001413483a311410efe37b8238800b01648cf8fff000a0004139827b1f4a3f6c37b83be916301648cf8fff04520014000890904da09c47ed8273074a3e9480386f70e3a0efe3a589b3136a22ac4588901126a08e41df82b30572112480087f706752206094805d00b622047b885671e252426114915e910304a4030805b110224247919161201d2426440805b0ace159479548818252022402f805b00b200140008f111f963c8c7dd82f704521d048cf915b04da40341cf83a504e61c6c7ee8fa70dee24243a58fed136622ac480823b06a20d6c1ae8f492022053c02985e90306076c4404f11810e022402f805b00b2464478891931e4a467c2b38f269e4b08a43a082f71e4e13a413f8f2523353c468c8808900be016c8aa91930e8611c402c874122b60e7c1d285671e2212cc3078880a2ab4644044805f00b6464c02c82290e8245548afc27b073e09ba8aac2f70e821d0c23880591e2212cc307861911013c968af826e9e2308a427384df1e4a3c7c484915522ea3c5c2988f1104e63ca402882cf0e22093a8d0c441113517962eb85e50cfd467e114873504fe09b28cec6910ab5466e23884e90e6612ca8ccc3450751465e0298182a32b45f4499518b93c226c24c8c8b1132218da8b5c14f036d457e0d58c04a007271449a4f6780ba017c02d80590712400c8af8f131ece3da417b915aa0070e24094808900be018402d8059000a00047fd8f211f923ee417b822904e209a436986db0e321cec39a827320063ffc7d286f712121d2c8b589b31156240411c82b30572462c800515f8252017c02d915f1f76464e2b38f18a2df151433f515f871204a402d805922b6457c7e582f71e45457e02c838922b608a43a0826f08e204a4090805f00c2016c8c9916f09be12cc30a915f0abe159c18d8df10cfe151434685aca3270e2402c82290e8209bc8ad808900b6464417c82f704fe09cc7958f2712123c5a8c8c12900c2016c8af518f88de089c02a802aa31b16d433f518b8a8e1fdc3d451898e1e153424c51878d2219fa8c2d1810e9523764f188dc938727844e151838abe185433f5181a2fa26ca8bfc71700aa1252892c7f9224945f64f18900a2f70c6c2d65179876a2ffa8bbc05106f6060a484c71b0dea001400091550e9603344dc8239116f22dc48440c583fe03128bac5c522e90bbe17a82ef081145d600380010dea1c6c3a59145090145ce0668c80a2e327144c851658d1614642cb8556917b23f435788bd135123ce8b288f2a2df3c7c7e382f71f6d45b6138873b0e7e22828b5cfeb22b63eda8b4c22904e1459e0a781b0a2cb279c4ce516382f205ac015416782ce05d401542098d2a08228b0c5690ade3fea8afcfcb1e36159c7e4411d83f60474110514b83f2452a8aec7c9113d456e114874104e1456620b845e919b275c46651578832117a8aac71b228d1ace32e86b2a29307e48a4515382c2255c470c9c511c126fe4eb89bea2a3278c4a9514f8e8209ba8a6c99d130b279c4c2491793ca245a4c5c9a7131522e645c8988938f07e44e3514b8d32452620b820a92b325644cd8906931f254c4f1898ea21f1a6488749c78d36271a8a3c00700021bd423f874b228b254c4f189b2938f109410548bb9176271a8a1c0e904154506115822d081144fe21187a7112944ae214912aa27b22ec46c812ca277055c10f492593ca249289cc47308ea19fa89bc5b10c0544d61a282a708361022899c15b03a544c620e816f08a544be1058207083a060a896c2ed07e60e5a895c341072d44a60bb81f4a24f07ec0d2821ea24b0a5419e51238e26125a890c8ff223f2784485511d81f63c6a4a6c8bd129926ae45389ab0da124864e48920923f279c48f511b829e00aa88cc1fb0441445e2da85eca22b250c889c9e711e523ee4d388faa2231b444d889e11355443e0fc80eb0842082a104c1f902e20822229c1f90411114622983e308a144360fb869f085a0852359c0a903e91ac635986610d61442e1dc842908a1) (ReplayFast.packedGroup 6 0x1ae2374c07f0dd1494e036925284e308a413851fd844e47f211cc6fd0471182e23a860aa3b701b48ed493588de24d28c4c46f23112206237888085071cd4141415983fa0562158c22b056109b6114826c84d708a4135420583f20812103c1f9040d08360fc820c84a7089c1294251844e0942126c2270499093e113824e84d308a4134449388de124a24cc46f093112ce23884b2869f08b41a745bf88ea16fa125c227049508760fd821c843707ec10d449588de1252248c46f092123ae39e88ea811301f404442c384560b0a8cfc079233d45862209160a2b702048ad517f88de45fa89fc697227d4b5e2a48494a5ab101420083a8a5a709f409c80ae8203040401552bf89a24afa968c281229d0976390822525760972170c073045209f417b826c85bb0b741fd82e0a59f19d42ba52cda45a263c31d52cb852604e4055522789a2489a964c139248d462e01f9226875f13bc238860d075d242e38f890b23164802935c70f24d544d621e9134a58f05540db52c586a2060a4aec99f0d5524564a0891492170894234890b12ba097425183890bea06da1ccc39908114b0e28c855aa39347243a452c1809213ec90e43c188920f02453c71f114d4afe01f91a9228a489a95ec097257747243a552b9a4621d2295bc8a912bd09be114826f04da0e6417752038d32480a4bec9e512f9489e23386f5244d4ad613d914ea53f017c3a5929f2559277e23489dea56746b433f81570b7d47ee2f391fa8903119c24052b1844a097293ac2250e4249d2161c7730585493e11282f105d2493a8efc71f23bd479e0918090874b01f411483a523cd4abe38f84a0a29f08a48a752ad8062073404952ab822a00aa4efc5f909452626338898913be265a8a7c39f229d4aa63799200a54f451490049b9919226e43a4529f9372232290cc7c9116127768e5809293ab078c94f49ad80fe48622eac5d50cfd23ae238807f0c3212ca1c3c069070d212634885ec8e470a5c952449780a6125c24a85e725450026391876b109227544ee89e3128226b447586d10012066a952c7ef0ecd26f64f189bca547146433f49e18dfe172441148d193c22342950c1e5253f011405852518e12494294ec0b701fd49462f09250926f279c49b83f4a53710ec22f5299829a070c2e2803f02c14a5e93d82f0a52b4a44047527f8bf249fa3f3c7050ede1f9c3d452938d821282948c8c91282259c24fc469093d49fe234927ea51f1724698527f8e5a49fc946c38d24a54a2e0f280450159492e036924b24a54a26114914ea50f19340f7528590b60eb22f9c1d7016117be2f786730be5492e9258914a507216c310528188de125a93fd239094549f6250927b81fe234c4b052798d2a081a92fc6790c35254e4a989e300da497a93bc03f0b8a0534240819b12a2238e4f088e28d8f1b1c3609275871a0972935c46f009e49aa939c061249b493404952718a3215d204bc225012d49be3b58784843f087c8f6526d829a066a90cc73308e213b490c519f85ee467a91cd23912c949ae2a88494a4d3153c2a0867ea4cf184c33f42f18e4a1282161c2f105860304158526590961bb2931c4e30ecd4986114826ea4b34964376525f92be476a92ed24d011d4786001819a812f1cac8f040958ede1ea2000c0950002025a92dc467006a12028b5c1d922d549462379250a4b3147c3bc51cba396254a92bc2010309495601a922ca4a3014c9285253844a1cb412e40898e6a0222928c4f9092d493e4b2923904b54936464924b9282259c8ed524985f2467a923c1e9052602ca922c4471f75490e4db874a91cf0e341af91a711cd4906007801f0e26177c24b523f8e420e3447391c9246948f62f0817ea47745444af52399336244a91bc2d50aa203c291ac6f10e9548ce3a59231a37226c2917c2d1040247e2916c4670dfe170c24051bf88e213948df522b8c8648a62da861ea44f171424052258e26177c8e0512388de448a911d20100c248864db921f8126231e4cd88c6a43b077c03880b0875f1cf403a84b2875b0eb41ff83aea437010c09991eaa357088c8d548e7844a239a487c90f11a7275c46946e98dd21b7490cc60f0965485e00781b29223089412d91d10125239e390806904b90e1e112814d03820e3412e819b122227144734383870e0fe41c15215894e186a8a7c081229d484e0b886950bd948462d086bca41f1eec44c515d888a4572906c441113906e602180ab003203c20dac1b9003606d28d0c8552341482e7218e7706c63982904c42d0d3e45d2903c5190ae548160a7817c8b5716ac32c86bea407008406c912e9233272448c491d929e2472900c71f0e9547fe15082eca3fb1c5c12951fb8bb219fa8fcc0bb01d908861fe83f7044147de089802a84e310fc2218270a3eb10f41d351f3829e06ca8f8c0cd199526e64a089b8914f229c4d84239844600e415c8238a3df053c0c151ed8176047a8f5c0bb01e144ee0fd913b0cfd47a611491e78e7e09c28f2c32307ba02d249fc3f5129e24fa496c9df12590476221811ca3c7171c612420b83f2082a22cc3dd08b1273e4f189ce855308ac154802aa38f01848e351e1871e09728efc8bf114f229c4ae84a0a3bb007437651db8e5a128623484a0a3b311a403684a2a3af24144e8c9c513a126d60ef89b4a3ab014c0bf51d384521cec37651d1a23e)) (q (ReplayFast.packedGroup 6 0xbb449089388fdb1fb43b349dd93ba48b2913c031255a472c9134db18b9236c29d9c121238d0c0e03c8302a763231c4db93af8e421d2a9d6c35104754eae39091a8a4af012c92b8185228249da9d4c04f0a9e1252981c03109a64cca07ec8bf11c6447c4608225268e0e340a686cb04ae03f498153a786b608d29c7c717271d4e96480823a851f014414752c58e064b129d1c811069d0366025846f0bd200ac24c80d90309495e0259256a26b1c5c02a9134a74301f41cf926086ef01441bb824b084248129cfc0510e2a0dec128539d809e124a9cdc0310396279a3bbc71700aa1262158c77705614e6601a8092a72f19fc0a985bea3cf00bc02d91e6a72b053c1b88182a727183c2709142a7230a1c1b98250a71f0154940538d805e1c6c094938b8faa26e64dc8090a71314ec2a293878c0e19fa98ad3150475490e4639242a70b074400053838bc224d29c0c5db0ba2158c33f52b98e364ae29bfc70308fe46d429182b323d54df638484f513914dee02a932ea5cf014c97349c9809e2722997c279265d4de63849358a6ef15ac33f428f851e1c2c9bac37104a14dc61ae9370a6e71c0c23f51d18e4e00bc09191d0a6e31c0411d52e18e064b829b6c72526d94dbe3fc84f50ecd4db60178129238d4dae28d8778a6d31ccc3b35195a32a0ef298ad31502c14d9e0a78fbaa6cb1c9c12d5363a5f622fa69dc3ad071a34ea9b0c08104dd4d7e393805f024e4746174809123a2096a9aec1430ff20cfa9adc0b905d203fa1b6c07d265d0bbe165826f0da60944127836705820bbc204839d04d10b2e165836d04954d662718494a6af1d04136535585821022892c2fb08aa44929a9c02f02464d4602d82f1238a023a9a7c073016146ce0ef91b2a69b46c423f534b807e0d6c11d53498a0a011c148921ca68f01a41c692b0a68b4c644d95343868a10f41d5534182ee445a99fc07103ba02c299ec291008e01cc997533b8e16093a99cc69125854cde020870326660d6c99ac95b116e08ea999c5c509014cc697d88fea5fb4bf43a449598e0646d44ac8480a65f1cd43859135a4c209b41289135049d4cb63fc8766a6571c5c12753298e9e15da993c2cd049d070e0e1899193be17e44c88962a56f053405c8037256d4c9603881dd01554ade23492b713bd4c8e023824aa6431c8498fd1ab0dee461298ec8b512ce129298dc07304fa02aa98cd17d047530c61d681c9071a30c298bc07509e202ba98ac8e112094c4e02484fd015d05be0b7841d26231a64229530f80821bdc3a489b322a245f423f91b50a460acc90d530d8dee1d2a985c965136e4c0639092f6a58b0104240823b0b824b1296dc8af12560e5a2aec05f255915662ac86750ab94a9e01f9300a4471bd4953920c8203053c08091f286070c0c91145dda5b648322eac5dd0ba94c0e0a681c10331277e03589dea527209c37649778ee64c0a2c8c03b0a5a16424bac6ad1276267a2c8c59112ee25d48a891b925254c260a79196a60f0abc37646798cf215d233ec67d0ae54c162f48498a60702f415851b1a28a1d124c7c43908bd18ee29591b088fb18ec4c7847ca603171423e41b985aa06e297fc68d11190e6e1cd81b6a4eb01a493a52b989421f5495c52fd93624bee8dc91daa5f31c7c25086f524654bde37a874aa5671bcc3a5520d80764aca6d8c6ff0901343e42a920c99f733ec687818d1b6133ee0c8818f19f54bd60c884a2915b22b407f52f380921c2424a52f1882e114a977c28500e602ba976cbbf032e2f52975c699040d22b646988ac8e9f09f4039922e8e9b1d3c360874ca5d31c3c96152e78bd2448a972c075225d4b8e39185768a3b147406252e18a5a11fa949d29308fd4b7e00992dd80e245b296dd14525954b5e96586f5007e26cc8a88480a5a71c8412d52cb8dea1d2295ec739096548e691c9252a56714b48d852a98e1e1252946c14f22d949fe33c8572a4ef034c015524f8d1e081a917c2f924471cec136518b888e4462006c8e1001945b60d981b7087e44628a1c741096544be39984b281fb03f4454512b838649da7b3d1392565125e237849684df09ec137491180be24424f3c4c9244527960fc912e93c71c8495e49d98e4a493a4ebc06d24fd272e114916c939311bc96b49c580f24b4a4ddc06f259526be26292a88e471cbc39146c780d21b1a4d3c135245d2696036928c877f088c1df499b9ece3c92108c1f70421085e0fb821693331a648a14237844608da11ec223047908d611182348477088c11d447b88ce11ea23ec46708f9120e2338482932f0ed4895421583ee0852109c1f70425097e112825e84af089412b44a388d2128a12dc22504b509661128258894b11a4252494f89a2462a47ec94f11f923c64a788f091b7253c46d4971934e26924a0c9a712e123be4d388ee916b250445a48c992822322459c99b116525964cd896491d3266c47448cf9336233a4b7c9c912dd23664e488d89277279449d48af93ca22ba4b5c9e512d51db64f3876c927b279c49e492993ce24a24cac9c513b125e64eb89789197278c465480b9396202a3b6c9bb0ed91b464d786d08ce326643384993932e19c249ec9930ce124ee4ca867087eb24ec1fa4939927a0fd2457c93907e90036457800c915b22b400648b39166003245ac8b5001949e60fc927885e3019c17852d98d1e) (ReplayFast.packedGroup 6 0x54562cc92c2a4cb10ec6818427088a36045e080fb1b8a1a7c10b88f911b2499421d8bc1088a15ec2c785851b8e36fc3dd90c90a32544e8f6807b0ae14996063843b025a2f021f9c85124c90e2e1f9842908960e2c175551180e609f4057550f808e0a24a1e550d809a0b5c129550b8a3219fc2a28574aa1314fc2a6867eaa0f00cc37b89e6a747171c1b1816082a305449d1550589d652fa962d15122fa4b12982c0532609540e97284f10e1246fca7f92f2aa0301043818480a6b31c24271935901024a0489794ff8d2214648c654fd8e6a0a1497785a90ecd53ee038814f03ae06daa7ccdeb024637c2a7bc3630475525e3879496a9eb01b495c54f3890a1442a41c07f0c1e520a8e4d1c904b553c63ef874ca9df165490354ed871a0972a75c07703754cd63818041266953a60c68dfa93b301b44ec53359b620d8c99a54e780821c0c8da4abb83fa07fc55c8abb0055534613c94d0a3bb007c8ee548f89ea523a90fd34b0396487c48353bd8e064ef29a5c703269553965c2815f16e9538e47f88e30335538637a847ea9bf137ca4754dd89be151c8bf54d1809a5342a6dc5c706be3092a6cc0512879535e16a854b01e548f6029923ca9ab1fd439a94a8a9a7075c05554d18e220b5c12754cf8fea1c143d453698fea1c149b4438590660e12a1ec2cf287953368e592aca7231c549c854cb92a20b8ca6554918bd2524298ac70106c64c52a65d11f04b553261c693bea98f1c2c3fc828b0ecd531648091aaa92b1c4ca4a54c3a24246d2a60c4bd094152fe0a094bd808602baa5dc1fd03fe08a4040802aa39b47348da54b9838a0002a5bc6530a1d52d639387d50bbb13342ee54b38de21d22a58d11508994d5e0409356a95f2514225538d89b61bdc9c654ad9232252291ec1fd03f248f29b6c4c326d9003600681608a4f149c49e54ab933a1aaaa54c7050ecd529e429861aa94b131c4eb54a3838e17e49e354898e1e012427b9488a94311c42b9549f904e2062a4ec403113d526e4138890a92b13cca4a4e2d8e4a471a714ce29098e12f47164e299c52134c717545980a25162251c5f5094552664338890a9271c3ca49549789e6151ca4ac5df092149f6033927ca927151c04a44a380c2128aa48c37b0309474e3b791d2a91f1c3ca44548d8ede227aa45c1fd03f6183c0d9471d918e26dc38e874aa913151c24a548780c252160e88092a90707f4201840703f606cc0dd81e1075152063e68746a8fb51f411c547f80ba06fc046547d920e231c9da547b88fe472c04854798d3e519a936c5f5071201740df926ca8ef1cd4136460d8c1a0eaaa3ac71f238d468e0c78212a26b1a4c20f91a28f331d0404091348f1f1e3c3cc86eca8e71c3c38685eaa8b7109434d945b1126209c41e4947925a251a3bac7750cfd51c64e3804b289d51661bd9458a2230ab4185483d8f2e1e34376482d905a20f437647838f061dfc888546f887e06bc7dd546d834e3eeaa35c12d11b626a2a34c71325ce4a04074820ca8cf085ca32c8f30d5943262cc92708fd3432476084bd21c902563f48094a8c71a54418945aa22344443a454618c1219fa2e7c5b10c56173aa11c0a50662508aa27c69b289d517e207942aa8bb1a6ca2dc425112150a634d9428a8b31c5412951318d3644c2a2bc7c906110c36429889c86130c342008308a4f305c493c545590a6483aa29c85324311ef63de8445113d514607189c6a89f1094229544d884a271c2a58462a4231a3490841598b7a0562a25c4370671503620c868d281a2242a24c3df08b9511e1ef9430a88b1a34a21c419112551064759143075150fe21d845c818b1484062543d8e22093aa1dd3870af150e60a99437902616faa1ac39f00fa459aa19c68f28014f4e1eb845c92470f749e948fb91f6248a354c5370cce1aa2a18c41708b9452e071914aa85f21d435d542d90622242a15c2a1057d50a62128892a84f14642aa5421922e2494a104209884a0822a12c0c7138d508e1f08761053d508615f83f306c9507e4198890a8331c3404a479b8a4250623c8c79b0f221bb2a0ec68f0d7503762d086be81ab037406a541b854e0c4c08787c9088a0c2a06ac0d50055506608280c4a82f1c3c94054158846504e3468890a82305dc2f6540f925a23da3dfc7bf060d503621d845d281721a444e54098876105422f9407938e1a6c16a8892a80b08fc1bf53dd882a0c449ee540381c2271aa00c5a30d794ffe32d93fd8d1a1aea9fdc68d27c14fe60bb8380a7ef01e401553f58d1e4fce32d86baa7e3168c9f7c68d0d794fb63479210a7d71e7c44953e990ea22429f3c435079e11729ebc44327ad4f9620282daa7c7199c29b417b82f6114a9f0c6450d754f7e18e93dd886e117a9edc68f25e14f6632793d4a7af042c88c53d58d121aea9e9c32d01694f4638a824ca79f038410553cd8d1e45229e5c68f04150f3621a83cd08b9464606680fb042e46449e4c8d911f14f1e02f84c70e5a024c8e284a2a78b075c8f953c38e16011c12753c1a5ca13c40d580b0a5cb13c497252638e12498a9dfd37106ba46529dec1cb2696240400053bb809606140fc82030cfd125e3848496a23701dc88d53b98e5a096a9dbc151069d4b4e37b8033118222fc8be911f077e08ec9698411054224e29dac093000a000249cc72100be4b4c9588341085e))) (q (q (ReplayFast.packedGroup 6 0x581e24c8777009e0b62b02c37306e23f4c2e48f40ac07005c014817eac0310e422e55ff913e22743e087b8abfb02d420d845d07fe106c419952d059e0dfaafdd1f7043912a62548576905316ec42688292b1149663c89258abf316c479155f79f860e3c7f455f58c9a1882af9c4bb1d6557c62b78620abdf3eec03b9118abdb19d42bc55eb80e206c2af4c4a70ae1579e02180acabcb004408f55e3aa42545c44f419d9f76067488c55e1838a3b3aaefc855075157763d5889eabb701c40db55d980fa48ba930c07324c1575e42a9532a26f18ac89b41af90b606bc1d555d5831a0e5aae9c1891f75574693f861cab9f10a41dc844cab9b30241dc8d409397111c4e555cb97d657261dc8cacab8f0d1c1bf512d81ee54cc7dd91190f5621040c480f922595716419945cab87107ca0f4f37a3ee44623c5c79f2a591e1e78281231e6d1b0e3c586c30f0d57061f3844aab7f20e40bb8382a91b4574a4655958cba56b2a46d131291906760ce91f6a91b107c41983db024254b444886972b8256fc19d8fd7291a1f9c4418fcf0cba16b466c87df1f9552367eb83db1066107ca9688910d2e52340b98121113e3f441ff837f19b21f4c3eb8fcf1f9656542d6548d87060e0438883ff291a1ea2adfc833083e2244339952d07b61e5c3c695beab8320cc20f88910ce654b41ed87a50f2a56fe53e8a7907e6226443d95890e5e1bb2a92c5870d0e5492adec0f7088e44642b49014a95b52b4a2f55bb894e1422adcd11301f60e4c3348216ab6f44e40c355b586763f12ad9c40105bd56c63dd889eab5f1e742314d299a5203ec66e41e183c23eeaad6c765110556ae1558408ab53106c123883706fd0e4e0fb9113123e0e4c49b55a780de02baac1c0eb2b05569663080fb191d44f689e88f8a3ef04648fb52ab8866085a08dc11b2555563608b958cab4741847ca838d2165557e07d84332abd56868f6800f23d5567e34a9138ab3b01f4136559ba22a113aaccd32b0bdd565e0db8fba9397272c03c9118ab2b1d9499d55518c925542ac9d02920421f3481255919892065c5fd558f880a0fec1bf558d822200aa6dccfbb227606da67fcc331b72063c67f558b8cba220aac4c34910312ba61bf838100a2093a572cae515d21bb2ac3c853116156161a3802a87270bac1c98210ab071a64106558187b20cd2abfc2ad061d55f60278510a60f45049838408aaf710b42148cfeaaf3013499d55778416114c02591eaaaeb3ba47e581251e3555ce4df8902a6ab4454225436788360d9c9aa5571809e1262ab7c699202a152c105421b81f2062410d556d8d32082c2a58fcaaad701cc134556986763f5aab3d121046d559624286550bdd228622388a08f8f1f1c37655498d2a5522ab1c855241d558642a9218aabf1a8410b555d81f60634108555b9286112aaacc7ab01ed555e21f8408a64f0134993417b883a05eaaaac1970d42085242cc1770bdd213e25585768f73213c42c86ec8f6b1ed43dc86ecaaa70a9c16d5551894e188207ec06901f9464621991908b2312dc2c840d98e260362177c27505dd4e8e01e93a2a9fb140ca7e54f5898253d2a59c7212965521602f9484a90f131ca43547d807251f2913c4d1244d4d863a09360a52f019c94b52b989824ae2911c4c124450db613c836ca3a301948e852f989764be2901c011240551a63899468a5d314649745535887254e2a5dc69d2a694d66a5d9358a9ef1c04a7b54c180c25302aa7c4192891468e35091a2a8ff00c4a3f54078846501a9dac02f27694e9e20d94048abb13742ae536f807a4e9a999c70926dd4b8601c92e092b301044ac5237807e4cca1cdc1550735221e02792368edb221c3b6480b910a202a473c1c111cd54b620f952caa5f1a2ca97550580ea5412a6bc14329ad4dce0209372a9ab09fca6a53b980da4ee2a45c07f291550fe20c943ea4c71ccc931525589a649526d8c03f1b6150d60ec9434a78b01c49e253cf88424f3a0bdc69502f50b2e14382caa72701fc9c949a78096269aa86c439223126660fc899886d71c44a86415186d60542982c713260952ee23894baa657015499553c385224f0a979c4fd25e5450e0409142a3fb01548fe554d8d0a160c357554b841651c4078554988a6082c05d916282f305e4106554784c247d2aa2c5190b2e15d2aa1c40f08951e0e3c08782a8d3124434c9468a5d34ba42ab554181c649e2a9fc855075554f634585970d6d3c8e7918214801b02e401b800caa771a840c78214aa730ca422f5537821a4462a9ac627226d54ce223889ca82320e4a085531834a10fc1d3552d9066223aa94c419087251229fbc7bb01ed0c2e183830b01764fda9f2c41b27ca0dfaa90c7c510a22262932c43b24ca37142228d81088e340c5e080fb084e54a4a968dc30d42085c47c88d92a421af42bd812caa4310eca9483f72a4154be28c85970ab554b6a94843b24ca4f846e2552b8b0e04b2a94c43b24ca1a346e2552790a621f2a92c12d11aa235c889896b27c6085aa91c853113147a603c91e8aa43031c1058cb0aa3b1a2c2cb86bcaa27544c2ba551980a647eca0b526588762f0422383f70d465474a8c92650b0a36fca8fc6990415547621d8cb0aa3310eca8c8cb0aa371e9c2315519888e10ec6818427088a36045e080fb0d3e085c47c88d9284a04b2a8bc7c10dd9) (ReplayFast.packedGroup 6 0x39967748e6502463c6ab21c1dd1f755906010801b023d46f689c91bcac7f4774012811e876308b4013801d03660ec2b1ec7a52c7720bc4475617913a0d3e1fb8890848707ec8a0961682ab055440a834e81430284121829c904b0d042188824ac730f84441563783ee31821e5c3cb0671560e34985ea82f31084ac140e78d2a10840738178931f501c4c7563588723eeaa25d44b08b958c642d81b288b7106421a845aac5f1064a1655d5881a0d92adcc2d506755576426955cab4b21342dd861aaabb215c3c741a3a3ee068c015552b82be173aa8dc2a1082222ba4c7c417131d526e1a083b72ba944b6280928a9fa30dac4e34fcf802200840c14977a89e51c40c143cba852517421281f9087258044e3944f08be0f2c0a88317064625da66cc917115e0d5c15e4a7787ba11724ccc1f922821a644cc851922763cda065d15d01951ff6211949a8fa70ed49aa4759a22a55521bac4230811032e63683750846032a3a8c3d107510a8e0ef8fba819729e453e80cb06ea546c15195a51fae3c6c3e9879f2b621eec907888f0ffa100440687590ea249623e9cccb024233642c38fcb0b5a15a43b28fd10fa63f3a151c3752a36332c06580f727ee33642c381939f9615a48c540cbac5e0dd411e8121064e44b453b8a7b193e323c65c8c612b4a3364215840d2c62332c2c38d0f195a0ed422589431292444cadc88d904225574151952b025e01740c98beb01960b5c25a85ad07c23f72b19c0fb1be1589e011801d023d44b6b17823d193e323c65c96272bae32b4206842b0896250c494891f088e44b2b18d51b06e9582e22381fb2282582c449522990a648a2b17c37523ca31b2b16c3b7072d582e3ca960aa457218c915434d869a0ea2b15c4eb015953ce3b2865329e558a6211951a8ffb200c2b487fcac47057c668429b844e08a414d445b879e116aa16c693285948a6320922886eb45741ba560d9e460fca974c4c70e5a2442791c6971e454a4e0798ee886eb0dd463f51f188320cbc94d437586ea323a791c7a3105e22321bad60d2c4608f41508f2318c2327cad28cb9086610441ba89432a860ed4ab18cac86eb10ccadc8375088232b2791c1210676569478d8f231dd247c434b8a7914fa548423183f7113e22743e0856925d20fca231c69708c622443c987a3252558361a384192c4629f46308a79191e569466c82a108760dd446a889f113a58343e287c119961a5c0c35623ac4631faac7c6970f3a1464ac7430190620c02b12c8311119588eb11823d193e323c65c82a10856589caa189432316247c07c9624ac4f0ed4aeb8cacac4b55641765623a7ee588c20c843908be04841ee8338ac4710e420c845cac43250caa143018cae220a060c3010181587e1e580b4ac3b1c2c128561b90b606ac94293572be957460d5922a906b20d4441555588521132a07c4312aa920960cb86a1072e503c10a40ef8046005407742b1883e0ac422e423da2ba08f2410c41f27a51b1641286c5104156a620782bcab031dc42bc53c9801e05fa1ead19307a9444600c800f01e1346602195108f8f56a418747c38852112a38ac70b0e0e0e0a2a9c4a72ba10c1e0c8818d1a310ab69e48210818b0ab40624267845608a4183411b8236099a1eac37d0e2a093a162c7c30f8d099e184911104ce00aa11ec23d02420f54ac0833b0aa6271c77482c5291b1a5cae14553847a52340908552ab030f5420f823d291a0484b0d95af05620b14ac08ee887ab107ca46823d02420f5421d845f2b620ce2b0dc41f056256bc07955158d2e1e74a8a45539066107c158952d1122154c07942c5a3e231fa158c2c528b9030606082b0a95b52b4b0956198d3607e4a14960b0ede03dab0bc69708c61e4cb0556158b7a19fa79bd1391e6d584e207844eac23444c48f821105d6062412a83a6ac1f23dc47681d2aa4b0334a92560d819a54aab04c81b02b6173a0d7c43f035d1c561be87150701581e21f83a8abfb01fc0db5557868a555aa46d5c5291957e6350862b2bf12ba61bf871115d145a614d829f00e645a24bbc9770811572e9e4812aa91b08f4419841f287e52340908cb918fe29f453c888f11221a5c0798ccb019a3ba4775833b0fea57f4ae556058d2e1e7444a55fd8f1a1e5c3dc887aab9b01dc0d855ab8c82445aac7d2c30aaa47e602791f89e4747b400791f8915714ac9b9473f8d2215521bac433123e57741764347887656c216bc8ab012508f6ae2823c8593501c7eb42c586ea513a11ed13505921e543d28833058a08f41ec823f274e0e0c1168349068e580c0bf86ed008a1d5414e873f10f50b2641982c5047a106c44a869307b208fc20d93a70706563c1a382df009605fa163c5b1048b1a84791423d847a0914636841b289e0dd4163423daa5a1e9c4198fd30f4a091420d8351226a2b5411e82d70592355a16bc40104562424af142c98836581c16c96051f8d08f615982c905ae581c7cf8fc70e02010411e890513a2207c41288070b863f544378fccab534a242bc41a383460872122c41b048a20cc63682c78d36271c16a8894858b57f4a464245abfa106cb048fc51c0a523456a95cd22820d1441984092b5656a41bf8381058e1ee412282c51e560eac4e39192858f106c20482c706fd582ea9980f70e6e56dab04d5fd1f8a1104ae6cd49291a5732afec3d72bf9)) (q (ReplayFast.packedGroup 6 0x38f611c82371c7a0acc9ae4e9f89b2131c2698ead1da63a7c84d90a50f9e42642b290a29d3f074474f4ed3a1c2430c86687cf0aca437a756cfa7208240e43e78565207d3a7e019835d04764efc47f8905120e0e2488f89d1118e207c3648feb11d64a2474f934700be023412d812105c60cf47bd4e9fa0b241443e7856520ad3a0e74184c709a64304850903d21b623ac0e880331f124efc1c4838d25124152741ce9f1da63a0c75685c306ba01043629069a3ae08ea6a6d07720d241bc8398d4d0f9e12e483a856520d5353683b90730fba41b23e3c2a70eba1c1438595050aca1f1c16f4d4ba2ba0cda68fd05b0eba1d6c6a2968d0eba1c24382875b10ca21ac69a95351e4622346a68d1f1a961a343c08d5111464372b46c75d0e0a1d5cb465691a1de23ac9448f9b071a419ab47c191132d5a36a148c6ea0b71c1443291169d47415425c905a9d433a8c74c8e9f297a1f3c2b28ea09d0b39fc3e785651d0952f674a84b91d2d412e824904d0f9e412a73fce7d097239fa884d601016a105419c4bcfa2122f342be8bcea213162c2c28dd8a1bb437488451bba7ca52f2241d1bb09052f262c4858f179142ce7d390ff06ba42cab45d14310b64a22966c5c325994f2600d93c8ad1306f4059968903a2134c85256899d623a8c25c81c91d7a23ac72f5103897a071487788eb1f35437688185c321b95a1e8eb86c4acf3411c25c90408f8f0fec1fb875d0eb6157c2b387c7061e216c8a151178832223a35cc18d0862519231ec6890c7a445a2cec59d0d714fe61a283c727f159ae4199678ac1b34d4a9987932c1927be4f589ef174a59aab1ec79d1a6920ee3c9936a8f471e8c41d8894ab2b0f84aca54878066521a901c1f9240554d6211963c9a3304fc68c54f7807a53da08ac4152a69031608a80c4a88300cc7d3490b80da242a9bfc04126fd0c2e133830aa8431044a1052b780ce4ada080c077020144ae233912a9b8301fca204a17954e18bc50b4c3b9992189c6634c37987637043198c36987718d43188c3aad0b216c30d56838c1e59a2a50d0fb21ae133c766528383564a0a123c17710725284123559982ee20e4acc95bea94311cca5056818cba193425955bf87b656fab3fc62d0c622d8ab3ec7130931545e07d9516975b10b4a9d4b97975a2e5a955c0fb255559a603f84b2a7cb006400780eca4b3594c357485f89b62e821a4c55110bd091e20d82db27ca0e04123834885571bb415592589d933aa4b348ec8acf71b4c2595679883e2252b3bc3ff07ee0dfa1a4c3490f6959d6358900108a10086010801301e159ce0a9817e85b7089c16d56718d362252b37c6550a1d59b60e893beacd71a145c5555783f6555a16dc22b05b559a625d8eb49b931a143418dc89b1b1a143418d8caabb11c439e955d09654be603092f8accf45fc24889350e260e0ab32c7092501090612080530705598eb318c3b0c5e373ab31c6330c4e30f2b30c6850d06331a2aac6970aa9597e3cb879d0931597611382290539037e06f802aacb711041d34bad975a503c5d740118022003c08f56599f420ae47f155718e1e124242fc70f2ae10d3642f834cacaf3c747ee81251dd5595603a8047015d594e4798214a8cb1a7ca328214aca3033462d54ed80d253b2b27c3b303e5593625986dd0b7d592620e81f92b0b4504ac28408ac8b038ca8f563fa11a3c0c15c9034ac4b1a7c21695398d5e54964798216aa2f10cca3c54678e4e0e1aa0cc69f085a519a5cec3b9173917fe34e85fea43f1a549e74fd19fa2108cb1e952107e61bb444e87fd104e0ffc8cec67310313f463ca84609e671464072859b2339090e22382429a6b1a4cb124ba5aa422e943c98460821b04348c54ba588c658341fb889c94ef29dc5d28d349ab710ec6ad4ba594ee2e943aa843b1a1e2274186954f1082487c66e8d41104a35626adc4152a712e960658ba49aaf5174a0c94289a531c343d44d21895a188a53bc923019629dc5c84cff87ba50fa3aac4392a6d032e11e87552a42032c0fc869b28ba209c89c882f19fe21a444c87c115a21bb267fc0cb28ba20bc0fc869b2272209ca1495210eaa545c67f84411a920484222833d2c8a34843ca8fd10dda59247994d218eaa33fc2229521019650a43bd945d03f21a6c89c88311ab6109c1fb964519ba2b446948d211aae118ca928d54abcb0d04a8d4d5b8eaa356a67fc0cb084a032c0fc9141113e33fc44e55918e0a1c3443d55178876032c20b81f9228222747928cff8f821f1467f521f9a6a30241db8d4099ff07e490f4307860e33fa90fc69b2b6d45a601a921e9fa3589cb1f86ec8eeb01bcaf280ac8eab457411e80cb2b221a6ca2e9429105e209c7e88d0f0eea0f843aa89c72a420dac8b447558242032c0fc96452c9a56443aa964f2c92545ab27c0cb03f23ccc79a889922721f048e986ed1e620e3c595564dac4e5484a8bc8992272545a3bad45d104e20c4417869b047a07e44bb944f0052009ca9081530dda1dd444c4fd190aa214443488651fa245a2ac8d15d2b214ba601992e8ac9705542045649955a03ec58154ebac8253aaac8d59102420ceca0380caac8f5904ae65591819629de20b843b14ed0c1e1839590ac8b58640654d499a8234d41da8d48ac33111c0fc8425228258621d0c4472bae0c340db415587420552761c7d91d85) (ReplayFast.packedGroup 6 0x3c2401c86910b824dc448289d11046201411b95bf016200748ee878f0a36156a11bcabd1a3a1e3c15c90f2801b156494087dd10ca4c5c97793130166569c82e8f3921ea3c2402c8071037a3e341c6800d278608da006c7dd071a0894784855910ca06f487a800d04a208de71f8039277d00360de85c106a2106c0bb93f91eba2b040a6800c81cb000c25a8559092a4a04398876710da4df42a882371c7e4f0cb0e8d3301ca1ffc05995a7048d08de25a80030ab212542a887dd10ca3a1415980e5262e4bbc98980b320ba43d48798071037a1be41ae8f8d046e0e348ca4e85896a000c9be8559250221944358e85262e02ccad391bb24fe484a742c559092a1f74436813f01ae02d48048e838ab21254940869108de2194435807525ca02c442d95ab02ce566455f8ac3076a2af271fce1f2a06411a001c0031c7e12fc9be90149c7f21ac80e4003896a156424a92810d221cc43b3886b000638fc74187f525853a0e4358003212538fe3ae9092800712d425f8e3f00053a0634891bd26d6100444f4e3f8ab21254398876700e24c4c2d4901480071f7443687311c7e3e540e485f900060e2493095a28007219443685591d023e5487f87dd00d638cc1de8933126245f488f88e3134a066c8308003267a4dc47d34e8186a209448594e3f8ab2125439885990ecd2e8e1458ba29c7b00cc0484d33859a4caa68fc1c70bf218da5d1c2cd2af1240e2fa881e8ebb140c3ae481f8e5a47623eec86d1fd11d7614b932c8ab321b43848d1f0ab2207c5d1875d215a12e4852475d9746207c69989030ab238f468f968d20b61d74384875710da1f7471f90a70972426a5d1c8650dde1d6c38587570e121d7482d8e3d120634cc40f968d0e6221b468f855917461f747409535067e05147f64e81897240143ee8e8f1f4e38fe0a28e80974759e471f8d55028a0cf419f968905c60acc74184b917453a0e86290e106ba08dc47f8905223e400c9dc83bd1a9a416271fc4cb097e43126aad0cf097243a2699c9030ab238f468f905b0eba1c2438287570e161d6c377886d10ca1cc469990a1207a436c1ae87c7218212fc865814501660cf419f81bd05c60acc11b88ff120a447c80193b9077a3a8c6a6c38924c134ce2ac8d1f0e0a1c2c43688650972207c69949038ab2347c38487050e1621b4432881f12063fcc25c8d33a156411474790f09207207c2ac8d1f0e121c2c4368865120659e47fc84b9215a2e8e74790f49207207c2ac8e3d1a3e5a343ae87090e0a1c2c3ad86ef10da219443587dd1a9a240c83c903120fa0d746999031047208dc78082b31d09240e25c90331d1e420a40fce3d0f8f214c9724789a14a43848208f8b20b207241c6835d07791b3641186c9268d1566b46870510d61b342ac8789211a1f748494789a11a421c2b290930f9e423a2acc86b0e0a1c243ae968d1c7a347c3c48145027e1afc2ac881f0b1215fc6aa47898e621d7471e86cd25ca216c930875b11d6347cb46905b0e121c143ab870b10da219443580b3067a0cfc98b81bd0f8e00b4021855912061e2485749038b1a15fc5d147899f4e43ec7c794c920bd1b36366886b0eae1c143ae905b2d1a38f487590ef0fba420440f8e808d9b21ac432886d0dde1d6c38587050e121d7482d968d1a3e38f43ab8e3f096e3a0c48189bf120a27443668789103f0514805478990d61c2c3ab87050eba416cb468e3d1a3e219443686ef0eb61c2471f84b71d06240c4df890513a23a04366d08d2122353481a84b706ba421c362881f08f21b343c482b305723c0c742c141285246ea741c86b10ca21b4377870b0eae1c14384875d20b65a3471e8e3f1a3e3a0c81a80411a9a4dc48484e839c7a1c14385886b1d06051409f8fa721f208e47854e838eae1d7482d8e81aa6a0cfa71fd09d21b240ec86990d70f9e1f741ae90d520f6431c2b28145217a0cf419f8e810566559a71ecd1f2d1a416c3ae87090e0a1d5c38586d90dae21b4432886b1c7a3a0c71f8ea921b240ec86990d70f9e1f7401990d520f6431c9b8856511fe42f488f8e811fa20cda740c2e305f24ee48294e3f90d621b43ad87050e125a3468f8e3d1d061d7438586ef10ca3a0471f94a11d0a133c3ee8ece9d0b3afc7d3944106ba12f49b890e311fe2414475911f13a23e3c40f81c50d924efc9a383892512417a740d0491d96440401984bd21d623ac7cb81c5277e0e241c6928920c538fe435886d0e0a1c24b468d1f1c7a3a0c82d875d0e161bbc4328e851d9a3a041ae804104763a444818905137e2744362881f08f21b343c482b305724d7471f4e8590d621b43ad87050e125a3468f8e3d1d06416c3ae870b0dde219425e80351d0a410c876835d26e242044818905137e2744362881f08f21b343c482b305724d747834e85806a12f4475856520963a143e79103220e4efc1c496909d0b3e6488281c5277e0e241c6928920c93a0e85a909d21723a6c3e787dd097a42dc8578565215138f668f968d20b61d7438487050eae1c2c3ad86ef10da21947418e9f1c7a132c25c8ead1d0a3a3c7504e859f4e3a147434ead9db23b1475c87cf0aca3b52747c0410b8639f61ae968726e138f6432886d0dde1d6c38587570e121d7482d968d1a3e1c147418e9f1d623a5473e8eaf0fba0d747478ea71c7a34ce48289d10d8a18a4429952d1a65)))) (q (q (q (ReplayFast.packedGroup 6 0x107c346941e890710ec44e4247831a457c1db960e846f14648c341f18e06120a006c071008a17ca001c003001a07c41428fc283e321ac0f8800d000608dc123827f20ce134c7454247800607c4006886b046e1e8473d4241a2fa4dc211bd05904fe41fa034c90126e100360f88ff910d621943ee800303e221b4034800d096a12e411b88eb201108de43588650fba000c0f8886d00d200342698241046e0a4473d424190d621943ee800303e221b4034800d09a63b6414b9094846f21ac43287dd000607c44368069001a170c269823706ba146c72f82971ef908de0018e87052e40da006c4b50e62436488390fd046e003476790ef006a440c4758f9b071a1e849df94c7209908de14b909280d312d42bd82470f8e0a4414b828525ca23ac2fa82372126132c87090410f123e2c498838d00d2072447191e1277d08de82c84cb20cd07c600187610fba21b4432886b0cf6125c0f8906704fe424a0f8c6b7096a12fc26c82370d9a09044758613039207c2120c29104f23a2a11bc7ff050a41720f8c1f1050a3884a8141f189b212d47458e8722864d641ae824100a608dc72981f10c7a478a35bd06104fe422224bc67b092e405228dc1c90779125e435901d092e12fc80444978cf6000c432886b0d9a146c24b8e331c6a387c26c82911bd1125e43588650cf61b3428d84b511d6184c3ee95030d6e3b3c82681c5271e17041de835f092e3d8a35bc86b10ca19ec366851b096a23ac30987dd03921adc26c8fa7271e17041de835f092e3d8235bd50310d6219433d86cd0a3612d447586130fba3a1c9c785c1077a0d7c72984978bb2125a1dec38d077a24c435b911f0d8d1b3688390ff1c721364a818ed88a371f74435867b096a23ac309838d0ab20d74380851b07fa540c3c792810b821adc1de81c92bc11ade4998931139e447c36646139f2a3e6c6ff84d92a06397a28dc73110ca21b42ac84b5000608bc3ee87870a360e34309451b88de09041c1837f250212542ec8407102a1a44376851b0cfd184e3ee84b50ab221ac30992e50f1e50b49404237846e07c461585891851184e3ee835d0cf611bc0018761096a1564432873110d6213442d86130dda366435b95030f1e4a0424a88490a3647ea3c7c02d00a608dc9df46b78cee38cc35b85891b2d1e1e11788eb045a007400a84b32502125442d94ff07fa38e46ff837f06ba0e34584467b95821e1c25a88eb00061f7443688650e6221ac3c78e391bfe38d40e4867b26b238845bb8de9052e38125bbc38d005e4efc71394c71c3d19ee71a8dff039238e433b867b0482014c02481f11bee17b4a6d478f896a1e1c2b387310f1e003c2b284b30c26157c33f950b0d262202560d37d00062b0477f827f1e092b069be886b1e1a1f7425a878711d63b8c0e48def10ca3c3c1c6878f005a01549df8efc8f1f1564432873125021254a4785450a7647ecad5919b003a15947404787a6fa000c3c382971e0a1e1c00182910f1e00e47d8478f8ab212d43c38049250221943ee878f205a170473e478f80060a447d847879cf621ac80e84c720111b26364882281cb469c929400390d61f7400180e500a60124432886d00aa013c0078731096a2b0499987871d26421426390928f0f1564398876710d61f7411b886d11d6159c3c781f10b4a1e1c5bb4ac1846e0e0c25a87ff093623ac25981f110b62ffc60090b32d22136476c835d1d0d1ffe3ff8ac121de130c87e4ac1898e136487447ff9d9e3b1c25f8ebc846f08dc76781cf1ca508de0e881cb1ec5039600184b50fba21b4432886b046e091c02280470f8e4b94b45885b096a1f1c47583830bde03943ff8d3115824102698c4b50996441c7b1904d2d220d742e48d948fff42ccad18d2a8f8f039487490c5099643ba11bc5590e6212d43b3886b0ff208dcb4587fe846f000c11b85590e6212d43b387f9008e21ac01687c70ffd2b062f790d921c23d5c1ae85c71a611ffe8499085097241fa3e3c5590e621d9c3fc87dd10ca23ac2d280b3037a4254827903729923df211bc5590e6212d43b387f910d61f1a001c5590e6212d43b3886b000608dc12387f90f8f1e3c83f87a189a6424a3c7c5590e621d9c3fc8e92848f091c7588ecf09963b1a123c24709b2134c8674247a1b2133c87e423790d61cc443285590fba000c11b84b50ece4a0424a8691048e3b3c88390ef26b223ac8338f9b038a0e343d0878f0af64b0c8498d33209a00cc9df47a18fea424a123c4b50ab221ac39887dd000608dc12384d903a21e3e3c78559092a1cc43b3859921111e3e2ac9281092a1a4439887670fba21b443293330fea43a487f92c311d64d6469995a328824efc7d342478ab24a0424a86910e621d9c3ee88651db23af49ac88eb1d16397c0e48069071a3a4c99993690fde4b0c76b8d330e4e3a1c1ae83bd234a4ac211bc4b50ece003424a8237097e131c76393331d2508de76784c30b3243f2006c00d1d9e12f486c400d8972131c758400390d6000c006901d09723fe2072c0e521b212dc87e40e5893612fc6aa400d80061564398886b0f8e431487784cb1aaa1d7484240038ab21cc425a87670fba21b494084950d22000c072800d0b52091c11b807525861fd4aae8023016a3a0a123c7a11e6508de43290f50ab21cc43b38495001a16a4940846f0fba4f0c71f835d0e02) (ReplayFast.packedGroup 6 0x7c23980250af13b2e800844c8af31eec2bc8ecb27ee047a77ec44706193b2e2d28eca9dc710cc5784ed982be091a479c8f30d553b5e0fc869922713b2e23884731d9529ae3428a6a9d9f219c32481b307593b26a16897690b320e432b88589d8b5914747d4031d1d3aee3ce94289d731a6c2129429141356bc5044a7d88461e7c4474017802e29f2129c42327d5005ea2795c504a6005c2128029163750b40c1425384a62c6cae28a7c95ab50a4504c79f2a95094e1a88a090dae005c53e8425285256bc3cf82531d72508c56a4eb9884a1a6c012954a941329f450486e50dae500c4e380e31d1d3ad632e8ece9d671e7caa94ea988722082748c33325353a3e3d494289d1321cc2f74e7f888e51b21c0c833083e0e02714c345088254fa504c0cb1411379e0fc869b22710f0e1a283c3086a0e9a004c4712012002425d90209a93285453a818f14812dbe80c8fdf06ba3ea25b3c471003e11cc012857b16c745748e14b558312443236fd41d0dbe000c53246df8d1a16722d4c29104a11196239847503f619fa16ec62d0c6a28d2001c5a905ba000c36f8b5508e211942688ffe96ab11bc25c84c51fe11b7e36f86d708de1d745aa84b91f8d2d562388fc88b530b742d484710972132c7fd45a988e211bc16e8fed097e3faa16ec2dd000616a414b8fcc95c31c6c3d042dd896a1b7c36b801705ba094412785a90f161d9a2d4c46f1fde16a425d90168b5311c47fe42dd88e23ff400b801f096a000c057846f05ba2d540a2908b097641ea16ec017003e12d400180af0dbe1b5c239846f0ece2d9c5b184b50dae1b7c3b38017003e000c057846f297e051448a85a905ba3c0c83d8ae121192d9e25a86d70dbe1d9c00b801f000602bc5b394bf028a2454b1f4b67800611cc2378b6396c604e43f7857496c7421c25b907a95c314c45704b5596aa431c25d90f696ab130425b90d094672c8c4518b308fe706340c88aaa80073aa400184c71d6919eeb178a3288cb11c42378fea8007000c5aa84650cf61fe47484465871e11c49fe847516de1fcc23288650c351fce238846f1d8a12e42628eaa88cb4ff41c78b6f00062d54238846f08ea1fcc3b0952d222e186c232886d297a35243188aca871f20c41c74b559d6638a20f8c04103e119ee238846f1d91000e75480031dae4ff423884b909a23adc43288311db22dba001d3fd000617d4754838f16dd000e76b80031bce0e3c7698b6308f22d5434b9138871f11bc23a958280074ff423784750006560c5b7400388e23b5c25c8eb908de11d4ac186d70dbe12d42388ed70972134475b87670b864ff45b58b670c6a28cc1f092831d2e2c9c0018b3d1d1e02d2001c4710972134475b846f11460ed40018ebb100e0e3c33d8e8904f239fa747c4710972134475b8eb3096a1b7c23794c71d1e39fa5b7d67f16de18a45b34ed988e211d430d4ed788de39a2762cea509a23ada75ac46f08e2134c7f54ea988e211bc7f78ffd097a39ba714c47108de38a47548eb5096e3afa714c47108de38a426184cf217938a6238846f218e12f48714de788e211bc7148de69d7b1a7c218925888cb11c423a96848887110c88c400988e2402476284b50dbe1b5c232801f002e12f425c9015203a39ec001887110ee40bc8168fe90dfe201c75e87ed122a02bc058921d2052409409d81bd1ef23cbc03183910bfa002275ecfe905220a147d88fc32bee0104929912126e13ace75e847108de3aca76ac4d52be53ace7598ea5097e3a9a759c4cb09723aca75ec4d31d792a2e5788a8b281e0c345804ed388e211d4a534ecf88e211bc3b280a90a193b364b785329d971eec2b84ec588de3fe275ec47108de136426390ba9d63010cabe439da41a13348d84399873a0e6236dc6d30db61ea233dc701008241a433d4c6b82be31aa56ccad90b06228c6a34ad995ae2b647e84eaf80e62752756c12301193a8e02d812709b60242745c05d1d153a8688f91b925ea4ac274fc7db1aa53a6e030803323993a4e37b87489d1700cc0e280929d0f02e409192969d0b17246d8835f22a51ffe41f93f88bf71bec3ff45f78bee3dbc2fd90068bef17e42fb8f768b8f171c7a285c31e99171e2e385c51fe922960a688a49d07195c2f74953896e254c4554e8189fa1c243914e7d808212023c3c68d0f0d397e0f480b09ca701c4a694e3f80be184a71cd22d228a46a271ac4eb028a59522c8c067024a1642719c067255d1ffe01d87fe932307244c84e27871217d4a7d4e21936246e46ff4e1fa29a1aaa6ffc71f298137de03080310396024a6f7c9531b6137a602893749b2f14040f28d95828a02ca3f6c72f0fd924563f9876684bf245412f460da51218348a14d5580ba07143ee4d33806a18ea698d29101252dde0289394961326cc3a648a7914e26ba560c6f509aa496a0c5c18b1151273e9b192ac9267194c0c1493180be048c9ad4901a472207a026c04d059a215e09a91ea87830f0419d48498de2279a411c05529212056017812901211ffe298847e8fbb13549cc47c7a4621ada3d0c6f129011e3e42b861a8f13073c31b4787883222423c2c073008e09dc05746cd8d6a4e1a35bc6f50976480233dc5c30dfe208a126c70b05160b3c126463d8fa21dac15c87848c271c848e445f3a286157c8c643e78856113c1f382ec8a3710b434f9010892f)) (q (ReplayFast.packedGroup 6 0xc3dc41678006059a542c00328b520f6001883c905b000c4164a758006458a538c00324ad035600180d48203000c08042a980060aa2415c0031055266e001899a830f000c0c346ed80061bb2015c003005522ae26788aa94d71c8402f86f7006629ac9588a7101260edc9a293ae94e31bdc9214a6b8e421bdc95d485785aa215a532c05f25a61fca52fc7211d25295e28c917e827704ecad34a41809201d427284b3237e53fc24a46c98de61b249594a3b824e471a513c14f03b6183cafe807f23e610fc9c98a270792466251ac051265d28ce03e82190746459a3ccc2730f3128b61448e348b53011c2d44a2ba99a4c0a513c5e103b64c22511c5e1232d288603592b8943f01cc13e92a0943701242494a15806601740494a0f829e075c02292c48f431c6c8c087a094070ae468e49f7876a55524f9c073050a4a824f4c1c1183e2fc40cb8c2692db4b848e5881491e709f49a747f380be38f23acc0ad008a0832372c6f704b9184e17480650c251b7e09f92468daf546c4a2455b8502397a2abc2931b2905060a095e681d3000c2cb85190d1e07e433f855701d247dc0a9913b07ee114a2abc68f03f2156c2ab9519249d19ee2ad9519235d198e2c7901081bf02e494b40d78006035c06f40db8006036c93b46239ed6399c0df8f428bf331ac6324579acc615e22f1c013242d15e66e88dd30c5630fa1e3c3c7268515c64bf896c88eb163cb3a4473908252ea238c58f0d61113620683bb089911be2fe8fc883c30784b0044659f82409c1748f2c85b3038416c4459831a3af21f3c39b08110e3ea2580b48703106422c42dd8982136c75242a3ab8a25da0d8d3551759047e296852b1de900962169612801351742f1944e800700240128002805310ac22740258d1a29d200fd13d042d005e20b93e680131b7c001c0170012111c18680092bae002422380030052007cacb4009800615e4014801f004a0b740048d0f03620e3c08f8de71509047e232811f1456228c1c0411f88ca1a7c2bc847108e60a8c47c91131242250c4ce811f0ae615c407c810f0f5611d42378b2314660f9c5784475961a2bb445183e688df0edc2378de714bd11be451840d2aa911962bc8ab514362a4c5478a9915560edc20688a30d3a55544a589712a9a290476b8aa08703289c5118a35076a10343ac940e8013000c16e800907b20f2450f83812b8a297a1c0c01f000600a40d8838f08de15e41c088a32b8a2a121c0c01f000600a40d88f788013000c00483ff2b8a44d4b018380871f11c423a88530c45002618680030052007c0d98e2905ba00942bc86e50dae11c423995c5226a570ca9688332c06283c34b87a90706002411f859f0ae603e42328a3b145a160c1c7446588ca11bc56c8f7888df1fcc594818f152511967b88f4903823f721c7ca3b1456286c45196248547457c151842d16450b7616e8de714810b76241884122ba343c21d830d00060e3c16e84311dc50e3e51a8a27281e065c47b88b9297619ea16ec69f0906210421d830d054623dc49688b910420b740c794bb071e58bc588438fa936295c59381f92b3d0b76594949b1629047e2bd859f0b36047c35582dd0c5e2d32151d15f2a762ca208fc68114d607e489c40258006119434f8b67169e009421d8f251a1e120c186856910820a8c219811f13d227cc501915f031a18bc12291130cc652aa151c025090621048ae843b061a343c5b384650d3e000c1518a2116022bc4889862f031e10c44ce86ab0cc6091208fcb670d3e03ec21982172226267400f8029036211c46f88f211e2644e434086ab0bf228d43f98b28804b2d9c1c78465000600a400f802513ee28ac687915d03622c8c08f8af7031a03ec789438f800615e4014846f071e2a12237c8a308ca10b42378451089e102c0018029285a0e3cb018a15141e3d440e781c128c911be00184650052250c4a5911312e2443435886251da60e3c6a444658052000c520838fab8a109476440038af2379c542858b00050a8e21d8d0f22ba2a2a001c2a3071e000c2328b4b1d6a2b2a232cde70546000c53288f31d6a2b3c6f38a5f0c4e0a8c451901c854715e4151846514e21194151810d0cba195c479858b001315e4014801f08de343c0dd8a65166216240048a3311462a645a08b3d16c62cda598c029003e06ec2378b7316d62ad45ae8b3116c7065c23c8f6c801311bc0048ff894eb44e420183fd29322272538c6e50dae3a3a4fcc43b288d162e21d954e88cb0a8ca28810d0cba11942c5858914c9162e2bc8a8488cb195c50782a30c4a23cc23884730b3615c42b987c901f2162c34e86ab133a444c520940f042e10cc232458b95562c0434f84332a4a1aaa151c65d0cae23cc2bc86a30b160a8c5a785ad1dae283c53a869d0c4a27e43554a0f8d0629c24fcc99d2226283ca0789f91a1e27ca5a7c471003e11cc0128b62941f3b5c52049f9933a444c4fc955f1a1e2a4a4fcc9f910aa457457849f9a43211966878af0854719748c580f70ad23c0c2bc858b088e0a8c78088f3169a1a7432b8b4b08ca1a043128fbb031254cc4208e1f2975162e4fc8a0f0b162d3a4fcc58f0b1227e25e4cbcf0b062f22780c47108de3c043f484bb1d4f13247534f0390d654ca780c47108de42ec76a90e49dff0ee47b548f38c9a3b4a3dec62f11e62eb22bcc7bd08e2) (ReplayFast.packedGroup 6 0x107c1138ee5002a009c55e835d06b63bdc0c28edc834b021c09086e10db20054375822d004603b40fc81a51f8a096419a843d084a2a4a0d2c121002a008c07681f9010e1b8436c822b003a1bac116822704b22b0c1aa8f9f0ebe06942ca843d15262b641008abd06b63d020d2c01504560074011843f034a2b6450e83bb1579165655c81210b291d7e0908229045a0e9c8fa843f15721656b13911d150d0d5600a802301da09645618229045a0cd48fa83551ca6513a1aac22d045210f41d4884123ea06240fc83550402107455e83bb143a54c40fa81ab150e189432b8acd085a0b1c5644355887a450212cc1f91b5d021e1e48229000a096477382271dca048400a801d07122af411983cf07a602ac50e8e3b1dd2022c043833f158a09743af8ef284b3048400a802301da10940908015004603b40fc82590dc21b64375822d157210f45494259879e048400a8023000a0b8c12c80ed03f20a841d9822b045a0cd47018e071586103c2159543128624dc1aa844108110d561138f9f040210747a08355157909666f58ee91afe0cd2002c0c714be55840908259041e589c00280cd1ba2031c00a801d07a23c74b2b812301f6399c57d8a4b0b2a36cc0564595819a165457d4259800a0334063825907ee10fc51e951f153909660638adb03f638d4ab08005019a37440638121044e271c12c96591f8a366419d4adb938e28f252fc9c7148509661e88a42800b2adc1e88dd10242001456d8259087e2a24b1380fb1e39096600282291ba23ed41138fa11c122adc090822d07120ea41d3914104b223fc8be911f1366494c7ed88eb14be3f1420c833a94bf12d43e5876314be3f8212cc039236a0efc3808fe110ca3f92002c2271ba23e8401c82291f6a382455b86e10db21bac116838905c610f4aa38a9307520014486917d047246d47f1870111163f92002d25304b2095c7ed8721000a23ac7f084f11ccd38d620c91409b331e746cc4e29887a0cea6e8c3b3045208b422095de830b20c40c24dbd914600926d9c229045a1a64975820b03ae0fdc1d34daf886a105c8a04d99938e299a6bfc43508ae4502428c3412c592096428884b107a34d23bcc3b5104919d63c6889f07ee100444986750ef120fe41f93409acb359472d8f8103963cf26b2cd651c9a07147a94d65838206fc74c4b2f894e53ba591c4392bde58d4a8681fb083251148ab845d05860f9a4cdd4b1042920ee216959b25550abe157883a931f18cc34f845120022c8a39fc59b2585038e07189c685771a142c2851a8563063c317946481c7038c6808b2f088e462c7dd8b4f289d038e063898f1b7a0ac434f8d7f01c62efc07d92ab11f22364490812d0576161439f8d6481c735fc1588daf085a031c0fc8b2f01c2038c6b28425081e1a6ca27942928ba1dec36d870d2b8650b4413945f1a52366448b8771128a112c1dd8df1186a19fc0b185be931f507432d8c3528662efc32c8db301160ac46d7864f092e5174a388d9912ee21d41dd801b015a399a4bfc43b06190f2e31786ac85630ac46de8b2f13350ac61588bbf1246350a158c3cb1a02271c063944f02b61a7ca2e881b28521dec21d943f28120ac46e883b31aca3664a1088f490c3061c44e43cb90c204740908439082e117c4c783ca88a7105c34793cb12fe114a547d1192bde2a3a598c69d164521863aa8bbe90bb218442e86ec85d7576c00991b285770a8421982ed0f560bac10782b302420b8c6d7833b0576085c34f8dbd1e363ba400891eb0a32165ca8942bb881e095447a88f92226245c46c8943057604acaa1822f010a0ecc14c8d4292ff58d45a7950c8e7f443c6db45d78d2e1e8c0fd82370b6e14642ba92070e7e2cc42eb88948e7f14642ba920716621cfa2e7c5cf12fe54ea30ec4a70c3937c642988270f8a22626f3c56901ed374e23c85329ba34aac6bfd15d1afd34a634d942928ba1cdc6944d49885a583c10a4d1d8d1a22740c3889e98d7063cafc497f92fe23da3e2c7c50f821bb2632c4cf12d92f3e019805f29864ac25d2c0cb140927a61ad89e896e7224433b889d22820fca169c2d308320cfa5b5d27f24292d9e42d81ab2be91bbe70086ef0dea29047d14481807612024f1c6f1247e278c12e8f651f5e0e24038814f29f6242c30c8fa496c71bd402f93b10fb92d7601a84cf00be51ea5a7c0bb0096000a5a6c4d327092d2e037813325151ff6346842508a64f2ca3891191f7602ec001473788461ff4a9a88930f2a1bb20c3c73711261dbc0c34b41807a1d2496b89b302be4c6259ec7030b8a39f259bc703142a472c73e4b318ede1ce43764b2980b600bc7564b27a0263cb40938e7896471a0c3564b15888e44ea074c59725b207e428c868b0cb2191432d80e90cfe4464903821d02ae10fcafe4b118b621a743004b0d8d3e594c3554b018a3e1f042ba49158e0a245240ec6ff08ce539c11d881d0f050e6639d82f9073209aa09bc13723d52bde027834909321c4c44a40038006446a578c0032c190aae00182aa95db000cac24ad980065922567c0031749068e00181a29597000cafd44638006118a08dc00302350b1600182c48f6b000c3da4ab58006578a0cec00303392aae00195fe9543000c8fb4a9980065632549c003260d2a3e00195488617000c18543f380060fca545c00323a51e4600187908f73))) (q (q (ReplayFast.packedGroup 6 0x380c70395e514a5021e0908259174a00760908015044e008c00e808701da06141098ee90636290a0c2c01d044e021c0908015004603b4a8a40ef845208ac3df40878846021a00ed3f7024200740778aa3030a545410941858242007407796271db628f407d8a4a81df005401180ed01de0c9c21a401d8242005401181850242589c0d28015003a2a745518335042655d473285a7015d2a8e115822708461e7c16f4a9d8242589c76d8a8701f62ae254dc9c702421b9c36c8a93059255bc3d441a5834a0de621d8594834b06942d583171485069621d8419228204841bc9627002a00740d2845f08ba53e46f28293157658cc5434a93a8520692546ca6d11462ac44fe8b0694db2bcc4fe8a9486ab0d545584a67894e2daa530c5d10c1528be58f842f15e52876187833a84b3125c12c4a178af649c4508c5850b1e2d624fec6ef01f644f24f1c3d32c351efe22287be87630ec41e983a8926f57c4450493390de219c1c14863abee40ba3a8c229045a11043a8485b8d3e457a3d3c1fb088e450214dca11053629b2103c69b040d1d8e7988f35072a3c52377c69f255516ae21d822b045a10642d546e5899a4d322d5ce05081110d63d3842305b50de60fd84391c6906ce114801d004e08b40d99607036d0d5650580fb160d0cbe214842b15dd0c561e8876510fd09669f882588537057c52742998d42063c6a44259a7fa193c32c80270cb625dc53093fd0cb6009c32789770cb2005400e80ad04b21b8432284b30db24a040c18a11044e293c0af82991e8e12f47a242999c96392472284bb1c9e21dc4388e4706ba394212cd3fd0c9e009c32280150cb6060c32c868d003a089c5178b0f169209645518b2316720eeca0080ad13fa022c90588751ccd09665af8a2f003a009c346820f031e06cca008b49145e005400e80ad13fa022c72a4213948e033453341a5802a008c0c2c0ed2c5203ba095c7610535039645794ae810f0c547594005845a089c0c282591036001420f837e800b08a40c2822d08820e9c14c80e5010a096440d8087000a048400a801d15ba06940fd946f2a6202b4109835515d60a8409588d511ae247c48b83790ec60a6c1978b0b28be10ac3bd82ed0f5656b428087fa86f300540118595228203b420c833b1dd10d560c2829908820014072808515ba04740d24213803a009c07c916c834b08a411683a703120ea41158a8d034a084c07c83788427572c10986a110c62c4a0d2ca8d045a2bac0d282a1086604acb0888d4853304841138005030a09641aa80e5010e0a6440d95ad00460054076944f002a02a41a8802712650d56772835d1dd50a66090801d030a08a411680e5002a02b4a98825906aa46cc0eb81ab053206141168229087a577a1bcc7c9061d0a66113881b16de048436c80152c4e0a6421a80fb15362a9c314862d15460de455644358db2005457c8aff0c5218b457e8b0306f317bca9e849486ab0614114822d2cb50a6678e835d1e2d039612c8185010e0014090822704520a6414e881b002a08b401187610eca039419d82e3087a551c1d488eb10d60d54a2e80ec86ab08a41138ee51dce3bac7788e3b1dde074497440e584520054116822700460e2421a83a9074e21ac47593e7082e03b47728ee71dd63bc471d8eef06ba07440724259830a021c0908229044e0de421a843d04b20a6414e8761067509661aa8005010e061412c8379086a10f409083f70dc208a400a801d004602b42d586e5075a07bc942886525ce12cc14d833b0dde56bc07846ef9dce3bac7788eef1dc23bcc77684d113ad1b961aa8121002a007405681bd071200140c28379087e10f41fb86e1045a089c0eb81ab06fa12cc37286ef1dd63b747778ee506b60392377c015004603b498880f08dcb0484b138229044e3ed47ce8f19126e3cfa2d5c229002a219c8d983ac86ab021c0c2825906f210d421f843d024208a400e8027143a02a4767812106f210d421e8185010e0e2421f876505360cec3e58a1d015212d4b138229044e0d547da8f9d1f7a3efc78c875f0e9a3cfc4d886e5237213947198fb886ab04841bc8435087a06140438389087e1d9414d833b0f96287425a962706aa13942d5924b1ffd16ae390874d1362447c92992b100ca3c821aac389000a021c0c28379086a10fc21e81210eca0a6c19d85ab0f96287405484b52c4e005401183550e421d344d8911f2562019476d8f1f01e2148c8a34355802a009c11383891fc2405c7d58f271fe20d5403292c5121a025c12b901f01f6216c50b8aac8dcb12d43e58a9300ca1bbc28387f70dca278a549c229002a009c1138f9d1f7e3edc9628b088ddf1b8411387212562447c4d887491d261bba50ec229044e0a6414e876306751b9603286e493c708a41138fa11f3a3eac78b8fad00ca278a49bc35b03490de612c8185010e00140908229002a08ac116802307120ea41d3859501da37ac2048eeb044e3b9400a886710ca3bc4b2e8ef30ebe3b741bc81d724091d7e1ad91ab039e46522cac22d045607e4212840886ab3f8480b8fab1fe24cdc7a542599fa6048400a8023000a3bdc076825901e2384421291412c0a38a20d2ca8d01f62baa0c2c3d1010f2adc002822b045a06946f58087158610d420c8408810f001404381a51dd637ac09086e10db21bac11684491dd20cd421e8a93138e) (ReplayFast.packedGroup 6 0x1b0437e891120460b8c3fa83c08a834bec80344559faa0adc73c803300be0fd404988c122fa4dc481588bf2372447c3848e150bea207c80384e325ce15bc2b58f4f204e17941ad8727092208ec9a386fd1eee408c30a950887eb07440e5901b24a23d3a0dbcfd503ba407c15b8e790066017c38483f508aa138c27c90072036528c7bb85411e9e014c0a781b70bea240440f93c70712259c0de91671192086440a861b1df216d44d38499133205fa0dbcfd503ba407c15b8e7900661154271900709f2406ca518f7707ea15047a7814f00be38542a788bf102a024c77c81bd1526269c8f981b7087e45022a7cfd503ba407c15b8e7908aa138c80383f525f515067ea81dd203e0adc73c901b00be273a22ac1dd203e3f5415b8e7907ea1c2470a8ba1158a04a477c804f01764ea49408495005615042dc867e87eb12d426184d9200e406c2b7912f135a494443b90270bea3ddc7a794671fcd0ade0378139052e4c4a0eecfd503ba3be402780bb026a221c81187db056e39e403783f5096a135c057901b052648948d98b4b161e3f9a1fac06f1faa04d402787210dee1d244d989b122fa447c97d900709ca02bc05682931fce46ac9a38b0a856f077477c8fd5026a02ec44390230fb6013c39086f701f2384c70a8e1700be00cc26d8a6b296638fc7f389b3136226dc171917d223e231c1df823b2562024c15982b7056a0d0421791eb07ea22bc49c85410a9e24b44a294f510a2112c8038189038e064403d821f2036115427093871b85077607c8e131c2e077473c805f09b604a42a6d38d14c9077639086f71faa01bc09c80490a9a401c2608b1109f6406c0ee89bb1fce275c98f8f771e9e053c48541dda036401c260857b01522c247f381dd0c4217dc81786bf0d4e3562588c0491faa02bc05682931fce2c2480d922523664a2c587d02b1eee239c7a74b098e42275c98f8b0a8a9b01247ea813900de1c8437b8e150ade139481380af015a243c14990231fce1c3c954854d1612406c26b931f29da2c2e7a781d71eed2c268e79376960f159c8034b038ade3cb257fd26b20452bf643b8fe695f7134c57cc87720352bce2b2901295df15948134aeba6e22b76438902a95b71cb40368a0f121a257c9588e27103d2b6601982031e5a02ec70a822900f200ac53a815306923fdc2678e2d26ee401a56ac60f20352b2638d87d5099a4b2c4d991510dea1b949b980351f5e39e455dc2891fa92ac6039804705dd2ab609c8aab954e1ade38f86b7257e26c47a791b913e6277c7bb4aa78dea0a4c144827d1fce3ebc7e094ed266e4eac7bb8f4f141e26ca551c96d22d23be454ecb4f1e9d2a6e03b807b0bed2a4e0e681c71e9e2d3c7bb48358ab220d2546c4252ce129b624a92810a8a14ec50bc5d10cfd277601a84d313b928461af81cb17fd282e009800f036d24c6397870b05164a92487c52f0dfa08e4ab9863c85d30ba4498890f2771046e21e811a907f189c58846438c8620fa504c4cd1da928160d5922a93eb1a7c8c8475190aa1d424f9c0451ca51ff62ca87fc912f14144f947ff883e1ffa140c2811d5d218e0ec8b7690c3130471947a38d2e1e8a071c0e3195d16a638585a890b3104466c4393885e0e4a3e9d5ef1b710f9602f92d2871707ec79b426787ca0e2a08dc26702351ed621594ac85571ed415547bf8cae50423dcc4232c151e9e2208aaa8b4f195c2d3467d8b3653fc33e81ff03fa12bc06b802b091a46da3cfc41908761c764308f24855f48643e482af0f71169e418842502e23cacab285ef24d6081a21ac84109050ec6adf932b10b10d5676586ac845b08b411483b0830b0d54211818485b3108416c440b84523f0c1138fb105d23f5c797832b066204e409a813d1cf63bec80a805f271a2adc81082b90fea4092193c89d11321eac14dc3f7000a0b6c1aa83270816225c0d28441205e10d481085a71cf6290c00e80a50535169e1138fb10dee017c01985a70e3a02422d3c4c909b640242b29014886b0b6c0d2822914860a544318a5288170b6c8144385881e291a1bcc70316b90d5616d8fd6853750b40d282db002a009c116822702fe3d441c2829a810f106416d8086864f08a47e142db81da0b6c193842514b50c9e07682db034a296a16dc6e70db21064a1f843b28162dca076c0ed05b60fdc0d28a8085b7165454040ed914603b416d859514f10c6e21687d3281d0b6e1fb8a79034b007437386d91d8903b69f8801d800a00744f540878876386c8a0401d86f2001450589f504b228144518595088a0072002c0050b2a111c090808704b2008c00289c7152603b45d280c70b2a069422282db221e284454642db8242069400289c715261654222802301da56e4b138259174a109434d954b2ada3c6c2c7835481db109434d8a08810f03b40028259034a021c5a189c7018e16545a3858f088e11145364087800a513c0ad8595084e0964043823d162e10342278945124a517440d821308822caa109c3b5068257520c2c79f05b5021e04380ed800a3aec00284250d3604840118ad4810f00142ca8425034a04847eb8a9b003a0bec17e8a16803b3f5c164833a800b45740d28a5b010e007400288a3150100160028a4b147a0484b1380fb1e5d00163d381a514b6021c00e8a811146292c21581210816108c20f844f067600145238a4f128a)) (q (ReplayFast.packedGroup 6 0x7b67ea8083203e3d3c70a901b09f239e426e86c1200e15747f3872503da3ebc02a93910f3240ac7e086f3253d07b6041901f1faa1b04803855d1fce1c9480d84f91cf213747a786f703da4a7c7e041ed8106407c27c8e790dee3f5436090070aba3f9c3928f4f2036073426e8031256a020413d8f7703da48bc602935700ba409c26f82f720262c9c9c547258e421c6c7e0902701021c8e13d922e8abb1b048038083203e406c27c8e7909ba3f547a7855d1f5e29ac98f875f1f821c6c1c4902705f2456a2aec083203e406c27c8e790d82401c26e8fd51e9e38543cc8fc10e42157446389b7246a1d3481194dd20261c663ef902e8d833d3c80d84f91cf2020c80f84dd00c21b047f386fda3be37da360c083203e3d3c80d84f91cf207340188fd50d823ebc02a939120561bcc4f346c1839a541a27cd01b09f23ebc37e90070106407c38f86c10dee3f547a78719263e3f9c9198083203e1c7c0248fd513be3ddc99f932509ee04e480988611e591c6614986c28dfb406c27c8faf0d823f54041901f1e9e1bf413e82931f824c847f346fda03613e47d78f4f0106407c7ea80490d82139470a86fd1fce0d6c98f8d2f0e3221fc41b8a408dfb01d4057813f1df204e479680b901621bdc01e8223267e3ddc0a68063158e0f4c454928913664ebc7e046c3a63e3f9a360c0491faa020c80f8f4f096a131426b9007202601d4a4481450aca408c057902705263f9c3d091aa89f3406c7ea8083203e13e426284d7200e28b480944f9a0363f5427c9007145a139437e44f99faa543c811871705124c9c77c84f90092093c1598083203e1b0480987db0e3e1bc43a289b3137a1b0a37ecfd52a1e1c5c1449327271e4ce48bf46c18106407c38f87171faa0a249938ef900923d3c27b814502761e140578f2d1f8201c411292b71eed13e6291852f22fe13dc80942e9a3b63f020f5c5df271d058626d85672025020e7ea81610e123d3c70a808309f20ba40f58e792a064b8a1fad351204d07ae04184f91e9e058479682e920260fd401880850e121b048038877135a4da44388fe703d640aca968a108d83126c37c8719254a15da1fac1270062016c14a828b04fe3f9c7d78fc107ea0d6c04688c101fa45f47bb823b135a1b0480386f9898628ea174c4f91e5a4df443b8ef91fce00dc37c8e7907ea0ba4145827f1f5e0d6c11a42e9a6fa3be43fc870926661fb49318735204e401c1748fc08df313e438482972382195c6ca408382c23cb43848f4f1c2a406c0418e792a06012427e829725e61c8c803902708d2019c39283c126fa53f40a28ef91f8202bc01b80b9044a01c47bb85f7029a4c721e0ce152a061c2427e92e28107406c0b08f2d1e9e021402d8031039a020c1e08295051609fc7f381f51f5e0d6c11a9013164e136404781b71182401c8be84e304762df437e8aff028d08d67e08f2d00b64df477c8ead118222fc8be911f046a08ec11c82b30d82408c12d949308c90f06796870907821fe49be84f50fda498c77c9027200e131c9a943c19e5a016c0429013164e136404788c312f206dc80392630f96164c148c6a7205d06de02d808f117e46e48ed93511f82492481340839e9e406c0e6803102c23cb402d8085001e020c7bb807f00fa401c7e084c70e5a06dc1488b2724b90a46384937d09ea1fb477c9353204d06de263803100b60a5414592ad14763f9c7d788c1202645f49be948f26de3be415c902281073d3c80d81cd00620584796805b010a06240f68083052a09fc7f38fc101fa2ca40468ef926fa2c9a041c085203606dc041873309c6301499984d9202506de796805b010a1cd40409333200e17dc59384c7252905867a781b7001e01dc037807b00f23ddc73c90071f8206fc0a6803107823ebc7ea828b267658740b0901b1536131c41c91c5103d0586007828b2c3a0d4499d82b3287a408c27c9241271e45fc498902b205e170429190270df21f3c0b0926f137e237a0dbc1b71f5e0a4480d84f9271e45fc2e88e15046d0a4670a81b71f5e1afc148900690732e8c77c805f1c2a52140478fe7024204a41b3912520251afe02a84e3225e4de4a7f938e852306dc7d782911cf238549bd8fc11e9e0734018805f098e4932148c62500aa0a4427e80b10b524e3c1ed883910f906de7a781b71f8211568cf8fd4870f21cc7f341b79faa0adc73c86bf200e138c897856f0ace17d481390130e4e06dc09a8ef9121e408c9b482951fce11541c384d915aa3dda35fcfd5056e39e402f803d04461c2470a84690e5a153c80987f9027a4df427a8ef90ad2409c35f9273098e406c43b8fe7110e408c37e82b904721dac5e788ff13560e241c691b9100a3ddc2b184a514da17d450588af0922182c8b748af891a19442d6488789ea151c9c088808d7f072c0e6861595f23f9a2a7c72d1faa0adc73c81b709864eca1e0cfd5056e39e40198709001e01dc03d8f77200e528c80d84f924a249049408f4f205617040df814d262906de7ea81dd203e0adc73c81b7052a3f9c1e084b509861364803901b225e15bc928860f0bea409c7a794671eed0f060ee901f1faa0adc73c81b7052a3f9c1fa803300be024c46088bf22fa4dc481583c11e9e4b9c27185408783077480f8fd5036e0a547f382b71cf200cc02f83f50126231480188c122fa0d6c9b7823b0566) (ReplayFast.packedGroup 6 0x1bcc7e0818b0bc24e3c7d7816129da29ac7bb8e7903ae020a0b0c037031617849c78faf1f820164973902b02c239e42648033200e4dc451388ff1eee447c93a41619f8200dc0c585e1271e3ebc7ea8053282e408c02c81e501063ddc93a890d22fa08e40b08ef9027e02ca041c05325021b640a78071010600aa0b0c037031607942f0938f1f5e3f540299417204624d402c92e7205608e40b08ef9015a152410c418b80b20ecc3a1803725ce21fa0b0c289027e3ebc77c803926e1016601b8fe700b23ebc01ec03d00f70a1c7ea40599fce016403d8fc104f63f52041c053126a480c8c9407b9fce01ec02c803725ce40ac3798e131c2e1c847ea82931cf200cc02f808320364ebc12e89b3136226dc8be911f118e0efc11d825b01260d5c1b0842f0542071c96d408380b23f54149807b006e014c70a81e70bc224d4a0b8083204501ee02c80371c2a3f541498e7909ba136c80d901303ce17840b081eb1269016603d8fc100b239e401b805303da062c2f089351e464a020c5c03700a6406c0c58f77229e4e8403e839f0da645ac94085d90f1d07b60de950707a64a24803407b80b239e4019803725ce40ac379805f00f606f40f3901b09ba48849d7407b806e4b9c3a1887900f6016473c803700a638542f0893525021b4c0f684c909b6401c8099389096507b601b80530bc2505c811893500b23854041c08302c207ae29d854502a619fa041ce7900be1c84019803725ce40ac379901303ba1f6c59389b880f7016473c803700a6006c041900700f601fc7bb818b203617845118161126a05fc1b79013164e591442f418b89ba071c602416180a61784511893502fe0dbc2a485450415020e00d805f0e4200cc01b92e720561bcc2648c050106404c0b08f2d00ee3ddc0e38ea1203623fc9d68a2282c33f5401b8e1513b2409c0b08ba102463be42b0854923f64e720b0c12102863a6c77c82b30572524c81140838e4200cc36f4059844600dc0298281267e27540f18fc11eee0164037807501663cb48038fd508d2365409f90131df2130443080b9007230144af818b249500f638b8de8806f00f480382c102c23ddc03581eb006e3f9c7ea8083203e3d3c0f6902b2736239c73c8fc100921d3ca889027028a4ae480941ed858200f480380371fce07b4041901f1e9e48942ef8e79271e13246fb94c51f5d0b0601e9007006e3f9c0f68083203e3d3c25a84fb1cf2018437e416182c207ae0f68083203e1bdc3798faf03d640aa0b0c03d200e00dc7f381ed0106407c7a781611f5e46ac48388c7058240ac9128e79099237da160c0371fce020c80f8f4f02c23ebc8d5917d136600f480382c103da3f549cd92b31cf2130402491b3059705148094161807a401c01b8fe703da3f54041901f1e9e4e6c73c8289258100f60f68e1509c200f427c8fae807b07b427082c1006e3f9c7ea8083203e3d3c01e86f7235645f44d981611cf20124912902b0e8e0b2c7bb88e703823f049df874104fa3532165d1b32d06051439c90130faa409a0b0c2c1006e3f9c041901f02c23f042ae8a6a82c300dc7f38f4f03960214041901f2356241c46388ff11c607b42708fd51c2a4e4c8a18f770bea181c02e814d1d1651fc0cd816102422c9c1c485650abe1b34944915b2a1645ea160c0371fce07b47ea8083203e3d3c70a871f0e421c6c8038fc1204e13843cc939322861d3c17c8faf1eee17d473c915b235601740df814d0712538a01bcfd50106407c01b80558e3e1c94803403783da3f54041901f1e9e385401b8fc104f60f9473c836700623ebc02a871705961e641779327049e401c03c807d1df20b042648f2d1eee0e6409181bf07e90f9602484fb03d24d3a1b3c1ed06ce21d481543679faa00dc7e0827b03da020c80f8f4f29ee23fc47183e50ba239e402483668ba312d413d84c9200e4ad4944914324da3dda1f2cf4f29ee45f44d98083261a407a01bcf4f044a00dc7d785db0d8239e402f83e5009e3be42e8902b29ee23fc48388c7102a479c8098f2d25f62c1a2e8c87503d90f9611280371f5e020c80f85db0d8239e402f8f4f007a07b47098e170e8a3be42e8902b0e26177c94084e109e6401c809936d0df20f9440a45d180be3d3c0f694f711fe241c4638815202613cc2e885408e8b089401b8faf0106407c2ed86c11cf21bdc7a7874520564614a7b47458106407c7a7803d03da1c4c2ef8499250215242709013200e1b7e0ee86f91e591b067a7803d03da3f5402484fb244a0a4c96481e9258202c436f8ac720563cb47bb80591df253dc05c88a48bb700dc7d781ed1faa020c80f855d1cf2012414983668abb12d4041901f04aa017c26484db200e404c2e8804f0aca3be42ed88ff223e157412d45db83da3d3ca7b82392056525c81145d183da3f5470a94df2046174415982b91df227242a481430da64e74888853d0bb64e1c25945d18106407c7a7803d04aa0efc47f911f04b615942aec56708c900de0f68e15006e12d427cd38f0bb6174452b867e86cf12d40f480b11b2a086603a90130982401a01bcfd500aa1c5c143824f1c2a09441b3943d20464c9c77c9391205607b4041901f1e9e00dc73c84fb248e07a46ca832b1d3e404a01bc6f300be00dc3a5825d136226dc1c4911f118e096c049809123ce0b8c0de81bf02423cb47bb82192c8d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55ac79682e324f900ce0008e79007200dc0a781d7006640ac3798071096a000c4859006806717a48bb4003800239e470a950309ca00e480f40019c2a000480f80331f5e00f47bb8003200e01fc35f4003806e000480f80331f5e0a3c7f38e1500a600f47bb92512036074411384c700b23cb45a780031df202dc061802f276a230446591fb271e1ddc27a8523202604a4067405980663ebc000901f1c2a00dc029803d1eee0db47e0872d24a2406c26389d9204e1cbc7ea828b17464ccc77c9013005e1be201ec0370002407c928901b00663ebc1478fe703a202140c481f3007a401c31085f7294a3f0413c8c06807b00dc000901f24a200cc7d7828f010a06240f9901b1fce074438480531c2a138c35f935926f24b9c940801b1f8240ac2e083bd06a247f4887817c806700dc000901f24a2406c38480531c2a016401e900709c64a042f385d900f63ddc0e39377006501ee39994ff2cd100ce796803700a6000480f803d200e4d647ea84e325ce40ac399803300f6404c9998235052a0d747f3407b806e014c000901f007a401c9ac8fc11faa017c27192e7205600cc928901b09b24d7c049902711821fbc8be926326e20a547f3403d806e000480f92512036131c030849b006600f47bb85f7038e34c201ec07b1f8200dc000901f24a2406c2638033010a022403e8fe703a200f481592e709ea11547968b27036e3f5203dc0370002407c02c870900a6385403d901309ea14ec8fd928080f700cc01b8001203e494403d901a80b300cc01b8001203e494480d870900a64de424a900709ea404c02c8fc100f7528c3968f770df23cb403b854e80b300dc000901f24a2406c0299379200e4c14815803d1fce1c2424a84b501123ddc2fb81c700c24a4450a403d8e0200cca43835d2749000601b8039096a00047e08059200e1c7c01e9305205601ec279901b01b23ebca8389af03a2071c4d88fe71eee46e403e839f094645aa06cc037007a00e403d84f3203600047e08059200e1c7c25a871701b205843bb807d1fce17044c88f7680f700f40008fc100b200e43a18085006e404c287807b0bc21ddc7d7403d80023f0402c9007007212d40428037090e00f4809807b1f5e03640b0807900fa3f9c7968b271eee21848e294b880f700047e08059200e1c7c01986f91e5a01e406c403d807212d401b84f30a92151c80d8ef9204600f47d7947d037a071c0f58f76807b15142a4803909e6121c24280011f82021401b805301b2058400d807d03e627940bf4001807212d401b8721000200f446088bf22fa46e40f3848500f613cc26f85490a8e406c8038ef92046277c11c8f7710c63eba03dc03903ce121c000803703da01ec7d741eda02600f446389b70e4200e425a87191d25079e01e88c7136e00e425a8037260a40ac37993ae807b017c01c84b5010a00dc01e8faf00661fcc04981bd03ce13cc26f901b200e071c7bb81eb260a229c81541eb829e014c24285490a8a27948c941e7a0260774593403d800200f401b407b80f637a2000c721007212d401b8fe714d63f547d7822703d6079c77c82cd23fa516481586f3256653b44d88f7723722d3c000854902861ddc0bd80f2800312d40428b2723b6000480381d109c2406a0f5c721007212d401b88bf118e447c4db927525663ddc815814f260a5164887882283cf00bc02f84b5102a52140f34059810201620f3d01309e6406a06cc0d91fa9058613a8de881b30164803871f045200e425a80371c2a0584813873b05f248bc39182731fce3ebc06c8033203613cc80986f91e5a079c09081291df22d3c10f827123d9079e019947482c30164803871f0452021401c84b50e8600dc0298e1502c2406c28780d91fce09ec1778faf03ce3be40f58f77038e277c8e28a1483d708a401b8053029e50d41cf826905c62a647438f2c83cf058480d8039096a00dc2a49305205626bca8389b1152646e40c5c2f11e5905860308039006e1784279901325724db43788ef90692408a06cc03703a2541c7d7871704e64c9ca6c8ef9204600bc4244059845200e425a80371c2a138426f901b20260164813871b0faa3f543cc8faf00663a4c4db88c71d463cb417b935704f63f9c0e88e8b276a3ddc041cb4f1df101667ea803700b217a4815803909c2406c70a879905f21c8c7d7915b1fce00cc1c4966c80b301647f387231fa9016601c84df2026138480d8229096a00dc0298e1503a23f543cc82f91f5e456c37b803307124efc815930500b2408c3ed947d0e9a3be44d989b722fa231c11d8e8b06a23ddc0a780d880b31c4c54591890a7e46b201cc03700a64b9c81586f300b200e473c80831f5e00cc9b8917d13660584a0b902315c2409c0f3874d24021f6c0c541e78992136c0c5caf3200d05860418faf00b200dc973902b007239e4019937122fa26cc48289d106ba17042f086c909ba406a041c03725ce01641d98743271e178443f4039810600dc029807300723ebc38b938f04ee09440bb80b08073058480d808300b200dc973902b1c2a0d740c585c10bce00e4482917d13a226cc4d786c9200e135c2f99012807300dc973902b26e200e40f3418b806e020c02994172046062c11c81e79df234647ea418b806e014ca0b9023010645f44d98ae1204e1d3c7ea4161810600dc50f8fd4810700dc973902b00b2) (ReplayFast.packedGroup 6 0x1662e49314806f00047fb8e15267a3ebc381807328ee1cd4930843d0712000c7a78043007a00dc8cf830305fe04cc185931725de02ac80384b50a0a067c80d8f7700d6016201ec503297d00de796804300e61cd49308003202600f401b900725ca13c405883d3250d00de7bb806300023fdc70a933d1f5e1c0c39a9261071201cc0018f4f093612dc02c901b0a0a156c01b80b080b317dc89540379c2a4cf47d780031e9e07bc01b8adc807b010c0008ff71c2a4cf47d7873524c201cc0018f4f01123f9c9e09007096e01640ef803c80b3010c0008ff70162141401ed337203500de0008ff7096e4cd2019c74f204d000e39a8229000617d40198e79112e01cc930804525ca406ca3b843d0bee075c4f993c502024462019c03d202600047fb8e15010a00d426780331eee017401b8faf051e28d49cf8fe700f240ac0e28b270dfe023c460915108fe14ac296902329a23be201bc0331eee00f48098003006e01647f3403780023fdc381805d099e00d47098e17038a3a2c59b8c65118222fc46185b11df245448be91b912f222ac23f91b52046148c294852505661f9c81790270fae00dc09382f10b261a9435389890bfd00de0008ff7006a1c0c8da82b3099e11fc29188ab20461f9c813804b1e5a4dfc05d812115b203d2019c03d20261cd41148e15029e022403e959d1fce28d41718faf0066401c4d6901b03a200dc0008ff7099e00d402d812718ca024c77c88bf0096234494e802a8067385403e8a351f5e02247f387352b3a053c0008ff7007a404c2678035010a08a424d806118ca2a8c77c8f2d164e012c01980910a1223040ed92c4807b000c0008ff700f639e401a803d096a13fc274901b200e17dc030808900fa3f9c0e88093117e46e47ea919f24923cb41789026807b01ec73c80030bea1cd40008ff72286401c25e803d203621c481580831eee01a47d780c3a98e3f52034c0011fee00d457e80691d15020e39a803d203621c4815807b1cf200047fb80030bea450c80384bd122a3854044807d1fce28d47d7835d2a5a34ba01ec07b1cf200047fb80030bea450c80384bd0e6a245481182291c2a17dc044807d2b3a3f9c51a803d03a23ebc796947d010501ee00185f5112e140c972901b001a17da001c00300f6030c73c85030501030e0008ff701123ddc05b895722e221dc439901b2056134c0e385c30c6d02de0008ff710ee21cc80d9255205501ee0008ff700060a3c7d7804101123ddc03d8e79112e0a0480d84b509e2401c035849f12be454491680a990e640aa03dc003051e3ebc809805980023fdc267804101123ddc43b902f10e6406c353902b038e4b32019d013024e03e40008ff7099e021405440038e6a00047fb8fe7000639e401984551e5a01648098b27099e01ec054cba102960c84a6a82f91aa6408c3e8902680f700047fb84cf00b600d49ab959d200e3ddc0e2929480b311547968033000639e47f38735007a4d5cace826b200e3ddc0e280011fee12f46a789e3180900f639a891520463f9c0008ff71c2a00f4803808122864a242b28a350abe10f48138faf00b2134c80d89ad0c1a21c430385d526860fe4202834b20564eec1ae8ef905be280a02ccfd5122a408c3fc8d530f9e40ba01ec73500023fdc01a84bd1faa0be43fc94c7204e1d9c7d782f10e0e257c120902a8067000c7f384b50066401c27684e9203611540008ff71cf207448098b27169a23148b8902f0d4e18e2019c455000612d401980031cf2018425a8fe700023fdc27f901b093e257c4b3915111924954a43902b273e3eba019ce7900c200047fb8035164e4a440484003845201cc022947705c6000c006814f13e612d4278802b0242040c80380b71e5a019c93d849e800701cca3b82e30e6a498421e8e15267a3ebc44b901b008a3f9c1148f7726860eac0e4834b005602dc00184b50a0613c4809900700d600cc01bc4551e5900ce0008ff7093e257c4b0896322a2234c8b8937301fe161431c4003808a08a4039873524c20d2c015840528ee10f470a8897203600047fb92ef0162000c80392e52ba229c43cd4003893612e43108d4e8003385401b8053000239e400190070066407c384925109fa4bcc80d92e7205600f47e08735267a53f41408073050a09b49308faf20263f9c058800d078e2d9c1ae84bf0bee368a01ec0370066407c928901b000239e427e8003200e0954036872d007a00347bb85f71faa0adc74083c108ca36540f184a51fce259c1c6825e807b00cc80f8001007339e414b8fd48067000473c803909ee000c01e8fd500664ca47e04033807201644b289b700663ebc37b84b5275d00f60198faf0006401c0008e79007213dc8098fd5007a1bdc01b81dd02723f044f9874f1eee28848134059807a000473c803909ee404c27d901b096a000c803871f006e277c4308f771e5a27cc09c8fd4807b00cc7d780011cf200e427b90130006401c01e89b12372218479681dd1f8209f47ea403d80663ebc37b8039096a000c9009006806700e40008e79006e00cc81585e9260a51641bd939f221e02a40c04033807212d400190070e3e000473c84fb203600cc7bb89df12ca26dc4d740338e2e000473c8039096a000c803871f006e014c70a814f00e2075c8c780b700663f0413b80ab049e09441bb812105520da420483a31466)) (q (ReplayFast.packedGroup 6 0xdc73c80691746543c08f829108f902367f380031f8200dc73c803900d6401c39693c30b52106c03480011fee4e7c81585c313223ddca7d93c525aa555a041c0371cf2189401c806b200e16a41a8806900063f040008ff700e2027c7bb85f70c42476c4af88dd25323d3c1478c311fcd01e601c870b0ece00dc73c85a90f164f0a035c5a927861c2c11392e50e6613c43b38829055501a601c80371cf200047fb84b500d2406c26584b92026401c399806b1f5e1c2cb2a85a50ecd01ae01c80371cf200047fb8069203612e480384cb2026541477c84b50e662454811853105723f540a2875d262e1c1c022902b0b8e3d3c1b181f0807300dc01c4069896a00dc73c80691f5e011c035900700ea1cccb4080b080d721dc0348faf096a00047fb849b096e404c00180371cf2011c09d870b0fda11947e08fe726923ddc1c683ad0b52349418495ed2a1e59aa034c8771fce12d401b8e7900023fdc1178fd500b2401c25b901310e236546cb902b0706195c7a7835d251d01660008ff7008200dc73c8075135a4a844388f771e9e40ac0e0814d00b100de0008ff7006e3f9c57d80371fce00047fb80031f8201a40358f4f039a017c4ee80a880d701ac3978069006e3f9c0018fc100023fdc1478faf1faa0a543f78873205601e42e19255204625644ad876f05662324a6787f3000a0484169846280f33f540008ff70e06189402f80351c2a40ac2e1925513ba25644a8895b037a071c15982b9223e232445b8f771df21fcc11d814f009604841a8817d03060ce4100820305c60bf417985eb04ae10242db8389276d01ae813806b20461dac0008ff70df6000c7e0872700d200dc7f3805f006a08942338e131c2e01e41478faf010640ac2e1925513ba25644a8895b038e447c4d588b704b64ac4404823b05ce546c4958850810700dc1c3407980063f0403480011fee01ac81186fb1e9e017c515406b80d200dc7f380031f82017c0008ff700d63ebc1478f4f14561bfc8158373049a3f52035c0031f82409c3938069006e3f9c02f80011fee00d470a87031faa28ac14a87f51e9e01ac80980791df247447968567058604f480394a31eee076404182b3266246d2041c07706720cfc17182fb08ae096c20489130736259448140798fea0b54025935d0286152c19c8137086e55fc078406b80d2000c7e0805f00023fdc3818a2b1e9e3f543fa80371fce0a54393803512da4d7c77c8f2d05aa04d403c94cb067101a630a803780063f0402f80011fee00d403480371226231c4b294850126406c0e28f77135a0222034c0691f5e00047fb84b5097a133c80390130e66030a01bc0031f82017c0008ff7006a00dc4a8895b11925214049901b038a3ddc4d68540806f00dc80380691f5e000c7e0805f00023fdc01a808500d63cb403d856520262c9c04880831eee1b1c07e847f1faa3d3c295828b29b2408a041c0031f82017c0008ff700d600dc803807b00d23ebc4d6901b24aa40ac0418f4f14564a9c37d852320463f5416787e681074e7c1458fd480d700dc80380691f5e000c7e080011fee159c2b79013204e1c9c9a38fd51eee0a2c5d189ad1df2406c29685fb254e408ca6c8f4e806f01a47d7822700063f0402f80011fee00d44d293b924a63ddc171838900d6259c4649485006e024c048901b1e9e06f40908051029e020c5509646810701a47d780031f82017c0428b2700f613fc4988fd480d7000c174406980063f0402f80011fee00d4381806922d23d3c03588c1117e45448be91b929ce08ec9b882b306a60d6403c90130106159c044d1db200d020e8158707056600047fb93730a4654048dc911f00063f04381822508ce384c70b8f2d00f6025481182b50efe1594803872d2772207c4d582e50b6224fc405407b9f82409c232936480f300047fb93730a46000c7e08fd500be00d44b688ab1df2408c02587e710ae409c9af8f2c80d7000c7e080011fee01a401a94851d16406c7bb89ad200e000c7e0933115d501a60018fc100be00047fb8035097a134c26790072036404c4d685671eee21c41c6902b26e223fc88f82570aca1192001c00304fe3f5201bc4bd1bed000e39a80011fee000c7a780371cf201ac03c8faf1faa467c3fc8f2d00b601a47f39169096a12f42698767200e406c3838715010240acb408a1080d301e47d78069006e39e40018f4f011202dc43b88731eee255c80d902b029a23849d140799faa01e401b8e79233e2e8c79681231df101e60358069006e39e40008ff700063d3c01f87351faa467c796805b011a2304462915122fa45c405b8fe726963ebca6384b509fe13a480d90070b8a347c9a88f772bb2409a035cfd500063d3c0008ff7006e39e480984cf00f201ac7f393bd1f5e01a401f919f17463cb477c805b017214b404788c11196033a03cc455164d01ae01b8e7901123ddc02e80011fee133c03480031e9e00fc04788c122a236c40544069806e39e40018f4f039606fc7f380891eed00de0008ff700063d3c01f87351c2a4cf403992611f5e51dc17180371df2115479680b900d2404c29681251faa1d3c813806b01a20ae481194d5096a13c406f900680d714b438188cf119a27044aa863d25c2408c25a94d480d300047fb8503122a408c29882b91faa140c0008ff71b2a1d741e987071fce40ac1ad85c903e1) (ReplayFast.packedGroup 6 0x406c8038aad031501a6001901f00023fdc00687d520260196280814509d6016680d8aab200d00360008ff70006407c37a806500d2401c006874b0e4a3f52006c069200e01940008ff7001a39e401a8003203e26cc4db9151118e538429180591df201e4809863b1d46408c796856f204e1c6c3ea8fd5009b00047fb8003203e1bd4023804d10ae1f747d7804b16823d3a03cc003203e003473c89b1223e01a4803806500f2408c7ea80470ace02042b2902700f61f3413d8d528103003473c8069200e000c80f80011fee00d44d9915129c2148c02c8ef91faa050c4db88c700ca011c3ee8567037a2b042e089b1223e38543f8807b01021d0413782d100420a8c079407980b23be40068e791362447c034900700ca3f5470a804729ae513c10085670aca4d8403d40598006407c0008ff7001a39e44d99151136e231c0349007241a479c02c901280d300047fb800d1cf2000c97c901e80cb003473c8003203e00047fb806500d201ce97c900680cb01948098003203e01ae46389b729e240ba034c06520263f9c0008ff7001a39e401a8003203e1bd47518d551e5a3ddc2b790270e361f543a5839d13663be48a8806920364c0ca428f4f1f8208a45a74069801a39e4001901f00023fdc307968322861b847e08b4f16c6072c7a740659fce00047fb800d1cf2000c80f8065136226dc710911f200e231c6aa8f770aca159c796805b0fba01ec0e88ad5228501960008ff70006407c37a920100bb1d2c02a900680b3159c79640558006407c38d8aee808f017c02e8fc1256a3dda01cc00300aa407a006cfd5001a401c01c8fc104fa346477c80472036000c80f80011fee1adc91182ca808f000c80f80391f82003480380471f5e09f438f807325423d3c36180391f821d3c13e800d03d24b246ca8576808f1e140238003203e00047fb874f1a3227140a290271df23cb480987d50b2100367ea80391f82450c2fa874100e608a40008ff70006407c37a827d1a320b8494493571e5a0e24062803b203600347a7894f12b622dc02c80471f5e46ac7f392d11eee018c895405980e608a4479802b03560d2c0ac400d808a003401581530c3d00ee68c827d26ae031417a82e325120e243a082e11e5a450c2fa80730452000c80f8a1f0c1e3d3c7bb814d00c600ec7f3860d03820d2c0cd802b11ca011c8be91ab1f5d00ee68c8ef9017200047fb803b08ce385455892471f5e048411188ac807300e47d780592046543c7ea405980723ebc001901f0e4200047fb86f500b21d244d991510bf63be403290071576595409f8fd480cb00047fb8003203e1c8437a92fd00b300e47d780470006407c0008ff70fb63f548098289145a05146ca9007015e01648a885fb1df20b3488893e502de092a02cc06d12be4aba01cc003203e00e44d98058807300e480380751faa00047fb80410006407c70a915122fa53841df8523056601a44d8911f00d601e481186db09660194809920d1df2010c09f80f101e602bc05f944f04062a9c9c3901a80cb09542b285671e5a019403d407980d6000c80f80011fee1bd4020917d04760efc8a8950129c23f543908225010a119c31d87830a621e0440e90130b660d0c405814511b604c45e6406b8006407c0008ff7008245f41df82b322a253847ea806b0f963f54001901f0e4200047fb86f50fd61fdc8139013296a184c77c930f1e5901ae2918003203e00047fb90230c7614c48098ef9028a50a407940698006407c02cc00126023fda01ec0011fee000c985901e807300047fb8003203e1f1c001901f00da4aba01bc1df05d5000e0008ff700063f0401b8e79007201a401e8faf1faa01647a7806b03c601e44ea80b31b2a01d409f9013200e3be48ed923b25c101e60018fc1007a3ebc7ea80371cf201647a7806b03c601a401c80011fee140c2789013200e476c4af895322a2408c9b992e10a463be409f81b880d701647a7803d1f5e01a401b8e7900063f040008ff71fce01e480d806b09e2401c4eb8adb1eed01ae0018fc11fce01647a78069007200dc73c800d00d501e60018fc11fce00dc73c80591e9e011403480390a0a4874035cd3b1eed01660018fc1007a3ebc0348039006e39e40008ff700d63f9c9a5933711fe406c8dc850500b20222035c069007a3ebc0008ff710ee406c59e895713a21714439902b06c61b1201ec03d203621dc01b8e79007a406c9a48f7700d63d3c0a680011fee00fc0348fe703823a1456e406b806e39e401e901b26923ddc28280690072000c7e0828f1a763f9a01ec0371cf200e403590072786089c03480031f8200047fb8625007a3d3c147939f011a40ac2fa86210dfe170c40f8071029e27cc4af80d522a202da01ec0011fee171403c872f204e000c7e080371cf200e403590070e5a011c03481c31eee01c4041808f0a0604ec01e80af1e5a119477c812101bd020e01b8e79007201ac803806900063f040008ff7051a025203cc0371cf200e4035900700d2000c7e080011fee01e4147828d012a3d3a03cc0790106189401b8e79007201ac80393c3044e01a40018fc100023fdc7f3809f0bea188440f895f12c645448b880a91e9e4e7c0a789f32056035437f85c3016f120477c40a98b8a1e2204fc0371cf2140c046808f1e9d02566f7902a811f3f9c0e790131faa00047fb85c5007e))) (q (q (ReplayFast.packedGroup 6 0x3b664b8be502be32fa074c76f2b010396386800d8ee2009a002c0050019037e002871c81b700143cf40d9800a0aba06bc0050cf903560028b4e81a300142eb40cf800a1f12062c00510b9030e00281868177001439b40b9800a34a205bc0051be102be0028d1c81530014412409f800a2a3a04ac00501d1024e00284528123001406d408f800a035a046c00515e1022600282aa810f00145674083800a068a040c005159501ee002846280f300141624073800a2ad2035c005033901a6002838a80cb00143d3405f800a2a8202ec0052b6d016600283f280ab00143c8404d800a059a023c0051509010e002883c80830014416402f800a29d2015c0051055009e00286ec803b0014015401590a62282002c005003a015400a802728c604ac1f082a2803b00542d5801d000a005452d8185070a291c02080ed025600bc07783b307b2294c5258a4f06820a847018e0701c9010600a8fd6803b00143a8801d0852294a00ec0150b56010458f8431003a2a52020c32f145d007600a93d701de0072002c0052c32290a002c015000a16ac5614005800a27c40218041150e10b400a8229089e250c8898259005e2b448278abf221a0e54a07909710a62b32021c0150456089c2078ab705b2290a020c041148500be220802e80832a1c2ca825915a2228c2208ad7157e571455e802328aa2b32017d16110aa575c1164023881a0c6a00ac041005e008c00a965f007f56c401ac3f72859008e011802f808200d42d287bb2b62483c3fd83f710ca223a011c02f006a008c2d282da804700d4011832b0081008e01a86e70db20054011803f00861ea407a833106661fac34d8ab71586103c68793f72b86548c55f8a87157a0c6c56640438f3a010616d802e807f00d437386d9008e1ea41988a5e805f00fc020804d2c52352c01f804d0d2e146401a859b0452009c37582271c363f0c7d8802f008601642aa888d064e15cc33f85e524ce16fa021c02f006a013470d86970b3604fc8d78043240d016680a85230242051c73d855106f23fe2017c035009a166c01f90151c3238741138fb104523f0c34b951d0a32048407c8139026a39ec39f8efb235e017c0178fe9052a408426d854c805f08a47e18e7b00be00bc1138fb107660a7402c8891205a107c9b8835d120e2c5c58e88c70b12024202cce1b0db20054445914105364db480484e30bca4a02026c041007e00d4026810d00aa00d402c83251485016670d9141053601541138fb10dce1b8436c80150dd6008c3d480f5204a224c77d86810d1a296c15c890f15ca0e1428d8a88809b00fc02a82271f62010401a86e70db2005401183f7084654dc3d480f5204a3bec15c8adf009a14bc53c85a32029015621281a4809b1a1452d83851502160c28d8a3c808f1a5c8d740438dc21b645204041810e00fe01a833106421eec55c840b205100f63dd90c8807719642ce40398c1619fa01ac023000a007475c89ea801b20ac006402d8b6a1904256878e801b1a5453a95aa80071a5c44a40018006407c0008ff7001a135473c84cd202612ec803802d1f5e28b47ea402d805a3f9c00684b500023fdc001901f099a404c25d900700aa134480d84d51cf200d40ef81e51eee3d3c8d588ff223e4d1c7e0803b1fa900d60168fe7001a12d40008ff70006407c26690130976401c02a84d51cf201d4268901b1faa00ec0a28fc1251602b47a78013235623fc88f93471eee183c2b3916c805b000c80f80011fee003426a8e79099a404c268901b096a07a42ab8fd4801b000c80f803f202601ac01c8fe700060004016800d007e142c8098fd51fee39e401a901f0dea3a8c6aa8f2d1eee010402f8fc104521d0417b959d007a09cc8138faf0e362b243ea852d0e923be44d98b4f22fa46ac7a7404180060034000802d007e142c2888e7900723f9c7fb901f1aaa3ddc307803520263a8c7968093102a06f40e58ef903662a7201cc003001a0004016803f0a16404c7ea8ff71cf200d480f8039008e01044d989b722a2231ca708d33241a024429190231df2161c0268b268083000c0008fd500723fdc97b901e807f00b473c80011fee000c80f86f5007e22fc46391b9136e37fc02e403f805a39e40068003203e00047fb803f09ce159c25384ab20363cb402d92270fba3d3c0de81c7251a3dda01fc0011fee00b473c800300e6407a01ec05b160500ce2b2850c805b3f540008ff70006407c37a803d2046010c80987db0a5600cc3a486e50bba26cc4d8802d007e010477c9151223e3d3c7d7813f059a11eca2c8289264640ac4f983710b863ddc7f3901b24ea079498d8fc08067000c80f87210e3600cc7e04043801a000c80f800100ca3fda01ec00d0006407c0008ff70086409c01e90130a0205142b28058807b543c7d78043204e1d3c7e0803d0006407c39080011fee01040068069205638e480d84ef011101a63f5876f00023fdc0208003203e1c3438c80011fee000c80f86f5269a17742918ef905aa1ea2021c0011fee543c7d78041001a000c80f86f50e3601a49a687490a4626cc4d8915122fa46e44e194e7056601e480985dd1df2010c09f930f222203c4796802305e2184c8038fc109de1d0413e92612636406c136843d1c7248dc171902b1e9e1ec438681e3141e1da43768811075501e60068003203e00047fb850109d6) (ReplayFast.packedGroup 6 0x1c216806508da11a404694650d5a046c0c4899d076626142ff8841075a291413182651c6e5a0471840a9810228fc06e808114f602a445181868153020400380dd14f61a7423684690d5a26744c285ff00172104a99400781ba020453d869d08da11a4003800b14ba02a40c48601131a23f48868139147d02a604080dd14f611b423480d30bfe26344a680a9248a28fa054c081001602a452e40d38102002c52e800713da037453d868314de1a1434080651082052c09488a30cae20c42338469285a0fdc446887d10f2226c86c90ef07c21cbc27194a88017020400540078102037453d868314de001cb178a5c8017037453d86832c5e29ba003c0dd010229ec0a58a83114603740408a7b08d211b409389850bfe1a74300814b1506034c4d4894d015201940de86cf0016001c36584750722066447489db108d052e04080dd14f61a0c53786852c7a29a2093c0dd010229ec3418a6f0d0a29a44ce80d32c7a2a0a069c8a308e102a604080dd14f61a0c537868514d210b4b1e8831150644fc45196131491020603280dd029602a40938a07010208240d7408181ba2d5c23380d3289e05b40b88163034605f40fb8e2b155e076c040417d82c605b406e81ab0d422abc02f918a81a71a6c233846b12d225ec0be80d3036505f606e846708da056c0b885cd16c9049e032814b024e513c34e846708da11a40ad816d02e2058c0d781a316a217344bd89850c020624233846d08d6020454f81f702f9049e032814b0152049c34e846708d61614342819d138d049e4fd81a5289e056c0b889ff284a049a0d2c583141a0536a90804681a7037406380cd041a108457340a980ca0824032814b034a06bc054944f138e056c063846708da11ac2e6898112de034c0d98a9e81a7513c4e380d328e205320d7c0dd036e2d943438b56835711b423581ab127906960a581a5035e06de341868516a106be0a581af12d225ec233846d08d6271ca2780c702b617345a881b381ea14e20d7c6a103ee11b4235893d034606ae2338e0c834b1a840fb80dd08ce11b42358b6516ae513c0d1868702b617344bd817d9c1a24f20bdc46d08d205f20a5c4252a4201ea032c0dd00ca28dc509814b0d06518c518414b884a037451b846908da052c42085ff130e25f4233945d1036172ca168a308297037451b869d08da11a4b0c8a19113a11040be8a24811b11b423581f712e90196046818f00ca28fc0c88a55087e574a08dc46d08d61ab408d899d07d60fa449e4065811a01940c781910312518c5528b25087e3eea09fc13f046d046e236846b06aa0fbc1f8897481b3099c1cb408d8236019404680d928c602a209fc5b900bd02a6b0c8aa4811b0364537869d08d211b430088b9134258bc52e8a3f01521ab4342808d14d102a6451953301522a0a06cc46908da1a74300898d11e223f40fb814b042a503c1f8813f0d021a1406c8a5d01be29a206cc0d9023f2cec06f8b5081b308542198427023e2c8457a8b35084a1e8c06c411fa5e2105c0ad81d30766117208dc06501ba29ec5b2869502f62c640d28aaf02961a8408f8b45130e26348a492f111fa012c0ad816b0356281c123955f15a62cb458283170f92046a0d5c69525e2056c8a480c7082e03740bd8b19243e2b9ca1f945d11260ecc40d877b284106962238425013d068e212869b15ee081c029930509321c3c546419f80ea59ec8df419d818e14d44b5895c8337056c1034139821a27b2032c13900ca037453d86830d3a04e451f846708da11a4a9988410bfe261c45c897d13421734355815f14a2107c1218a690b06061e9fb8a8280cb061c341869d08ce11b4234945d2852586440d870d0b9625ec4c2860103220194548418781ba5864557413981ba11b423581f702961a840c7811f131a22e447e821507e2264c341868714f62d145ab84172b5e452c0658a06824f119c236846b030d0376a0680dd024e4ffc514412781ba297406e812702b22a5a093c19b27f6037459f8139166618a4093419b81ba503459d864f281a03749ea8b3a83171a3c97881f91e4a15842ea41878d0e14d42b885cc828f10bc0c680fb028d04fe2368469027d0616a2693ee82ff123400e417d832e503c7888600827b111c03540dd827a507406e4147855a04ba06ec1471506037409ed211027a051c541413da7da1a3c3228625028e2dc4687865b1472052c55980f7088e04f42b087d282df124c248800f2cf5059e4e380210545051e0a3942928ba1c3434781f928c654844138161816e039433f85bf02a6513a0a5c6a1023e3c445d64147828e4ff434695c31a1e19145288a55004629ca0a3c14b028d056622387fc829b058c0414147947e109434787cb089204e423381472852082ca19926b2b723f1a0a5d18b1bce4fba0a3c445015d050e1a281ae827f04044c38600827b1a3c35e413b884a02ba09cc68d007504de0fb846d08d619c447e82148267214c90a413188ce11a4539812b0b6a38bc85e861b0cfe122428f80c48257129c539412996d22a0caa08b5a824f1a8408f898d11fa109405784272a75049622080ae823f11b4234818f0c010016016869503f219042da861b095e463428f85210009040e4a6910a820311ac236893a81ff1a3443a886f2c2d02460b1809081fb151cab840f58ef650a206fc43b08321a5c06f40ef9e86)) (q (ReplayFast.packedGroup 6 0x12ca01dc081029a361c0eb8cb70d1a37546e58d09084a04946d693f5007630f20ebccb702b205360a681d18f7656c490795210cea0fdc4258059008658ea0e7d53500b10226a9a8a7d104e54840444167a8c6059a0d1c0f302f63bea0a6c14d0345070e2068c9c82fb08c4119817c829b046c0a681a5196d053608d8cd7023602040dc814d010e070a0a6c14d039311140b6414d823602040a6858f19ad053608d8cd7029a55a20e1cc7d036633220a6c14d2c5254d409790151fae16b419e95950eca209c44480cf2b2506e608d8cb6829b021c0dc8081029a03cc0bd8ee922ba0cea0dcc14d289e271ca388087004206de21295c5163506ce207858f0d0a03343c081b72a9a199c29b8973129a24740d941b7881e267c4d48917129a06ce0d583ed2c2506be0af81d2835703343c082be834f204c0ab85be829b45740a641998d0a33220a6c1a3033232dc66b88a3029a3f5a0d1c0cb0101040e08189a8833345740cc419d8f4a1e5401341998102032c0408199033a0b2445196191b22346ca1289fc833b02040cc9619010250940ce414d867a02040cd94070196343c0408cb7034658a40a641a3884650b4b149661034606964518cd683472fa40d181a5081a146c62f41a588a23fa44a183d9222635e43778cf483470ee4655419d9b0e27f4684419b888e05b20ccd10f0299062e15080fb08560ed41c9962082ff03cc0bd8ee882fb05f40bf40a187be10e4893848313964424039806b0ab202820bdccc9019a31f206cc0d90422210447c9113113224844a187ab02f5036621683b9031a084447c88f722262484496894301b1058e0b19280800f001c16b4187800e22d20bfc0070da105f600388b2828f54bca0b91648077161c0a3808b0076370a096c0fb025a235446b911312d64f8c955417bab820bb20a6c58f0b0a377a02ac57b00a904ee21d93d282734f6c34781f91e4a120c35e941d0ac2062ca1c867e825310ec8ab408182522ebc0408139175104a65c7814d088a04ea040c129178e343c5de817b176a0ed41a0840d171e10a42258945122e2494206945d2852206c3bd83650102517a0bdc497029b2e3c0958bd300ca2f1c451814d17a905b6a9a807282c7004c2df41618872106459181e127f9052e2159010825704ac09ccb8f026f1a6c09741318d1a04bea9080ba80ab483c3dd884b2a42015404487570ff504ae5c78ba902522f1ca14877b22ba2ebca1287b4825301945c741278e12033a039c90900e5047e05b919d019d0406448867302650376ae1952d083e20cc33987970f1a2dcc02c83ff103222643db804280bb0d3cad8403590a600d444e403f913e52741fb805d0cfe1dc4449400d8f6619d2003c03f000e03740068a7a8103031c0cd403f81ba001ca318a7a800f046c0038685010e29a2003c0070202046c01f8a6f0c4e020201fc11b2c5e2974451803f1505040608d812b14e61a740938a3f02522a0c080858f0d5e268c46c88bb0236001c3168a630c4e29bc2c7811f01ee1eac3f18743231603e42b4856f025e0214b37412b8236049c51f811f000e18940d38853126e0872093c11b02522a0c080858f0d3e1abc4ce91130dde29343e481268203046c08f80070c4a040452e843b12fe0f7c241915514e601cc313883514dd040608d89ed021a28fc34f81f702522a0c234813114e604dc08083eb1c1e146c095858914c504de216869f023604a454188f5133e085caa686af01f229a42c48b2f14c504c608d811f13da043451f842d0d3e07dc003862508da11ac3168a63014e387449d8137128a0624b2784508253046c003945514e6189c01f8a6e824f046c003958714e6189c53786932c5e570c52e80f7116246845288a3f10821de452a411f8236001c3128a130c6a18cc3178a6314de29cc2da81328237518c006407b884a548c03d80470ede02e2016c425023e51a408d8206801b1a6c0fc945d28525484413882f02c100162128f2b0d2a07e42da8005005a4634a39884d0019047e02992e7282e2a3208dc34915190356a868439138e513c06a8fba80cb1a6c06d400780ca001ca2e881b084a50b408d80dd08ce11b4b0c811f01a62db45b08b5315521a0c2e596292b5e260c5718b71129a36f208fc425285a046c06e811f0262049c34181af01be2d12093d45d28521c3405b945d103611b42338425285a047c2e5897d133e586406e8b6d0252049a098c11b01a62dc475d8b5281a75174069942882535174a14870d0b1e02dc59f8b5322962802093caa90d3e1aaa08dc42501ba119c236846b0a460534a14945d285a1dec40d81af01a62db45b08b710b96160c766898081a71c3405b408d8f6e548a032c065000e0206539808d01ba29ec4518080815353fc06b81ff03fa382c084817e80cb001c5398065011b25fc52e4065800e29cc0328081a8aa2a0a032c065147e10b406e8a7b0d3e001c53980810d6226744d49113129a085c07c808d13da4aaca298a4c811b019451f80dd14f610b434f800714e6113c1f5808d0d0a1a0c53480d714dd02060328a3f000e29cc06e8a7b0b0616245348a63165e03e4a0c86810d0629bc31f813080cb001c5398469248a54cc308861921dd001e040800714ba10ecaa78064800f03740408a7b0d3a02a40bd8a550882001c45195b11505001e04080dd14f61a74054817b14aa) (ReplayFast.packedGroup 6 0x375202ac1b50d0a015403ec21503223de202ac68500aa0522017c23f0d0a0034106807d084200bc34e862f0d5a268447680e117722ec40c886b9035e2e645e28447013d0386085941b01c21a1434e862f0d5a2684476825f040e056c10282159afa097467c420583220952017c07d010236b40858d09086200ba085c0e10842491490f8a0b040900be6d686850d4634240a486b9031a08542bd85830af2370c0178dd480fb1a145c48cb704ca18bc15384450626328c35c8c5703f6042c10e830500fa4b1c1ba42658d0a32dc34e862f04c61ab44ce8929130a328c0c8817f2a66210489b8d9d10a210bc643420da7ba0832073c0e7133a444c655915f18bd083611f800d041a099413386852c3218bc34e86ad133a444c5cb825d23ca2e52133c43b06524562106c00d04ca18bc20a86851ab60834a99962f030205e47b18867039e1e5444742659ab60202073c6852a9a039c356426398ae0974643425f99e609746b9423f888205b2106cb8104ba2e0a0ebc345078a08fc1be9609274d00be34a80e108420cac01741a388324f9a0b5c0810202068a0a4cd0908b236b2073d62f03ad026e679952b1a0d00be073820d02d6026c01782a90f35026e084809b0291097621982b084b71624358425987760ee46c94237998e18cc11b41af876e06ba12bc40f081a2e9a12ac3b703a509462dd949e843303cc10c400da8a60032127c5830d6109360128c72846b103c62742298d3e3284114823519a508e634f823884971e042c1824b123650aa125c68512e22504354400d92fe0032123c6850d3e1aac120c99d2226457c642423b88323a4211cc6331db108de64c8ed9194d08562be8214846b3b640714231ac5e5982113c6330d061ae210cc2031df508168f782048407033462741e58b3e154a0f1c32d2c3d06b635889a31176318c0728c4e833f0ffc574418781e6061c77d418b904e009a020c0412b11061e5c180cd18e104ee666858919790036a2a800c8267228c23a412d87c21aca093c6271661047e32481328203047c09640d389ca067a05cc413027502ae216899a806b1a843de400d815600d400688a300cf02dca2e8ccc801b02ac01a800d0af6214c08f9523016e0c3477e83ff07ee019c0f1942d111e02e406795710fce56447fc9021076613346ec85891a1a263c6eb40b99886162462340ab801a160c2be80ab28aa02dca2e8cc4815700342bd8efd00cd0236215842d19e1019e25386492b4a214c099955124be299c2de85b52bd2049c03b87c12bd607941138203062a007408280aa808f061c4b34035a8aa003418683f7008e37342be80351b8d011e18683f70b12160c6df8035816e1924080400d80ce00d4451800d1dfa458418683f7084e50b46c680b90462034c0468047031618cc645418b961a063464240d39b1e18cc06940b9983a02340238bdc806b003477e8d83182a33b434291611afa10c40c68b0d0c6600d46c2400d80ce3bf405c800c818b08641ec887a8173228c06280b928aa0c341fb942d10a64584215818b01a6189431a86331bb602dc0d6921483171a143418ddc81a72c340c680e281735154a9195210f8202e45f640c5818a515418683f7285a45842158d011a2e0ee40698945023e550c67440d3924a318ca2e95c51036062c67b40c597fa02340238bd6801b003411a830d07ee50b46e4843301a60c341fb942d22c203143398891016f20bc05b40c5818a2c340c68ca2801b3bf462b945d285220bc413807b001a047c36d423581a62f8a119c685191108c6a2a8cf080cf17d44299523000240542b485651e5e40240338729094a258c4ca8845100a201c067882f2059060e215961281cb1e043f040c58c4a04cc61b4005800a1a6ca27947128525174ae1818323de1c3441385bd03d6147c07280c51a4108b66af80cd1b0508664148837004d06860d08218845710c458641ad8ce6224202fcfbb035a017a114cbed0c66334a113c5070a1e0124b3e4225a4764dca111c1c51c85087e36a86dd0ecd0866325861c801b02340068026842b18d4586411f90a60c34a9183ff2a6a047c09742119b121bbc685420b8d26190a101c5070092143a100c19d2a5907c62c78585199907b63418cb483b716140ed402b8d26147c290802b009a17b20f5c1fd2c2905e6a728b8c824f129caf495bb024e143a02dc05b02f103ae34f953880b707e434c80eb0a3219ea003cfa70446016ca20800683d3163c2c28dcc82870f240a141e78fd2282475390ba83cb1d4c3ad802683c716ec40c41e1881a27da0d0c1a90341077e2c78da683bb01d4b1540058c820012037c0ad236601bc10e41a1834200720edc69f117a1bba096d535007610ec0394069807627e4034401f803e1984096406983f2513c01d95c52c5e25dc0a9869b2886452403480210a8619fa034c069007610649f381b50d364524a2195c5289e58bc0ec897728ba02049ee82d52c8202d41ee886904d2336c6938d3f01f61d8a0ecc01b001e060a0ebcc4b0c66378a034c69b007610e4978947126ce01a20a6d1f9284d00ee0a69211007654740a641c3a22610341dd955a8317057c109417f884650b201dd15d023605fc01d814d092e020408d868d1a1e04bc19d80f302f637b462f8c8d0386327463e818b195505fe0a680810d1a1ee419d817e8077457401d41258036)))) (q (q (q (ReplayFast.packedGroup 6 0x2dd40668bda8217120c79281f90d1e04e4a0e86bd0ac25182081c629058d007e07d801e80c303dc77e868f088e462c2b687d2805f026c017806101b7074465988a319990186017800d00c20d1c081953301b658bc420868119922e2c34e862f2bae07c470f810a8207106421d802f001a332462d869d104258bc9f3823680c300bc00680612c5e343c664869d0172040a095c32d0701026e00595c5010a00bc0068151013600ec317812b171632cc1dc813327ee3332095c02f0203343c653409b821a0542042c0b90017343c017800d010a002c0349619036a0522005c0851a1e00bc0068151013600ec005815c813700bc0428d0f001a08c4b17848303022104080869d013626744c2810b994e0514663410182560404085817b01e63b7a042cd0f005e0034042961900c254cc4208cc902bb32646538cb3032207844a38996810b343c017800d036a0544212869b00ca50b40ae862f010a3e6c9f48f8304b234146d58dc90d7105766da8da5076e36d46898da51b96063434f840d01550546687800d036a00bc6648149810a3de2081c23718b502160c8818f19f900d664c815f198d00c68ae8c88805f046c017810303a2228c01884472a66210401a869d010a575c89a807d01c60ee4214819119a6320489b840f131a25342254145832244da042c62f0d3a54cc42084470d0a575c65080e3077606444cb892f12e2262c47786ab0c0a44dc0ea857b0afa126c6698085198a01cc2ac94b6806b00bc006810303a20692018c02f020607444518c630206074401788a3001a335c01a8145226a1a1434e862f1a1e457404681b50afa07dc5d6818f11ee23f46fe88ed117229fc0718cd3077216c4635883f0ce2210c0184145806a15f468781b518c618bc0c78f73198a194c11440358d0a00d46314135877610342254115881e10ac225410380aa58640818055001a045409a85830d0a54cc4208c77196e575c3c0869d0c5e328c3558191133a267c4d0898512d623b489b8603196a19b42d791350d2620c42998c9508ee0edc89985f0826b040c0e88cba822b066c02a4103801a01540d6843902d9018608a81ac80ab074402a806528ba206c2128685001a040c6858d090b061a7431786ab2b8a50b44cf8cf300c2341a081c1d100aa0194a14945d0e1a1dec212869b03f21a14006869f02061ea43b987710ede04d42c181450c5e063c3558b0d133a267c213898512d6226c20488410c0619b429b80c7040e46840a84145884a5714a1691a11b3e373c11c8dac826b3754317818f113e226433f8427108216bc1224103826e0152018c517006101560e8800d00aa315c3428cbb0b0632dc317818f161a10cc8ae8c8680ab1a14006805518c6160c62f869d0c5e58bc68786ab18ba31544ce85b10322261421a860280ab1a1402a862f031e040c2c18b0d0866343c8ae824682070154b178d0f01c610c4669843518d501560068cd70b0658bc687869f0d0a01543558633199d01864be952a808f104c9f3403183a60754018815d00c2011c250409f833e54b2017c11b005d026e34e83ca8113103c02ec5830a35010e212869b0f7601742d28893241e203402187310e7a20042bb8135138d00be0178685001a02240e8915d1a1e026c207809f0d3a18bc35689a9129a060cae78c84813f103c3428cab19ae573c2c189490a3622ec62f955901c9026e63e8c750d3a18bc08186ac811300bc342800d01121a7431786ad133a444c5d6809b02da45742238c508113112404486a3007605fc687816d088e335c0da85831ef23f5c80a81450b3e39ec32f81c72039026e0bf86850c5e1a74356899d22262eb44d4894d133e25f4211842b089a442c04d84472bae01f4649409b98ba314c62a81d7189900be017809b0b0a56f204dc02f0242026c0a4809f02ce315a04fc149005e048404d8685013e18bc2c2869d0d56267c48b899d2226557c15883ed084e0f8c8ae8d5f035656c41084149805e026c0a482c918ad0526342802f0242027c158842702d9026e3428121013e18bc2c2869d0d562674889809b0292019410c41498242557c032915d030d027e006806902d5026e09081010c5e10540d7402f801a00bc04f814901365864342869d0c5e1ab44ce8985083e575c6518191285a54cc2398cb4829300bcae2809f0d0a00340a440e79a1e328a04fc0b9005f039cb0c802e81370434040402f805e039c0328685013e1a7431786ad133e25f40e88425001a50b4a2e9429103620bc3d4876f234206d404d862f0562063c2138f9b10ce226a04fc02f01ce01940068d091ad21a7c0e8809f1baa11042c1954d134622ecaee80e4835f10ec241845d10de4072073c02f0d0a0034073808101e62e2434e862f0d5a26744cf897d2c5e06040bc8b8d1bf23b7c6fa85b10a4e1732073c10d01cd06b622395ef248a462c0fd84191e4a50fc06083e681cf1a1400680e7196e1a7431782630d5a26748898c5723461ae407c8ca318ce0c641309456829332dc8ae826281cf00bc342800d08760d1c073869d0c5e1ab48ae889f0f56343c0a4825d18c6160c0d6414984823142073cd0f01ce1a7c62f410b993a057c6674055933a444c62f885b195500be01795c5047e00bc05c8b8900aa0386223807d883620cca9695350f2a2dca02ac00d283606d4342805500fa027e34281490b06) (ReplayFast.packedGroup 6 0xec42dc912903de02740dd40558d621ab42c78054827b080cb288ce28157065c055413797ee189c5fc410986a2457405441058d0a2f9a06bc1c1044502a605c81d1015102f65f9940f185902a602c85f5002a5714a468d0f005e06d405e8f7917da228c5f1405981720162047c59b0a321a4405480d729fe07ac23b8109011e46da02cc0dd00b1040e04d8c44818308d48ba405980b2040c06095c519ad040e45180c1020901660608059291a040c8988cd68207026c625405981820054a4681032b8a041409b83db00b20664664808918f904de04d8be8820b571465b4103820644c462f410381362fe2067ccd30c623312060d48d001a0f6c41980e08133026c61e40918b6a129c2cf80a70a12122c0d08521020a15ca02ac68319a5002e02f800b00aa162c6b9405580aa017c067405580be320c09b805f012235e402a8d73002a33ac00584192c5e35dc093899d2226503c1e68d708123017c02a897f1ae5015602f8c8300be3574207801519d6002c02a8bab28a20824a2789c71aee36340488099018235e43139208818319340d481f307c2348a02ac40f002a017c675842d0d3e002c15d8d751d76169c6bd80551aed027e491809e80bf02e4005805f00fb0f6c02cc8332b8601f4a96953507fe1e54081805910f61cbc44c405fa26a002c00a80c118a2017c06e8c871146324202fcc8710660f6c070805f191903863269526818344c4005405f80be059c64540a18b06028202ac6830cc5002e043800b08920304609801500aa35d2005c0c11ae6002c067c8a303a235ea005c0c11826002c00a8ceb1ae610b40678d79175a0ac48898683128635dc0128831227e3572067c0c119060304609801519d61094a1691611aee089c6b840c1817203040ae8c151146037460e40c182a257145ee40a1832e3af2039c40f0d06482202fc02518e10056086805f02ca00549fb961901423252036c58503bd017e00a961917be586401780df002a0594b0c8c94802b005422383db083e20cc039888f0e2204f41c14015821a02e4070918b0226111caf7924527ee07ec19d801501ee343c0608a0b083e2bb200ad18b088e17d40068143002a20a4429805f0a46272c067856f0ad2000424782491f663f247e58fc71f3e1cac03684a5096e08920b2c10d02c905ae318825a82cf05ac4a54165825e059422481670f960cec0b9816d2c322e120b6c8a30f961a8c20f9131048605b42c18b8a82e711240b387cb0676059445181732c3231cc0d98087193105ce2c788a30f961a8c0b6c3db083e20cc07b82432a5a42243f3958b0b59059e0b3816502da4fdc5db416da26203745c9416782ca059c9fb9619194105ae4b8812682cf112489895c30d2e03cc06e833b190233340668ee8827b05cc09e4165825e059445187cb089255a20b2c16527ee30ac419945d17d90596b0c8087005d057641995c328ba1a5c0174151a91a026a0a4c42d0361047e0fd844701ee54cc8c592450182592a061cb0100b2483a057c67701865272020c12f008100fe3dd803e80830744020409f87ae10644108833013d0106057811f0082571465c411f8082046c53b8cb88083046c02080871995009e791942d0cae20c469a83f712121e4c02c802711361cbc43c40b791f647fa020c0b718fe02dc21284490a460104ae29619285a51746ab8d6319ce35ac40d952302be10b434385cf1ad903162bf8dd2816f043408d8c611a1e046cb1b814910a6548c18683ff07ee0944a9080b70f82033c08f888f0e0a0314636411f861a0fdca16885307fe0944a919453016e033c44788910e1e19cc08f8cc3193e32b46688c8f08f2383400f41498892148c02081bd036a0c1c7b4814922ba112419b83d92b923daa0a4c42d193e052466a40c3818622720a4c1c32a7503d610982a1124e246407a82be807f16949078679259e15dc39e803e8083010408d8cb8808304bc020402b805615d2020c10d008200120a2cd35285a0c041fb87e7113d04e60b2817300390106687811b008204ce18688532a4602dc32683f710f21f9c447412faa6a108ca90816d025e0ffc08184610316223a081c6730f2a067444481cf10310106abd8c6119aa32b48ae8c8f0046327c89a8cd12a4220ccae1952d0ce61dec0818c7f04021e5442580408207008c64f83db281e23d448b8197054256a4636822f2b2a59dc661889d1082040a098c5150f5a1df4152876c817f1a3c9f040bd97ae065c5f04021a79a1e1ca22870d0d1a1064aa586db0f5202f405f86e30ede0082030cd0f00c101ee346807a822b45e46004107aae22204401401f88560ed41a086d7022900160e8801f000a02be05c8a76800b007c00280cb16fd0016086801f187e007c5fd801f1a1e30cc5f580052b8a31240118c288127041c3e4859f109d007ea06801e80f74f840b0402180f6024c9ed93cd03f250cc33f941d0baa0084ad0943b0b7d01ee0fc843727be117c22e91112aee09bc187401f8262007c6208bed1a1e30d424b8c2b02b250a45fe86db00f6008c625401fa2ba04cc61c8c15181a1e045f184252c3202bc5f9842728662dec2c380cd003d04ce8ae81331822306424b8c231a1e30bc1da81151286444c5f38d0f185e0564a148bf50db601eca078c448267457409c93f1067604cc9494139a8ba50a441787a90ede226443393fc8267)) (q (ReplayFast.packedGroup 6 0x15620680290236015201ec12f00ba042403580292ac600f40058c0b0286307a01ec06b0d3e103401e802900ba010cab18be080d701ac032805d00e61d54035c05d021a00a4035915d17dd01ae086805d005200345fc8bf50d0a04245f88bf3081a10ac34e806b28c604dc8ba406b80ba00a40358bd680e700a45eb406ba2ba4fdc014805d00c62f8c02e8029081a015602a800d17ce2fa45ee8bed0d3a00962c1802480c700c400a8bf080bb04bc0034059801a026202bc00d020501560138104809b0ff4057403f837a0212018c351015100be1a88058805306f404d4027837a00ba012c8a30295007e2798a6c800f162c08d801f000e00a462b8025004e2e24018915d1966321c019c68503b500c62cc958e804f007c0128b890052315c34f8c77000e03e465d858f010e32cc066946b2a9900960e8801f010e32cc65d85830052315c342800701f2043c643843301d5007e00380f90052017c043801f004e1a7c012402781e6009c5c0401f806207440148c4f081e021c62d805500be314c0038c630b06043c628814b1a1e19a4335801f18a9009621682172226250c01240318d3e001c07c842d042e444c4a1805f004b0934206844e800f00940038b8918ee021c0798cb3019a3bea015d15d001500960148007010e03cc0128027005631e434281db22ba31c2015c69f081e20ec15d8030804f04f477d4025810e00a4003805f13de095c5c08b8b00ba07445c94007800e00942d287bb259e19e432b80c30eae51cc3fd4025804a32ec0038025004e021c34f8c7719661e042c1954d134622ec3f2874318ce195c4189638804f00940148c56804b001c0158033004a189402f8c811942103c0138ccd0d0a146c2be8cc50122335c0118d0f01c5009e2cd808f19ae31bc31680a529e63312012c033000e1a7c02f802518e600fcaa6802718f1009634f80251286252c8898971221a55340c48027009a48a4664404da81e0402019c00700524574631802700be00a4629840d00aa313c62d8c510b06052c334866b0d3a007c62f8a0518a900ae02b802b009a07dc02f80330cca1a141198c9918f2007c080402b80ae001c02f804d00c61a1464c803f0d6215ec09d86550f92024c33c84a90055018e019804c80ab1a1462d404d80be00a402a8c5280671a7c35689a9129a01340194057804e001a01fc40d085a403a019c05f0499001e01f8033196a001c3138033010e04cc65b4007810e457401981ed00ae00a40de805f18ae07dc34f86ad133e245c64a8c77197632cc64384110f02160c12582a108660af458680eb019201cc117818919620794053859f196e3afc0ca8006806700fc019403d876a02aa019c03300ae021cb308063081a00f463c805d190100f6b308063009a1a7c03586af0af6020c66980cf0c4e00f466b4083acc21a7c35780252a9a250c61d813b22262d540f2406380be328464c808918e500ce01f8057006600a462e86270c62317c62c859f007b214c5334033807a00a401980558052318c62d8055049d00f601e802901063174313863100c5020e014803300523174631805502d6049c031cc59165e317a02bc03f0c4a021cb30802900ae315c34f86ad134622ec4cf8917133a07dc02f8cb3192a31dc52c8cb5197610443c0858322ba321c1508433049604c407282bd28ca51e406487ab0f5e018c0398cb10c96167c65b85750b6206542898975110a05f2039c78112fa25ac06284790cda19bc42c85ca80af00fc04396610c4a015c0268625005200ca02bc6250052015c019406b935225340124057805231746318055024e05ac62f864b18b1015601489a9129a07846878c54809b1034904403380be326c639807318a500a604193f700aa111c0868029006615ec5e48655009a05c48c5927900d6486c0278eb11d1207d2026c055021a03cc01480331792017c223918b0232044c026865500d604b40518056806700a408680550d46047419d803280af122c2f793d100ad00ce32b8447028a03dca998d352112590c4369493006616b2041d62f0051015601485190d2207ec418867f00aa16e409f806b010602841fb80d0814344641fb84011e56152c28e405582ea12347414029ac3200a405c8e7f023a00a408680a118f61a745c68c8b0306252c4b893f719a601540d98087187502e6a948cb4805339fc01480b92a5231da05cd529023a00a4086803b190e049c4ce891f130a111caeb8ca301ee54cc21787ab108247fc10d94ba80530434224803b024e26a44a6915d002a10340f080292bae3212050d5290075027e43d87e71131017e05080b90182027c1a8915d00b2005402f841f285a571406e812718b903764d4894d0306315a060c35122ba017c04f80150172338421580590d3a107ca1695c519ca189c060409f821244c404f80a18d02570a04fc0dd1a1e0d448ae805900be027c0a880e70c4e44d4a468ca919a6028466340e788661a74a3286ad032e26a44a6818301cd05461a8915d00b20544313913518f505461a8915d00b2017c2199465032e343c63a409f82120f6c0ae8625013e05420aed48d2a5a20cc44187e71e490546a4682312a5a20cc20f835122ba017c219810907b60164a32818902a20d1422d83c306fe09cc574415188665194a8b8197170d050ea0791150305027610587ff0d2605dc1ed86570f7e) (ReplayFast.packedGroup 6 0x1ec1078d0f27fa03fc32280a2807b015c8ae803d03a2362a01ec07b030a01ec9fa809100c200140e8803c814706f405381b519f63bfa048c07b0b464fbc03d408faa3a001203dc1d100db009c006803e80ab188c06b8062800f01b40038054807b343c0538d11007a017202bc0570d1a125c64b93d9011e316403d93f30d7632c45f28181077603bc0488c68811f015c34693d927e62f9402b868d27c2330424b8c97197e028c0478cb08147015c24b818117ca1a349f081a302c2028a053c11b194901de9228077231502960e88027001a0172051c1b501da33ec79d40a18bc602c204fc68b254502761fb95b280cf019c0f38a0905b9017ea45805e8137351c1dc8d3c8107168c013406783ce019c26784b71d6d019e75584c3217d000ea0b84932246000a020c04100ce50346e6406780ce377c666809b000a010404e8d15092e518c041808f1bb902760ac804081374ffc02040998106057c6694093a7e2009a047c62b011d024634686bd0c8a0f449f483f70442158c3e9408f8776057c14c408d8f0e125c41893f512ed02262cb868b029a54ba042ce731dea048c794407d886603ec05b955e80c7188c72a81cb1e75017e6f98de5037e37ea02cce0505ee01f40fe840703f610dc02c83cf074e0ea403b963080b30c5c03e81fd07fa19dc0fd95cd00b202149f486ba80b307ec031805f29d20162042c317063e0c7418883fd071d01f61fe8437289101e62af867e800f001cb114005800e0012039c0071b8901b60038bea80c7001c604405f800e337202cc0071a81015e0038cc280ab001c64f404d800e2e42021c0071aa101060038de0807f001c5e5403d8772063421680fb01b100ce34680ba806301d4259402b800e08f2014c56b270d009e0038040804b15249ce4015800e094c065400d800e032a005c80f0b7d001e0e8800d004a4574003800d025e55a2003d15d001a009c1a3800d000e00fcb148030800f00a4005801501be04bc006805f000e302c6118bf113ea2de2014c43b009a10641a88029001a00ac032803d01be00342c58be717ae2f740198b74807b00340134025810e0092015c0df007d00a6a99943f025249148c5811f02aa21a41ba82c3222d009e06f8024801b07440068063004e228c01496192b8a33da014c06300565234a968833021201f41ed809f109600a400a80f723161f9c03c81170222220c3888139126500a6014803d005620cc01388a303a204241ed80e1007601f46879135291a0162015c02711460744006806300e633da013d15d00ad00368ae81d10056010c04285850b1e083c01e80630052046c0438d0f025e0034013806d188e027402a803a810b163c01e806303d252346d0404380561a9c0e8803d00520214a468109179201f48ae865d06763f32015c1d1041e00f40148087005604241ed80431146343cae29135106601f4070803b00b3457402a404380860744107803d22ba0162015c1d100c600ac451808382363282015c1d1007a018c0218087041e01646cd81c900563582021c1d1007a00a404295c31a1e44d4419868102120f6c070803b0106228c0214085807a018c0148bb711462ec2015c06313ea00aa041cbd1177e4bb4313822a80e703dc3e48014805f0ed4017406ba7ca579a031d15d007a0744014806300d603dc043812f067601cc2c2819280e7586401e80da80d7018c02b88a3007a0744014811b010e343c097800d01e60cec01d8ee9027a45cc0118db680c7015c45181d10052017608d8b9280af00f40e8802900ae016407b805d0b1e04bc19d819280bb00f40e8805700b2586465d40598052046c0438d0f025e00340798c57067600ec774822d01f63c6ca758f69032e328a02bc03d0052010e08d8b88807b04bc8ae802903a200c620c929b19fe0ce2017c40d0f8500a60438029087625fc018802f00ca04ac0138c06805f162c014c029001b021c0978133001900a60e88031005200f44518da922ba00ba014c03103a200f44518cd722ba1a6ca2e93cf1b22206c6878d6f005236ea01ec1b90063457468780430062046c02c803d00ae307a01ec059007a010c08d962f00ae002c217803100c630940cb8627086a0b1a02cc03d087604ac08d8043006258bc0c08059287e01742fa81b518aa32a45f0818f02be3cea02ec03d0832010c08d85f5036a2f64317802703221a5c9f48f7280b31d5401e40438b1600f608d803d0086228c5f18057810e009a021c03d03a2046c0218031192232845f6842b081a0eec09a81491286318c49495d72a66038c420968e807b00f445181d1023604340438d0f025e015489a942d028a0fdc1f0889d1082337c69b87791a85015604680e319a6318c0cb862700460b1c65088412a5a20cc1ed809e807b343c021811b0d3a04340438c57196600f434285830d5618b43138cb1196a20c4aca8c668087074408d8cba807b2674889940f194500a620689c7289e031c0ad80f4804b009402e800d005201945f4802500ba019401e806b0052010c5f68be70d3e00a4aa6899d2226503c5f040438346009201ec23b004b00a402e802500d6083c02c8c390d3e0744620954d133a444c68780bc804b457402e810900d61a7c0068029007a306c6138057081a1a1402180251895010e0218be8807b0174084806b005204bc01e8055184630ac60586850111))) (q (q (ReplayFast.packedGroup 6 0xfa017c02f008f21c406c402f8086032c9c780930052005c00a805d004e013c97380650302475420995c6805302d4021805d0166005cb1a80cb03a20c8c18b8775005600a40358047019e00ba023c043019603bc02480de8053020404a4017802a017406380430196005c0148439016a00f422e809300ce0fe405980371436370414b807c8053178c0da802903c646ca00bc05d002e005402180cb03a2011c049818100e1027e7a28f470122390a00ac419002a031c02e845d27ce10e40da408d817e5252023c0c700ba3aa402381b4802b02d40e8808300ba009c02180cb2c6a027c043801501661dd4191802f8086031c06c80d5105e1b6c3d4803101d1005602e8027016a020c02a80a103f200540469407005d0286065805d004e01540158180813f02d40418437062e50c422e80b3082603aa04ac0db082e07640514073a9160332027c073009d0216891887a80e701cc6b281bf039602847bf4073809e03d46b281c11cba025472c404f810a013c7ad80a11ebd001e0029667000e01ca038c08700430014010806d819239b202dc67f1ece01b443d404f810a02940388f588013343c063804f0012032c02e8a0b0926505c02d404f8012032c027939d25021b5430580c724d207ec0584009812626d401f860f01961ba4305914311d6520c04f81d100420022058c05d036900d60738035016201c47c240f59d323a5c04a8e9c81cb019c01e40c99e92072c7ee401f816e4e0c02985e10a9214ec00f867f0daa03940a980c90b7d03ce38480bf0921031605b867f018a298436a849081cb014c0a989e52ce5033605b807f019a01e40de80e481e3016c04f804f25021b5436981250b7d033605b86e90abe02fc33f8005019a182a077c4fb143502160428e4c81db024c92340a5814a025472640c5818a285a075c18100a9022e7a58f4701163d1202fc05f0009039e72d8e5701523972030c1dd0282004c03040e582ae159c8c1916c817b01a405e404b83a20082017c04b005d005e00b802e80c30184017405780ae00ba071d413005d027e04f802e8113022401740e1a7de00ba019c033005d037e0a3802e81bb4bfc01740dba7b600ba06cc787005d035eaa2802e81ab511401740d1a82a00ba067d165005d0336328802e8197193c01740c98c8e00ba063c645005d0316344802e817f165c01740bd8d7600ba05bc6b5005d0206347802e80d31a3401740678d1600ba02ec65b005d016ea97802e8087196401740418b4200ba01ec6bd005d008e03480668043010401e8022802b04840e88015001b008400640158d36105c4488015280e50bc05a403d8086010402e4023817a00f4a068bc3016e2e6c687805b1776008c04040bd80562eca05bcb8b02b200f2056d3c9251502ae73388771cdd029e7ba808b1ed9028eaf38758811b00f49ed8169011902665ce8b9e80d301a405f408fa0d63a340529070808302b4057804080974f34a0e804b0b46165c29e80f10baa3f3a042ce4f012a392a039cf491e9601c4721404d80e6013405580a91d3901ce84d8e99016242c2026ce9500e2427a01acf9101563e1a004c0bd1cd9001e0de8181006a55c450d84910da6001c026800903a20262004c04300123b0c7634009801206fc05280730fb23e5487e968321d101ce87c90e72d063e4a026c00714364e74ab88881006a06f4039804d02f217e4042809900864032042c331020d001e50d8881011e39c42488713037a001c04295710d6a2232042c08f14364e74ab881bd000e168c2d081790132028c2b28567010a1f3473a40a3943639bc0518e6a811f06f4003804d0b4605e2039c0b71da100260e6800900e6029c7aa88811ebd01f604780c51fe201f47ff40c5815202547f540c39fb63f640458fe0818346b443d408f9ff63fb4045900c804f07440478027001902fe0338d39076e34b205ed00d01623fb205dc0bb1cd239c40458e6a81730ebc05c40bb81763fc40488ffe817702940588fea8173450c1d640b79d8214bc720400989a60022058c4d5001102be2c08008815b163400440ab899e0022054c4cd0011029e26c8008814b132400440a3898a0022050c4c3001102562608008812312f4004408b8976002203ec4b7001101ee24e800880e71374004407189b60022036c617034d00ae24b802a80d30eec1dc8d2a80cf045460140618d1e493c02289e480b74fec017c027005e00f2006c00d0079015e32786b5272d005e06a80bf002e06d2026c08b00110086a8e8020805301c4050400ba6ee00a42e9800a808715fc004402b804e00aa01fc50b00ce0022015c02b007b046c02640098012015a017c00d0f960292004c03d005e00248a5803f001a00bc01e91f1008500f6a8e8008805f0024a28802f178201cc004869903f2165c04a8d032a7a457493292a300b6360444f889d1ace1eac304807d00d10026030803d005e00249f68dc680c3042c01ec0a5001300243e5806c801350cc34786bb001251c44e3944f28ba50a401784970cb621d44388fcf06d6076407880ad280e02d414f8d44805f01ec9f8807b27fa01ec01e84971a1e029c030915d0f96112432d80ff005e0ee409795b4805f10ac01e915d0f9611240028c212c5200bc1da83410676303c4a28e231c4a546a030d15d00f601849ff8c1680c345740308cef088e01ec3fe805680c3) (ReplayFast.packedGroup 5 0x31c897801925ca21c402e80050196020c02a855f008201e49e481d900ae205c20e954b280a087a001c00d00ba00140018043002200d402a8dfb002b02dc06380cb0abe01e402b8153286e0302008c043001a031c03a92bd075e2262006c0e10106017400280030086032c008800d0176030c0e0808b225a02b4022801b036d003600580c7010600ec02e8005002221c443580010bfa3f6c0e0800d1e8d004604180110006010c02e8f6d1ede02440538e5501660a5c7b44011802a000c02180e1002202ec438800c802b005402e8043000600140708011017621c400580c7010600ec04f81cb1cee39ac734807b008221ac000880706be27844e988b7139a447c02e80050396010c9a580971cc20a0c73140158086000c0708011017618947ec8fdb012202aa008c0830086031c02e91b30026178c96e81fb0022158c05b80c70196016a008c0c700ba010c04191b30bc607ec00992dd006e10fc05980b701960a141a685630071003602e80cb005651740c040078ec2026c05780988007000c02180c700ba032c003801f001a004405f800514360152008c0b70bc64a0424986d50a7600e2006c007016e000c02180c70196003421f8fbb2232004400a853b00b500562b180c48023010c06580f2801b001c02180cb01e60174021800701060054001801f0196009410380fd001a4e3c00580c70022005c0118a0b1f76015404e80890009008e00380b70086017406584930a762c5492280770741005e88c821d0442110c1ff809d14160f5419a8023011d0056024806e8023001c02180cb271e031c02e829d053e004400a821d14160e940424015a3d2023443d401185ee110a003c0070086032c01640078086032c00380e51101001e02e8043019600440248053010e001a008c0430196021c24940038006017491e804301964e3c06381fb036a0ff4203837d1bf637cc70089e91c11000e1fe81fb0086032c063805d0022178c001401187fa100c20383ab10ce038a006c043018e01748a18011080e100ca4583a70019004606380cb008605bc008800f282e03c2008c0c70196010c0b7806709664af436e86d301ae058c9bb400d818e032c021914301a64e3c005805d080e0ff491e837d002244bc00640118086032c9c7805d247a0ff4203837d018e034c8a1800b001e5994006c29d00463822005c043018e032c00b9635012600bc00680d902de019c9209123257a004c06b800b00b20042006c047012600a400b8015008600d405a80930052005c00a805d004e010c06580d9005621c402681c1038a00346b28e490152393a006c1d10302501c006402f812600a400a802f008e)) (q (ReplayFast.packedGroup 4 0x42b285670086031c8a180b70106000c43a93e901b20fdc1fd8a1c800b010405f8001000621d402180c7000a006c25980d10db60372002c043016e0004065805d018e000c00280bf000e002403c964d096200cc06580c7008602dc0008007017e01740018005001201e42df86e30daa010443a87a901b900260ff81f903fa017c9e4801c800f157c009800f2c9a381433f4005816e020c076803103ba1b740098e050b7e01e2000c00310de00040418043018e0174002800701da02cc1ee803b08de3da2003c00310ea21dc02180cb000e02ea002c0830196010c0018877000a02ec43a800781fa0372002c0030086031c02e80b307a200da001c08700d2001c001800d00ba00140058043018e032c01e80170012004400a4017800a020c01d8191031e01d405c80610ace087462a4015807a001c001800d00ba001402a8015001338240e28de4800f01a4021800d01961ba4305805d29164ddc33f8521000e010c02e80c701264b7c8d94007808601740068073135a0024063807f22860014049829d000e012c0364007829e014400e4003801a01740028043018e032c00192e5225e001c00b81f92792018a003c043018e00348a1886b075a44bc972805d000a002c0658081016e4f2404980210c46001c6b24017800600f4008c00d0086) (ReplayFast.packedGroup 0 0x5e80e1000621d406880050082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29620 : (runProg 6 (evenMask 217) (s29620,get4 s29620 0) p29620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h24 h63 h80 h103 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have good : Claims4 f s29620 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2891 u128 128),(R (R Z7456 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z714,Z4027,Z714,Z714⟩,⟨(R u93 Z1490 93),(R Z4940 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2211,(R (R Z6294 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨(R u65 Z130 65),(R (R u124 Z3103 124) u128 128),(R Z7653 u24 24),(R u65 Z130 65)⟩,⟨Z1023,(R Z4174 u14 14),Z1023,Z1023⟩,⟨Z1736,(R Z5098 u14 14),Z1736,Z1736⟩,⟨Z2329,Z6799,Z2329,Z2329⟩⟩,⟨⟨Z328,Z3489,Z7824,Z328⟩,⟨Z1190,Z4400,Z1190,Z1190⟩,⟨Z1862,Z5254,Z1862,Z1862⟩,⟨(R u49 Z2531 49),(R Z6972 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z508,Z3712,Z508,Z508⟩,⟨Z1356,(R Z4751 u14 14),Z1356,Z1356⟩,⟨Z2043,Z5532,Z2043,Z2043⟩,⟨Z2750,Z7345,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2969 u60 60) u62 62),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4068,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1534 93),Z4981,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2240 u111 111),(R Z6446 u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z181,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7692,Z181⟩,⟨(R u29 Z1044 29),Z4220,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),(R Z5123 u14 14),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u45 Z2395 45),Z6835,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z353,Z3540,Z353,Z353⟩,⟨Z1237,Z4471,Z1237,Z1237⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5322 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2579 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z542,Z3760,Z542,Z542⟩,⟨Z1402,(R Z4789 u20 20),Z1402,Z1402⟩,⟨(R u103 Z2064 103),Z5604,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2776,(R (R Z7400 u16 16) u80 80),Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2999,(R Z7530 u128 128),(R u1 Z45 1)⟩,⟨Z923,(R Z4124 u14 14),Z923,Z923⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5008,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u124 Z2271 124),Z6725,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3352,Z7736,(R u65 Z232 65)⟩,⟨Z1122,(R Z4267 u20 20),Z1122,Z1122⟩,⟨Z1824,(R Z5151 u14 14),Z1824,Z1824⟩,⟨(R u49 Z2490 49),Z6857,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z392,Z3613,Z392,Z392⟩,⟨(R u29 Z1255 29),Z4532,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,(R Z5358 u20 20),Z1957,Z1957⟩,⟨(R u113 Z2617 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z568,Z3816,Z568,Z568⟩,⟨(R (R Z1439 u20 20) u60 60),Z4849,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7421 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3042 127),(R Z7611 u128 128),(R u1 Z92 1)⟩,⟨Z967,(R Z4150 u14 14),Z967,Z967⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5068 u14 14),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2297 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z287,Z3417,(R Z7767 u128 128),Z287⟩,⟨Z1147,Z4336,Z1147,Z1147⟩,⟨Z1846,Z5211,Z1846,Z1846⟩,⟨(R u113 Z2514 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z483,Z3645,Z483,Z483⟩,⟨Z1325,Z4651,Z1325,Z1325⟩,⟨(R u103 Z2006 103),Z5432,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u124 Z2672 124),(R Z7271 u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z601,Z3866,Z601,Z601⟩,⟨(R u124 Z1459 124),(R Z4909 u14 14),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2177,Z5807,Z2177,Z2177⟩,⟨(R Z2864 u24 24),(R (R Z7438 u16 16) u80 80),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u49 Z2902 49),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u1 Z15 1)⟩,⟨(R Z720 u80 80),Z4032,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4947 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2218,(R (R Z6306 u16 16) u80 80),Z2218,Z2218⟩⟩,⟨⟨Z148,(R u126 Z3201 126),(R (R Z7666 u24 24) u128 128),Z148⟩,⟨Z1027,Z4194,Z1027,Z1027⟩,⟨Z1752,(R Z5106 u14 14),Z1752,Z1752⟩,⟨(R u109 Z2356 109),Z6809,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3496,(R Z7847 u128 128),(R u103 Z333 103)⟩,⟨Z1197,Z4422,Z1197,Z1197⟩,⟨Z1866,Z5262,Z1866,Z1866⟩,⟨(R u113 Z2551 113),(R Z7008 u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z512,Z3719,Z512,Z512⟩,⟨Z1360,(R Z4757 u14 14),Z1360,Z1360⟩,⟨Z2047,Z5538,Z2047,Z2047⟩,⟨(R Z2759 u62 62),Z7357,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z2976 124),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4079,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z4986,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2244,Z6534,Z2244,Z2244⟩⟩,⟨⟨Z187,Z3319,Z7698,Z187⟩,⟨(R u93 Z1076 93),Z4231,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),(R Z5131 u14 14),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2456,Z6841,Z2456,Z2456⟩⟩,⟨⟨Z366,Z3572,Z366,Z366⟩,⟨Z1241,Z4492,Z1241,Z1241⟩,⟨Z1935,(R Z5335 u20 20),Z1935,Z1935⟩,⟨(R u49 Z2589 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z547,Z3764,Z547,Z547⟩,⟨Z1408,Z4807,Z1408,Z1408⟩,⟨Z2072,Z5639,Z2072,Z2072⟩,⟨Z2783,(R (R Z7404 u16 16) u80 80),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3023 u60 60),Z7547,(R u65 Z65 65)⟩,⟨Z929,(R Z4131 u14 14),Z929,Z929⟩,⟨Z1606,Z5042,Z1606,Z1606⟩,⟨(R u124 Z2276 124),Z6754,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z257,Z3359,Z7742,Z257⟩,⟨Z1131,(R Z4286 u20 20),Z1131,Z1131⟩,⟨Z1828,(R Z5159 u14 14),Z1828,Z1828⟩,⟨(R u49 Z2496 49),Z6863,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z402,Z3617,Z402,Z402⟩,⟨(R u93 Z1287 93),Z4562,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1963,(R Z5368 u20 20),Z1963,Z1963⟩,⟨(R Z2651 u20 20),(R (R Z7194 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z575,Z3830,Z575,Z575⟩,⟨(R u124 Z1443 124),Z4859,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2156,Z5718,Z2156,Z2156⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3082 124),(R Z7633 u24 24),(R u1 Z102 1)⟩,⟨Z983,(R Z4155 u14 14),Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5078 u14 14) u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2304 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z291,Z3428,(R Z7775 u128 128),Z291⟩,⟨Z1167,Z4352,Z1167,Z1167⟩,⟨Z1850,Z5218,Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z491,Z3671,Z491,Z491⟩,⟨Z1341,Z4659,Z1341,Z1341⟩,⟨(R u103 Z2013 103),Z5458,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2681,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z611,Z3976,Z611,Z611⟩,⟨(R u29 Z1471 29),(R Z4915 u14 14),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2182,(R Z6026 u128 128),Z2182,Z2182⟩,⟨Z2869,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2928 113),(R (R Z7465 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z745 u16 16),(R Z4050 u14 14),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),Z4957,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2225,(R (R Z6338 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨(R Z164 u20 20),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7670 u24 24),(R Z164 u20 20)⟩,⟨Z1031,Z4207,Z1031,Z1031⟩,⟨Z1759,(R Z5111 u14 14),Z1759,Z1759⟩,⟨(R u109 Z2360 109),(R Z6822 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z340,Z3503,Z340,Z340⟩,⟨Z1229,Z4444,Z1229,Z1229⟩,⟨Z1870,Z5273,Z1870,Z1870⟩,⟨(R u113 Z2555 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z522,Z3729,Z522,Z522⟩,⟨Z1370,(R Z4763 u14 14),Z1370,Z1370⟩,⟨(R Z2053 u39 39),Z5573,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2764,Z7371,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R u124 Z2984 124) 126),(R Z7502 u24 24),(R u1 Z37 1)⟩,⟨Z900,Z4095,Z900,Z900⟩,⟨(R u29 Z1565 29),Z4996,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2253,(R Z6599 u128 128),Z2253,Z2253⟩⟩,⟨⟨Z191,Z3324,Z7706,Z191⟩,⟨Z1091,Z4238,Z1091,Z1091⟩,⟨(R u103 Z1810 103),(R Z5138 u14 14),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2460 u16 16),(R Z6847 u128 128),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3581,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1246,Z4500,Z1246,Z1246⟩,⟨Z1943,(R Z5345 u20 20),Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R Z7095 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z559,Z3793,Z559,Z559⟩,⟨Z1412,Z4827,Z1412,Z1412⟩,⟨(R u45 Z2084 45),Z5666,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2810 u39 39),(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R u124 Z3030 124) 127),Z7589,(R u65 Z69 65)⟩,⟨Z933,(R Z4139 u14 14),Z933,Z933⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5059 u14 14),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2281,Z6761,Z2281,Z2281⟩⟩,⟨⟨Z270,Z3382,Z7748,Z270⟩,⟨Z1135,(R Z4294 u20 20),Z1135,Z1135⟩,⟨Z1832,(R Z5173 u14 14),Z1832,Z1832⟩,⟨(R u49 Z2505 49),Z6869,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3632,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z4595,Z1307,Z1307⟩,⟨Z1969,(R Z5377 u20 20),Z1969,Z1969⟩,⟨Z2661,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z585,Z3847,Z585,Z585⟩,⟨(R u124 Z1448 124),Z4885,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2164,Z5733,Z2164,Z2164⟩,⟨Z2843,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3092 124),(R Z7637 u24 24),(R u65 Z116 65)⟩,⟨Z988,(R Z4164 u14 14),Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5088 u14 14),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2312 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z296,Z3439,Z7788,Z296⟩,⟨Z1177,Z4376,Z1177,Z1177⟩,⟨Z1854,Z5231,Z1854,Z1854⟩,⟨(R u49 Z2523 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z498,Z3677,Z498,Z498⟩,⟨Z1347,Z4679,Z1347,Z1347⟩,⟨(R (R u103 Z2024 103) u111 111),Z5509,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u113 Z2713 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z615,(R Z3986 u20 20),Z615,Z615⟩,⟨(R u29 Z1476 29),Z4924,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2187,(R (R Z6110 u16 16) u80 80),Z2187,Z2187⟩,⟨Z2876,(R (R Z7447 u16 16) u80 80),Z2876,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2942 u125 125),(R (R Z7471 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z767,Z4055,Z767,Z767⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4970,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2235,(R (R (R Z6345 u16 16) u80 80) u128 128),Z2235,Z2235⟩⟩,⟨⟨Z172,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7688,Z172⟩,⟨Z1036,Z4212,Z1036,Z1036⟩,⟨Z1763,(R Z5118 u14 14),Z1763,Z1763⟩,⟨(R u109 Z2364 109),Z6831,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3531,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1233,Z4451,Z1233,Z1233⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5298,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2575,(R (R Z7069 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z533,Z3741,Z533,Z533⟩,⟨Z1388,Z4773,Z1388,Z1388⟩,⟨(R u103 Z2059 103),Z5594,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2772,Z7379,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z2988 124),Z7522,(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z4107,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),Z5003,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2267 u60 60),(R Z6706 u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3333,(R Z7717 u128 128),(R u1 Z195 1)⟩,⟨Z1114,(R Z4258 u20 20),Z1114,Z1114⟩,⟨Z1820,(R Z5143 u14 14),Z1820,Z1820⟩,⟨(R (R Z2483 u80 80) u111 111),Z6853,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z385,Z3591,Z385,Z385⟩,⟨Z1250,Z4526,Z1250,Z1250⟩,⟨Z1949,(R Z5352 u20 20),Z1949,Z1949⟩,⟨(R u113 Z2613 113),(R Z7144 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z563,Z3800,Z563,Z563⟩,⟨Z1419,Z4838,Z1419,Z1419⟩,⟨(R u109 Z2116 109),Z5693,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2819 103),(R (R Z7414 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3034 124),(R Z7596 u128 128),Z88⟩,⟨(R Z958 u20 20),(R Z4145 u14 14),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1653 u80 80),(R Z5063 u14 14),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u124 Z2285 124),Z6770,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z282,Z3395,(R Z7753 u128 128),Z282⟩,⟨Z1142,(R Z4300 u20 20),Z1142,Z1142⟩,⟨Z1836,(R Z5183 u14 14),Z1836,Z1836⟩,⟨(R u113 Z2510 113),(R Z6882 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z455,Z3639,Z455,Z455⟩,⟨Z1318,Z4606,Z1318,Z1318⟩,⟨Z1973,(R Z5403 u20 20),Z1973,Z1973⟩,⟨Z2667,Z7257,Z2667,Z2667⟩⟩,⟨⟨Z594,Z3855,Z594,Z594⟩,⟨(R u124 Z1454 124),(R (R Z4905 u14 14) u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2171,Z5757,Z2171,Z2171⟩,⟨Z2851,(R (R Z7434 u16 16) u80 80),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u124 Z3099 124) u128 128),(R Z7644 u24 24),(R u65 Z126 65)⟩,⟨Z1019,(R Z4170 u14 14),Z1019,Z1019⟩,⟨Z1723,(R Z5093 u14 14),Z1723,Z1723⟩,⟨(R u109 Z2322 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z300,Z3464,Z7798,Z300⟩,⟨Z1181,Z4382,Z1181,Z1181⟩,⟨Z1858,Z5247,Z1858,Z1858⟩,⟨(R u49 Z2527 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z503,Z3691,Z503,Z503⟩,⟨Z1352,Z4738,Z1352,Z1352⟩,⟨(R (R u103 Z2029 103) u111 111),Z5515,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2731 u125 125),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4012,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z4931,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2198,(R Z6231 u128 128),Z2198,Z2198⟩,⟨Z2885,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2885,Z2885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2892 u128 128),(R (R Z7457 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z715,Z4028,Z715,Z715⟩,⟨(R u93 Z1491 93),(R Z4941 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2212,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z139,(R (R u124 Z3104 124) u128 128),(R Z7657 u24 24),Z139⟩,⟨Z1024,(R Z4175 u14 14),Z1024,Z1024⟩,⟨Z1737,(R Z5102 u14 14),Z1737,Z1737⟩,⟨(R u45 Z2330 45),Z6801,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z329,Z3491,(R Z7826 u128 128),Z329⟩,⟨Z1193,Z4402,Z1193,Z1193⟩,⟨Z1863,Z5258,Z1863,Z1863⟩,⟨(R u49 Z2532 49),(R Z6975 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z509,Z3715,Z509,Z509⟩,⟨Z1357,(R Z4754 u14 14),Z1357,Z1357⟩,⟨Z2044,Z5533,Z2044,Z2044⟩,⟨Z2753,(R Z7352 u128 128),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2970 u60 60),(R (R Z7481 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4072,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4982,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2241 u111 111),(R Z6449 u24 24),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z182,Z3284,Z7693,Z182⟩,⟨(R u29 Z1056 29),Z4226,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,(R Z5127 u14 14),Z1789,Z1789⟩,⟨Z2435,(R Z6838 u128 128),Z2435,Z2435⟩⟩,⟨⟨Z354,Z3542,Z354,Z354⟩,⟨Z1238,Z4472,Z1238,Z1238⟩,⟨Z1924,(R Z5327 u20 20),Z1924,Z1924⟩,⟨(R u49 Z2586 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z543,Z3761,Z543,Z543⟩,⟨Z1403,(R Z4790 u20 20),Z1403,Z1403⟩,⟨(R u103 Z2065 103),Z5611,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u126 Z2777 126),(R (R Z7401 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3019,Z7532,(R u65 Z62 65)⟩,⟨Z925,(R (R Z4126 u14 14) u20 20),Z925,Z925⟩,⟨(R u93 Z1593 93),Z5012,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2272,(R (R Z6749 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R u65 Z233 65),Z3353,Z7738,(R u65 Z233 65)⟩,⟨Z1125,(R Z4270 u20 20),Z1125,Z1125⟩,⟨Z1825,(R Z5152 u14 14),Z1825,Z1825⟩,⟨(R u49 Z2491 49),Z6858,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z395,Z3614,Z395,Z395⟩,⟨(R u29 Z1261 29),Z4534,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1960,(R Z5359 u20 20),Z1960,Z1960⟩,⟨Z2628,(R (R Z7191 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z569,Z3818,Z569,Z569⟩,⟨Z1440,Z4850,Z1440,Z1440⟩,⟨Z2150,Z5711,Z2150,Z2150⟩,⟨(R u103 Z2829 103),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u127 Z3044 127),Z7613,(R u1 Z99 1)⟩,⟨Z970,(R Z4151 u14 14),Z970,Z970⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5069 u14 14),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2298 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z288,Z3422,Z7769,Z288⟩,⟨Z1148,Z4347,Z1148,Z1148⟩,⟨Z1847,Z5213,Z1847,Z1847⟩,⟨(R u113 Z2515 113),(R Z6931 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z486,Z3647,Z486,Z486⟩,⟨Z1327,Z4652,Z1327,Z1327⟩,⟨(R u103 Z2007 103),Z5438,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2673,(R Z7277 u128 128),Z2673,Z2673⟩⟩,⟨⟨Z605,Z3868,Z605,Z605⟩,⟨(R u29 Z1468 29),(R Z4910 u14 14),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2178,Z5839,Z2178,Z2178⟩,⟨(R Z2865 u24 24),(R (R Z7439 u16 16) u80 80),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2916,(R (R Z7461 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z721 u80 80),Z4034,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,Z4953,Z1500,Z1500⟩,⟨Z2219,(R (R Z6310 u16 16) u80 80),Z2219,Z2219⟩⟩,⟨⟨Z159,(R u126 Z3202 126),(R Z7667 u24 24),Z159⟩,⟨Z1028,Z4200,Z1028,Z1028⟩,⟨Z1753,(R Z5108 u14 14),Z1753,Z1753⟩,⟨(R u109 Z2357 109),(R Z6817 u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z334,Z3498,Z334,Z334⟩,⟨Z1198,Z4426,Z1198,Z1198⟩,⟨Z1867,Z5264,Z1867,Z1867⟩,⟨(R u113 Z2552 113),Z7009,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z515,Z3722,Z515,Z515⟩,⟨Z1362,(R Z4759 u14 14),Z1362,Z1362⟩,⟨Z2048,Z5547,Z2048,Z2048⟩,⟨(R Z2760 u62 62),(R Z7361 u128 128),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z2978 126),(R (R Z7486 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4080,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z4987,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2246,Z6541,Z2246,Z2246⟩⟩,⟨⟨Z188,Z3320,Z7700,Z188⟩,⟨(R u93 Z1077 93),Z4232,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),(R Z5132 u14 14),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2457 u16 16),Z6842,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3574,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1243,Z4494,Z1243,Z1243⟩,⟨Z1936,(R Z5340 u20 20),Z1936,Z1936⟩,⟨(R u49 Z2590 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z548,Z3765,Z548,Z548⟩,⟨Z1409,Z4813,Z1409,Z1409⟩,⟨Z2073,Z5654,Z2073,Z2073⟩,⟨Z2787,(R (R Z7405 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 (R u124 Z3026 124) 127),Z7548,(R u65 Z66 65)⟩,⟨Z930,(R Z4134 u14 14),Z930,Z930⟩,⟨(R (R Z1627 u16 16) u24 24),Z5043,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2277,Z6755,Z2277,Z2277⟩⟩,⟨⟨Z260,Z3373,Z7743,Z260⟩,⟨Z1132,(R Z4288 u20 20),Z1132,Z1132⟩,⟨Z1829,(R Z5160 u14 14),Z1829,Z1829⟩,⟨(R u49 Z2497 49),Z6864,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3618,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1292 93),Z4564,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,(R Z5373 u20 20),Z1966,Z1966⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7196 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z579,Z3841,Z579,Z579⟩,⟨Z1444,Z4863,Z1444,Z1444⟩,⟨Z2157,Z5719,Z2157,Z2157⟩,⟨Z2840,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3086 124),(R Z7634 u24 24),(R u1 Z103 1)⟩,⟨Z984,(R Z4156 u14 14),Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5081 u14 14) u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2305 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z293,Z3430,Z7777,Z293⟩,⟨(R Z1169 u24 24),Z4370,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1851,Z5222,Z1851,Z1851⟩,⟨(R u113 Z2519 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z492,Z3672,Z492,Z492⟩,⟨Z1343,Z4660,Z1343,Z1343⟩,⟨(R u103 Z2016 103),Z5489,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2682 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z612 u80 80),(R Z3978 u14 14),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1472 29),(R Z4916 u14 14),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2183,(R (R Z6042 u16 16) u80 80),Z2183,Z2183⟩,⟨Z2870,(R (R Z7444 u16 16) u80 80),Z2870,Z2870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2933 113),(R (R Z7466 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),(R Z4051 u14 14),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),Z4966,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2229,(R (R Z6341 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨(R Z165 u20 20),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7672 u24 24) u128 128),(R Z165 u20 20)⟩,⟨Z1032,Z4208,Z1032,Z1032⟩,⟨Z1760,(R Z5115 u14 14),Z1760,Z1760⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6828 u24 24) u128 128),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u103 Z341 103),Z3505,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1230,Z4446,Z1230,Z1230⟩,⟨Z1871,Z5279,Z1871,Z1871⟩,⟨(R u113 Z2556 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z524,Z3733,Z524,Z524⟩,⟨Z1374,(R Z4764 u14 14),Z1374,Z1374⟩,⟨(R Z2055 u39 39),Z5589,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u126 Z2768 126),Z7372,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R u124 Z2985 124) 126),(R Z7503 u24 24),(R u1 Z38 1)⟩,⟨Z901,Z4096,Z901,Z901⟩,⟨(R u29 Z1567 29),Z4997,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2255,(R Z6626 u128 128),Z2255,Z2255⟩⟩,⟨⟨Z192,Z3325,(R Z7711 u128 128),Z192⟩,⟨Z1095,Z4239,Z1095,Z1095⟩,⟨Z1815,(R Z5139 u14 14),Z1815,Z1815⟩,⟨(R Z2461 u16 16),Z6848,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z380,Z3582,Z380,Z380⟩,⟨Z1247,Z4515,Z1247,Z1247⟩,⟨Z1945,(R Z5346 u20 20),Z1945,Z1945⟩,⟨(R u113 Z2604 113),(R Z7107 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z560,Z3794,Z560,Z560⟩,⟨Z1413,Z4829,Z1413,Z1413⟩,⟨(R u45 Z2089 45),Z5668,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u127 Z2815 127),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R u124 Z3031 124) 127),Z7590,(R u65 Z70 65)⟩,⟨Z934,(R Z4142 u14 14),Z934,Z934⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5060 u14 14),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u124 Z2282 124),(R Z6763 u128 128),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z275,Z3385,Z7749,Z275⟩,⟨Z1136,(R Z4295 u20 20),Z1136,Z1136⟩,⟨Z1833,(R Z5174 u14 14),Z1833,Z1833⟩,⟨(R u113 Z2506 113),Z6875,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3633,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1309,Z4599,Z1309,Z1309⟩,⟨Z1970,(R Z5378 u20 20),Z1970,Z1970⟩,⟨(R u124 Z2662 124),Z7240,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z588 u16 16),Z3849,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1449 124),Z4889,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2165,Z5738,Z2165,Z2165⟩,⟨Z2845,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3093 124),(R Z7638 u24 24),(R u65 Z117 65)⟩,⟨Z1016,(R Z4167 u14 14),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5089 u14 14),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2314 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z297,Z3460,(R Z7790 u128 128),Z297⟩,⟨Z1178,Z4378,Z1178,Z1178⟩,⟨Z1855,Z5236,Z1855,Z1855⟩,⟨(R u49 Z2524 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z499,Z3679,Z499,Z499⟩,⟨Z1348,Z4680,Z1348,Z1348⟩,⟨(R (R u103 Z2025 103) u111 111),Z5510,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u113 Z2714 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4004,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),Z4926,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2188,(R (R Z6174 u16 16) u80 80),Z2188,Z2188⟩,⟨Z2878,(R (R Z7448 u16 16) u80 80),Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2946,(R (R Z7472 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),Z4056,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z4973,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2236 u111 111),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z174,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7689,Z174⟩,⟨Z1037,Z4214,Z1037,Z1037⟩,⟨Z1765,(R Z5120 u14 14),Z1765,Z1765⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6832,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u103 Z345 103),Z3533,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1234,Z4452,Z1234,Z1234⟩,⟨(R u109 Z1905 109),Z5299,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z536,Z3756,Z536,Z536⟩,⟨Z1389,Z4775,Z1389,Z1389⟩,⟨(R u103 Z2060 103),Z5599,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2773,(R Z7382 u128 128),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z2989 126),Z7524,(R u1 Z42 1)⟩,⟨(R Z907 u20 20),Z4108,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5005,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2268 u60 60),(R (R Z6716 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3335,Z7733,(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),(R Z4260 u20 20),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1821,(R Z5144 u14 14),Z1821,Z1821⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z6854,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z386,Z3593,Z386,Z386⟩,⟨Z1251,Z4527,Z1251,Z1251⟩,⟨Z1951,(R Z5353 u20 20),Z1951,Z1951⟩,⟨(R u113 Z2614 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z564,Z3801,Z564,Z564⟩,⟨Z1425,Z4840,Z1425,Z1425⟩,⟨(R u109 Z2121 109),Z5694,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R Z7415 u16 16) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3035 124),Z7600,(R u1 Z89 1)⟩,⟨(R Z959 u20 20),(R Z4146 u14 14),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1654 u128 128),(R Z5064 u14 14),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u124 Z2287 124),Z6771,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z284,Z3399,Z7760,Z284⟩,⟨Z1143,Z4314,Z1143,Z1143⟩,⟨Z1837,(R Z5202 u20 20),Z1837,Z1837⟩,⟨(R u113 Z2511 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,⟨Z1321,Z4607,Z1321,Z1321⟩,⟨Z1974,(R Z5408 u20 20),Z1974,Z1974⟩,⟨(R u124 Z2668 124),Z7259,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z595,Z3856,Z595,Z595⟩,⟨(R u124 Z1455 124),(R Z4906 u14 14),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2173,Z5770,Z2173,Z2173⟩,⟨Z2852,(R (R Z7435 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u124 Z3100 124) u128 128),(R Z7645 u24 24),(R u65 Z127 65)⟩,⟨Z1020,(R Z4171 u14 14),Z1020,Z1020⟩,⟨Z1733,(R Z5095 u14 14),Z1733,Z1733⟩,⟨(R u109 Z2324 109),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z308,Z3465,Z7800,Z308⟩,⟨Z1182,Z4386,Z1182,Z1182⟩,⟨Z1859,Z5248,Z1859,Z1859⟩,⟨(R u49 Z2528 49),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z504,Z3707,Z504,Z504⟩,⟨Z1353,Z4740,Z1353,Z1353⟩,⟨Z2030,Z5517,Z2030,Z2030⟩,⟨Z2734,(R Z7333 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4015,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z4932,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2199,(R (R Z6234 u16 16) u80 80),Z2199,Z2199⟩,⟨(R Z2887 u128 128),(R (R Z7453 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2893,(R (R Z7458 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z718 u80 80),Z4030,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R Z4942 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2214,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2214,Z2214⟩⟩,⟨⟨Z141,(R u45 (R u29 Z3124 29) 45),(R (R Z7659 u24 24) u128 128),Z141⟩,⟨Z1025,(R Z4176 u14 14),Z1025,Z1025⟩,⟨Z1749,(R Z5103 u14 14),Z1749,Z1749⟩,⟨(R u45 Z2331 45),Z6802,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3493,Z7827,(R u103 Z330 103)⟩,⟨Z1195,Z4403,Z1195,Z1195⟩,⟨Z1864,Z5259,Z1864,Z1864⟩,⟨(R u113 Z2549 113),(R (R Z6981 u24 24) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z510,Z3716,Z510,Z510⟩,⟨Z1358,(R Z4755 u14 14),Z1358,Z1358⟩,⟨Z2045,Z5535,Z2045,Z2045⟩,⟨Z2757,Z7354,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2972 u60 60) u62 62),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4075,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4984,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2242,(R Z6451 u24 24),Z2242,Z2242⟩⟩,⟨⟨Z184,Z3317,(R Z7696 u128 128),Z184⟩,⟨(R u29 Z1057 29),Z4227,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1791 u39 39),(R Z5128 u14 14),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2443,Z6839,Z2443,Z2443⟩⟩,⟨⟨Z357,Z3564,Z357,Z357⟩,⟨Z1239,Z4487,Z1239,Z1239⟩,⟨Z1925,(R Z5328 u20 20),Z1925,Z1925⟩,⟨(R u49 Z2587 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z544,Z3762,Z544,Z544⟩,⟨Z1406,(R Z4794 u20 20),Z1406,Z1406⟩,⟨(R u103 Z2066 103),Z5619,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u126 Z2778 126),(R (R Z7402 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3020 u60 60) u63 63),Z7534,(R u65 Z63 65)⟩,⟨Z926,(R (R Z4127 u14 14) u20 20),Z926,Z926⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5023,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u124 Z2274 124),Z6750,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z244,Z3355,(R Z7740 u128 128),Z244⟩,⟨Z1127,(R Z4274 u20 20),Z1127,Z1127⟩,⟨Z1826,(R Z5153 u14 14),Z1826,Z1826⟩,⟨(R u49 Z2492 49),Z6860,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z398,Z3615,Z398,Z398⟩,⟨(R u93 Z1281 93),Z4535,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1961,(R Z5363 u20 20),Z1961,Z1961⟩,⟨(R Z2649 u60 60),(R (R Z7192 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z573,Z3823,Z573,Z573⟩,⟨Z1441,Z4852,Z1441,Z1441⟩,⟨Z2151,Z5712,Z2151,Z2151⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3080 124),Z7614,(R u1 Z100 1)⟩,⟨Z971,(R Z4152 u14 14),Z971,Z971⟩,⟨Z1659,(R (R Z5075 u14 14) u20 20),Z1659,Z1659⟩,⟨(R u45 Z2300 45),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z289,Z3424,Z7770,Z289⟩,⟨Z1165,Z4350,Z1165,Z1165⟩,⟨Z1848,Z5215,Z1848,Z1848⟩,⟨(R u113 Z2516 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z488,Z3649,Z488,Z488⟩,⟨Z1330,Z4655,Z1330,Z1330⟩,⟨(R u103 Z2009 103),Z5450,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2674 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z606,Z3875,Z606,Z606⟩,⟨(R u29 Z1469 29),(R Z4911 u14 14),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2179,(R (R Z5970 u16 16) u80 80),Z2179,Z2179⟩,⟨(R Z2866 u24 24),(R (R Z7441 u16 16) u80 80),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2921 113),(R (R Z7462 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z722,Z4035,Z722,Z722⟩,⟨(R u29 Z1501 29),Z4955,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2223,(R (R Z6311 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨(R Z162 u20 20),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7668 u24 24),(R Z162 u20 20)⟩,⟨Z1029,Z4202,Z1029,Z1029⟩,⟨Z1756,(R Z5109 u14 14),Z1756,Z1756⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6818 u24 24),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u103 Z335 103),Z3500,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1199,Z4428,Z1199,Z1199⟩,⟨Z1868,Z5268,Z1868,Z1868⟩,⟨(R u113 Z2553 113),(R Z7021 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z518,Z3724,Z518,Z518⟩,⟨Z1368,(R Z4761 u14 14),Z1368,Z1368⟩,⟨Z2049,Z5552,Z2049,Z2049⟩,⟨(R u126 Z2762 126),(R Z7369 u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z2979 126),(R (R (R Z7487 u16 16) u80 80) u128 128),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4088,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z4991,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2247,Z6542,Z2247,Z2247⟩⟩,⟨⟨Z189,Z3321,(R Z7704 u128 128),Z189⟩,⟨(R u93 Z1082 93),Z4234,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),(R Z5133 u14 14),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2458 u16 16),Z6843,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3575,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1244,Z4495,Z1244,Z1244⟩,⟨Z1937,(R Z5341 u20 20),Z1937,Z1937⟩,⟨(R u49 Z2591 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z551,Z3767,Z551,Z551⟩,⟨Z1410,Z4814,Z1410,Z1410⟩,⟨Z2082,Z5657,Z2082,Z2082⟩,⟨Z2791,(R (R Z7406 u16 16) u80 80),Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3028 124),(R Z7551 u128 128),(R u65 Z67 65)⟩,⟨Z931,(R Z4135 u14 14),Z931,Z931⟩,⟨(R Z1629 u16 16),(R (R Z5057 u14 14) u20 20),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u124 Z2278 124),Z6756,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z263,Z3375,Z7745,Z263⟩,⟨Z1133,(R Z4290 u20 20),Z1133,Z1133⟩,⟨Z1830,(R Z5161 u14 14),Z1830,Z1830⟩,⟨(R u49 Z2499 49),Z6866,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3619,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z4568,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,(R Z5375 u20 20),Z1967,Z1967⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7199 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z580,Z3842,Z580,Z580⟩,⟨Z1445,Z4864,Z1445,Z1445⟩,⟨Z2158,Z5721,Z2158,Z2158⟩,⟨Z2841,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3087 124),(R Z7635 u24 24),(R u1 Z104 1)⟩,⟨Z985,(R Z4162 u14 14),Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5083 u14 14) u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2306 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z294,Z3434,Z7779,Z294⟩,⟨(R Z1172 u24 24),Z4372,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1852,Z5224,Z1852,Z1852⟩,⟨(R u113 Z2521 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z496,Z3674,Z496,Z496⟩,⟨Z1344,Z4675,Z1344,Z1344⟩,⟨(R u103 Z2019 103),Z5494,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2705,(R (R Z7297 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R Z613 u80 80),(R Z3979 u14 14),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1474 29),(R Z4917 u14 14),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2185,(R Z6055 u24 24),Z2185,Z2185⟩,⟨Z2872,(R (R Z7445 u16 16) u80 80),Z2872,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2934 113),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z22 65)⟩,⟨(R Z747 u16 16),(R Z4052 u14 14),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z4968,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2230,(R (R Z6342 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨(R Z166 u20 20),(R u126 (R Z3209 u125 125) 126),(R (R Z7686 u24 24) u128 128),(R Z166 u20 20)⟩,⟨Z1033,Z4210,Z1033,Z1033⟩,⟨Z1761,(R Z5116 u14 14),Z1761,Z1761⟩,⟨(R u109 Z2362 109),Z6829,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3506,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1231,Z4448,Z1231,Z1231⟩,⟨(R u45 Z1879 45),Z5281,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2557 113),(R Z7056 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z525,Z3735,Z525,Z525⟩,⟨Z1380,(R Z4768 u20 20),Z1380,Z1380⟩,⟨(R u103 Z2057 103),Z5591,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z2769 126),(R Z7376 u128 128),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z2986 124),(R Z7505 u24 24),(R u1 Z39 1)⟩,⟨(R Z904 u20 20),Z4100,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1580 93),Z4998,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2260,(R Z6650 u128 128),Z2260,Z2260⟩⟩,⟨⟨Z193,Z3327,Z7713,Z193⟩,⟨Z1102,Z4240,Z1102,Z1102⟩,⟨Z1818,(R Z5141 u14 14),Z1818,Z1818⟩,⟨Z2472,Z6849,Z2472,Z2472⟩⟩,⟨⟨Z382,Z3585,Z382,Z382⟩,⟨Z1248,Z4519,Z1248,Z1248⟩,⟨Z1946,(R Z5347 u20 20),Z1946,Z1946⟩,⟨(R u113 Z2605 113),(R Z7116 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z561,Z3797,Z561,Z561⟩,⟨Z1414,Z4832,Z1414,Z1414⟩,⟨(R u109 Z2110 109),Z5674,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2816 103),(R (R Z7412 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R u124 Z3032 124) 127),Z7592,(R u65 Z71 65)⟩,⟨Z936,(R Z4143 u14 14),Z936,Z936⟩,⟨Z1637,(R Z5061 u14 14),Z1637,Z1637⟩,⟨Z2283,(R (R Z6764 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z276,Z3392,Z7750,Z276⟩,⟨Z1137,(R Z4296 u20 20),Z1137,Z1137⟩,⟨Z1834,(R Z5178 u14 14),Z1834,Z1834⟩,⟨(R u113 Z2508 113),Z6878,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3635,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z4600,Z1315,Z1315⟩,⟨Z1971,(R Z5385 u20 20),Z1971,Z1971⟩,⟨(R u124 Z2663 124),Z7249,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z590 u16 16),Z3852,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1450,Z4890,Z1450,Z1450⟩,⟨Z2166,Z5739,Z2166,Z2166⟩,⟨Z2846,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3094 124),(R Z7639 u24 24),(R u65 Z118 65)⟩,⟨Z1017,(R Z4168 u14 14),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5090 u14 14),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2315 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z298,Z3462,(R Z7795 u128 128),Z298⟩,⟨Z1179,Z4379,Z1179,Z1179⟩,⟨Z1856,Z5241,Z1856,Z1856⟩,⟨(R u49 Z2525 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z500,Z3689,Z500,Z500⟩,⟨Z1349,(R Z4733 u14 14),Z1349,Z1349⟩,⟨(R (R u103 Z2027 103) u111 111),Z5512,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u113 Z2719 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4006,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1483 29),Z4928,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2189,(R Z6229 u128 128),Z2189,Z2189⟩,⟨Z2879,(R (R Z7450 u16 16) u80 80),Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2956,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u65 Z26 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4058 u20 20),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1532 93),Z4975,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2237 u111 111),(R (R (R Z6347 u16 16) u80 80) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z175,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7690,Z175⟩,⟨Z1039,Z4218,Z1039,Z1039⟩,⟨Z1774,(R Z5121 u14 14),Z1774,Z1774⟩,⟨(R u45 Z2383 45),Z6833,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3534,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1235,Z4454,Z1235,Z1235⟩,⟨(R u109 Z1906 109),(R Z5314 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z539,Z3758,Z539,Z539⟩,⟨Z1391,(R Z4787 u20 20),Z1391,Z1391⟩,⟨(R u103 Z2061 103),Z5601,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u126 Z2774 126),(R (R Z7398 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z2990 126),Z7526,(R u1 Z43 1)⟩,⟨Z908,(R Z4122 u14 14),Z908,Z908⟩,⟨(R u93 Z1590 93),Z5006,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2269,Z6721,Z2269,Z2269⟩⟩,⟨⟨(R u65 Z226 65),Z3339,Z7734,(R u65 Z226 65)⟩,⟨(R Z1117 u24 24),(R Z4262 u20 20),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1822,(R Z5148 u14 14),Z1822,Z1822⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z6855 u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z389,Z3594,Z389,Z389⟩,⟨Z1252,Z4528,Z1252,Z1252⟩,⟨Z1954,(R Z5354 u20 20),Z1954,Z1954⟩,⟨(R u113 Z2615 113),Z7180,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,⟨(R (R Z1437 u20 20) u60 60),Z4843,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2122 109),Z5698,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z2822 127),(R (R Z7416 u16 16) u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3037 127),(R Z7604 u128 128),(R u1 Z90 1)⟩,⟨(R Z960 u20 20),(R Z4147 u14 14),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5066 u14 14),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u124 Z2288 124),Z6773,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z285,Z3413,(R Z7762 u128 128),Z285⟩,⟨Z1144,Z4318,Z1144,Z1144⟩,⟨Z1838,(R Z5203 u20 20),Z1838,Z1838⟩,⟨(R u113 Z2512 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z463,Z3642,Z463,Z463⟩,⟨Z1322,Z4608,Z1322,Z1322⟩,⟨Z1976,Z5418,Z1976,Z1976⟩,⟨(R u124 Z2669 124),(R Z7264 u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z599,Z3857,Z599,Z599⟩,⟨(R u124 Z1457 124),(R Z4907 u14 14),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2175,Z5798,Z2175,Z2175⟩,⟨Z2854,(R (R Z7436 u16 16) u80 80),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u124 Z3101 124) u128 128),(R Z7649 u24 24),(R u65 Z128 65)⟩,⟨Z1021,(R Z4172 u14 14),Z1021,Z1021⟩,⟨Z1734,(R Z5096 u14 14),Z1734,Z1734⟩,⟨(R u109 Z2326 109),Z6796,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z314,Z3467,(R Z7802 u128 128),Z314⟩,⟨Z1183,Z4394,Z1183,Z1183⟩,⟨Z1860,Z5249,Z1860,Z1860⟩,⟨(R u49 Z2529 49),(R Z6958 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z506,Z3708,Z506,Z506⟩,⟨Z1354,Z4741,Z1354,Z1354⟩,⟨Z2041,Z5521,Z2041,Z2041⟩,⟨Z2737,(R (R Z7342 u24 24) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4022,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z4933,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2209,(R (R Z6235 u16 16) u80 80),Z2209,Z2209⟩,⟨(R Z2888 u128 128),(R (R Z7454 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u49 Z2895 49),(R (R Z7459 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z719 u80 80),Z4031,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R Z4946 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2217,(R (R (R Z6303 u16 16) u24 24) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z146,(R u45 (R u29 Z3125 29) 45),(R Z7660 u24 24),Z146⟩,⟨Z1026,(R Z4190 u20 20),Z1026,Z1026⟩,⟨Z1750,(R Z5104 u14 14),Z1750,Z1750⟩,⟨(R u45 Z2334 45),(R Z6805 u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z332,Z3495,(R Z7831 u128 128),Z332⟩,⟨Z1196,Z4406,Z1196,Z1196⟩,⟨Z1865,Z5261,Z1865,Z1865⟩,⟨(R u113 Z2550 113),Z7002,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z511,Z3718,Z511,Z511⟩,⟨Z1359,(R Z4756 u14 14),Z1359,Z1359⟩,⟨Z2046,Z5536,Z2046,Z2046⟩,⟨(R Z2758 u62 62),Z7356,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R u124 Z2973 124) 126),(R (R Z7484 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4076,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z4985,Z1553,Z1553⟩,⟨Z2243,(R (R Z6490 u24 24) u128 128),Z2243,Z2243⟩⟩,⟨⟨Z185,Z3318,Z7697,Z185⟩,⟨(R u93 Z1070 93),Z4230,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),(R Z5129 u14 14),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2452,Z6840,Z2452,Z2452⟩⟩,⟨⟨Z360,Z3568,Z360,Z360⟩,⟨Z1240,Z4488,Z1240,Z1240⟩,⟨Z1931,(R Z5334 u20 20),Z1931,Z1931⟩,⟨(R u49 Z2588 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z545,Z3763,Z545,Z545⟩,⟨Z1407,Z4800,Z1407,Z1407⟩,⟨Z2068,Z5621,Z2068,Z2068⟩,⟨(R u126 Z2780 126),(R (R Z7403 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3021 u60 60) u63 63),(R Z7538 u128 128),(R u65 Z64 65)⟩,⟨Z927,(R Z4130 u14 14),Z927,Z927⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5025,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2275,Z6753,Z2275,Z2275⟩⟩,⟨⟨Z247,Z3357,Z7741,Z247⟩,⟨Z1128,(R Z4275 u20 20),Z1128,Z1128⟩,⟨Z1827,(R Z5158 u14 14),Z1827,Z1827⟩,⟨(R u49 Z2494 49),(R Z6862 u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3616,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),Z4538,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1962,(R Z5364 u20 20),Z1962,Z1962⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7193 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z574,Z3829,Z574,Z574⟩,⟨Z1442,Z4853,Z1442,Z1442⟩,⟨Z2152,Z5713,Z2152,Z2152⟩,⟨(R u127 Z2831 127),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3081 124),(R Z7617 u128 128),(R u1 Z101 1)⟩,⟨Z979,(R Z4154 u14 14),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5077 u14 14) u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2303 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z290,Z3427,Z7771,Z290⟩,⟨Z1166,Z4351,Z1166,Z1166⟩,⟨Z1849,Z5217,Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z489,Z3651,Z489,Z489⟩,⟨Z1335,Z4656,Z1335,Z1335⟩,⟨(R u103 Z2010 103),Z5454,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2677,(R (R Z7294 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z607,Z3881,Z607,Z607⟩,⟨(R u29 Z1470 29),(R Z4912 u14 14),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2180,Z6002,Z2180,Z2180⟩,⟨Z2867,(R (R Z7442 u16 16) u80 80),Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2927 113),(R (R Z7464 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z724,Z4036,Z724,Z724⟩,⟨(R u29 Z1502 29),Z4956,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2224,(R (R Z6315 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z163,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7669 u24 24),Z163⟩,⟨Z1030,Z4204,Z1030,Z1030⟩,⟨Z1757,(R Z5110 u14 14),Z1757,Z1757⟩,⟨(R u109 Z2359 109),(R Z6819 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3501,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1200,Z4442,Z1200,Z1200⟩,⟨Z1869,Z5271,Z1869,Z1869⟩,⟨(R u113 Z2554 113),(R Z7035 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z519,Z3726,Z519,Z519⟩,⟨Z1369,(R Z4762 u14 14),Z1369,Z1369⟩,⟨Z2050,Z5568,Z2050,Z2050⟩,⟨Z2763,Z7370,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R u124 Z2983 124) 126),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u1 Z36 1)⟩,⟨Z883,Z4094,Z883,Z883⟩,⟨(R u29 Z1564 29),Z4993,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2249,Z6574,Z2249,Z2249⟩⟩,⟨⟨Z190,Z3323,Z7705,Z190⟩,⟨(R u93 Z1083 93),Z4235,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),(R Z5134 u14 14),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2459 u16 16),Z6845,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3578,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1245,Z4498,Z1245,Z1245⟩,⟨Z1940,(R Z5342 u20 20),Z1940,Z1940⟩,⟨(R u113 Z2602 113),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z557,Z3773,Z557,Z557⟩,⟨Z1411,Z4820,Z1411,Z1411⟩,⟨Z2083,Z5659,Z2083,Z2083⟩,⟨Z2794,(R (R Z7409 u16 16) u80 80),Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3029 124),(R (R Z7577 u24 24) u128 128),(R u65 Z68 65)⟩,⟨Z932,(R Z4138 u14 14),Z932,Z932⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5058 u14 14),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u124 Z2280 124),Z6758,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R Z269 u14 14),Z3378,(R Z7747 u128 128),(R Z269 u14 14)⟩,⟨Z1134,(R Z4292 u20 20),Z1134,Z1134⟩,⟨Z1831,(R Z5172 u14 14),Z1831,Z1831⟩,⟨(R u49 Z2502 49),(R Z6868 u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3620,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z4576,Z1304,Z1304⟩,⟨Z1968,(R Z5376 u20 20),Z1968,Z1968⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7200 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z581,Z3843,Z581,Z581⟩,⟨(R u124 Z1446 124),Z4872,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2159,Z5732,Z2159,Z2159⟩,⟨Z2842,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3088 124),(R Z7636 u24 24),(R u65 Z115 65)⟩,⟨Z986,(R Z4163 u14 14),Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5084 u14 14) u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2309 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z295,Z3437,(R Z7781 u128 128),Z295⟩,⟨Z1175,Z4374,Z1175,Z1175⟩,⟨Z1853,Z5225,Z1853,Z1853⟩,⟨Z2522,(R (R Z6937 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z497,Z3675,Z497,Z497⟩,⟨Z1345,Z4676,Z1345,Z1345⟩,⟨(R u103 Z2022 103),Z5495,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2708 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z614 u80 80),(R Z3980 u14 14),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1475 29),Z4923,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2186,(R Z6098 u128 128),Z2186,Z2186⟩,⟨Z2873,(R (R Z7446 u16 16) u80 80),Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u113 Z2939 113),(R (R Z7468 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z748 u16 16),Z4054,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),Z4969,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2231,(R (R Z6343 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨(R Z167 u20 20),(R u127 Z3255 127),(R (R Z7687 u24 24) u128 128),(R Z167 u20 20)⟩,⟨Z1034,Z4211,Z1034,Z1034⟩,⟨Z1762,(R Z5117 u14 14),Z1762,Z1762⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6830,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z343,Z3528,Z343,Z343⟩,⟨Z1232,Z4450,Z1232,Z1232⟩,⟨(R u45 Z1880 45),Z5294,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2558 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z531,Z3737,Z531,Z531⟩,⟨Z1383,Z4770,Z1383,Z1383⟩,⟨(R u103 Z2058 103),Z5593,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u126 Z2771 126),Z7378,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z2987 124),(R (R Z7511 u24 24) u128 128),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),Z4103,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),Z5002,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2266 u60 60),(R Z6651 u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z194,Z3328,Z7714,Z194⟩,⟨Z1113,(R Z4254 u20 20),Z1113,Z1113⟩,⟨Z1819,(R Z5142 u14 14),Z1819,Z1819⟩,⟨(R (R Z2482 u111 111) u128 128),Z6850,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z383,Z3589,Z383,Z383⟩,⟨Z1249,Z4520,Z1249,Z1249⟩,⟨Z1948,(R Z5348 u20 20),Z1948,Z1948⟩,⟨(R u113 Z2612 113),(R (R Z7117 u24 24) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z562,Z3799,Z562,Z562⟩,⟨Z1416,Z4834,Z1416,Z1416⟩,⟨(R u109 Z2115 109),Z5676,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2818 127),(R (R Z7413 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3033 124),Z7593,Z87⟩,⟨(R Z957 u20 20),(R Z4144 u14 14),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1643,(R Z5062 u14 14),Z1643,Z1643⟩,⟨(R u124 Z2284 124),Z6769,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z277,Z3393,Z7751,Z277⟩,⟨Z1140,(R Z4298 u20 20),Z1140,Z1140⟩,⟨Z1835,(R Z5179 u14 14),Z1835,Z1835⟩,⟨(R u113 Z2509 113),(R Z6880 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3637,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,Z4603,Z1316,Z1316⟩,⟨Z1972,(R Z5398 u20 20),Z1972,Z1972⟩,⟨(R u124 Z2665 124),(R Z7256 u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z593,Z3854,Z593,Z593⟩,⟨(R u124 Z1452 124),(R Z4904 u14 14),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2170,Z5754,Z2170,Z2170⟩,⟨Z2848,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3098 124),(R (R Z7642 u24 24) u128 128),(R u65 Z125 65)⟩,⟨Z1018,(R Z4169 u14 14),Z1018,Z1018⟩,⟨Z1712,(R Z5091 u14 14),Z1712,Z1712⟩,⟨(R u109 Z2317 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z299,Z3463,Z7797,Z299⟩,⟨Z1180,Z4380,Z1180,Z1180⟩,⟨Z1857,Z5243,Z1857,Z1857⟩,⟨(R u49 Z2526 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z501,Z3690,Z501,Z501⟩,⟨Z1350,(R Z4735 u20 20),Z1350,Z1350⟩,⟨(R (R u103 Z2028 103) u111 111),Z5514,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u113 Z2720 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4008,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z4930,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2197,(R Z6230 u128 128),Z2197,Z2197⟩,⟨Z2882,(R (R Z7451 u16 16) u80 80),Z2882,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2968 u60 60) u62 62),(R (R Z7477 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4060 u20 20),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4979,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2238 u111 111),(R Z6398 u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z176,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7691,Z176⟩,⟨Z1041,Z4219,Z1041,Z1041⟩,⟨(R Z1787 u39 39),(R Z5122 u14 14),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u45 Z2386 45),Z6834,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z347,Z3536,Z347,Z347⟩,⟨Z1236,Z4470,Z1236,Z1236⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5317 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2578 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z541,Z3759,Z541,Z541⟩,⟨Z1394,(R Z4788 u20 20),Z1394,Z1394⟩,⟨(R u103 Z2063 103),Z5602,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u126 Z2775 126),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z2991 126),Z7527,(R u1 Z44 1)⟩,⟨Z920,(R Z4123 u14 14),Z920,Z920⟩,⟨(R u93 Z1591 93),Z5007,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2270,Z6724,Z2270,Z2270⟩⟩,⟨⟨(R u65 Z227 65),Z3351,Z7735,(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),(R Z4266 u20 20),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1823,(R Z5150 u14 14),Z1823,Z1823⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z6856,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z391,Z3596,Z391,Z391⟩,⟨Z1253,Z4531,Z1253,Z1253⟩,⟨Z1956,(R Z5357 u20 20),Z1956,Z1956⟩,⟨(R u113 Z2616 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z567,Z3813,Z567,Z567⟩,⟨(R (R Z1438 u20 20) u60 60),Z4845,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2133,Z5708,Z2133,Z2133⟩,⟨(R u103 Z2823 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3038 127),Z7605,(R u1 Z91 1)⟩,⟨Z962,(R Z4148 u14 14),Z962,Z962⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5067 u14 14),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2290,(R Z6778 u128 128),Z2290,Z2290⟩⟩,⟨⟨Z286,Z3415,Z7763,Z286⟩,⟨Z1146,Z4334,Z1146,Z1146⟩,⟨Z1845,(R Z5204 u20 20),Z1845,Z1845⟩,⟨(R u113 Z2513 113),(R Z6916 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z475,Z3644,Z475,Z475⟩,⟨Z1323,Z4650,Z1323,Z1323⟩,⟨(R u103 Z2004 103),Z5420,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2671 124),Z7266,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z600,Z3861,Z600,Z600⟩,⟨(R u124 Z1458 124),(R Z4908 u14 14),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2176,Z5803,Z2176,Z2176⟩,⟨Z2857,(R (R Z7437 u16 16) u80 80),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u124 Z3102 124),(R (R Z7651 u24 24) u128 128),(R u65 Z129 65)⟩,⟨Z1022,(R Z4173 u14 14),Z1022,Z1022⟩,⟨Z1735,(R Z5097 u14 14),Z1735,Z1735⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6797,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R Z323 u39 39),Z3488,(R Z7816 u128 128),(R Z323 u39 39)⟩,⟨Z1186,Z4398,Z1186,Z1186⟩,⟨Z1861,Z5253,Z1861,Z1861⟩,⟨(R u49 Z2530 49),(R Z6970 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z507,Z3710,Z507,Z507⟩,⟨Z1355,Z4746,Z1355,Z1355⟩,⟨Z2042,Z5528,Z2042,Z2042⟩,⟨Z2744,Z7344,Z2744,Z2744⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4023,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R Z4939 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2210,(R Z6290 u128 128),Z2210,Z2210⟩,⟨(R Z2890 u128 128),(R (R Z7455 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29620 ok29620)
