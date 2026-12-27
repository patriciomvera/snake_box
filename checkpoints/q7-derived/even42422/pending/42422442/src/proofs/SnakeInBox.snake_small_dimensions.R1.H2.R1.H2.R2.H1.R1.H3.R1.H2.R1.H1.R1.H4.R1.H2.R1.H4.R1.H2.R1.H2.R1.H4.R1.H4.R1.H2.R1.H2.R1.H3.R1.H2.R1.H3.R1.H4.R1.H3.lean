import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s30659 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 963877533244899358) (lf 548871) (lf 548871)) (node (lf 135801968418983) (lf 1116985077168799774) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 1144026467216113740) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 1130534359494672422) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 112711552966797) (lf 105565330522147) (lf 112711552966797) (lf 112711552966797)) (node (lf 17248559293) (lf 9371900839435329765406) (lf 17248559293) (lf 17248559293)) (node (lf 17248821457) (lf 9371846809433940754486) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002337) (lf 1130538762373087342) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1302559) (lf 139646433083459) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 1008918477992099916) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 9371909871923351961676) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 9076734911060837531662) (lf 3244331) (lf 3244331))) (node (node (lf 15570641060) (lf 1116988375569465372) (lf 15570641060) (lf 15570641060)) (node (lf 6510223433) (lf 1117002670294368328) (lf 6510223433) (lf 6510223433)) (node (lf 860241) (lf 85221546852364) (lf 860241) (lf 860241)) (node (lf 3342697) (lf 8707908152260916215888) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1089541) (lf 123158389915744) (lf 1089541) (lf 1089541)) (node (lf 516123) (lf 810743601041932318) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 1144050656471924856) (lf 1810525) (lf 1810525)) (node (lf 1693419988130267192) (lf 936856485035114564) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 86871016292486) (lf 12885540931) (lf 86871016292486) (lf 86871016292486)) (node (lf 97926681115941660810297348) (lf 123156846411872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 9298276005921082507318) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 936856480001851400) (lf 3195139) (lf 3195139))) (node (node (lf 123158188507292) (lf 1135030264486920288) (lf 123158188507292) (lf 123158188507292)) (node (lf 100344237589254090412032012) (lf 1117015864165466208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129196200) (lf 9372062998708729348180) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877763674252) (lf 7822239228152575868956) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 1117009267364134996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329300533) (lf 1130511268139532302) (lf 68727329300533) (lf 68727329300533)) (node (lf 3375485) (lf 9076897092324469669996) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1006706695) (lf 123156845822019) (lf 1006706695) (lf 1006706695)) (node (lf 2056363) (lf 9150395795362336374814) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 1144019870549000244) (lf 14832803997) (lf 14832803997)) (node (lf 2089211) (lf 1062958374113345606) (lf 2089211) (lf 2089211))) (node (node (lf 14161436819) (lf 138551552901244) (lf 14161436819) (lf 14161436819)) (node (lf 98531217785703672605851654) (lf 918833291304992820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 116561118134350) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 1108013059601661960) (lf 3326217) (lf 3326217))) (node (node (lf 125905692598437) (lf 9297870667660967264284) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306960629901) (lf 139649655079038) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 10402054152) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457357) (lf 1044943972181000248) (lf 3457357) (lf 3457357))) (node (node (lf 16308936883) (lf 9150485866255372320796) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 918833291707646004) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 138005084798996) (lf 139104664330421) (lf 139104664330421)) (lf 878288799225069596))) (node (node (node (lf 9597722763) (lf 136352529498232) (lf 9597722763) (lf 9597722763)) (node (lf 16980091037) (lf 1116998271308333086) (lf 16980091037) (lf 16980091037)) (node (lf 17114603743) (lf 9371954894725486215220) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 140751448268880) (lf 2089087) (lf 2089087))) (node (node (lf 10256632915856606773254) (lf 1008918477656555596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 57729259970569) (lf 116561118822484) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1135030264285593696) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 9002947933666353479692) (lf 3359007) (lf 3359007))) (node (node (lf 127005338443943) (lf 918828892453175324) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644899552838074382) (lf 963870387358842934) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485231) (lf 138004547862536) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539291) (lf 8781587035567761784900) (lf 3539291) (lf 3539291))) (node (node (lf 134702859460773) (lf 9298122869240100470812) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239497) (lf 109964049104968) (lf 15101239497) (lf 15101239497)) (node (lf 65427854778423) (lf 1130517866685792292) (lf 65427854778423) (lf 65427854778423)) (lf 1116978477548462108)))) (node (node (node (node (lf 1204357) (lf 1116979577060089886) (lf 1204357) (lf 1204357)) (node (lf 135252682399922) (lf 810742501530304542) (lf 135252682399922) (lf 135252682399922)) (node (lf 2056413) (lf 136351119769678) (lf 2056413) (lf 2056413)) (node (lf 9150697582724241866934) (lf 138001863180344) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918828892453707914) (lf 100060793167926) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 581699) (lf 9371909846634584522782) (lf 581699) (lf 581699)) (node (lf 843877) (lf 9371864823832450269238) (lf 843877) (lf 843877)) (node (lf 141304358772929) (lf 140754334695542) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10551960982613777399822) (lf 1135023662652096579) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99740291179273090748661770) (lf 116559507521614) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 9298276018015710412876) (lf 8121032777) (lf 8121032777)) (node (lf 3424565) (lf 1153056754067488782) (lf 3424565) (lf 3424565))) (node (node (lf 11611234443) (lf 864790094971043868) (lf 11611234443) (lf 11611234443)) (node (lf 123159329734856) (lf 954875282731991116) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 1130512367516958732) (lf 16443662547) (lf 16443662547)) (node (lf 3482023) (lf 1153049061915164752) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 98967589650467) (lf 4630585349) (lf 4630585349)) (node (lf 1548467) (lf 95668115456030) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 8264961099116549947444) (lf 6510321693) (lf 6510321693)) (node (lf 141303956300009) (lf 1130533261996294212) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 783713206178758790) (lf 116561320345684) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 125908377247941) (lf 98967724818484) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 963880284305670216) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 140750642249736) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 1144052852273938499) (lf 417827) (lf 417827)) (node (lf 130306155323595) (lf 1144050656069271672) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742795) (lf 9371954913417183887446) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 9002947946860493013028) (lf 3260741) (lf 3260741))) (node (node (lf 105015105872015) (lf 9297978754052024352796) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 1117010366875762774) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 1130531059349127182) (lf 139104933028083) (lf 139104933028083)) (lf 3473789))) (node (node (node (lf 1543626759) (lf 138551552737404) (lf 1543626759) (lf 1543626759)) (node (lf 4094074909) (lf 7379517371482252951582) (lf 4094074909) (lf 4094074909)) (node (lf 9298167940976408625308) (lf 9371864822732938641460) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14020088513050675347548) (lf 1130538759688732742) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46732801122323) (lf 918844288233209928) (lf 46732801122323) (lf 46732801122323)) (node (lf 1035937878814244998) (lf 900819992307105846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 138551351017550) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 140753998102536) (lf 3277077) (lf 3277077))) (node (node (lf 99517413499013) (lf 819747501627588636) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898132620) (lf 918833291573428276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 137999849668616) (lf 130307497500845) (lf 130307497500845)) (node (lf 3375445) (lf 140751447654456) (lf 3375445) (lf 3375445))) (node (node (lf 8929043885775664726162) (lf 8265060165114212745244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672278) (lf 1008905284255219764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150688575524852891828) (lf 16844783638) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 95668451639324))) (node (node (node (lf 13624270987) (lf 105565196288035) (lf 13624270987) (lf 13624270987)) (node (lf 8523341855) (lf 9298059819944828796958) (lf 8523341855) (lf 8523341855)) (node (lf 1144037465621446814) (lf 900825490804768822) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 14093884496544365527102) (lf 1130534363923857512) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253979) (lf 1135019264605519939) (lf 253979) (lf 253979)) (node (lf 12101532530700077023240) (lf 138551351378044) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927719) (lf 1144052856703139964) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 9076861010750892507148) (lf 3490079) (lf 3490079))) (node (node (lf 100617059360903) (lf 1008900885000749084) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465229) (lf 1144014372453990454) (lf 5436465229) (lf 5436465229)) (node (lf 139654017663150) (lf 138005084798984) (lf 139654017663150) (lf 139654017663150)) (node (lf 3440993) (lf 9076843027138708570180) (lf 3440993) (lf 3440993))) (node (node (lf 134152566751396) (lf 9371954881531346681884) (lf 134152566751396) (lf 134152566751396)) (node (lf 1745097) (lf 117660630499414) (lf 1745097) (lf 1745097)) (node (lf 136905775538359) (lf 1130537657895387172) (lf 136905775538359) (lf 136905775538359)) (lf 1144000075715338268)))) (node (node (node (node (lf 1204359) (lf 11544101027) (lf 1204359) (lf 1204359)) (node (lf 66524279136309) (lf 918828892587393054) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056415) (lf 1144030865262624852) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 127553751547960) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2080497675) (lf 1116999922186387510) (lf 2080497675) (lf 2080497675)) (node (lf 1630403) (lf 9298275992726942973982) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8265096208204882935862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956119745) (lf 936826793187459080) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 999903581552459918) (lf 1008923977362178134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1679437) (lf 139649252048974) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 1008923970718318670) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178809) (lf 936838887815544854) (lf 3178809) (lf 3178809))) (node (node (lf 95119232770189) (lf 7822230220953321111580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1144026467081896012) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1098963530625744908) (lf 16309182643) (lf 16309182643)) (node (lf 3252619) (lf 9003083079038570184784) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 12886310979) (lf 2483200005) (lf 2483200005)) (node (lf 1564851) (lf 1116988375703683102) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 900825490670551092) (lf 8389369933) (lf 8389369933)) (node (lf 17249018101) (lf 1130538759554515012) (lf 17249018101) (lf 17249018101))) (node (node (lf 663567) (lf 123158188548192) (lf 663567) (lf 663567)) (node (lf 8412634141899923931268) (lf 117659422490710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1144024269400817736) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 1107994367903711240) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 6641539521041959993372) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 12886327468) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 9372081019704308629600) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 1153056755543883812) (lf 3293511) (lf 3293511))) (node (node (lf 1071952929991475342) (lf 105563585888284) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916741) (lf 1135030262943416416) (lf 14295916741) (lf 14295916741)) (node (lf 134706483601589) (lf 140754333843470) (lf 134706483601589) (lf 134706483601589)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 12886327459) (lf 4765048839) (lf 4765048839)) (node (lf 12953559213) (lf 9150404802561591132190) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 8265096207105371308084) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719085) (lf 1044949473161969744) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981046450943836164) (lf 1008916280780783688) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 44535120453701) (lf 963870387090407478) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 1117009268706312276) (lf 15906676933) (lf 15906676933)) (node (lf 3277079) (lf 7674584201973245181964) (lf 3277079) (lf 3277079))) (node (node (lf 8412490009117514285188) (lf 1008898685977493532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 61028331806735) (lf 1008905284121002036) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 138001863180296) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3539285) (lf 140753998102584) (lf 3539285) (lf 3539285))) (node (node (lf 64325255864357) (lf 963856087936253980) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 105565331505206) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511283) (lf 138004682096662) (lf 69827109511283) (lf 69827109511283)) (lf 105563585798172))) (node (node (node (lf 1946263557) (lf 918841538447507508) (lf 1946263557) (lf 1946263557)) (node (lf 17114341567) (lf 8265060166213724373022) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818524) (lf 963875885588070454) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304358887647) (lf 140754334580840) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269899) (lf 116561319460942) (lf 1269899) (lf 1269899)) (node (lf 14027399367) (lf 954873083440300104) (lf 14027399367) (lf 14027399367)) (node (lf 16040927463) (lf 9298167929425630068808) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 7674584203072756809742) (lf 3260709) (lf 3260709))) (node (node (lf 8486322021408760414342) (lf 810743600907714588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223439) (lf 116561118855252) (lf 6510223439) (lf 6510223439)) (node (lf 7449976913) (lf 17180876808) (lf 7449976913) (lf 7449976913)) (node (lf 3539297) (lf 8560226107782356140102) (lf 3539297) (lf 3539297))) (node (node (lf 31339772698647) (lf 94569275572254) (lf 31339772698647) (lf 31339772698647)) (node (lf 2040009) (lf 139650863054974) (lf 2040009) (lf 2040009)) (node (lf 136905775440055) (lf 1130511269750145062) (lf 136905775440055) (lf 136905775440055)) (lf 105564056305694)))) (node (node (node (node (lf 1335435) (lf 112161460944931) (lf 1335435) (lf 1335435)) (node (lf 516157) (lf 1008900885134966814) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1144031964774252630) (lf 1728667) (lf 1728667)) (node (lf 1693419988264583272) (lf 138005219033144) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 43432789794823) (lf 109964250579016) (lf 43432789794823) (lf 43432789794823)) (node (lf 46734412161093) (lf 12886311080) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 9298122883533751631926) (lf 1876163) (lf 1876163)) (node (lf 1157564758855778496) (lf 1062939679260966920) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1843359) (lf 1117015860944044099) (lf 1843359) (lf 1843359)) (node (lf 44535388872717) (lf 1008923975550238806) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 1144037459110920270) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326265) (lf 1108015258624950294) (lf 3326265) (lf 3326265))) (node (node (lf 130304812884109) (lf 9297969746852769595420) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 136350985551950) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415221) (lf 738675560569667598) (lf 68727329415221) (lf 68727329415221)) (node (lf 3449251) (lf 9076861061328427384936) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 13087637582) (lf 13221601413) (lf 13221601413)) (node (lf 1466539) (lf 864790095105261598) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 963875885453852724) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 140754334285892) (lf 2056315) (lf 2056315))) (node (node (lf 663561) (lf 136352529645688) (lf 663561) (lf 663561)) (node (lf 47834058006599) (lf 139649655046270) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 1008918479602712652) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 1071971067906097160) (lf 3178761) (lf 3178761))) (node (node (lf 1315106069256880132) (lf 7822131141761518780444) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121510062301325) (lf 117659422523478) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501035) (lf 85221546491912) (lf 8389501035) (lf 8389501035)) (node (lf 3244363) (lf 891820483057057848) (lf 3244363) (lf 3244363))) (node (node (lf 1466419) (lf 1116998271174115356) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 1144052855360962684) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205941) (lf 138001863180308) (lf 136905641205941) (lf 136905641205941)) (lf 3506559))) (node (node (node (lf 108862792384647) (lf 116561320198228) (lf 108862792384647) (lf 108862792384647)) (node (lf 12685058205) (lf 105563720106014) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 9298122882434240004148) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131196) (lf 1071971070926241872) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30238650327047) (lf 112163272900684) (lf 30238650327047) (lf 30238650327047)) (node (lf 44535120453641) (lf 1144014372185554998) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1117010368217940054) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 1153029266142167052) (lf 3440925) (lf 3440925))) (node (node (lf 1324114368157466630) (lf 95669055619100) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100949364644900102929465414) (lf 105565331488822) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735147) (lf 138002668584968) (lf 8523735147) (lf 8523735147)) (node (lf 3359067) (lf 9076689904751377694788) (lf 3359067) (lf 3359067))) (node (node (lf 93089501971846011145191444) (lf 9298113862040845713436) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843415) (lf 1008906383766847542) (lf 1843415) (lf 1843415)) (node (lf 69826975260759) (lf 1130494776941264932) (lf 69826975260759) (lf 69826975260759)) (lf 954848888547205148))) (node (node (node (lf 112711552835723) (lf 1008905279020490804) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819226783) (lf 1008893184392675358) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 1144019870683217974) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 1108015261108060268) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478164998020038606868) (lf 123158389325902) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107132035269) (lf 1135017068535447624) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 9298113888429124780108) (lf 16577847527) (lf 16577847527)) (node (lf 3211559) (lf 8560181040999756775438) (lf 3211559) (lf 3211559))) (node (node (lf 127554691580068) (lf 95667981238300) (lf 127554691580068) (lf 127554691580068)) (node (lf 5436448841) (lf 138551351410812) (lf 5436448841) (lf 5436448841)) (node (lf 909393) (lf 137998104690700) (lf 909393) (lf 909393)) (node (lf 3342691) (lf 9076734941847163109446) (lf 3342691) (lf 3342691))) (node (node (lf 65425170161703) (lf 918826693564137502) (lf 65425170161703) (lf 65425170161703)) (node (lf 761931) (lf 112161863614540) (lf 761931) (lf 761931)) (node (lf 135805995245751) (lf 1130517866820010022) (lf 135805995245751) (lf 135805995245751)) (lf 918821190502998046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937332641822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802505322663) (lf 1134999475678314526) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 116559910174798) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363734) (lf 1130537658029604902) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 774704907278172292) (lf 105565330628662) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 140750441922748) (lf 8265105202209998159902) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843409) (lf 7896125297933001785398) (lf 1843409) (lf 1843409)) (node (lf 141304359002305) (lf 140754334629998) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10551816850382935736334) (lf 963886874261880899) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5302231115) (lf 1117004869049188428) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 9150593979034708475980) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 1153035863346249742) (lf 3309867) (lf 3309867))) (node (node (lf 1400875) (lf 1135002774078980124) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 1135017068803883080) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 882790748511567884) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3285391) (lf 8781695128555888640080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 138551552704636) (lf 872488965) (lf 872488965)) (node (lf 1007679) (lf 819750800296689694) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 1144052855495180412) (lf 6510321749) (lf 6510321749)) (node (lf 141303956300021) (lf 1130517868833275972) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 95667109314694) (lf 13087801422) (lf 95667109314694) (lf 95667109314694)) (node (lf 97926681115943859833552900) (lf 136350985945208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 9372080996614564446262) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1044942872669356040) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 1144037461594194016) (lf 303139) (lf 303139)) (node (lf 100344827885064449117683724) (lf 1135030262674980960) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117020815994978472) (lf 9372081013107238862932) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567))) (node (node (lf 8707709974640019669132) (lf 7896026204447548293148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 1135023665873649748) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 891797947900542990) (lf 68727329169461) (lf 68727329169461)) (node (lf 3391869) (lf 1153056760375722092) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1543577607) (lf 123158389948512) (lf 1543577607) (lf 1543577607)) (node (lf 2056347) (lf 9297969747952281223198) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 9298059832039456702516) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 1130533262130511942) (lf 2056435) (lf 2056435))) (node (node (lf 115460667555987) (lf 139650862964862) (lf 115460667555987) (lf 115460667555987)) (node (lf 98531217821732469624815622) (lf 954862088324022324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 117660629778510) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 140753058463752) (lf 3522833) (lf 3522833))) (node (node (lf 99517145063557) (lf 9371657643955939688476) (lf 99517145063557) (lf 99517145063557)) (node (lf 8707854109071898132676) (lf 819754099771097140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 16844505096) (lf 130307900154029) (lf 130307900154029)) (node (lf 3490125) (lf 1044949469739221048) (lf 3490125) (lf 3490125))) (node (node (lf 12282388627) (lf 9298059818845317169180) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 98967724081204) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513108) (lf 138005219033108) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107213659275292))) (node (node (node (lf 11476770955) (lf 138550143377532) (lf 11476770955) (lf 11476770955)) (node (lf 1564735) (lf 1135012669817847838) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 9298276004821570879540) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529118) (lf 140754334384208) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777031044682629126) (lf 1008918473160097859) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 57729796874249) (lf 117660630450262) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1144037463540351072) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 9076734909961325903884) (lf 3408159) (lf 3408159))) (node (node (lf 100616656707719) (lf 94568469610524) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712209) (lf 1008906383632629814) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 130852286480392) (lf 140203773452463) (lf 140203773452463)) (node (lf 3318163) (lf 9002947964452679057476) (lf 3318163) (lf 3318163))) (node (node (lf 103366241173668) (lf 9371909845535072895004) (lf 103366241173668) (lf 103366241173668)) (node (lf 16711950549) (lf 112163072360524) (lf 16711950549) (lf 16711950549)) (node (lf 113039213253971786519593046) (lf 1130531060825522212) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 1116999920441557020)))) (node (node (node (node (lf 1335429) (lf 1134993975838007326) (lf 1335429) (lf 1335429)) (node (lf 135252212596902) (lf 819749700785061918) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810587) (lf 1008922876441264212) (lf 1810587) (lf 1810587)) (node (lf 9372063017957162926262) (lf 138001997414456) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7527046286980775231620) (lf 107214598160438) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 614467) (lf 9150593953745941037086) (lf 614467) (lf 614467)) (node (lf 827459) (lf 1008906378532208694) (lf 827459) (lf 827459)) (node (lf 141304224751841) (lf 639588113840177160) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 86441664369572064459407374) (lf 1135023667417153620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15772262603) (lf 117659019165774) (lf 15772262603) (lf 15772262603)) (node (lf 13282196222757368004680) (lf 9372062994310682837068) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506485) (lf 936838887815544852) (lf 3506485) (lf 3506485))) (node (node (lf 15772000427) (lf 7379508363183486566428) (lf 15772000427) (lf 15772000427)) (node (lf 15034097868) (lf 1008918478260535372) (lf 15034097868) (lf 15034097868)) (node (lf 16443662515) (lf 1130531059214909452) (lf 16443662515) (lf 16443662515)) (node (lf 3178869) (lf 8781713142954398154832) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1409392645) (lf 107214598930486) (lf 1409392645) (lf 1409392645)) (node (lf 1548459) (lf 954858789118050334) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 9150404814656219037748) (lf 6241820749) (lf 6241820749)) (node (lf 17249018103) (lf 1130534361507938372) (lf 17249018103) (lf 17249018103))) (node (node (lf 1006739465) (lf 117660629778467) (lf 1006739465) (lf 1006739465)) (node (lf 117111747289221) (lf 100067236446262) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 1008916280579457096) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 936857579513495560) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 756691609286066204) (lf 1351843) (lf 1351843)) (node (lf 114912724082829) (lf 1144052855092527228) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960523) (lf 9372081014206750490710) (lf 7449960523) (lf 7449960523)) (node (lf 3293509) (lf 9076734923155465437220) (lf 3293509) (lf 3293509))) (node (node (lf 131403384938639) (lf 9371765730346996776988) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879364) (lf 1135024765385277526) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905641320629) (lf 1062934733740933134) (lf 136905641320629) (lf 136905641320629)) (lf 3506557))) (node (node (node (lf 4764852231) (lf 139649520484419) (lf 4764852231) (lf 4764852231)) (node (lf 8389107765) (lf 7527091324072197799966) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1008905279020580916) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347516) (lf 140750777180230) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29139004465157) (lf 109964249645128) (lf 29139004465157) (lf 29139004465157)) (node (lf 8486466154191170060422) (lf 918834390816620598) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 139650862661710) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 7674485122781442850828) (lf 3326229) (lf 3326229))) (node (node (lf 125906229502117) (lf 105564391833628) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854107422429315212) (lf 98967589863476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 10402332680) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391829) (lf 140753058463800) (lf 3391829) (lf 3391829))) (node (node (lf 1482805) (lf 9150503880653881835548) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 1116991675312308276) (lf 14430134471) (lf 14430134471)) (node (lf 9298262528114529304756) (lf 138001863180310) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 107214061928476))) (node (node (node (lf 7453250302387237781643) (lf 105565196410932) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953575607) (lf 9371846796239801221150) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 918839889314283574) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 1130537662458789992) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286299) (lf 1135019269370642508) (lf 1286299) (lf 1286299)) (node (lf 12101532530700077006856) (lf 139650863005822) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7986798663) (lf 9298077857433082495048) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 9076870017950147264524) (lf 3522847) (lf 3522847))) (node (node (lf 127005875364007) (lf 1116987276057837596) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412361) (lf 109964049088584) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654017630382) (lf 135250333057032) (lf 139654017630382) (lf 139654017630382)) (node (lf 3473761) (lf 1153049061109858372) (lf 3473761) (lf 3473761))) (node (node (lf 1098981675319574692) (lf 9298275991627431346204) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040021) (lf 123158188638304) (lf 2040021) (lf 2040021)) (node (lf 140204444672231) (lf 1130538757407031332) (lf 140204444672231) (lf 140204444672231)) (lf 94568603475998)))) (node (node (node (node (lf 1335431) (lf 13087637672) (lf 1335431) (lf 1335431)) (node (lf 171527639580724) (lf 94568603828254) (lf 171527639580724) (lf 171527639580724)) (node (lf 1826971) (lf 1008923975952891990) (lf 1826971) (lf 1826971)) (node (lf 66528440393785) (lf 138004279394360) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 2080497671) (lf 1135014320695902262) (lf 2080497671) (lf 2080497671)) (node (lf 1663171) (lf 9372080983420424912926) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 9298113876334496874550) (lf 1892581) (lf 1892581)) (node (lf 1157564759124410592) (lf 140747017928712) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1302685) (lf 1135024762163740739) (lf 1302685) (lf 1302685)) (node (lf 59928551710789) (lf 963886879764824148) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 1144031961552699470) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 17180327958) (lf 3211577) (lf 3211577))) (node (node (lf 130303739125901) (lf 7896017197248293535772) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 116559775957070) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1130538755796418572) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342711) (lf 1153052360450097232) (lf 3342711) (lf 3342711)))) (node (node (node (lf 4630683653) (lf 13087801516) (lf 4630683653) (lf 4630683653)) (node (lf 1564843) (lf 1135002774213197854) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 918839889180065844) (lf 6241755165) (lf 6241755165)) (node (lf 16712114409) (lf 140750642249755) (lf 16712114409) (lf 16712114409))) (node (node (lf 106505) (lf 123158187999299) (lf 106505) (lf 106505)) (node (lf 8412670170696942895236) (lf 123156980629600) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 112163071574092) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 140750776483848) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 6715326497336932417564) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 109962841129032) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 16844546070) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663))) (node (node (lf 1071961176664260750) (lf 954868684588482588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416787) (lf 1144037462198173792) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028069) (lf 90170355646484) (lf 139104933028069) (lf 139104933028069)) (lf 3408255))) (node (node (node (lf 11208351879) (lf 13087801518) (lf 11208351879) (lf 11208351879)) (node (lf 12953559197) (lf 9297978755151535980574) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 9371900851529957670964) (lf 6510338079) (lf 6510338079)) (node (lf 141304224653533) (lf 1130531063778312272) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981059645083369476) (lf 1117002671837872200) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729259987013) (lf 1008906383364194358) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1135023667215827028) (lf 15906676901) (lf 15906676901)) (node (lf 3293463) (lf 7674593209172499939340) (lf 3293463) (lf 3293463))) (node (node (lf 8412526037914533249156) (lf 1116985077034582044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 61028197556295) (lf 1116991675178090548) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930401964) (lf 108862053597192) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3359063) (lf 7674737355146901635140) (lf 3359063) (lf 3359063))) (node (node (lf 64325255864341) (lf 1008892084881047580) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255893) (lf 100067235708982) (lf 15101255893) (lf 15101255893)) (node (lf 69827109511255) (lf 135250333057046) (lf 69827109511255) (lf 69827109511255)) (lf 107215269888028))) (node (node (node (lf 5167620109) (lf 98961281540148) (lf 5167620109) (lf 5167620109)) (node (lf 12819292335) (lf 9298077834343338311710) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 1008911881861857334) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310388959) (lf 1130534364192292972) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1286173) (lf 117653516173379) (lf 1286173) (lf 1286173)) (node (lf 128107132035271) (lf 963880282695057480) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 9371954905720602493000) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 1098956382189060110) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 819750800162471964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223439) (lf 117660630483030) (lf 6510223439) (lf 6510223439)) (node (lf 909421) (lf 17181925384) (lf 909421) (lf 909421)) (node (lf 3162467) (lf 8707800060372300988486) (lf 3162467) (lf 3162467))) (node (node (lf 65424767508519) (lf 819747501761806366) (lf 65424767508519) (lf 65424767508519)) (node (lf 1117015867253227720) (lf 109962840358984) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 136905775308983) (lf 891803996086911014) (lf 136905775308983) (lf 136905775308983)) (lf 105563720015902)))) (node (node (node (node (lf 1597579) (lf 112163273637964) (lf 1597579) (lf 1597579)) (node (lf 499739) (lf 1116987276192055326) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 1117015864568119392) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 17181925432) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 96217938911371) (lf 112163071557699) (lf 96217938911371) (lf 96217938911371)) (node (lf 55531042086981) (lf 109962706878536) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 9150593966940080570422) (lf 1876131) (lf 1876131)) (node (lf 1157563659344150720) (lf 114354578456584) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1581213) (lf 1117015865977405536) (lf 1581213) (lf 1581213)) (node (lf 59928820162573) (lf 1117010366607327318) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425576) (lf 1144052852273938510) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359035) (lf 7674593222366639472676) (lf 3359035) (lf 3359035))) (node (node (lf 846771849111306380) (lf 9371756723147742019612) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 138550008840270) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867093) (lf 747682759824424974) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506553) (lf 1153055660595642472) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 116559775957027) (lf 13221798021) (lf 13221798021)) (node (lf 1466523) (lf 7527082316872943042590) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1008911881727639604) (lf 15101304989) (lf 15101304989)) (node (lf 1024123) (lf 936857584546742342) (lf 1024123) (lf 1024123))) (node (node (lf 1225023080049508360) (lf 138551351017507) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 56630687948871) (lf 819754099502661684) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 1117004870659801164) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1098992666072973320) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927598900822020) (lf 7895918118056491204636) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306155323533) (lf 123156980662368) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 85221680726024) (lf 8389501029) (lf 8389501029)) (node (lf 3293515) (lf 936856480001851448) (lf 3293515) (lf 3293515))) (node (node (lf 3691421747) (lf 1135012669683630108) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 819754099905314868) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 138002668584980) (lf 136905641074869) (lf 136905641074869)) (lf 3539327))) (node (node (node (lf 1188989884648439812) (lf 117659421818915) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16980091061) (lf 954868684722700318) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 9371909858729212428340) (lf 8523604047) (lf 8523604047)) (node (lf 9445872513900345000124) (lf 1130534362313244752) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 47830836371463) (lf 954875276826345539) (lf 47830836371463) (lf 47830836371463)) (node (lf 57729259986953) (lf 109964049055816) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1135024766727454806) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 7674737324360576057356) (lf 3473693) (lf 3473693))) (node (node (lf 10847144912192639614982) (lf 810742501396086812) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100948774286038799349235726) (lf 900819992575541302) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735143) (lf 127553751547912) (lf 8523735143) (lf 8523735143)) (node (lf 3391835) (lf 1153030369411907652) (lf 3391835) (lf 3391835))) (node (node (lf 93091568025198314593337380) (lf 9371900838335818137628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868617) (lf 1116992774823936054) (lf 16711868617) (lf 16711868617)) (node (lf 69826975260727) (lf 137999715598372) (lf 69826975260727) (lf 69826975260727)) (lf 963856087936163868))) (node (node (node (lf 95118293049477) (lf 1008913530995081268) (lf 95118293049477) (lf 95118293049477)) (node (lf 17114325167) (lf 1144001175227056158) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 7896107283534492270646) (lf 15101321425) (lf 15101321425)) (node (lf 9445881521099197104318) (lf 1130538762238869612) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10478164998020038606860) (lf 136352529055822) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15638012101) (lf 1144024267790205000) (lf 15638012101) (lf 15638012101)) (node (lf 16040911047) (lf 9371900864724097204300) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 9002902898769591320590) (lf 3260711) (lf 3260711))) (node (node (lf 127554691580068) (lf 954858788983832604) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510223437) (lf 139650863038590) (lf 6510223437) (lf 6510223437)) (node (lf 7315726417) (lf 85221546573836) (lf 7315726417) (lf 7315726417)) (node (lf 3178857) (lf 1153035867104346182) (lf 3178857) (lf 3178857))) (node (node (lf 65424633159703) (lf 92369580572702) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 963882482120966220) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 1130531060959739942) (lf 140204310323415) (lf 140204310323415)) (lf 86866653634590))))) (node (node (node (node (node (lf 1106053) (lf 1008893184392585246) (lf 1106053) (lf 1106053)) (node (lf 104465887019174) (lf 1144006674933071902) (lf 104465887019174) (lf 104465887019174)) (node (lf 1810643) (lf 117659421818958) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363702) (lf 1130538757541249062) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 918820095354028164) (lf 107215270101046) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1597507) (lf 9150548917749667250206) (lf 1597507) (lf 1597507)) (node (lf 2105569) (lf 8265060179407863906358) (lf 2105569) (lf 2105569)) (node (lf 141304358969569) (lf 1130538762775740532) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10551960965571011592206) (lf 1008922871206674499) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7181279307) (lf 1135019267558703180) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 9298167931624653324364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375413) (lf 9076861011850404134926) (lf 3375413) (lf 3375413))) (node (node (lf 1342130965958639626) (lf 1144009973333737500) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 663625) (lf 1144024268058640456) (lf 663625) (lf 663625)) (node (lf 7986913395) (lf 1130511268005314572) (lf 7986913395) (lf 7986913395)) (node (lf 3408241) (lf 9003056057440805912656) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409359877) (lf 11678351395) (lf 1409359877) (lf 1409359877)) (node (lf 94905178124558540946620442) (lf 105564794503198) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 864791196093300788) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554793) (lf 1130531062973005892) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 95668115988618) (lf 116561118134307) (lf 95668115988618) (lf 95668115988618)) (node (lf 117111747322053) (lf 138550009200764) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 109964048318536) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 1098986069003108360) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 1144037459110920259) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947084) (lf 1144037461929738336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 9150593984532266614870) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 8707800041680603316260) (lf 3178821) (lf 3178821))) (node (node (lf 1062952877763625100) (lf 8264961085922410414108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 46734814781461) (lf 1144030865128407124) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389300) (lf 936833944174329870) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3416479) (lf 1153056760912593012) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 136352529481848) (lf 2617319431) (lf 2617319431)) (node (lf 9224227824150015983770) (lf 9371756724247253647390) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 918833285265195060) (lf 14832738461) (lf 14832738461)) (node (lf 2056427) (lf 1130534361642156102) (lf 2056427) (lf 2056427))) (node (node (lf 29139004465171) (lf 139650862661699) (lf 29139004465171) (lf 29139004465171)) (node (lf 1035945575462789314) (lf 1008905283852566580) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 123158187999310) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 1108015258624950280) (lf 3178773) (lf 3178773))) (node (node (lf 125906229469349) (lf 94569275555868) (lf 125906229469349) (lf 125906229469349)) (node (lf 8117504253868195217548) (lf 105565197271092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 90170355646472) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359055) (lf 1062963868517138488) (lf 3359055) (lf 3359055))) (node (node (lf 16308953267) (lf 7822338307344378200092) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672326) (lf 954862088726675508) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298276040563618513076) (lf 17181925396) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 107213927710748))) (node (node (node (lf 13624254603) (lf 138551552753788) (lf 13624254603) (lf 13624254603)) (node (lf 4228309023) (lf 1144019869072605214) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 9372062981116543303732) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902529086) (lf 1062977065811017832) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777044238822162438) (lf 1008918479804039244) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12101532530700077023300) (lf 123158188589152) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986864231) (lf 1135043458425127032) (lf 7986864231) (lf 7986864231)) (node (lf 3440927) (lf 1153035863212032012) (lf 3440927) (lf 3440927))) (node (node (lf 127005875314855) (lf 954857689472204828) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750412365) (lf 1116992774689718326) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017663206) (lf 138004682096648) (lf 139654017663206) (lf 139654017663206)) (node (lf 3375457) (lf 9076734940747651481668) (lf 3375457) (lf 3375457))) (node (node (lf 1098981675319574692) (lf 9150593952646429409308) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843413) (lf 12886327374) (lf 1843413) (lf 1843413)) (node (lf 113038991888536552793096246) (lf 1062939682415673380) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1134992876326379548)))) (node (node (node (node (lf 1597573) (lf 1135014319085289502) (lf 1597573) (lf 1597573)) (node (lf 135252682399910) (lf 105564660285470) (lf 135252682399910) (lf 135252682399910)) (node (lf 1827027) (lf 1117009267498352724) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 114359611818040) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 918828892453707908) (lf 963877534855512118) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 680003) (lf 9298167906335885885470) (lf 680003) (lf 680003)) (node (lf 843843) (lf 1135007169977630774) (lf 843843) (lf 843843)) (node (lf 141304224751809) (lf 936825693675814920) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 12819095695) (lf 1144030862041055299) (lf 12819095695) (lf 12819095695)) (node (lf 13758980235) (lf 123156577386574) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 9372081008709192351820) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 140751447654420) (lf 3359031) (lf 3359031))) (node (node (lf 11745452171) (lf 7527082315773431414812) (lf 11745452171) (lf 11745452171)) (node (lf 15034097864) (lf 1117004869317623884) (lf 15034097864) (lf 15034097864)) (node (lf 16577880275) (lf 1062934733606715404) (lf 16577880275) (lf 16577880275)) (node (lf 3277173) (lf 9076861048134287851600) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2483134469) (lf 12886310947) (lf 2483134469) (lf 2483134469)) (node (lf 1548443) (lf 963865988372807710) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 9297978767246163886132) (lf 8389369941) (lf 8389369941)) (node (lf 16712130793) (lf 1098986071620747332) (lf 16712130793) (lf 16712130793))) (node (node (lf 122893) (lf 117660629778499) (lf 122893) (lf 122893)) (node (lf 8412670172896167502018) (lf 12886327464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 1117002671636545608) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 1044943972181000200) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 774706007795548188) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 98967724851252) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 9298276029010826690656) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 1153035864822644772) (lf 3342661) (lf 3342661))) (node (node (lf 855780147877691534) (lf 900825489059938332) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544200348022960848916) (lf 1144031964640034902) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664576213) (lf 1071941932995690510) (lf 139104664576213) (lf 139104664576213)) (lf 3539325))) (node (node (node (lf 2617434119) (lf 139651064365182) (lf 2617434119) (lf 2617434119)) (node (lf 8389107741) (lf 7896026205547059920926) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 1135006070466002996) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 140750776918086) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 46732801187861) (lf 954873085252239432) (lf 46732801187861) (lf 46732801187861)) (node (lf 1035945575395639430) (lf 100066833055798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 963886881375436884) (lf 15638241445) (lf 15638241445)) (node (lf 3162391) (lf 1152999579327774732) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436549) (lf 900812294920405020) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898083468) (lf 954862088592457780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 16844783624) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3424597) (lf 1108015258624950328) (lf 3424597) (lf 3424597))) (node (node (lf 64324987412501) (lf 9298077833243826683932) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650899) (lf 1135006073821823028) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040562678857908) (lf 138002668584982) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 878300893853155356))) (node (node (node (lf 1155085) (lf 107215270084660) (lf 1155085) (lf 1155085)) (node (lf 12953575599) (lf 7822338308443889827870) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 105565330718774) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953183) (lf 1108013062084804712) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1302683) (lf 1144026463994478659) (lf 1302683) (lf 1302683)) (node (lf 114912455614661) (lf 918844286421270600) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 1008916274136858696) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 1153055654421626892) (lf 3178789) (lf 3178789))) (node (node (lf 127005875298439) (lf 1135001674567352348) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436465225) (lf 112163072344140) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712696983726) (lf 138005219033096) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3490145) (lf 9076861041537218084932) (lf 3490145) (lf 3490145))) (node (node (lf 134153036538020) (lf 9372062967922403770396) (lf 134153036538020) (lf 134153036538020)) (node (lf 1843401) (lf 136352328171640) (lf 1843401) (lf 1843401)) (node (lf 140204444672215) (lf 140754334023716) (lf 140204444672215) (lf 140204444672215)) (lf 107213927727134)))) (node (node (node (node (lf 1597575) (lf 12886278307) (lf 1597575) (lf 1597575)) (node (lf 1405189058262908980) (lf 954857689606422558) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1728715) (lf 1117010367009980502) (lf 1728715) (lf 1728715)) (node (lf 66528440295481) (lf 138004682096696) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5301723143) (lf 1144021519950659638) (lf 5301723143) (lf 5301723143)) (node (lf 1728707) (lf 98967590600756) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 9371900852629469298742) (lf 1925349) (lf 1925349)) (node (lf 9482770506747171569856) (lf 17180033032) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 12953313437) (lf 1135024766928781398) (lf 12953313437) (lf 12953313437)) (node (lf 59928551710733) (lf 1008922876038611028) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 1117015860944044110) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277113) (lf 140751447654422) (lf 3277113) (lf 3277113))) (node (node (lf 103915460010125) (lf 8264952078723155656732) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 117659287601230) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 140754333827084) (lf 2007157) (lf 2007157)) (node (lf 3408249) (lf 1153055658985029712) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 109964250415176) (lf 4630814725) (lf 4630814725)) (node (lf 1564827) (lf 1144009973467955230) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 105565196501044) (lf 8389369885) (lf 8389369885)) (node (lf 17249018089) (lf 140750642962500) (lf 17249018089) (lf 17249018089))) (node (node (lf 5435924489) (lf 123158390112352) (lf 5435924489) (lf 5435924489)) (node (lf 8412670172895966150788) (lf 136351120162936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 954875284074168396) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 1044949469739221000) (lf 3514795) (lf 3514795))) (node (node (lf 1315079680977813508) (lf 7526983236581629083676) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 114912724033677) (lf 11678351438) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 138005084799003) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424585) (lf 1153035864956862502) (lf 3424585) (lf 3424585))) (node (node (lf 1071961176664227982) (lf 963875883843239964) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 1135043457082949752) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028053) (lf 137999715434516) (lf 139104933028053) (lf 139104933028053)) (lf 3441023))) (node (node (node (lf 13355835527) (lf 109962841055304) (lf 13355835527) (lf 13355835527)) (node (lf 16980123837) (lf 900825489194156062) (lf 16980123837) (lf 16980123837)) (node (lf 6376054863) (lf 8265105214304626065460) (lf 6376054863) (lf 6376054863)) (node (lf 141304224653501) (lf 1062963871671484496) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 30238650327059) (lf 1144024269602144328) (lf 30238650327059) (lf 30238650327059)) (node (lf 40136939708425) (lf 1116992774421282870) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1144030866470584404) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 936825693676175372) (lf 3375389) (lf 3375389))) (node (node (lf 8412526040113556504708) (lf 1134999475544096796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 61028197556239) (lf 1135006073687605300) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413527748780) (lf 138001997414408) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599))) (node (node (lf 64325524299797) (lf 1134992876326469660) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430150857) (lf 954863188238303286) (lf 14430150857) (lf 14430150857)) (node (lf 69827109511223) (lf 138005219033110) (lf 69827109511223) (lf 69827109511223)) (lf 85767142006812))) (node (node (node (lf 95118293049483) (lf 107214463942708) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819292319) (lf 9371864810638310735902) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818512) (lf 1116998272918945846) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445881521099734106334) (lf 1099008061853302892) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10478020865789331144716) (lf 117660831105102) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15638012103) (lf 1008916278968844360) (lf 15638012103) (lf 15638012103)) (node (lf 15638257863) (lf 1008918473160114252) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 7674728318260832927758) (lf 3326245) (lf 3326245))) (node (node (lf 128104447402149) (lf 105564794486812) (lf 128104447402149) (lf 128104447402149)) (node (lf 663631) (lf 123158188621920) (lf 663631) (lf 663631)) (node (lf 7449944145) (lf 698136016963354636) (lf 7449944145) (lf 7449944145)) (node (lf 3228003) (lf 8781587036667273412678) (lf 3228003) (lf 3228003))) (node (node (lf 65424767508503) (lf 105564391850014) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 1008916279371497544) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 1130512369261789222) (lf 140204310421719) (lf 140204310421719)) (lf 107215269904414)))) (node (node (node (node (lf 1597587) (lf 116561320149076) (lf 1597587) (lf 1597587)) (node (lf 1007677) (lf 1135001674701570078) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 1135030263077634144) (lf 1663131) (lf 1663131)) (node (lf 1693419988264583224) (lf 891820488761327684) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 96217938911367) (lf 112163273834572) (lf 96217938911367) (lf 96217938911367)) (node (lf 46734412128261) (lf 116559776645204) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 9298167919530025418806) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 127550328602632) (lf 3162371) (lf 3162371))) (node (node (lf 1843357) (lf 1135030262339436640) (lf 1843357) (lf 1843357)) (node (lf 59928551661581) (lf 1135024765116842070) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 9150593983432754987092) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391803) (lf 936838887815708708) (lf 3391803) (lf 3391803))) (node (node (lf 1062952877763674276) (lf 864791194482688028) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 139649520484430) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867061) (lf 85221681070094) (lf 68727597867061) (lf 68727597867061)) (node (lf 3187075) (lf 1153056760107286632) (lf 3187075) (lf 3187075)))) (node (node (node (lf 107763146522757) (lf 116561320181844) (lf 107763146522757) (lf 107763146522757)) (node (lf 2056371) (lf 7896017198347805163550) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1116998272784728116) (lf 14832804045) (lf 14832804045)) (node (lf 1040507) (lf 1130517868967493702) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 138551351337084) (lf 1204243) (lf 1204243)) (node (lf 47834057990151) (lf 105565197238324) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 1135019269169315916) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 1107999865461932040) (lf 3260681) (lf 3260681))) (node (node (lf 99517413531813) (lf 8264852999531353325596) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306960629957) (lf 136351120195704) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 10402037768) (lf 8389501005) (lf 8389501005)) (node (lf 3342667) (lf 1044942872669356088) (lf 3342667) (lf 3342667))) (node (node (lf 12282405043) (lf 1144019868938387484) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003847) (lf 105565197287476) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 138004279394324) (lf 139104664461525) (lf 139104664461525)) (lf 116561319460899))) (node (node (node (lf 1006739467) (lf 123156980039747) (lf 1006739467) (lf 1006739467)) (node (lf 12684992669) (lf 963875883977457694) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 9150593965840568942644) (lf 6375989279) (lf 6375989279)) (node (lf 9445872513899808129212) (lf 1130537660848177232) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47832447049751) (lf 954875284275494988) (lf 47832447049751) (lf 47832447049751)) (node (lf 57729796874309) (lf 112163072311372) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1144031965982212182) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 8707800028486463782924) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 819749700650844188) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 918834391085056054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 138004279394312) (lf 7449927759) (lf 7449927759)) (node (lf 3440987) (lf 8560226106682844512324) (lf 3440987) (lf 3440987))) (node (node (lf 93091568025198314593337364) (lf 8265105201110486532124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761481) (lf 1135007173333450806) (lf 1761481) (lf 1761481)) (node (lf 69826975162455) (lf 882795697320525860) (lf 69826975162455) (lf 69826975162455)) (lf 1008892084880957468))) (node (node (node (lf 112710479093893) (lf 1116999922052169780) (lf 112710479093893) (lf 112710479093893)) (node (lf 17114325151) (lf 8265096195010743402526) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 8265042165009354391606) (lf 15101305041) (lf 15101305041)) (node (lf 9408965512754617893054) (lf 140754334613612) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832345229) (lf 138546787237955) (lf 14832345229) (lf 14832345229)) (node (lf 15638077641) (lf 954875282463555660) (lf 15638077641) (lf 15638077641)) (node (lf 16040911015) (lf 8265105227498765598796) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 8560226076996030562318) (lf 3309863) (lf 3309863))) (node (node (lf 127554691580068) (lf 963865988238589980) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510223437) (lf 109962706141256) (lf 6510223437) (lf 6510223437)) (node (lf 893033) (lf 137998104707084) (lf 893033) (lf 893033)) (node (lf 3211625) (lf 1153049061244076102) (lf 3211625) (lf 3211625))) (node (node (lf 93696104730989123407855654) (lf 963862689837924382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 1008918478394753100) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 1062940781927301158) (lf 140204310323383) (lf 140204310323383)) (lf 107212987547678))))) (node (node (node (node (node (lf 1138821) (lf 1008913529518686238) (lf 1138821) (lf 1138821)) (node (lf 1107989974220161190) (lf 95669055635486) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 123156980039758) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968232630) (lf 140754334040102) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 918828891447050372) (lf 900827140072210486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 565315) (lf 9298122870339612098590) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 9298077847537477845046) (lf 17248821457) (lf 17248821457)) (node (lf 141304358969537) (lf 140754334679156) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10551960982613777399830) (lf 1008922877850550356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302214667) (lf 1144026466813460556) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 9371954907919625748556) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 9003083042754686468110) (lf 3391797) (lf 3391797))) (node (node (lf 11745468587) (lf 6715425576528734748700) (lf 11745468587) (lf 11745468587)) (node (lf 794705) (lf 112161729396812) (lf 794705) (lf 794705)) (node (lf 16577896691) (lf 891797947766325260) (lf 16577896691) (lf 16577896691)) (node (lf 3457393) (lf 9076843033735778336848) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 13087654060) (lf 2483101701) (lf 2483101701)) (node (lf 1564861) (lf 918829992099020830) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 7896026217641687826484) (lf 8389402717) (lf 8389402717)) (node (lf 16712130805) (lf 1062957274601717828) (lf 16712130805) (lf 16712130805))) (node (node (lf 95668115988614) (lf 116561118134339) (lf 95668115988614) (lf 95668115988614)) (node (lf 112713432342661) (lf 139649520828542) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 954873085050912840) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 1107993268392067080) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 1144037463741677664) (lf 352291) (lf 352291)) (node (lf 100344827939109294114897932) (lf 1135043456814514296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 9298167937122211463254) (lf 7449976939) (lf 7449976939)) (node (lf 3195205) (lf 8781587017975575740452) (lf 3195205) (lf 3195205))) (node (node (lf 96218744414351) (lf 9150404801462079504412) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 1008923975818674262) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 1044920335231418382) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3441021))) (node (node (node (lf 4764803079) (lf 138550008840259) (lf 4764803079) (lf 4764803079)) (node (lf 1548349) (lf 864791194616905758) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 9298077846437966217268) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 1130537660177088582) (lf 2072701) (lf 2072701))) (node (node (lf 46731190509587) (lf 139651064529022) (lf 46731190509587) (lf 46731190509587)) (node (lf 963880284776317062) (lf 105565331456054) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709733) (lf 136352327729230) (lf 15906709733) (lf 15906709733)) (node (lf 3195157) (lf 140753863868424) (lf 3195157) (lf 3195157))) (node (node (lf 125905424130181) (lf 810740302372831260) (lf 125905424130181) (lf 125905424130181)) (node (lf 8707800064226900869260) (lf 900818893063913524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 91269867290632) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457359) (lf 1071971067906097208) (lf 3457359) (lf 3457359))) (node (node (lf 16308920467) (lf 7896125283639350624284) (lf 16308920467) (lf 16308920467)) (node (lf 12617996332616565440534) (lf 963869287981432884) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618382004) (lf 137999849668630) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 95667980886044))) (node (node (node (lf 11476787339) (lf 139651064381566) (lf 11476787339) (lf 11476787339)) (node (lf 8523341879) (lf 900806792127774750) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 9372080995515052818484) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902398014) (lf 1130533264412213352) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 237595) (lf 1117004870861127756) (lf 237595) (lf 237595)) (node (lf 12101424440460528091144) (lf 136352328122488) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927751) (lf 1144050657679884408) (lf 7449927751) (lf 7449927751)) (node (lf 3473695) (lf 8781695091172493295628) (lf 3473695) (lf 3473695))) (node (node (lf 127004935774343) (lf 963864888726962204) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436465229) (lf 1135007173199233078) (lf 5436465229) (lf 5436465229)) (node (lf 131407344877742) (lf 134150821412872) (lf 131407344877742) (lf 131407344877742)) (node (lf 3408225) (lf 1153035866970128452) (lf 3408225) (lf 3408225))) (node (node (lf 134153036538034) (lf 9298167905236374257692) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711852233) (lf 116561118871636) (lf 16711852233) (lf 16711852233)) (node (lf 140204444672243) (lf 1071946881670430756) (lf 140204444672243) (lf 140204444672243)) (lf 1135014318951071772)))) (node (node (node (node (lf 1138823) (lf 1144001175226966046) (lf 1138823) (lf 1138823)) (node (lf 1107989974220161190) (lf 900814494077878302) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 1135023666007867476) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 138002668585016) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 1008913531129298998) (lf 1171471) (lf 1171471)) (node (lf 1614019) (lf 9371954882630858309662) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 1144014369366589494) (lf 942147) (lf 942147)) (node (lf 141304224555201) (lf 140746883694600) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14966579343) (lf 1008923970718318659) (lf 14966579343) (lf 14966579343)) (node (lf 1053954476615417994) (lf 136350717116494) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835915945) (lf 1008922871206674510) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 1108015258624950292) (lf 3424567) (lf 3424567))) (node (node (lf 15772016811) (lf 810733700068573212) (lf 15772016811) (lf 15772016811)) (node (lf 123159329734856) (lf 1135019267827138636) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880243) (lf 1130533258238197772) (lf 16577880243) (lf 16577880243)) (node (lf 3309941) (lf 1153051260938453072) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4630618117) (lf 12886311075) (lf 4630618117) (lf 4630618117)) (node (lf 2056381) (lf 1008901984646594590) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 9371765743541136310324) (lf 6241820701) (lf 6241820701)) (node (lf 141303956283625) (lf 1130537660042870852) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122889) (lf 117660831973462) (lf 122889) (lf 122889)) (node (lf 7822338331541218279556) (lf 109962841096264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1135017070146060360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 1098987168514752520) (lf 3416479) (lf 3416479))) (node (node (lf 1400995) (lf 783713207050289180) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 100067236479030) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 9372063005305799114848) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 9076861023945032040484) (lf 3162439) (lf 3162439))) (node (node (lf 1071961176664260774) (lf 918839887569453084) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879316) (lf 1117015864433901664) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664576181) (lf 1130534357884059662) (lf 139104664576181) (lf 139104664576181)) (lf 3359103))) (node (node (node (lf 4764917767) (lf 12886327331) (lf 4764917767) (lf 4764917767)) (node (lf 12953559221) (lf 8264961087021922041886) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 1144013269854961716) (lf 6510338127) (lf 6510338127)) (node (lf 14020088513050138345532) (lf 140754334302278) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 46732801122309) (lf 963880284506996808) (lf 46732801122309) (lf 46732801122309)) (node (lf 1646665) (lf 954863187835650102) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1008922877649223764) (lf 16443613413) (lf 16443613413)) (node (lf 3211543) (lf 936825693675880460) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855906) (lf 963862689703706652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 61028331806791) (lf 963869287847215156) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413930598572) (lf 107762541953032) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3473749) (lf 140753863868472) (lf 3473749) (lf 3473749))) (node (node (lf 31339638464533) (lf 9371864809538799108124) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650887) (lf 1144013273076580404) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 138004279394326) (lf 2023543) (lf 2023543)) (lf 105564056289308))) (node (node (node (lf 1946263563) (lf 900827139937992756) (lf 1946263563) (lf 1946263563)) (node (lf 12953575583) (lf 7896125284738862252062) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 954868686333313078) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953151) (lf 1130538761970434152) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1269907) (lf 116553870327875) (lf 1269907) (lf 1269907)) (node (lf 13490512069) (lf 109962437705800) (lf 13490512069) (lf 13490512069)) (node (lf 6912794663) (lf 9150593976835685220424) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1153056753933271052) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 1144008873822109724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465225) (lf 12886310990) (lf 5436465225) (lf 5436465225)) (node (lf 7449976937) (lf 17181138952) (lf 7449976937) (lf 7449976937)) (node (lf 3514795) (lf 1153055658179723332) (lf 3514795) (lf 3514795))) (node (node (lf 1499191) (lf 9372080982320913285148) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 138551351427196) (lf 2040033) (lf 2040033)) (node (lf 140204444672183) (lf 137999849816102) (lf 140204444672183) (lf 140204444672183)) (lf 107214061944862)))) (node (node (node (node (lf 1204363) (lf 13087801512) (lf 1204363) (lf 1204363)) (node (lf 1405189058262908980) (lf 963864888861179934) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2056403) (lf 1135024765519495254) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 138005084799032) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301854223) (lf 109964048269379) (lf 5301854223) (lf 5301854223)) (node (lf 1613893) (lf 100067102228534) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 8265105215404137693238) (lf 1990885) (lf 1990885)) (node (lf 1157564759124213952) (lf 936838887815544840) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1581215) (lf 1144031961552699459) (lf 1581215) (lf 1581215)) (node (lf 59928820162629) (lf 1135023665605214292) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 1135030259721961550) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309881) (lf 140753058463766) (lf 3309881) (lf 3309881))) (node (node (lf 130303739076749) (lf 9150395794262824747036) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 123156845822030) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415253) (lf 85221680775182) (lf 68727329415253) (lf 68727329415253)) (node (lf 3424633) (lf 1153056758496673872) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 112163273670732) (lf 11074117765) (lf 11074117765)) (node (lf 2056383) (lf 6715425577628246376478) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 954868686199095348) (lf 15101305037) (lf 15101305037)) (node (lf 1153058410315284712) (lf 140750642700356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 663565) (lf 136352327729219) (lf 663565) (lf 663565)) (node (lf 1630279) (lf 138550143418492) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 963882483328925772) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 1062963868517138440) (lf 3383707) (lf 3383707))) (node (node (lf 1315106070263537698) (lf 711654508266242076) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 130306960662733) (lf 116559910895700) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 138005219033115) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 9076861025044543668262) (lf 3457353) (lf 3457353))) (node (node (lf 8781505959233624260750) (lf 1008911880117026844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416773) (lf 1144050656337707128) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028021) (lf 16844783636) (lf 139104933028021) (lf 139104933028021)) (lf 3473791))) (node (node (node (lf 13356032135) (lf 13087653966) (lf 13356032135) (lf 13356032135)) (node (lf 12685058221) (lf 918839887703670814) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 9150548929844295155764) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131228) (lf 1130533262801600592) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 47830836371475) (lf 112155421147203) (lf 47830836371475) (lf 47830836371475)) (node (lf 57729796874311) (lf 1135007172930797622) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1008923977160851542) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 1071933684510556172) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 1144006674798854172) (lf 1368103) (lf 1368103)) (node (lf 61028197523471) (lf 1144013272942362676) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 114359611817992) (lf 1957999) (lf 1957999)) (node (lf 3539287) (lf 9002902928456405270596) (lf 3539287) (lf 3539287))) (node (node (lf 64324987297813) (lf 8265096193911231774748) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761493) (lf 963870387493060662) (lf 1761493) (lf 1761493)) (node (lf 66528440148023) (lf 17181925398) (lf 66528440148023) (lf 66528440148023)) (lf 107212853329948))) (node (node (node (lf 112710479093899) (lf 954870335466537012) (lf 112710479093899) (lf 112710479093899)) (node (lf 17114325175) (lf 963857187447881758) (lf 17114325175) (lf 17114325175)) (node (lf 193520556802128) (lf 1135012671428460598) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445881521099734106302) (lf 1130537662727225452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10478164980977407000588) (lf 123151745400899) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14027399365) (lf 1117002670025932872) (lf 14027399365) (lf 14027399365)) (node (lf 15638257831) (lf 9150539935839179931724) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 7674737325460087685134) (lf 3162407) (lf 3162407))) (node (node (lf 11342758052) (lf 918829991964803100) (lf 11342758052) (lf 11342758052)) (node (lf 53331750395977) (lf 136352328155256) (lf 53331750395977) (lf 53331750395977)) (node (lf 909417) (lf 85221546557452) (lf 909417) (lf 909417)) (node (lf 3309923) (lf 9002947965552190685254) (lf 3309923) (lf 3309923))) (node (node (lf 65424633258007) (lf 900812295054622750) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 1144024268192858184) (lf 761939) (lf 761939)) (node (lf 140204310421687) (lf 936839992360697894) (lf 140204310421687) (lf 140204310421687)) (lf 900827138461597726)))) (node (node (node (node (lf 7158066364012550996100) (lf 123156577935456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516147) (lf 1144008873956327454) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 1144037462332391520) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264484920) (lf 1130512371275055172) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 783713206178758790) (lf 12886237262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97926681079912863791333380) (lf 117659288272982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 9371954895824997842998) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 891820483057057800) (lf 3187075) (lf 3187075))) (node (node (lf 1843393) (lf 1135030259721961539) (lf 1843393) (lf 1843393)) (node (lf 100344827939109294114947140) (lf 1144031964371599446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 9298167936022699835476) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522875) (lf 7674728330355460833316) (lf 3522875) (lf 3522875))) (node (node (lf 1062944631225090188) (lf 7527091322972686172188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 1008922876307046484) (lf 16309182611) (lf 16309182611)) (node (lf 66528305913909) (lf 882790748645785614) (lf 66528305913909) (lf 66528305913909)) (node (lf 3219847) (lf 9076870070726705397868) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 117659287601187) (lf 1105927) (lf 1105927)) (node (lf 1400987) (lf 8264952079822667284510) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 1135012671294242868) (lf 16980353237) (lf 16980353237)) (node (lf 2072827) (lf 1130531063107223622) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 138551351017539) (lf 1543675923) (lf 1543675923)) (node (lf 56630151012359) (lf 900818892795478068) (lf 56630151012359) (lf 56630151012359)) (node (lf 7315693605) (lf 1144026468424073292) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 140751447654408) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552453) (lf 9150296715071022415900) (lf 95119098552453) (lf 95119098552453)) (node (lf 130305886822541) (lf 138550143451260) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 16844488712) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391821) (lf 936857579513495608) (lf 3391821) (lf 3391821))) (node (node (lf 12148170899) (lf 8265042150715703230492) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 900818893198131252) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 138004547862548) (lf 139104664461493) (lf 139104664461493)) (lf 711654507528044572))) (node (node (node (lf 5033287691) (lf 123158389964896) (lf 5033287691) (lf 5033287691)) (node (lf 16980091053) (lf 1008911880251244574) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 9298167918430513791028) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 1130538760359821392) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 47832446984199) (lf 963882483530252364) (lf 47832446984199) (lf 47832446984199)) (node (lf 44535120437257) (lf 12886278222) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1117015865776078944) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 8781587004781436207116) (lf 3522845) (lf 3522845))) (node (node (lf 96218610196615) (lf 105564660269084) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 954863188104085558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 129752774836232) (lf 8523735119) (lf 8523735119)) (node (lf 3473755) (lf 8707800059272789360708) (lf 3473755) (lf 3473755))) (node (node (lf 134702322573477) (lf 9150548916650155622428) (lf 134702322573477) (lf 134702322573477)) (node (lf 2040023) (lf 1144014372588208182) (lf 2040023) (lf 2040023)) (node (lf 69826975031351) (lf 936838892849070116) (lf 69826975031351) (lf 69826975031351)) (lf 1008913529384468508))) (node (node (node (lf 112711552835717) (lf 1135014320561684532) (lf 112711552835717) (lf 112711552835717)) (node (lf 17248559295) (lf 9298113863140357341214) (lf 17248559295) (lf 17248559295)) (node (lf 1843421) (lf 9298059833138968330294) (lf 1843421) (lf 1843421)) (node (lf 141304359002361) (lf 1130537662861443182) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 990895282651873420) (lf 138551552344142) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1044949476249747652) (lf 963882481718313036) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781959) (lf 9150548943038434689100) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 9002947934765865107470) (lf 3326247) (lf 3326247))) (node (node (lf 15570641062) (lf 1008901984512376860) (lf 15570641062) (lf 15570641062)) (node (lf 663629) (lf 1008916279237279816) (lf 663629) (lf 663629)) (node (lf 893009) (lf 747682759690207244) (lf 893009) (lf 893009)) (node (lf 3309929) (lf 9076861042636729712710) (lf 3309929) (lf 3309929))) (node (node (lf 93696104730989123407855638) (lf 1008898686111711262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 1117004869451841612) (lf 680011) (lf 680011)) (node (lf 140204310192311) (lf 1130533259983028262) (lf 140204310192311) (lf 140204310192311)) (lf 963857187447791646))))))
set_option maxRecDepth 524288 in
private def p30659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443e1438029054144162968566a1ff43e42638217039643fc8828f28a1ff161c87f429f89ee43e43078289098e424c78f82a1053e0e8c188910f1e56184c7948f2d0ca2438e871854ca21f13dc87c8289098e183c8498f1f05420e8c796910d1e520ea4785510d8b0e19442e1510b8dae1b8a884c18f0489441e27a829105ea0b22882c1d31e1543fe2e483a3076e43fa881c12509de056a880c6351e5943fe1508f1ea1f70a2487d50f385120b0c1dd86070cd643ca87ecf2b21f7436478850f9804a3c2a87bc17321eb06ac879c5731e4d43c63148f2ca19f07c430b81d30dee433a877c005002a13541db82b2a1db1cbc3ce90eb8d72016a874c7630df9439e014829ea1cb12cc28550e3894a170a870c1d301a5437e3028561095d40a602b90288ee70a3c3b950dd83f6433a86dc2cf05de142c25b8f1ea1b313ac1e182c2a1af4304023877f21ab016c106c7630d7d082e10582310419434e26486330a3d1c460918710a19f049486750d1824a056484dd09b00b5433e271804d02b50b1614882c4a19b049405f81f102b6432e07286fb21931e0c36850c780aa0b220f6c14303d307b411481e8a00b015c80250c5879e0b122e6c2f9099614622e3c5ef20a915562e684970b8d154e2aa84950aa5430e2ce859f19a54306270850aa17f13640aa50bd80c2020a85dc5870b8942e613a827902e542ce13982049e8b3d0c7a3856f1e8904e61ba838706fe33d2016c123005a04e2336c5872165027e030809e8c1719b420f46078c0e127c30550b784da408a0c4c0a3031201840d147bb8f761c7e11287230e3d42d63da870f8f321c3a859c4f90cd61812858c19d034a062404250af80c20212856c0f101d60212855c3970b2542a603080a0a14f04bc0c4801ea14b07cc0ad50a3802612ba850c4ef05830a24160478d8f061e3284fc1bd0489427609684fd095d426e2b586b88ddf1bbc3cf86baa09b0044826509985c60b5c6aa5097830e06b284ace17039e37023a6c7990e99163625786430b1a107a849c2fb0a314246278851a8f470ae47b846af8f461abc3cbc76708e11ac63588796a11f109c324508d850e0a7a845c79d0e5d4226205841d0689421e0f98ac8a10b048c09c464b8c76092c325508389e2146283ec64320f9420614384b705ba0a7a83fc567030e091283ec589083d1c460e784b9006204ea37bc2170dee1e743884067830e019c04f507b8b82196a83cc303084a0c8283bc46502210236233827d0cf502260448007011941d621e82a5068941ce32084630bfe19e21fcc5bd0b5a12ba193c63d0ba6198a191c32307f20c9a838c42308d941be31f843f0b6a197a836c2710cf541ae1e490699ff21b9232ec4430cb9419e31f865b0cba161c26784ae8d471aec350c0030d461a82832c533061d418e32085e70cf210342c9506188e619a482fc7af0ec9417613d867ca0b7132c1565059899a05d428e5057897204e282ac2770ced414e1e782caa0a311ac090504f80ce069c04f504d802e0282825c1c5048941260de82068e273fec389467d8c8219f238ac7830e291b1e3cf86c68f1f093c09046a98d521e3a6d7cdaf1b5a107a823c4d900760ac2822c7630e553fee3cf86ee8deb13d482046ad8d5a1bd2035c0f100d51b867fd86e0a0870a44163504185220b2281fc4fb207b140c0d75029852240a281dc1df09ae162c2e55039827e007a81bc43508522ec281ac45308ba2e5a812d0250dc140ce2ab81b2a0630d6c817c6b30dcd1ade35b86e08f6f134c2a846498c7619223a3c7b70e8d40b62968564a05719040b984fd0a0219f2814c5030591409e09681728e8b1d14812c7b10ec9408e0c381b2a043113c214835b203f1adc3a2501d85220b3280dcffd08e54066096850302e5405e08b89fea02b045c50c5013822e3382808c6850d0e19fc670500f8f621d12394c7290d931e0c364500d8b0e170a805c6830a962dd2804c63f0cb9401e3cf8726a00b140c0b850038eca1d4e3d88752a0031b5c3b346b38d661d1a35bc6b71fff1d942394ffd9f661d9a7fdc7b10f413fe635887549fdf3fbc532811b12853fbe08b8fee9fef1cac3b186f29feb045c53a4ff384a23f2a7f8c7090f321b627f7c113137919de32086769fdb1c9c3cf877c9fd703b407880a09fd31674125864c9fcf1c243cc87a69fcb061c0d74fe389e614627f0c1870a9205040ce452389261812290c5210926148a7efc49f094a15927eec493092a15927edc19b048a04cc0dc81da9fb31ad43d54fd780da3f5629b8fca9fa713e43024a4984d229223c3c6b30f0d3f4631e845b0abe198a7e2c2491f893f3e11c81b69f9b04bc09882449f97061c0d04fc98dee1e743924fc78c7e097c2a5865e9f6f18ec7db4fc58c7610d42ce864c8daf1e9436b4fc3827a095c0cd47078f4a1c1a7e0c293052a107a7dfc07f0292068a7dec1bd1f77061c12b82449f73039c21a80f89f6f10d4326477389aa0aca2b5c79d0ded15a62b4849d0ad5029e04b8fae814b029400780a68d3f1a7c3b984908f6f1e243db4fb5828605f27d9c7a50f453ebe31e8fae9f631ec43704faf88ba03a42af82690cd204247d6c7b90dd31dbc37447af8f621eba7d5c06d03411b7612b819c8d6b1ad436e4fa99dba15cc76f4b8d80e62e327d3c371089e11ca23bc30b068511d623b83f508e9) (ReplayFast.packedGroup 6 0x19a2166c62305991bae39186ea8dbf1c8c36f46c38e461b0a3a1c76f0ed91c863b787428d571c8435547198e421c62360c7210d811c063b187008d4f1d8c35346d38ec61b4a3a0c7890e811cde3c487368e6b1e6439a47098f321c2238ec7a50e3908963d282248e7f1e9439f47398f621ce2386c7b10e191c0e3c887028d4b1e44352469d8f3a1a72248c77909211d6e3bb84908eb31dd424844018ec2100239ec75d08011cee3af84008e731d64200471d8eb61002184c73d06111c0e39c83088e031cec18442258e3a08920c2c70303091a96380818480071a94001469d8d3a000a353c6a700051aae355800286af012c1ab506d80a2440a832c291218d416e09590bea0b3190c855504f897e00b2823c051214140660769076a00b0a4c832465d8c7e19727e3c64120d93ef6147905a9f6f13dc82c4f2d80a6413a061c0ef0185164e32185928ceb190433a46798c8219e233dc6410cf505be096816e861f0a4c18740ff81d603fa0aac12b02a9054e0958152829f04ac0a7415182560542157c28f055d0ad614782b48a6b191429a465b8c7e196a32cc63f0cb1195e31f865685970a4416541c9826207221d0c2950741044607681108cbf18fc32f4f2b849a3eda158c28f05610ab614782ac9e5309dc839408d8c820232793c05720313c8e14790469e43110c7e34f1f866a0ac278ec2390466081a0d2c6990b6a1a5a0cfc19f04560692163c29107760b1a78dc4fb20813c46296854c835313440d44f0b84e63ef237fc7210dfd1afe27c86be9d2f118c82e475588021d541e4479f87561e063b3874b8f4a1d2a397c02900b50a8614382a082b704940ad472784b6091235fc66b0c050b36267910c8593009402d4173859a0f7c16682c91d2e3c2c1f880251e3a0a440b98f1100861afc1708f1f0e4e0b2c27d90048d7f0a440b9805b0d7e1d8c37e85770e5e3c9c27d82ca8e5f05cc02b8f251e350b360b982cd059e0b243978f1d0f020f3c7958f110c2a07d456a902904151e0674b8173059a0b8478f82cf05921cbc7858f1d052205cc7888727059613fc2818f2b041618540fa8ad48e4f05cc02b90ef1e36433c79442cd9d2e1cbc1648f0b1e3a05cc7908f11004a05cc021805b0d761b043cf87210e4e1e041668f2b0c2a3c8c57b42cd804a010c02d829109fe3cb478d805705991d563aa87990eb93c8e0b982ef1e463c7c1888287096e439a796c17309c643da792c4e302b13c861ee83cf15ee18547954ed180aa4072164cf211d2e011c0b982db09c20b2476886bf0ec61bf479281591e353c9614490fd0a023c92768c04702e60b6c7684f2582e615f42bb8f251e5a3c9c830c52d0cd61592802c5771e4d3fb67f690c09e4705cc26f90db0c2215f42bb8f2d1e523c9479384cf0a5a19442a6472f82e6141c0c042c982e60b6c802872e8567013486641739e4644041648f1b1e3a3a5c0228f2320c2132479481731e561e0c785417382e63c8c15984f505220b3c862506185660b2479184f502e60b3c0bb851e8d9b011427686130d990b2679182b309ea0a440b982cf00ae0b226f0c45120c11e0e0e986130ded0ace15991011e451c6e26083a90b4d1bde0f986f721491b4602380bf0d9707ec1e190cb22050ace79086cb1d2e3c740b982cf1e460b540bb8f1f0996147c2798f2b05663c42365ce971e4613dc84981728bcb1ec438d822485670f0c2758173059e3c8c16a90f91e3e0a3c26585e5056600e488e46bd8da21e0c35e45e583ea0edc6f08f290d96161430987210f261792849c2d51e3e3bc626590929bc30e8c1db8f0b1e5202fc870417382e6378402a8ef1015e3a5a6f0cde102e505660928158a1e3161c30150b983a60ea4069435789ce0d5c16050058f3a1ae4768d0f900b537867888e971e423c7401f90f900b61afc3b186fd1bbe3c6c029911a9bbf07c4881417382e63a5a395c12d20091b3685285850bca1cac37f46558be6082a245c28f0565122624a8566834f1e7436641739e46441c0d38173096218cc79484bb09823c9478f82fb223a06a614780390351069e7908173015e02cc7788ed100c2011c24490f900b61b0435c90f70e421e7478d87330d9a04b427b90fb1e5602840518101217206ac0d38f11091607bc88980e08917122c24482c3077612c46f08ddf0c0e182404684a50b1e43cc1228f250caa06642a750a5824a42920b9d11902e643c487a511d81663b4288dc0af1de105ce0b99119a20e3c8287fc4a10946007a87bc1250d7e1d8c37e8158a1d30a240fd90d922061cc6874873082e705cc87acf2b008e43ec397879d0d7243e484dc04700b505ce0b990f6853f1c9c3cf82818d76016a0d4c33f056105ce87c909b1e3a02cc76880af1de243d4023805b025a011c14484f31bc2377c36087210e660a7c0b981a9034e06ac79384e705860eec85486090c0e043c2c7867b048a121414086550d350a7e35f87630e2e1aec3cf8727051207bc14f90fea1eb43d487bd0531e4143d687a909b9e3643e40228f1d2136440c0f88f10a0a70a4427982f520a543d60968f2509e643dc0b780af21ea3bc287bc0af01663bc47688f2509e604b487b806102ba028a88bc4f70a3544562f384ae8407162c12242018402080c1225113817e3c2a395c7210f2505c609681708d531aa43955111824a0114852c4ed2149)) (q (ReplayFast.packedGroup 6 0x117c762514f8872196a390c721063d45360ab81fc9e9b092c7a6864ca297099422c80dd0bae042c0ff86e58e1e1b928a4c4f920cd451e3d78668a28b0e6406147518dbe1d4289ac55f0cd144b62e98666a237066c87ac4d302a543ce12684350a6e193a85ad0b503f9262e391898aa1c316540f350bf86060d727f3c053003d064e0c982450392125c2524fa38e8611b27d0c4f9217d3e6613486671f5a04227c6c4f90c053dfe27f82c49edb01b4099819a9e9b3f9c0ee4f378cd21d1c1ae4f2f84720672792c06d033d3c66216859b0c993c3e2cd8f2a9e0b1d341d543b38766107a774c5df0ccd3b1613387318baa199a390c7210f551c4e187841e894b12942a645cd8b9e08221a6c15d03590a7e359835a842f130c0e88712834f13248a2402d9e9a173410b8ee9053e00b41a681a709e23b1402d86bb1ff6130c7d18fa08b9b0a7c782802d22023dfc76282d922523e3210bc29f1e0a00b48808f7f034e13c4762821705aa0b647b68f8d2236173210bc1a7042e3cbc7a6829f1e0a00b48808f7f02ea3cdc774834d1e1e1cc2774d1351d8900b60d382fb00591c9e277815885e717242e181bd0e4d00b67628f6d00523c141798f7f005a014c79b8f1921c21ae42b587631e9900b67b682f31efe3b1401482cf069a3c147928f2f098a00b4774806121c21ae47828f99053d4386167834d0e613e6687a80a303563cda792cf6d05e63dfc7628029034e085c167834d02ea1cc479b8f4d1e1f1ae4277912c869b0d3476241a79d8a069c1a6c0431e31069e7cc81a71efe0d3414f8f0505e244020d3cec5226a3b147cc82db1e0a0a7c39886b90ad6069c78c8f251e6e06ac87981ef1e0a3c3c8708101014943ce02990f28e63016c7624217853e3c1410b910105e70bcc1788f8c842f1cc476282171e5e009c14f8f050f623cdc02290eb1efe0a7c78287b11e6e13bc8968f4ca28b13c4317851aa287118433c47319e0a0a7c76282cf22023dfc16d87311f31440602a8f1a8e630a7c2789100842f0a7c76282170e620b3c78d8f7f05b63e6427884cd0a391cc610b829f0e623dfc27d8f1b07ba4072840c3a92101085e78280551efe3b1410b8f9905b61cc2893c4d905ee1dda398c29f1e0a1ec479b8f191d8a01147a6820b224e1d8c0f887310dfa08341f6805b15a600a41b98f6d05ee3e3210bc29f1e0a1ec479b80551efe3c6400284cd02a6072c7a6876303e21bec38a82170c1e42423d8c0530f6145060f88212a27f00dc0a84135839e04d273cc4d91cf144f60ba8152a27718cc28c51398b1607227d1d1331f4544c61789040a24b00e4157510389b200ec15a500580ca4012880cec5059e0b54892851c9f3f129424a85c89cf300ec245402d80b61aec7fd802c85e702e4762429fa2023b1405c8f8d05fa3b1405c8f8d01663ba48988f6d00523c141798f7f220639e401b8f2f098a0a7c84683111cf7120c1c4429f9d8a00a48818047053d39e676280b91f1a02cc77491311eda00a478282f31efe440c023805b1d8a02e47c680b31dd244c47b680291e0a0bcc7bf80471f3e39ec73c86bb0d723fec2b584e91e6e014c87e8f2f226f1314842513189960be43bbc0390eed43f60ba90fc89d313a40ac4f05a2623c1289ac0251e1d130e0e884c2a26713243178518a26302bc762512f898a4232896c56b223e3c62179c4f505e5130e261813a86170c2c29a512b837a0822389c713042d440e762910305aa00e47b6512989060e32893c1571e9a3c6410581f1159144962658f6c85e70bcc832416f8a0605ba881cec5059e0b6416a9102a247069c37651218066073c09d511f809a07c40ad511d89ae054a88dc6351f4544660de82730411444e2499040a21b095c7e551039f1a3db42658776a20344047cc4ff7898a42147fb82a0a20315dc7cf50fd89ee133487dc17102de054c7858150a1f313640a950f7846606827f4c4d902a1101e243838c869b16047c64347868e101c1a64ddf8cd63fa21a7c4ef00a20d3c6ef50f589de014482bc56b02b13fb625b8fed20ad43ce0d584fd204d1ec60d587b0a1d309d410450e7873e163c06150e1817e038286fc5a9095d436e3b28470a1b309ac14150d788e21c743b350d1837a078a867c1c520b143360c784aea197030c00f50c7893a1532862c277048942fe7ef860ca15713ec80e50a18b0e188c35f5093896a185c2855057805e415a840c4c105411cc60f88730a0f713cc31290f0a0f310541a2507789e21472839c46702210c36186806aa08f18cc1dc4731a08e1cc48365057863242026efcddf208d40ae289862d0c66164c257500b9fba420a7f4cfdf0d7d3c7e278902c9bbf1ccc37f81588f6313f40b746c98d92000a3d2c50305951e7621484708f3313e486f4791808a43423c4c2db21ad1e0e340900a8def011437b46cb80a21b2a3bcc12d20551dde1478f1e8d9b07cc3664775808a1e0a3b7c05121d11db614490d88ec701446ef47618246415a3afc63f20f50c9e22b83268ebb0d9483c40f981ce03e2081c0e9020504260748108826f048c09b4135824604d209dc123027503ee07380fa81eb039c07a40f781ce03da151c2870545042e074810a820f03a4083410581d20412161c2890585199631e86648ccf18f433346638c7a198a391c63b1fd1193631d864c8c9f18ec32746698c7a) (ReplayFast.packedGroup 6 0x36ce00291c5006e0cec17e8db29be700148e2803700720b3c6d7833b1b6705dc8f74daf9b5e0b5416f8e3a9b5f387416c8e209b57153403f854e8ec3131489046f5800a1bd2054c041000a441a020c15901a2010416781a90ec20b6c170903d1c3a369c00291e5015205ba6d3cd8d02b1367e0958037003d010602087618ec203426ccc197006e020a3b0c0ed0ec2001405790a91b4d1d860ac80b91b1a3942363c039067e42b20b7c0af1b3d01062c0804101a205640b7800500aa36348f3416f82de01043b08159047e08d48e386c68ec302bc3b0416f8b02010414880d11b2200dc6cc8057047e08d47f5816e9b33015c8e8913123cd365e0578d9682df06cc0c0816e8ec315dc20e8413081610647f58dae850303b4854404181a2395402080210052009c012858102b203ac0788e270116065c6d9404182b203ac07880410b0202146c680830502065c3968e5902e50a061888dab1c4d010601b800500823fec3b080af1fd63662020c28101e203b40238045008237cc8e78da29cb31ab43b04e5581a2056420e84130816106405780b90aee36bc72c8d8d1c8300147f54e2786760cfc7104dfd832e022a6f3c413046a08ec20c85930ca219e26d5c4b721190d5e6cc83571bcd0bb61768daa9bcb406c3274dab86663c8a38dc0371b551aa6354871a9ba70fc41c64dab89a6065c0a84d8d867642b26c3c0ef01e2129c254801e9abf13e42b341599abe3634720804723ae389c0ac8de5006a374c167805b02b237946e98d871caa0bf47328d8d1c82475c71384c5006a0b3c116840b0d7608348038ffb0efe0a84846813b21820e8c18881cb0b3e183c73a838b0aaa12048044d8d9b0e39541788dd282b305640028037238905666e98d871caa056417e8e6482b3357c6e98d871caa05641788e4082b313848eb8e27096e363405584e11b56011c8eb8e270052374c16790eb008e15ac7f5805302b237f26c6c04723ae389c0148dd3059e03ac0788d8d015e36ac0428feb0622014c8468dfd20ae1c928ebcd871caa034401c83352159418611f822d01d603c40428089006e06726e9cd8722523952160c2d50581364607780f1025a015c00f4d878172357a6c1c3ed07b20b126c0c45f021135fe21a824d0c9d35ee06e85df1ba505be02b816e9aeb10d43274d4181d603b40904d39a0c2419a3b1c4c70026005411d841909e2475a37dc3c303f62f5a364c6c901a51b1e27d91048d43477c6ad40d181a202b40578d3881a347140688d391aea01540298d871afe35ec6c087630df61bf438a820d1b0200fc6bb9141004a074c02d8d91059e0b548778d8281a302cc69d80b3238a014c6a3812500aa354c1448d41016e355c01f823f045a03ac11a823b23c634f46a58205017e00ac0f887630d961be437d8d6b0d8e1a8438a806f042603444ae81d3074606841668d66a3ff12642538550a3fb19fc32d51c9847e08d48e451fb82ee14728fcc4c70a5a13c48ea854ea3ef04b40bb51f58b52164a8f9c5791ac547c631a8518a39306bc8e451ef898e08b4205851d0a42127431986350cb615328f6c0230052360a8eac519045a102c8ea51eb8a3247a631a8d6ea3cb0b3c78d91e905c20b6c8f251e99aa60b4c6a751e7815e369281ed03d05c20b8c710503d9aae0b746a740a9847e08d407880ed015240f483251e5a26238728f1c22d01d608d40768483050604828f0c4f920c1477e2c08d56a3bb35bc328854e8587011c16151db8a5a4272158c4d10561476626882f705630ccc15851d5a276475287fc0ef01e243fa292c5250d3d475e2968519205614728eac6350cb547168e28d391fd602b469d513b899244ea898c4fb2261471605991c4a3a70bf428c51d181e203b48e7c1ab0151473605081b2a34b114c8d251cb879e08228e4c0f101da02a28e3cfeb03590146277805102b1471607880ed015e02846ba475f887e096c3af51c382ba05fa8e0c12f025a06b28dfc4510c7a039c214871ca37b06340d951bb851e0a4c1a151b9884a0c928dbc5af0b7e12ba8dac4510e62417c23851b3889a114466e51b1893e124c2e4473184ce1cc28d7d00108e146b68008472a357025c1b981092353409423a46c38d861dc28d3c4d5091601f407f51a58212468e812847084df09bc13e8698a3430e341a3519f9eba3ad416a8f70a33b0b7c16e8ec29ed73d9c75482e31ed5466e0b1820aa333098432d5197a00a107a8b7c44722dd46560af8176a327058c0bb41b58bda118c33c41b1836a08cc0d8519187261ce28c7c15d041546362ff8208a317057478ecf1d035d46262668154a30f141c30c518584f619ea8a5c0972295460e2ab815704da06ba8c0c4270e4545fe12a90088cd309a422f8668a2fb134c0a8517b8862193a3ddc63d0baa06ec3dd8666a067023c819517989a6053a8bbc5ef0cf145d61158227045205740d7866b040d45ce0dd821103b545c626b84d30cbd1cc62288730a2df0984804516d8f5e44d27a6c5a31e990c9618183248d171a2c8b5c5b70cb545a60b490b2a25b115c896513588b644d28b3c24b0b4619323cdc46d0e861e6a8a4c43904be11843408277201219e433d8541229145960c3827b0365458e22e8269226945863d8820aa2bf06f48aec13d03c5456e27b8518a2b304f40bb5157837a079a8aac40f0691454e14b8344a2a3))) (q (q (ReplayFast.packedGroup 6 0x3f40409196a2f7170c0f351679dd2274a8b1c537068545860398741064944f611c81aea26f1de4029833ca26301b428e507396c62e9c8398a18a25f08e4115823f20d5448604d801ea22b08e411581e69b1b02740af81b68b2707042c946a98d523632883c1c10b56418a87fc34b05ee0d22875c5950b761934795842d13ad43a621884351391438e0cb81e89d2f17b474b50d5837e007a866c2571f763f340e084aea147111407f4e558bfa3952840c1af207a06ca839c0dd020d41ae7e690cd0489416e6458097149d415e01b90bca07b014c0b84ff7827a05ea7f6c1c10489040e06e81029fd3125c249860883d737840f54fe7848a3f340c584ae9f93301c04b8a2e9f332c041a889509e5f00e415a433b86760e2a774c09708ba042273dc7271abe023273ac5571ccb119c13e867c9cb3158c2574e558bee12ba192c369064939460c5830a9c7715841854e2784ba02047e54e2184ea091270ec0dd08b2041a6fec53d22f537de0a281809be712bc6ee816b040d378611c81a29bbb17a42f884ae9b6706f48744daf827a06026d3c1870339369631e8de082b318c40ac4da3889e46aa6cfc2d71fd934ee26a8d3a8583011c1604d9d84ee46326cdc3652371366622f8f98826b09640f34031806204d26cbc0351fed061609381848d4b049c352470385161c0a184c28b06111c0614587009aa7117c6a94d4584ce3512379c25b0de51476126851c9b2310b48b34d8d806642023b6c4cd2279013e027876c865b134c1964d8780763fa26bbc44723311e9602b87a49adf00ec82d4d6ba2c6417c7d34d6784f6158c0b08fe49ac710946adc37b08e5355e79181a90335354e13486669a9f3ecc8708f2a9a97096c2e081e69a8f05748594d4588ae3ba269ec46104ee19e269dc2ad088a469a1a8c43306a134e6226879c949341ac08346c988ce09f433e91610679017602e802b0d9121f6229863d08e637843b285571f6242dc047810890ab099c524476388e21d8682f8666869b09cc1a6472788ce09f433c46f584ea0812379c5b70cb11b1e11c8229027a0672350c1af036601847f3452584ae3cbc0f2451d886a03ea275c27104f62f82274c54b0cb90d4603980fa869f17ac88a433d84fa41ca196c037032e055217dc32d067a107a17ac4cf23b50436086827b01490b3601384b90f110ac607780f11b3d0a06296823589f615920b7c4cf21c50566328812389021a4a054c5b50cb5022e199854c8083022c02080a905e20bd435040a98152010406881590352022c0918d5b1b3640f2091c0d10522131c27a86f51b2234e48fd40a98082034404581590152356c14086f51a7603446cd8d57052208fc077823501e236440d68855003e1d8c6b1835117e502a6020815901a2366c8ef408b82b202a40688d9b0082477c04580411ab502a6045804102b203446a98d5b01521b1c17f40a989c2010406882cf05ee353c25b81591b1a008401b8d3d1a8a0d3c7fb86f31ff60ea4822877d1ace142c267860f1ade1944091408b8082022c17d82fd015205bc27881590a5a010417d8d4f01a20b3c07580f1059a366415842cd81a2131c319851b02ee065c8ee40a98082022c17d8d4f05fa355c6a980d1059e05646d191e901520ac48f985871ade1afc1ea82cc8563352c6a280351ace130c3799045210234f2054c289008235ac275804105f6353c0ac80d11b46351401a84c509ee04b416784c71a9647a40548d6f0ca2048c39686ad0ec234f2091c035098a44bc15083110746438a054cd4b1ad63514091822d047610640f28d670b26184c2c281d1098621f43768525095d022e0ac84c70082022c27b91ea8117056426380a90562001401f804102b203ac07880d11ac6351c0d484e91a9e05bc37c833b1ff6022c0cb8d45069f00d489b42b1808205648e281a9056236cc0b742b182b247140d484c70082361c87f91d50a9a0cec0b7cd531aae358c6a78d4705a20d3a054c4f10ec647e428e816f238901060ac80410e4e0b3c0548daf03520342054c15901520ac2393c0d10152056405c80af1b1a369402a8fea8503015414042b19b1a0342020c0a90082369c068404180820ac405c8e3a8563034415882811b390ac602a8d9c80831c9c01180251aee056402080a90e4e0ac40138d9702b202a469cc0eb01e2065c04142b1804e00a407580f1056247b46ee833b1bf91c9e054815901a2363439380d11a7236740768dab80a642a26d1c1750e3534e611f823501da06bc0528d9c8e4f03440ac8041098e14b469c854d0a9e0cec0cb8d9702b20cec278852d0ace1c9c0d58d9d8172479a393c15906760c4402380b91bee389c3938fc9225d365e05c81729a73056406880a901d603c4042854b01050d5e00a90a285630be4158416f832e05da054c005238a00dc01c802102b202a469c8dab1c82368c0238d9d1b2e05bc02d8dad0d72422c1ab4d9d815e36726d6c76121aa1bca6d1c0af1b4536ae00291c500720b3c6d78d9b867639ea69cc0411b3613dc00291c5001a0564263852d1a7242726cdcdad000a4714005800d02b201042638dab000a47240578d9a9bcf104c11a86810cf536b60ab80a9000a4714005800d02b201042638df31b6636b46d5c52d09e212bc69ccdab0a5a002c006822d0816159469c8de69b5b055c00291c9015e368c6d2834f1b59) (ReplayFast.packedGroup 6 0x77c0ce52158c7e1c9c046846709f24852919c257032e03fa906d20d033947b674b91ed04ae48cc141813d241a04f412b86c703c548ce09e82572469440e15a91030072066a914c257029248a2901c4a1094e15928f6ce9704ae2acc13682830d06045c91c8b24a3d309c48eac6830505416e12b85bf0a8e1962809c07301ed3a5e74b905b04da09e40908e9720b609b466290131d2e416c1368279247632e42188231026a09cc13d8ce314be117c0748c7304c618ec77483030dc61ba438e87b922a2337c2dd8ccf07260f7c66b5199849a0d428b6c5570cd1435604b8cc4a18f09347dc505b9d2e08c412b915d15653a5e86a905b116222d4923916d0c823a5c0b492369d2f416c809924721aa45b48cc8a5f18e6099474b8557198a025c22e83751dd21b9c359835d060632e491d81209d2f404c923905b21aa45b40c381b300a6023c8cc8a5f18e6099412b8e9719ae116408486e32152493c7e18fcb033626dc840814b2476431a8ccc641116222d407692571f76057c8cc91ed136d45b682d8ce322da43ae8758a5ea2db416c86a924722da0574572516da0b6338c6398267248e061c80991e90366155c8b68cdf0baa19943d9924f23a945b6923818720b6338c639826723d206cc07690d520262b9427e88b1116a061c12b813d23da057c0ce89b70a5a46648f2916ca3d3416c9239013198a157c1ba91e89d2f3a5c231869b230943ae0538cc4a1ab416c45a9247030e404c7f281ad0aae023c86a8a5f246619049018cc508ba0dd49268c7304ca43ac37186e70dae1acc1ae8303197248ec4db92530a3a487403680d0a477095c85152339f5a338a86ad247030e06b47f2905b116222d412b80ed013a026c9198641243a052c0ce84cf21a948ce82d88b51162491c7f28187035a33141ba809d0aae404c6718fdd23d2099c63981bd040e13e491d51e9998a116c0478257226a3cdc3d98303249e32e485189b6a1d73ba4662505ba1d6491c809811720b6061c12b813d033a14dc020815f050647b47e1811b0fbe48cc349864121523eec81181c105ea07a282dd24721d647a40b4905b04ae0a0c09686930c82208491b523ba46e190c32284aea3d3046c8099247022e47a291cc9ff014e2c328b6d23d2139416e12b924705061a1c08b90eb025a404c08d916d02d2416c32284a7246d416e0de8209037a095c2e7923b100e1f7c91c89269f5f293c645905b1f5d45b608d825705061a1c8b69012a4af03b40c3864124223c2c81e833ca2db2b4c592826722d94956750925185a63aaa875d15904ae491c1418117202643ac9238fe5030e06b492880152026095c349864124aa03ac90e814b033a133c0f45255a49a47a2929c005001e095c0a5819d0336152404251e993fe2b4c4a88b0d04ca093477491e90dc549463499203830e095c32080a11fd642a400d819b029648727d6c2691f5943ae12b8283249a1a1c08d9251151e327c4f48265240643aa928cfe50aae494487587af0cd2293c1339220a4a3269449e82651f59493e12691e8a49b06f4102516d961a25448b690ea9e133c240578ec8a33308e40df9198a3d7093421a91eaa37346e428e524b8f4249263d78d44a48f2fac12b9247156604f4868813d030213dc813811b027a095c0f18005001e08e40e086c71f86131c042854306ad491e8ac8ab2a3db04f412b81e3086a093411c86c71f8614dc8f650eb886a093412b86d50f421474875864f00da079c29b82390341027e279867c80cf019c04f81a0a1ab095c0f481e702924352922c5d51b31490e08b80a4a47706f491d523984d2117c91c524189e6181291fc3a1083d480622c82691a8a037490051f3849a03cc7cc8fd923e548ee8f28ddca473199c6a787b2a46f3c2c8e880f10082034400f853700fe41827d6c187035a3f9404785571f5a3602809cb23202604f40bb815d1839404e8098a8d193a48dc91c923b246704f4919523d8c86433291dcd311a5a17546cc80971a2d48e609e8ce11242095c3208177030230740c3815f033a3f0c29b84c70082487485490b6a3333f0c03a9198a46f04f46708257050648d611881e2a467060431781e89f5b3eb43345231a3ce12bc6ee8165040d487613d921ca45f17bc393522d98fa142464d522b84f23eea914c07b0335489e22080fe863710c418d864ea43f06f48f28f0b0c86487a89bc46704fa44da912c5ff0cf9488e7748d14a44344d453c43f587ea03ea90fc1bd1e1609cc3228df29bc3095c6f081e2a43b158c2b090cca43716e490cc14503d1485e1bf8cfca0e72e9c22c9072a217442c1a852159f82419a909c14303c5484613d8563035e483e2808e64a41b19440f4520b8c8218fc698520982ba1bd2903cfb11dd2345a902c9e506a2340a1fac3f50ccd480e7d88ee91a3148067d681068b9b17346a951fb837e45128fcc13121a947ce6fe8b00a3df05ac7f250338cd240cc6c051ed80da47ae3278fd90a3947a67d986d7086a1474327806d0a6e44328aac40322a9479e322818b0489479612b814b0b7207928f1c59503d1428e04090a2a3bf052c2dc81e8a3bb0dbc15c835aa3af3ecc32751d5822626da8e8c0ef037e3eea890c09d2241473e0a481e8a3933cd478a81f11e91471e02980a2a3733f6479551ab934a0d4464251a7829242ba8ccc07b003d465e2ca864ca31b)) (q (ReplayFast.packedGroup 6 0x435452f41b78aae06da3ddc267042206ec074845f1aa636643dd87b5011e060c387914d03594b5e0538c4aa5ab327c1088d2ea5a71a0c09052d18a8a16cc32b522584ee489286fc4430cba196c29f854521bd4b3e27a84aea59b16d432b52cb8cfe48ba962c00501454a9613a9018a4f3161c8d88604a46f10fc2e44b9797622e5c4b451f38a2e05fa78ec27302ba47cc37487b91aa619a42e785571e3947ce6c0808f259a0d32839c2770bde3c4e3438678972f2dd48f98a19246e2d8c1c78b5104ca3c4c95286e31dd22e5a789cb3b23e6286491b8b6324f209ec1c78b5104ca1a1c0da9073174e1b8c06e86e51e2548de8f992c516762dd40ae826b246e4b2c89ed18f1a8e19ac89e52cb84d60a0c1148d46a46f2864126843525962ecc36a82690a3a02b491b52cd8472351a965ca19167609cc95d8bb28dcb093437252c98386351a1ccc399072e0722963c0c501961aaa364c5ef0d914b168f99017024147ce08b8b74a02f405c40fcb23103e2a828f7c2691dd22c3240fc11712a227fc1288821103e0e3c562826b05062acc0c392b9164a190434391f316423f143d586b50a3a01b40688fcb048a15242a181c51cb247bc257516182d206b23d4d1610f514b0e0c38fcb033a00dc2668152a58301fc03c801f257f070c8a252bd9f8a16743d387ab0e121ad428e806d01a23f6a95dcfb10f5e173411c9032a573061c7eb87b30dc640ca95bc5570b8d4ad636f87ad0e46306a959c5710c9d4ac629b8346a02f2b9480b825115414abe76b8c4aa55b075c795501795662b9459189511542405c955cad31fae1b8c76b8b0ca553092421780cd01f14a967d992a49e9b10d40668f4c9faf093421a86d71f663f5a819c26920654a9e8cc8fd91bf938761328e1ca54b3f145d752a3849a10d436a87a11faf14747eb864ea543099c89a50f9807643e2372c6d71f663ee40e98f2a83ff037422c81ff0dca041a94fc4c90b893fc6136828283bb3fc40ee529d8342067401b911ca53700640058084a53316dc9475297806e078a94ac5d50bbe34927d7c5c11f5e4a1a949c1ad0a5a4a460b085649cb3158472c4eeb89fa15921c7c38f1dd54a3e12d81e6a51b06b40d992032139497e1cb841e9f5f1c6c0f44b8b9f5e327a1c7d25f04da2e2c12d91d5022e0e3a945c01b001a020a0fbc1f70da94a2622f8269020d4a1e12d85c1087e197a6c0c2691b014a1621e834b082a0ee2676c375070a33b2941d2070da94a0626684c903d149f636a8fb11dae345a93ac557011e06c25c5cb8b1dd5497628086089717046c5c55219825e04b40d752138dc23b5a8ebc4630cf936ae0d98dab035d470605091c082a3078c9328150a37b3ec476b81f71a3146e67d891b9193e2a3c76b8d18a3731ebc7d7826703ee48821c7c38f24f228628b6c5570cc544263229108a06b029c68b41f78f5e45b431e826501d23ec43d78d8103ee023c81a85e4a06f029c4e95035830606ca5c5cb8b1dd70e3c5ba4b8ba4be0e3c5c58aa11dcf06f46a34b8ba4be09b412791bd01a20a0c90986930c823f341c78aa116c62e2c2b08563172e0e3c4b488431762093c08b8a191dae1b8c7d98d4f1e5607042ca92189daf09947744b8b871e484c8de80d115422e2c0569275071e2ec44b4824d206e2d8c421925f04da093c14186930c823f3408b8a1904ca3b5c0f381e9047207040a281af02c212bc5cb8e3b1dd214dc8eb4ed796c6099481a8bb097172ec44b4824d206e2ebc8dc851d0b361b7c5cf87ad0c9e37f429b85730afa2e2c76b8ee70c263bac27983e91de24682909c24f24be09b41418687071e484c0568bb317622d8c133838f12d240dc1269015246f360437186e91f661ee432785730cd1484e127925f04da0a0c343838f24b907de133845f1aa607dc08351bd849e497c136838f00da46f455092132372165493f90bd010647040d9801b01e215842b18fed2433486425751bd871e01b492f826d24fa49fc85e8083237a155c91b9014a4bb2ec45d98b6312d21474133925ca46f2ec45d989690a3a48dc3344fed8c863fb293fc03703d149f6036838f0b2a46e2909c239031a484c041527b93ca26942ea89e8a3732ec48dc8968a4f32ecc0538b96a4ef06cc0d684fd02e147f612d85b723f949d64b48073171549ce2ea861aa4e3111c075916f242a14b4046526f8b6e19fc6bb526d8886197429f92148a47161c29185c2a4d7096490952698b9e1862470c8e111ca007a89fd265227e078a933cfb31e3117363d785cca2ef09dc8bb526583c6135c0f352638e7e1d2c19083ff075538860de8e20a3af475c3715261945e029c603525f871e2cea92ec6d50f5e44d45cb525b8bde082292cc43d0685491e2ff912a8793175c1c980dd079148e62808604a46f1ad43dc51ed837a367281ac59520691a8e351805aa06b3cac3d08fb1206a04221c7c38f246e3a5e09e81e8871f3a5c12b9237027a491c6d386510a96150431f923901d63c2c2df85af0b6e47b445a88b119be32e463984af06fe359c0b08ce302f2175428884f3071e3e5a92bc4671f81027e278809ea47348dc09e923903d1494e2eb8393149311645245239a3da048474b88b1116a48dc09e92390a8246dc5f5816104f2493e7f2923d89e205e291cd237027a095c0f186c7246d3cde22d8f36a46f47b457252358472) (ReplayFast.packedGroup 6 0x9e40c386a102c218bc076810f03320cac85a8339873e030a195c4970a2a18146768f971e9207d478a4199871a0ce41958515083e0e7c85a4193a4c22e5c1fa80bd0326097c34b83f1071a33b4971419384be08a40cc81952412064a317c279094612a42b2921883271a5c13c81870326408c0d681611fba3f7c3178697071e4b5a317c517071a33b497841938d2e05dc0d581810a2e0e346768f8f0ae63e4a05ecb9724c2061c0c9819b027e04ac7e5862f04f203b41fa8699017a200c31f854b0a820914881838f206e061c0cd813f025609e4076912118e60e2c09c81c7065a4722401cb9724c2061c0c98fcb04f24a4c5cb926107ea18bc34c81870326066c09f812b017a22d40a0827901da44840e3832d1fca1e64401432d828204ac85a92f4832703b49308279172e061c0c9863f048a18bc1fa838f0d3213a491b85410a8e0cb4784910301da09e431f8245215e0e2c09c928d007205cc7868f670cb63e541d4843f25f13c2613c815d1fca48f42b246cba0324a520c9c3f50c5e1a549308279172e061c45886cb1e12369c9498da7071e22d407682790d2a22c40c381931fc201fc2a19121038e42d492784ae9e132e5c93083f50c5e1a5413c88b10d9622d40a08fd320463f7c3cc811108ca31cc94a8f089fa72e5c09f926107ea18bc34a80ed04f222c436588b5030e4bcc8908fe5038e3f4c401d26104f22e5c7f2814107ea1a5463986d182fe13c428c83dd05fa4a547cb80b91d911b2e13c815d1fca3f7405e813f00fe3c446d340bd84f205747f29203030e0d3404e809b1006007c05e86ca8c5f498413c80ed172e061c368863f048a3f343178fcb0336150409f88032066440e8119291035940ce1c780ed04f2061c31f8245206e151c2a0854b1f9a026c890830f071604e40e380c1095e05842878fe5050213e497780a91f2e3cd478a8f891ef6440c3b782d31ecd200e13c818702ba0d340e188031fc918be1c78279030e4bdc3179023035a058481985410ac940ce0c3827901da18fc12290330c62197c20181108c5f4bdc0768279030e18fc122838f25f63f947ef81c9001242bc2748f210c5e05fa97dc09b071e03b413c81870c7e091481b8fcd02c24bcc6d3854b0a82151c1c58139215e12bc187928d02e600e42c892fb25df194c97752fb81523e547b38f0d07524be60eb8c50a5ef03b413c863f1f9a061c122815d069a070c7f292311007480c89046d187ea22d43688b9724c2061c7e5827910064a4e949902290071a5c5cb9261030e066c7e5838f10064bd61c5813925c73b940598ebe9007061c0768279025604fc89081c70d2e050485a85431fca4b8c25746d1972e49841fa88030da14bce04e809b04f203b40c38141027e021400f81c721691b4645888b50d2e49845cb838f0da2064c1c5813925e33c0c0578ebe832709e407690af071604e4004813f1cc6064c6d346d18d2e498413c8b97030e0e3c7f086d1204606b47ef91db02c2369c0ba92d78222119430692d68da349845cb818700fe3f8413c80ed2242071c85a86d0a5df043c20f46d1a4c209e45cb8fe5013a1a5c1c792e30d2e0f7c80e860d25ae145c1c68ced1d7e3c3479a8f971ef61b4478a52e38a1e13e496bc63707d6172a365c27901da442412285651c0e13e427d8e891c9e1b2c6eb50b5830e05840d584af0a860c2a0e3c643038e0912401c279030e05747f288b5216a3f2c0cd852d0256050440150b5830e0d3404e809b04f205747f280ed246242bc7f092031fbe481485a5231827e05da902c4a30952159285ac01f038648c281bc4ab003a072281ac01700120212819c4e91b4e196409f9139002e0212401cddd231d0fd69308b97071e09b408b903507ea265449e89e51e3a09a47d689a524f6055c0dd8211216a354a1fad03504a23fc4136838f10061a4c1fa92d7147d1c2e180841e87eb061c12483f50e162e2c36a92050f7646aa5c5cfb10f5e40ca385c249149e2a2c5388267037608442ea83510daa1ebc386866503fa155c0ab8fe487eb09242a58f211f96369c2ca806d02660fd45c580a70f7634521fac249149e2a2c13381bb042217540ed87050e161ebc35a83f4900740d4128826d030e0e3c0ae8f1d069a3f9451f85570492200c5388fd586fe0d4436d8787238605dc283813f0b0642bc7ea480384a23fc478e826d02ba3f94349880710063f842a58f211fbe17241eb92e2a06b40d481b893ca06b094413692e1071e40d462f92b9147d40d6136825125c24bbc12492f1206a2a32978d1b925454bbe136825125c23c7454692a30f5e29e47e885cf231d4bb629b81331b4d4a362c59139251a002485752379b4e196480481410b1648da975c45708b63442930d261183d4b8e13592c0a4c34b8c93052c1a5d6082c104816304724b02975d07b0c0605940bf52c1a58206822dac5b51e414ba61258dfc9fb34aa47ec8d90a5cf04fc0c052e5825604b40bc52e3822e2faa054c43f01510d76181836906b94b86346828283bb03340ee5015838608225cbcb97167640545ba92df84aa4b763418ff0a02b2dd45d9838f16a225a41248aa116762e5c12a826d202a2d8c08b8ff114321a345d787bb8baa1eea80acbb31e3a405296dc37506b14b66335918e836f3ec43d78d810cd2023c0db52d1a1aa0d3a8a6c2cf0719435622192d09b33)))) (q (q (q (ReplayFast.packedGroup 6 0xe4c14c83aa89d309941348c9e866702f408982a521d6338a196c25d049637f48518cb8854b046c05e40f584be13a205ec0bd01ea2b9205ec0f502420a945ec8b97017a03d478f8f09071e4044195864104f603b448e8187187626dc45a8ce1198a337c124825f065a0dd412281b906663cb465c843306a21b6c36c87410e120c9429b8da70266076c2ca859f0cbe10fc6674f2d84be3c847f0858b1cb10cce07681870c8209ec1228e6522ca3f942c7809b066607241c58009010a3b5278fc0f5054a191c1c78c3b136e3f6466783eb0d353bfe09f86ca854b03d415281209ddf442c7744e1184be16a432d4d978032004c8e0461b8282066a152c38f172e02f407a8bd9054a186a48ecfcd04be2472491c25f0489186e39380ed04f6061c32088b51162338412f82451dfe48bc1cf9236854b2e5c05e8bd901da023439380f5116a22c44db838f1876200c65c8e1104523f6466782490b9e0fac66f8fc50b3a1e9c3d587090d621ad428e80b3241231cc19581bb0c36076c4918d9719560a947544e1184f6061c32082451fc2163c72c4349a55a3ee210fc43d0696087c1a44e0d833614b4678c4d30a992f6607a8bea83bb09240ee92a89247142466f481f8bae1872382c069061d192e89180e2873f15042a38e54873309f432080ed1f9a0e7c8044335802e0044051421f854a0e3207ac0bd172e03d40ecc68304e23bca07acb97043e02f4128811701ea254459189ff25562e5c05e821f022e207c07ac251071e0ce478f80f5132a27944f389a5127a16740dd821104ca07647d8916686673f8485a41d984961c143d081db25da192a07acf1f04a20e3c07a8c5f147e30a45ec92a281eb3c7c1388ef304a20ce40c38641049203d40ec8c9d1a0a2a3493e835083b309240ec859d1f8a1eac35a91ab0a3a01b406882111ddd07664018d0281eb359c7f080f503b234b41088c9c83b33f841248d67030e19041c792a31fb23ec40ec87ab0d6a14747dc806d03a6034412289231e5a08446458c9106ea0fa49168519071a3e120eccfc51e5903d60c38641071e3cc469680f5019a347c21e81d901a23f2c122892307320fa41dc8cf10a320ccc28483851e8507660c381d9008215fc2be8e0d1c220bf41c641d9887a1904122892307320fa41dc832f19e2146419a833f0ce20e147a240f5993a2a3413281bb0492061c07a819b02660764903870481eb32745468265049201b494180f49e63061c3208f310b3a3f143d586b50a3a01b40688eee9e634a8c7d88f2d9516326c13292229e3f09c47798f09a5b204e277fd037030e484404687270ac2163c25781c91fc2050400b8009010a066a10fc0bd04e22e5c10f86831de70944141439f8a82485210fd017017a2e5c10f839f12fd3bbe1258fdb03421c2429b87a70c950cbe21e841f065e0ee21cfc39f18393b262cf8d1e873f0e3c1cf8bc897b33ec4957439f849a18ec08b80e704a20ce460d8a2f17b216747e281bb04ca08443d087a70f56179438486b503060e7a5fec537033d248e2c585c4843f25fc1c78bc9017a2e5c08b821f183a09241388251067219047ec8803124614747dc806d03a603447e68ec90472062c5fe885f041239540a08549033d3b2612882710c8201b40688339071e066c1228141038a17147e480a5016e302c77f83e90719248e36f87ad1f8a306a10fc117017a2e5c4918c1d04e2094411c8d9d031604bc1248339086a4ad407d806d015a217c60d8a2f182616747e284590f421e9c7d887090212087c0ed8205041204cc7968e55033e133c7794923817a2e5c60e824904a20ce41388641257a306a401c24d254d1b2e03f819a867309c43438282817b02f46719261172e02f4592838f18c227a4124826d022e1b2c19c8d0706a246e436a46d18b220e740e4433993d209b412883390d96327c970838f18c24b540dd82490a963c846d385950266076c8dc87048d970ce4128826d25c20e3c63089e90492248c493818702ba0d3409c85570d963f5468346cb8272152c7908fe11fbe17241eb92c086730944136838f18c227a41248d31022e2a3c9518339237a327a1cfc51d1eda076a19cc2511fe21a4c8e18629231d02f65cb9261030e0e3c05e8951158a09241cf833913fe18bc7cc86d51f6247ba317c25f0a964a74790439f817a49845cb8b23073e04844ff895107eb09b412892b8873f02f419cc11715c90cb612f806d00e63f2c2a58cb8817b0fd405e8120865730ec66f821118e506560e28206832705741398fac827305741398fe4817b2e5c05e825f045249841fa81930272065434b8279030e0cac811834d035a31cc0b08fdf0c0a1b2c401432b828218bc34b82791a8e31cc1958fe524063f7c3cc86d0865704fc3178697116a0cb419c912083330cac9714139972e49841fa80bd04be064c0cc8139033e09e41cf8fe51e3e05e21cfc38f24c22e5c1fa80bd04be064c0cc82291a8e31cc09c819f0d2e05840c0839f100649ec94a85d507ae34b462e8fd91a39200e76480b31ddd0e7e263851907ba181a195c0b701723a3a0ccc62f0d2e09e40c3838f20460d347ee92031fbe31cc2e28799071e406494a8f511e623e940e88c3a827305dc93083f5172e02f4114825f0d2e064c6a38c73045e0e3c0c088b5033201fc1c581391e1a05cc7a481cf1875066685781ab0c5e) (ReplayFast.packedGroup 6 0x37fa448c6450c8208d2397c2e10e5d18361e7860c911b0b6c1708e1e8df718347184517847a08dc1028411082e05fc9a085170a1e13c427a83d10df6381474446fb846e08f410286fb048208dc0d786411122371c0fa888c912319040f9888d97b62f5c2e98bde8df7090411b81af047a08146f78dc90df6382a3b7ce4f0d9b38e416a8d728a2f04ac11e8237040a05fc26693410c8a190c2088417266a12bc14883d10ede18cc31a851711aa22547248e4f111a0b546e58e091c5e0f0c366488d9a9a350c0f983c311191dbe208841705220f4411e8237040a1dbc46a8895112239266b68e4905aa38c2448c641112207cc0fd8dc8912b35246fa82d51be11dbe148823d046e0814167876f1c0a381c208841705220f443208e8903e6224644a888d0ba62242702c63f1bab190424286928edf37bc6e48e0b0ede386246ac411082e0a441e8823d046e08143208887119e23542ef8e191c0a07c46ea53418c861904279862d0c094cfe70d86151d114cf62bb8e5aa67714dc32453398c5639c299ac6450c8604ac14784d9095d4cc63228641266215dc11a8e14a6630a44322841b0c86090c208840902564cc42c684af09b613ec99a93378aee38aa99ac4b70aee142c30a8e80a66715dc739533189a6135c99884e30afa37fa998c57d212639da722c5771c894cbe71f8e2505aa3572996c4b7096a38ba995c37b0a7a3792994c4b705a64302993c1d30d5141e621e907907714876320921ca64b114c2139122a647114c6f2532184a23f5a8dec27323791a2e12d84390d154c7e3a1879c9e2709c4789531d84ae3eec8f38566a6370e041bc8b00a63300d409d5317822e290a98ac38d1e914c4e229847320be354a3b0c4510ec14c460b98f9503a23d22987c2550cb107ae12b813d03d54c3621a846d1ffa3caa958c7670dae3ecc28e8d7f00da4ac2968c5b72581186e33f861b0e4e14fc9684b978d1a2e5a983d307064d4c2e13d8676a61313d41625307a0be11d2185c53f06154c162a285bd0cbd4c0e134912ca603113423852ff849203e2938c26124e10f2622c83c8a02710cc8094d8d84f236327edc25f1fb5040e1328102a5d71144975466d8c4619b271dc18f1c7543a621390e8a5fb08fc0208537045a068290cc02702e521f6134887c8d434864350502b8a1e40aa6f2c4271bc94bee1338bd0838f03bc0e352f984ca09a45ef514788a2451c23852f788a2114c50252f396f646d45ac52b589964ad2526c73114994bbe2288453089a2a22976c2ef07e54b8e1db81e6a5b3353c28e82391f554b5e05780ad01623a32745c0b9016e3a2a96ac00f000a020a8f7d1ef08e54b3628184aea58b02dc05880b91d153cbe22986d50dae3ec43b38109016211ca19fc33f1e5d46e68dc82aea583096c32f4fa39f461ee23b0c76108e5451e8a38764a57b005c0048086a55b04ac95651a784ae06748d381a0a577111c32f5081847206f484052b984b2489a1dac1c1076938860768e208d6f1adc6c052b58072122a957c2950956128430283d0a55b04bc0ce52ab884a108c65a52a78a6e010291ec39d24791af635e80e2a16b0e0c85a52a39e460ab426a81e8a52b132426681e4a527132c2455291884e108c669528d8baa177c66c5283937a01cc65f49c58852109421189c4a37300ec8dc527d8baa268a91ac257246949ee12d91b70cbd1d8e2288762a4db110c1a1523f837e08f40e0923ea3ef04ac8fb526188a61adc082524f828600f291ec1bf0185468e22991a3020948de2138429084a2732917cbe306a225d21dac5b120b10ece1da83b29fcf095c7f349d9884e10a421189d8a45b1b5c07d522398ee387466d5215899e170a268c4d105593cbe2688f2e8bef09dc2fb8194a40f114c80d51efa04a041a8e0c4532346041a8dece550cf9431632081bd218946e612b803903d514960a584c90a4946ae26981e8a327014c926517b884e109465e516788a611ca8b2c49f0926170a891c473204a042285ac37d15d940de2138425084633e27eac1e70b0e3666932917a9aeb1d0c23a4bfd889a0f12373c4ab09321722359c27d1fa9186e21f92cc866710fc1fc865a865b093436b8fb30a3a35d40368bfc83bb167c0ee42a58e1e07f205ec0bd0549094e0b4820a8217131c2678636817b0e3c199912317d609ec05e8b75216a297c1298c3b0c3619e433b844b08c6155c6398cc51b32335c13280dd02161b8c3738fb30d660d7465c80f5065a338230dc64117d609ec0758b7504ba061c12290371b2e163c7e980c1209a4594339861a84a70ccc13b80bd04a62fac0ae820b066609dc05e825316ea09745f58187027215841a690b51b2e459c0a088b51ca9459e8c990a90335094e1298282a24702f41998253221709c41414ec98ac61822628cc511d92317a628c59d18a136b60148dac8ddf016c37790848c3739648c6861aa20709f4075864104c23f3493850b5822602f2851c007258940ce00380050141405e0e482449fb7151c2d986589abf44846af4fd581da19047e6926c9fa7163c0e44fc98dc63b5a0ffc26503fd3ee607380e912793e660e781729f0b16ec0f34f6d84ba428a152c2a515c93d1612487ba9e6340bc1ae4f2d84e64aea628c59b18a13c7e0dc85cc9e1305ac1054bd984aa09ac9704b9784aa02a22c6c4ff0b1924762e7861c8db7)) (q (ReplayFast.packedGroup 6 0x18fc05a85c30c62371205ac0291b76013c117823d03ce054c01b8d3f016a35e2091c04f045e102431f823d082e134c26b92651b7e37041dc831715fa2c142d18ac080530564091857500760b246b98e1b096a1384849877d0ef61dfc803908b1c72083431c8d851a6600a2164c12302b212d42ba803b0c721204161860f0c5634dc7188d6d26521df43bd877f200e422c1068028858718fc3208692841f400c2374159841e048c7098e250b2a013c1178409047a105c0f383b91b7a074c1d48ac28247048c10782ed1cd5048e3208123096e12cc0ac41238aea00ec31c81230efa1dec3bf9007211608341648d351c5e35a4014c4e10052443c6c282c3058242341c98455060610ac3aa42c98aea00ec3068db91aa2011c164460d89ae00ec321863f0c1a170c1d182a1269600cc69f460d8c62189c744412389c200ec321863f0c1a135c285860f0246170c1d18e391b8a00cc150872d0d8235cc023872e8c1b00ec285860f02463a1a2bac5750df61bdc30683630076013c24086410c7e2bec57c8af5084e11446d282190afa379237dc6f707e2048a37bc60d041e39c47418e390dee15f473e46f7896e00ec02786450c7e1c6c269854d1b2a0c44017908d0e4a15ac0568db10f620144703460d8aee15d62e7820f007639c409182b70c1e1ccc70942ed9ce20ade31881238c7e1904091420f85fa013c26690770076013c12082371f6e06bc557403b859e083c15b8f23007615d417686cc8aeb15d416c82d51c4515d66ac82d11aa100ee16782b71e4600ec1078d551c3e0b7c71e856d9c9e0bb624082ec856f083c01d82cf056e39e427184830ede0bb631f864105d9138e027841b08120d1438d834285db18d434942b7841e0b3c0278521041e013c2048417056e43e482342b7845e08f47c2420f841e00ec167804f045e08f49978dc721f1083e01d82cf009e07ec87c8e7903f608bc11e92e283f722346aa82d31aa1022e84c8d5905b638f201dc1fb01160b1c01d8e25058e013c9a48d868077022c16782e3041e0adc176933500761854705403b88220a4409584090c8a106c12184d90b1a013c6c3803b1cbd0bb630786430c820bb49a68e3085db185470442b785220adc02786450836090c208840902560bb426c90f9266a39e435c858d039613ec1d184e30aee3a041db8e7f0b0a169c3c5856b0a2f43746e844e3912a15bc70042ed85da37c402b8f1b266d0bb60ab91d8841f022c15b82cf0c8212cc1078e2302b34cb471481591c71083e73c83b71c8d07ee0458d51266a13ec6b282cf058e35742ba8d59009e361c26c8241045e0bb43bb81a08117022c170812b09c61ae46a486430c8a0a4425784fb0822102420d82430b1a35b40278237047a350c10781fb09db090411b81af1555138e04582e1059e135c26984b7050e08dc11e9113007e015c6a18d491ac235a4271856d1aca149c2768d6d040a051a276c1250b0a07ec24886ff02b5022e163808b1ab90b1e09584cd259d022e1678e13009e190c11b863f0c8208f46e7808b1bf608140f88ad9028e39bc27682c70a2e183c30985d31cd62b4426b83d70b85145e31f804f15ae2b5437b83eb03962b3c88e85a31cd5051e321864109fe1832045c72b23961e92027c51702ea013c0458e3f0df63912045c08b0a2e05d411e841702560a4428180570d72134c0a38d7d016602bc6c58da900c2432a6c2c0430e5d35f632286410afa15dc2b28e728e6739ac7128e6f1b7a161499346b98c8a190c14892cc809f013c045c51702ea357432286410aee3bac6b2404f856e145c0ba822f047a022c02782cf05b24cbc73c8e53076e079c73b404f8a2e05d404580470c8a190c35c828f09b24274734804f0e661b0402d80231b16449c9a3404f8116145c0ba86b9266a1404737804f1b9d1ae628b81750116011c712802900b61ae46be908b1b9e013c99c8e6e9afb381473846fb8c8a1904775408b8a2e191432184e105b61bec14784d9266a42742808d851afa424c045861526863a12045c6450c7e43942c085771cb6022c7394d7d8a2e1bec99a850105b61dec845877f041a02e4023805b004636846c9804f1af936866d0804f224e397a6d0d1271b99361628b86fb0c8a190c26c828f213a15dc70a46fb8df636146d084b700521e243078e051d0d368625b8029008e190c31f84d70e5e1e2435d860f200e170c1d1934a9b0b1bec71784d70a2e190c320857d1c5215dc715920323b51bee16d84e10a2e190c3208dc91c12424c3bd908b05860eec0598d85015e368402980610146372c0ae8161009e1bea6e4c2db008e37246ff50c18c8619049a84dff896a138486090930c1e37fa9a8c5010c054d3e322863f0b0215f46ac808b1ac14d3627f83cf0c054d2e25b82e1221d47662b693369cef35bc01dc03b048208bc8ec4e47896612d473b8e5d05da391a2b6c645048208dc32084fb220206b42b651d9a24e47640d05349a66a13ec73493491b16065c2b98e66a6934cd427d8e69048208bc03681a105da4d1e2bc8e52a68b31a4618821119594b3e322864305224b3a9a1c4d90c8618fc1db85c30c623a22724c4f502fd382e31f860f0c22385c1db91649bff381470d4bf78abe2fda6fac641240537263bf820d0e5d371e9718e7891ab0c7484642c7800a36f416382b2912b37e46f88df505da) (ReplayFast.packedGroup 6 0x12f425fcd750f5512f6126828f052a3cac78c85950772237225bc28f062e120423a8ea90ece1b5c059851c89030c5c18a82f709663f641f4890688131d0418f43e18b363d8a17bc28f05ee0f6e2428f66862f0c5418b83ed049a0f6c1f8840906c60f4c48d926707c1102618d83db07c20fa41f6890687c30f6c1ee8647093212ac1d185c307c20fb448d43e18f2a1d9c147859b1ede38bc7168485097d0f6e21a83db06361d9c1ee848087b710d41f087670f2a12dc24083db08110f861b1828f0dae3ecc28e8d7f00da14dc1a384d9049a3c641f888e6862f0c5418b8363097a0f841e98435096e1d9c7d98d7f051e1b5c28e806d09c714dc1a384d987d2237225bc4710902113c1ea88f087c30d8c1f084b711b90f4e48388e5087a0f4a25ec317062a0f8c3b3879507e210261f683a3086a191c24c84ab0b86102448d8471089e23ea204c3ed06c609341478f190f561ad428e806d097a0f4c844840907ba12fe2cd8fd906c610d41488015001a0a3c240887b12220bfc28386190b9e174c2eb81e9124e223c87e8277209112062408470897b007400a800d0036238469c83dd11bd12de21b83d289670e3c43d4481889e113447a431b849a1b5c7d9831b0a3911f61b8837b11b10c661b987fc862f0c6418b91ea87c71b5c7d990c707523caa18ac24d01e6003400d83e311920c54042807306a21b5c36f87670f5a34e46bf88d1090a0a3c76c831709063b9223dc47f083719042308fc0862b0f8c464841b086a039c31d88cf07b2234423887670dae3ecc863851d1e5635fc18a871d074e0f5c466441b88f6233c1ec841a88f7115446543e387c611ec241841a88f70f4c21b841b91a2113c46543e3886a106c1b183e309062344238930d08f61d9c21e86d7119a0ea4863447b886a0a3c14a8471261a1d9c2ca86d7218e0ea41dc88cc87c70f8c20dc435051e0f4c21b88d1256211c21f1c3e311a20bde240847d05ed0f8e1b1828f08ea4c343b287670b2a3ec436b8fb30a3a35fc0368537250a23347ec859b10de234c1ef88cf07c61fdc70e8887037a079c12b883487c7045c44c43d385260a3c8dd83450a6e01b48f542f7851e38d471c847b1f810a8e1d482a285db12fc37742c982e6486426142c78a5a14c40d942a1892612742a8405b8086009c02d4243867e03fa11ac5c122ad00be25e802e82b3185c10b412388c20e32027cb210a122bd201dc7671f4d00a6027802921f208bc11e803b05ee371a01dc03b0246056472e4123807600a426c86430c7e0edc09141598052013c87c822f047a438205acd6d03e613b201dc029266a136405c934f0af235742788d64805300a405c80b4805300a401d82c7016a0d8c271857f0592390a01dc03b005238fc05a8029046a15ec721403b82b200ec6ae4235816a0d8c27182c882b302d42bd8d5c816b08d405a802902b238fc014856c82b30b1c11a88911cd215cc0ac42358afa056601481591c86013c38d8d89016635520acc04f058e00ec733871b1b1602cc6ae403b8c8a190411a803b0256056499984d30d724cc20acc77b0ad60a44322841b04861044204812b0aee39cc26986b90b1a380428b8e80816b191431f84e302b200a471e82c7096500b63228241046e19042b2856909fa06b2014c0b5005a00a415040b5805a00a427186450c7e133405a854d1c510a8671185811c4902d62668029005a388c3228643025615c471584f11bea12ba016c02909c60a2401d804f0c8a190c31f8641025602d4019802d097a0bb426682a1062e2bb4582881b10322c1c84684af0e4a136c28684f109e62c0c2b885391d02174434f42a185da133401684bd016a00cc01484e30076013c09583d307c60e8c150872d0d82426c6ac43e38c8618fc31985c287a7191432184090c7e105c1dc8e5d096e0ea42ba853d162d0bb601680b50052138c02784090c7e105c1e984d707720f8c2bd8e5d07520bb21f1ce531cd60c5c1d48afc87a700b425e80b5006600a427182890076013c32286430c7e190409583d31ca60c5c582881b10322c1c8468539095e1c942b884db0ad639a434f909d09f237ec73785db20d90f4e2be802d8052138c322863f005a05666788e568247170c3188e62805b02d401484e3005a0f4c2c08123059205647334123809e0c6457e83a9024639aa1e9c6430c7e135c2e1860f0c6218cc7388d9f1cfa013c38d8d94805b00a4271803b009e102420b83b90b020f4c01683e315da0f9c58143e3809e00ec1e9802d07c60d9430643e38c722bdc1f18af48c730f9c1f08b208c1b2c3c1f38aee87a70f541e98aed15ea0d94577402d8076013c320802d0c1a18e457983e116320d9458546398c82174c57d83e1164a0d94588460d960e174c57f402d89ae191431f854d0c82399c83d802c82b3013c0ac871b017235822bacb0510362bf4257859b0a1a2c0a25bc63f15e22be42cd8af70c6a398a259c57d1ca50bb658b853d15f900be01788d48593191431f8cf082b31334322863f0a9a363a091ce17009e206c3228643046e08f409584cd095e13dc27982071c063a140f98aca816b02d40148dbb0592138c01d804f0812105c1dc84d702b2048c6de42c9809e0c5c18c8dbf0e3635e20acc6330c822bb45818b0707aa2bfc83d85d31b85048e322863f0af615346df40b58052138c6dd81230c86))) (q (q (ReplayFast.packedGroup 6 0xa3c21b841b0082120c8b14821857e120240ed203088603d437b868125a5206e9168766903300a40ce458d8b1a1f12169cf671ef60b4c7c4480da33a3daa403c25b22d51a7e149828f052a0ecc34f41fb83f64cba400c029048208bc0ce47fd89020c5c33885d10d351fde12a91d4888b0a4c147844501020d123efcf6d0241153e253849905260a3c9458345068e110c2a747c1a35a4aa23dec7e7255221fa25bc4b7115d16063e5802f10c912de25b8898863302343158e64862f0fc4235838d06321bdc3bf811702261ef423e8317088600bc2c047bd91321e2e148828f0f16467c169879585b63a823bfc6350c5a1c9a396c67f01e90c661f8846b071a0f7c1488015051e006c050831911ea20044678371012e3bdc77a82d51d210c6600d801501421cb41f8846b071a0fac32083190efe228c47883870236108c3eb846f0eca1d9c7d886d71c3a4aa4445885710ea20e483984131e151dfe1f8829106e21e54343877f11311e5604b8f028eff025c15c8ef686330fc4235838d05221fd418c87fd0fee1a1c3bf478b85220a3c7a983d31ee11dfe15c8f7a8ef711bc3bbc7410ed51dbe15c83588eab0d9423946f781da1bda3a8c27d03691c8639087c08e673c2c429472f885211bc3b386d725520fac454472d889e114c3fe472581d611147e04721805e203238dc02921f51bee2db868d1aed1bde320925689674aa43a883ae8903120437b8921049612ca37bc6f71169120642180bd0966072c24087df01d6126400e800d0956097437d88b50d0e1a344938921022a09fc403885f030e2e2c3d08dfd11ca02040cd802902a609140c981c88df722d437d86f7817a12043ef8683124e23e405386f68df702f424087df02361a6a37bc115100d120624088b489b306f494c448190be120449386f70179120626c84810c1b09b412a828289032084240887b0492183438d8f1d0df51c6e48d826d10f6223c3dd86fb822e201a37bc68309b11bbe13080fe8d83093c8ab46ad888647f2354c1bd04ee496a34fc43f077118e634c80bc83ff06ec10885d703fd183634684d88ba318fc07584471f81163601788488b030dcc47f457b870e11ca2bcc35d201e1b522bac24f221515c63b38fb31b2110ee075843b083515b600a800d215a471228fc53d106d145e3e9850d805e2302276c7f50522005400d88a30142025c77c44e384da425a26cc02f124112f6231841e896f0ae445143e391be14f448a431b88a609948f7431786e21f5a04ac437237500be017809505ef0bdc1488293052a0afc242847908fe0b447258e4f083d0bde147848508f211fc71c8e351f81025601782cf0942126414884d9012a0b7c16882dd1d6647c4756409589b20c6c04a82f7012a00bc21a8291051e0c5c036851d0dbe1eb41e9919f07c60b5475f8635096e246a1f1c06d0a3a1b7c3d68d7f005e0b3c04a849905223dec31a90830ae63dd21e9c2e124a10c5e18b8095005e0a441e983e30dbe1eb46bf831d1db60b5474643e3812a46641e942f7851e11d43b386d71f660f8c25e90c70a3a3cac6bf802b00da130429b83470546237439686ad209e05cc17b8871027a20da17bc59d05ed1366147809509b23d9c1488f53005e0b3c25084991d420b6c8f88f5c89b300bc148828f09c613647aa82e31d3d1366148828f09c613647ad44e3805e0a3c16c8ea9005e0b5c16c828f1d46136601782cf094212648f8431b812a00bc18d82cf09421264148828f09b23a8475f8eab05a6138a26cc2cf0942126414884ed05a20b7475984d91d5913b616784a109320a441478ea91d3e0b5c26c8ea28637025401782cf09421264148828f10420c6c3b3847505be0b641718f5b09b23d5218dc28f0dae3ecc18d851d1afe01b429b834710350c6e01782cf09421264148828f063612f47b38f5305b6138e8cf84d98c6a147a25bc723096512060e584b287fb095c8ae42f787d6239a112c1270252089204ad14d005f00bc17b8095120e0c5e7ec84b2862b0e9439c42f7862e0afe241848508f211fc7308e631f810a1604b8d80812b0fa418a402f862e0c5421a84b709020ff417b8317050a0a3c3b28767201e1b5c7d983e3218e14747958d7f00da00bc2ca85370e4a1cb494287bd11e214e4037844f107a136404a859910ee07ac40e409589821aa434f92c70aba025415f835e89b31434454448185ee12043b384bd8dae3ecc28e831d1afd120618b8315086a12da1fec31708ea0bdc18a876707c6136217bc2f707e20c5217bc31709020bdc28e86d707c31d9c23a42f780da0bdc18b8481062a191c24c829309560a3c1fe84bd09c6236483a85c307c223c2271c31709020bdc03683fd097a0a3c18a824d086a113c23987671f6635fc78c84e2897b10d414788e711f60d1c227853708e63ff46bf43fd862e0ff424042f785ee0c5c2408315086a147436b8767096f11cc226844f07ba23d21fec24d086a4cac6fe853d07fa1c8219bc59b26190bde036831705ee120425b833700e612f219bc317086a191c25384990a6e35fc2a686930f560cdc320874308e6112c229844f1f8203b43fe44bd896e0c5c17b8481086a191c25e84ed087a1a6c28688fb108a3e9c3b3932110c1143623a824d0ece3ecc78c883d26422162276c31705ee120425e831501e6191c1f48448897b0a4c147834b11ce) (ReplayFast.packedGroup 6 0x1b3416d8357099639c2106c0571c9e35cc0148ded0c86190428086050c5a183c1668e70807f00fc744820d028f051c727420d9c0e386c277820d0dfa147a106ce0709de00fc7448e1b005237b46b98027208a083474384c30dda15ac28fd11f1bad083631f86410c4e148c87784ed074638e49a58e70807f386c0148ded1ae6009c703803f214a1be47fd84c31d0e1bf41068dd700b6147c7278055015e36c228fd0ef0d9914360148643045e18fc11e850c8a2f00a46f686430c7e072c0e88e870c664a7a286c1e3253d13b63218641248112de0f190ba895700a46f681cf1b89128611b823d0b9e081c8434499801a06840ce8061207112060068273030e06f478591d101e24bf494b801f232645821a9c27123ad0c5e11c822b03c50bde00684d323b50a4600682b123890a3e00685f71cb103f6105866b0c561a6204acecf1d1a3b8476a8ee30eea3b4a017cf2d0ec90076211857a80370bf46d74015837a1732006c2f7090200bc006801502261fd418b88c704d2025200ac02f001a044c3fa80150a1a231a00ac02f1172003408984a1093200541f483d71132146428484b709d9005617b8481001a0e1c320802f117203ac24c84ab051e22a423a87671f6600542e887251f8223042e1869b113a03f42cd908f1ede0c74776401585ee12040068113070e00bc454842308ea1d9c7d987650ea63ec445c86410fea114c07480eb002a006c2018463115e228c050839307923ba404b888510a608641118f1921ae2304130801d1e1606f407f8d47227d007601788a911720074148886d0dce167c77d83531e0d143613482f7090200bc04acda31145003601782f709021f4c00688c708a210a428b838708e61d9c36b88330eca1ebc090863f094212ac28688af012a35141f883e9110a180c454827522564aa4436450d81da00bc14883df07ae119495788a925521ccc436409585ee1204017800d118e11443e984290a2e0e1c23987650f5e0484076863f115e3514442850d0d3e0fcc26c80948a1b00bc17b812104ea20cc00e810f2046214a17bc02f07da0bdc44c400d805e147c3e9850d003a003400d883304be048404686f70886194c0428fcb10a5147e28f8517805e145a2b6c6990ebd153e1c384748a3f00746f388228a37086407d43e38d1a03d2017c11b005d012e135912a805f00bc00e801500360f8c08f8481022e146c02587ef10ce35ac42b451b84e21fdc2c044ad84da3f921f1c3e3216d129e2288d5a88fb1a0c7e3447b8abe0c9a017c02f102510ee12a92e086c7406c391402f805e209a025c4290f9500be017804b06c6128424c863523a50d8e00a826d003a006c1b1436b97163ffa017c26d003a005400d802f06c73fc41158117239900be08d802f00960d8c08f8481238611d43b287af10921a0c346836a886f09c433b436b909a2114398882a8097012c08d854e81470b547bd404b823e1204051836b009647fc1488f73051e3d7c0518eb705aa20d2025c0a300961e2c41a404b8a6e028c2508499009614643468633261d028e148828f01460bfa20dcf8b0aee3e02051c41b002a003400d8087087610dc12a8ff1014611167728ebf01563c0a21bc4a70932154421b443b801a006c04384a70932154420d84a10c6a146c21d804b1dba02cc75b443b801a006c043841b023e120434184750eca1ebc25384990aa2106c08f8481003a213441b88451f521cc4039882b0f8a209c78e81150fd910de0258f8e8837047c23e848087c7045c050437f8d5e193a1bbc24110310dae1b588d906ee232a1b5c36506d6232215fc2671b4902563e9872f10d9007604a8481070e007204ac01d06c6480c15f8437012a4a9c20d42bf803a0dd41bf88d8852b0a5415f8f9d0c263d2a15fc6110c2e3d4214acf4f1f4a18547cd401d852a00744194295a406046c00e858d052709c43fb402f805e1f12025c51f10910076149811b05260074901843b1eda0e2a00ed203052610ec3fe8481062e190425384a108f6159c13d82950806118c3398f9700960afc075825d030e091422284a70932007400a84ab0a9a1d7c0e480ff21520d3440b404b85223dec1478f67088a129c24c801500360fcc16782bf0a9a35dc37380a124663c3478181731e923afc0258dac857f0a447bd844522de3e3c1f183c31e290a5625384a124060a4c2b3844504ba03ac3208499052a17442a682be88f7480c149843b0ffa111425684a709421264938854d0ace480c233825d01d6190414a82bfa31a3f2a149d203094e1284006801b0ace0a4c15f881d010a1ef43e942bf85261f5c25384a10ace20843f3818724060c5c213844f0fc611b43b38fb30e461f3412b87c3027a067499d85951d2e1f0a149c4a70942159c9018499001a0a3c00d8293010a1ef415f854d08f612041c58317005e1a6c7b38ee51f1e0c74475447b8ada11ec901456d852615b215fc2bf04be480c25384a10ace0a4c00d800d010a1ef4240838b0e423f2c3298198904710e420d47bd830e09ec253849904a206843fb854c8e43480c37b905086831a0c07a4293903a129c2508567030e480c13d86410a1a09441498481085200bc47f8fa70ece1b5c390840b087a091448587bd06821b1c411434186823f0c4114721805e10a447f8fa70eca3ec400a801b0dee02843908ed711260d3441142938526)) (q (ReplayFast.packedGroup 6 0x23c31680230d0619f4225838f056e0e1c23a876712564c8450142b78a6e0e1c23a87651f62042413284b715ad008e127818703360524136823d1f760ad47e18f0b24ee0a0c7e68fed221a134c31382b7090a4744166809503f2023c0ef8487096a008c302838e8c2f152c349460588ea1d947d8861713f6114c302810904ca323a30bc44f0abe28143b28fb10212099456c44b5890a0e1c1c740239d723dd476f8f911f063d1c01184b50c2e1e22316cf6d01fe111c2a6409584da093c0c38fc303360ad40a4823d1f763c2c93b8fcd1fda44342698627056e0a0c17b91d1059a077c25685570a5a0b2404a42b78292134c13690fd095a14b427882b68c4f137c39584ac85ef09b48f084ad0a02420215ac24f030e066c0a4826d047a3eec0ef910d09a63c2c7f68fcd23a20a0c02b86450aae15ac29682f705920b3415b91e109e20256136824f050644342438187033605242698fc3090a0e3c316854d0ca603fc04a82ff07d20ad204ac627216a3eb404a8b0700e6255a316c485090e152c7b6869307d60fc4245862d070602548cf80b324a9121e243838b071a152c1f886928c8b42dc02984ac80af015402b81ac8c5b27dc57d8af907ea2532313c9f713f228144f989ff2636109415f423d849e08f401481e28c37003c00280848af315e41a8461188aa0dbc15c835e8c0b08c411c8b8a8617063c1854603899240322fbc05b0cf11746226801c8b9717ec2fa80508b8b152c713458d88a2108c2c0c6af1b2115de1c9846f0f020eba2b5c187035a3f2c17b819a8a3f14dc943443988c210e433c805b0cf512ce21780cd0965145e32d8403081619e47e6820483cb12740de849f09260792286c25f1c223f6c804854100a1016e27c90090a5a016a285c5ef1a7913b602a904289bf14b427d805089bb1c040c244b9868e35bc0b944b7a64a08646f2405da18e017428e422f847a18fc117802903c6172a257c45323dd12ae2c386230c11128601c833f056a135432f44118a5e0194187400d801a186a203c00d23790fe60068fe6873f003493d437f801a47e21bbc00d1abd0cce0068332869f00341cf42f5801a437a176c00d1cb10b3600691208593003490e42b7801a4332158c00d20d508de006912e842f003490f420d801a3952103c00d0d410816006834e83f7003415841f9801a476a0f8c00d05e907960068df283af00346ee41d3801a46da0bcc00d229105c60068798816b0034853408b801a0fe202dc00d20cd014600684ae803f003400f4045808602fc35e805a807f118c2f68674805b1a4c05e4027804e00fc3158050804f05c40228027005a075c0e9808b220202d4171933c816b00a42838179047a08dc10380b51a99075e203803e83a737e41718d4882e30144013802d0a0e00fc0148241046e18ac3188179035a2ab41208237035a00a42838179047a08bc0f282070d2205c40eb8def1bb2074c70141d7805208f411781e50c7e19040eb8e1903f22ae455b8ab3084e15dc8a341d7805207cc6f58e8503a707445544171805208f411781e50c7e190455d8ad715b22b4c125857d02b3109c228837e808b009c283802d005205f401f822f047a078c55f80450c623812016c03f1c0a074c0ac87b100590566013803f205218ac318848502e2074c307840702b200a40458aef0a162bd43be83731ff6383c6ac82c91cb9074e0138507005206020b8c4df09ba3a020a3cb550a7a2d22013c027007e18d470240518c7e375401f4045805201146ed8de903a636d2022d09503a2075c6db4027807e00a46f18e13045e08f46ae8181004e05c40f28e6b03a2130c55f86ed0ad60114028902903f501460a38a94808b35747098dfb008a429473781f100a238fa0b8c029030235747098171056e394c10290291bf607c42508e6e82e300a46f18d5d1c2638fc106804702e238946d68dbc841b05c40fd420585be05c471241f19bf600a46f180271c26190c11b8641047a13fc6e7820503e218143078623042e39aa0b8c0290c8608bc31f823d09aa078c31885c482b300a425c84b51bd1051e0148241045e066c0d4837682772fdc5f9403f9ae604ec0ac803f1ce205c40a38029059a37b20b8c0291bda00fc738813b02b235cc0b89029059a393a0b8c03f1d1239c470d80291bda35cc70391110df23fec3888dc4807f04ec01f93411d1100fe006813b007e386c0148ded1ae6009c322823d082e08343198e8709861bb42b591111c0e04b427b902b02e1083670d851702760564014822f047a14340f28c2b03ea375a0acce1b0c1e05642768e890c26143474341598c1e386c0148643045e18fc320823d1ce2185c99f8e870c0a124c25b413b9ae61044738820d025a04ec72786b9005237b470d802703de056474384d51c720b842678e7d1bae010c17644118276393c01f8237047a414c104413b801a08340968e1b005237b432282410c8608bc11e813b1ce213dc25784c90996131c94a8e870d9a06740e88b468277386c0148ded1ae6009c16d84b91bae016c35d8ffb095604ea106c237047a081201fc237047a00fc102803f1ae61914321816300ae05b40b48e4f06ae083473882db155d083670d80291bda08bc11e84c909964a5474386cd03a22afa01fce1b1ae619143218411082e00fc02b8e4f1bae083474483d103ea0f0c5688c7b02ce) (q (ReplayFast.packedGroup 6 0x128a39ec63b050e0a34145842d0b461cf240dc11b1eda20c240cc2890516407c1ac47f7889a1fda40bc28d051603a486b4627884e189c3914815850e0a341458e371c66435a3bdc287051610941be877a90270dcc47e4811887e0ad2406c37111411ff634b80bc8fef0a3414590d68f9b202c08a88be8f8701b43bdc77b064110be1b7880506ca1fea1b7c11f02321fcc3fb87c3085e039c1b787cc88af0a34145863d08ae1ce23fbc11f07ca229a3fac1150ffd1fc6143828b00e610cc19047bd850e0a343de436f87da225c1b788a08fdf142417247cd91420a7e146828905161f3404b845d04460a7a3f6c117101d1f9e04f85188fc7202c47e87cd812e1f323ebc27b002512ce2cf84b28e8f44d43a387ce8fa70d9c79b47cf88b60a24145855f25b51f36144828b08ba40c408447cb8a6e1a7a3e4c55f06ea3cda3abcfb11dd223f214fc29f0e751bae146828901ba0f1c3ab86eb1c391f162eb826501ba29223e1c11d023e1f423ccc42d0f311ef62cd842d07551e66143828d051618ec2cd873d9e0a1cf23c5c2cd02211e260c880868d131a244984785812e46a4082477d8df21cce80082828e5f10c4253472584e6462a390c24d1bc91c466288c5d1a3a168c6964061835601848e346fd84d6351c8c7815d0472173c8b681ae8df3109425346f79e4a1472005c27104aa110c00546ef84623f3a21bc687086d06d627986290a31002e00581b4856b002c15a4439801610e2225c00b089507e600581f889bf002c26f45cb8016172a02dc00b00b51436005850c8027002c00941e58016079224cc00b09310a3e005828e801b002c00644078016101a1cfc00b073d0dde00583768667002c199434f80160d3a17ac00b05e90bb600582ec859b002c16642178016085a106c00b04190816005820483af002c0eb41d38016074a0bcc00b02f105c600581708117002c04540518016014200fc00b003d080e101865a8ddb0c0c22f46e99ed620347c482e11d7d1b9e2138fa68dbb109c80d8d90803309ec00c46cd84f204b2363c1411b4d1af6686835113dd1aee221865e8d7313f40d591048d4310bc06683ae8d3f098495d46918992131c32b46899282364449c422f8c8608ba2d8c2650b6119d6076922a854700cc15143d385ba0f4a339c2511fe108d612d82348cdb110c98244c5898a4c6211bc233046d142e342850a88230cc420845f78a863942292c0eb23190d2612483488953096489f449b89a246e2240c23b247d11f6118908088bf11548ee4399898e1492120c25f073108de12082368897118c82e830b0b9510e623182b584aa09c40dac6830bee11f2097c47520be4c0a095c4270852255408d8ae8810709c434381b480271a0421c400b8902004c041800b0236218c097812b04a2066c03692ad0a6e47ac3e4412d8c7e248a041c85100271204041812b001622f409692ad04ba1f3c19684350ece004c4588fa7113d04b629b800b117a12a424d812d025e04ac2a68815056a066c113825d035e1f3c2ab832d1afe1e143d586b50a3a02dc2c1850725c90ad6036808123d61f3a041c481025a12b404186412409076613d82448263116c2bc408384da117a005c00b0c7e120412f80831f9a117c6a04083826209fc336811b010504c6098827910a104c615a848103b2120412f800b025e18fc0988d41048a09ec428428384920d42005c11d0016020c141401988c219ea005c68f00160064141882f08960212141c12f025619b4141882e8cdb04bc095825503361202322c685036918b61c984b28c4f3ff4980460588a600722d8c0dd24a512d66c092750cd1128e2138470890f111c3774481a3ee204222fc12f0262094495692a70489112e2a5825f25590ad63f882b51185004e08f84a9094604b40098019023221440508d97036209ec2b242b5814e227a041c00b0032020c07a929a8507097c0cd423d8d3240220fdc45308be117468c41f9841a41520d3d2d71d163a440598eca812b01cc4b7405787160e3417c834a8047008c97e823d04da47440c3824f04764a5c103828303ce078c09e81a703f6015c09584810cda0ad493280eb01da0adc04a86830d121a1c176838f0b6207e44fe894f163a2c6c589845305ed07e622681f915ae252456a8acf05ef0e1c19b41f98bae280458782651b45025633680eb082608ec20c80ed049e02540fc8a0515b22c7c70e85d70dc62ca46a7868d16550ade209841907a107e633680ed03f227cc2ea863114010ad6020857d1cd907e62ab8413083219a43dc83d10dd207e46bd8285159907e61428b0a812b255c495894924020f444a74023847a09b48e881871f763c2c011806d012a07e436e86c7246a052c01b82070aae0b2415a80811e420e1c08b82b712ae0adc17b842713aa029c4a042f7857e21f449942b788520adc2288da508e6086440d42b788520bdc3b382b72642328a17bc47308a63e9c53d42b78eca1d9c7d8932115263b5c68d42b5830e08f4785802304da3eec0fc86c70dba00dc08d82b483f309b412782830046065c0f481871fda133c04a846b036607e43228117215107e60cb81e9099e194416486310d2506ce0d981f903590ad6857861b24ed025608f838e804708f478581871f8609b415a9277012a40f424e910d049e066c2698fed03f20a0c7e684851f76052417b91d1059a) (ReplayFast.packedGroup 6 0x8743b391a50dae03ec0558d708883097c07a82ad09a2135432c429f853e240221bc07d000210a41b78289102a4bb4726429f800201f421480e706e60a7a143c43f050e1a0c20483b71c6d083e000807d0852039c146828b0c7a114486b41f1887e022c32b4115891a01f40f8837b06e223f45cb88d711de110c08a91fd10e507c624684cf08ae000403e8429041e11bc2e78765086e3c4c8078557081a100c39e844111fa22240ad917f081207c4105448d899e115c000807d085222b43f9848f0dd611bc44187650b8e403c24644cf88ae1c9c2e78117115a083c247c80d00f9083e000807d08520a34144820f17f9115e03e844d08a6113c47980830ea21fca220c8f30dd61fea1e2d01d00aa0cf20adc1c523e9045603e80012552033436c874d02b501f61b788b306de01f44928117100a09a408a407d86de01f41e2891e885716548ab4421887e196c32b82290a8a14fc10681f920b20bb2204c2550d06196a1e2c8b30d0602f21b0c455051a0a24145900f0ea60cf41e2808f0b9e39d41b043ab8736164a190c1bb0422077203ec36f11660dbc03e89190d0e2174339884080fb0dbc03e890f000210d431d80e7051a0a2c08b880508b21ce43d0838f0e4621e203ec36f00fa0f5c482407d80020dbc7ec838f10f100fe1308d3b007e121a03bc07700fa007a02dc66b00b50ad626484c70d3d056e143828d08460eb2000c00102b60ad408d81130fe609a4215415b82b60ad20d4c39508820f542e09287257206a41dc411586de1d1c47b403f867e1a7a000c2b506420dbc000803f022a247c487892506de111c21c88b2822b102419082b5000200fc22b842108460eac08a88a707ae10221b4c463072a09f4732811107a20f54880411588720454407838706d224021d5c8fd07561f3222bc321056a000401f8457117e0454405824304461f8a22bc409056a111c22b8439022a203c12182231b46240222bc2b5051a0a2c0898456891b155c39e88a088af1fcc074845321ae088c215cda31141102619082b5000200fc48b8913115a0ad4190868322061ffc47983ab86e60da604b874108ad00fe01f836f121e1d5c08987fe807f056c01f815b0eae056c1b483ab02361fca1d5c42707561c8c3d58743022a1b9c45043ab8756045431d842708c61904075828d051621ac453839525722284036844f1f4e435c3bd87670436226c7d99197065d0f8622788a087571ef43a687a71e32086c3cc844f022a22821b4c8b7022a202218fc27d248d056e1b7836881531a6c3934001856a0c841b7800101520eac0ad890f010622ca0adc63b084e056c45682430fe9056e04184270c760a34145831f02b61fca18fc0830bda109c7328557063e22821d5c913010622fa18fc44f0e7502a619082b5000202a44944243851a0a2c0adc0e908a6435a054c36f124a00fe3ab8113101d00060ad8001007e23b407a884a807f0984054800106de102401f84230856243c1f088b2807f098405484091aee16541b78287051a0eac3a4900f048600fc041831f0aae22cc227873c848735dc2ca828d050e0984054840907561d2c3b3910306de243c1c382428813236c48188a707c3118c005431f81062282121d1670ffd056e346867f11890006130836f050e0a2c000867f124a10941bd8243121a41bc29b815b063d090e2128287051a0a2c0ad831f0a6e1a7c2ca83ab0f0211d20adc73f07c100061888261088e0dbc8b78d77015214dc2ca82430856056c88180010ffe243c229881482b70c44215836f050e0a341458925121a0eac1bd84090e9d00062d484cf0c1e123c1438001091a0a242f6803f09be07c47ac8f330bc61e4c79c86ff03e6056a15ac7d506de1f7415a83730e821f3a39ec28905160dc41ac42b586421f6c1b787dd051a0a2414587e908c61cf43df80e908a61f4413882b50f861f94341867921ae0f3c72647c38fd20c843ed84630fa20ad41b787dd0e7a1efc22987f6856b0dbc3ee8421084e0ad43f2475788a6207239ec7d50e7a0dbc1b987dc8e7b0c843ed836f0fba11d43b2900f0e7a1d1613e90188e831d1423a473d811e1f5422bc289051610c6227835a86430c843e88431022e1efa218c32108620dbc3ee844d01d21cf43f4845721b51cf607483210fa210c41b787dd089a0a34144828b08e2435c3b2863b0ea61f945fe86830b9e0c843e8827108620dbc3ee844d0cee155c3ea873b86e62062218c32106de1f743e88387051a0a242188bfd1ff21da423a443186de1f7421187d9084e1f945cb87e104aa174c8f487e886430dbc1908369823622ca190c81b0642046c44d432190361134190837d084a0a1c14587c3090d0c863ab811b06421134218863b11360df4146828b022611bc3f9876501d21ce2190c75708620dbc471836f02260c841c78805102603a422c84410e790c861b7863b050e0a341458113100a03a422c873b0e820da4190481386de01b407f825d10810da61b7836911ed1d5e474836f123e204c423825d01fe110408989090eae202a409c36f123e1094226837d050e0a2c3e1443186de109c21888e288570dbc40989050856238a409c423084a236a3fbc63b102d1cf61b789050e7a21e23f1c8fd06e61f8a3abc42301d211343fb822310261d5c3b24813902611ba3fbc4230fed2076074828b051a18ec213871d0ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1882123c28b048e1d4466e4247848e0a2c06a868101ea2dca123c28b01aa32dc5f486ff14ba330c04b828519ba118434087d7230a091c130855709be26d2142c09708ba0a142af8f308dff046414542059fb6081235bcc570e62309a1d2c20526150a2e1458cd680f701ec00f428b870e1adc14580d5136a46cc214847316e61d9c12f86d7074a32dc07a854b1e421a6483785b7199a4aa461c43a5851626d406a83a519851bde22385b725a2438c24344378cfe023439390d5086d1ade5b9828b136a10a45f480d504be2b8c6b38cc31f4e0e943b38cb70dae152c7908e3b1f96074c036875b18710e962148fa70eca1d9c36b873f089e10a4073807306a20a0c8098d9b0eba0c0c10e8c390a6e1ce494383a5199917ae286827b04c203ac31f926f0cfe17ac6bb916f0b5216cc15082ed0562171c0e492bd090d17ae130867f1aee435417a85a90bd5143633f8fdb0a1a38442f5c2ed0bd64c2a145c0d5022629742298be915c62dcc2e28cb71ac61d947d8900f0d6e09941454003a192000a35bcee919851a161ba8d10886f179c176428b98e20a2c66143e1885210944e341db8a8e150402840d581aa2eac0ed811f01aa076c6938c17004631641368251070e2c7408b8ff102362a1c4f0843708a610a412484730eca1d9c7d886d706c203ec64c80ad04ca04220edccdb01ab03540ed811f16e50cb666e928d18e1076e06a811f17d203540ed811915c6297466c811d136a200c65b832d0f661b8c1f08cdd0326454463843e199863b5c638813902ba0a3c6a382291fc10cb67d98fd71f8a095c61c41db82322974571811d136a076c66e80a71985076e126827b0a161a146618c710032450c22e80971dae155c2b085790dc6081465b86d70a92050437b40d581aa076c5d3428d8e922eb206ac28d03b62ce4196811b01aa046c4b38a9f07c20ce41c38229142e1d5c99282651a8e2d821f0ca17016e2eb2196c1170519076e14686ff065a2774609802318aa061c136824d04a22c6408b8a8307ea200c6948cfd0c820ce46b38fe11a4a3f142ce87a70f561c2435a851d00da3fcc068819b0a860914099805103721bac0ed8211192d0cb637f828d065a045c01182510e3e0e1c1f0432d8dfe0a3408b842704a20e1c4be8a2d156202dc2298c1908e60ce43b38c151f660cb4391813d178d02de229842704d23cbc28e80b7015a1ada37fc11b0519192622786dc851b0a343248120840308042c7925c8c932dcc1468cd714ba109c1c3845315c611cc3b38fb31eda32dc29e932b0c92092c2ca8e97187110ae8cc90010e5d0a365f4842b051a1bfa3adc24901f51d6630d90a88eaf285c04b8b948ea3330c08c80a714b91b2612684350a7a1ea46fe40d98d9217bc8c740d5870e045c06a8453142d03562138a1708e6259c3b3824d17521b5c7d9864d05121c8c41f8595169e1b045b082650636035406c800126490f8621383e11fae1d9c373847308a629da1f0c4271276481c1f0474f8e0217b23a0c5e30bd91c7e21382510ce6045c08d868725de199c352cfd70f2d199e49d842f13c510ae34d874f16e6335c3ef838719b2044c4da842b18723f143d587430e8110ae66c8187084e095c3338cdd236611cc3b287670f5e3ecc7628f2b085631c2333c27901da3fb40468727218a3b2215fcfa7204a3b5a146cb73022626d40768cd7070e109c1468cdd236611cc3b386d71f6614740378751084e11cc3b38fb31e561d943d787210a7214ec3b8824d01ce22ac31d821704ae31c46a78267057e06e4333871f0ab61614352428d822626d466b8387084e330c2278fa70e421d9c29b8fb31c760a343a8cc391b220fac666428d830e09e407682571fda477c176828c8e9f335c65b837d0a7a1bfc52e8453096e025c66146ff996e200c37f474d8dae4b623a4cba90baa2d823a3c9df24fa278a3a0c4271f4e330a352c6a50cb112fe25f8a2c8e7b340467f85d519051cee1c392168dff044c4da45938b26285a375c64320951b66061801e80bb095c0d0400180020172351c0010d451aae00092c68007000400146a780021aaa34ec0010d39196600087588bdb00043ad4491800212422f1c0010d4d164e5d68285172913fe284861e89bf11742bc44cf88ba025c2bc44bf812e3012247c4c70fcd123625f8f0e88df479c088833503910f861f089de88af092c995443793c234ac214842f870e21f21f0c72313250f167eb876686df06f46a7436182ba44f214fc00907410a361028e648517061c09c834d0aae023c1ae41a581ea069479042899e323ff400e428780da121a107cf1f0bc904560de8d4f0f66354c03ec5cf0095002e27f83c480030454107827d0016000403e842905120a2c14384710eca22841b088ad2032023c1b99020850f002c1f0807c841f083c00588c48487023c810411584861fcc005c24300fa00041b78457022e202c08a846300161fe42178475053e1d9a08ac11506de115c121811710161a0c000807d0852039c146828b0ffe113486b8287086d04561b784570486045c4058683010604543ff4457822e01f40008429051a0a2c31d80e721ae113c12187fa86df090c10787ec853f1cfc3f84243853e000403e8429048618ec11181010fc50a7e22b829f00020404079836f02410a7e1078683053d115e03e8453000210a412184710446) (ReplayFast.packedGroup 6 0x39c227835100e60c0c809821d062a1d723c0c2ed08951dee1db91a08c9324e44a089370c9224c23b8c427085226ea35cc429084626ca01cc08108d600e409043e1a1520f3e03f83568797335462092a913790abe1f08ac6833f319c69192a913dd03f66328d21255227b2030ce79033d00e61eb846b01020e341c383df08ea1d9c36b87810f1600e434c84411ece3afc37482d51ef640a41e784f522760f2a01cc46b071a0e1c1ef8781007203d479482ae807311ac040838707be0e34086874508ea1d9c36b878b0f02097c2328039055e489407e80610d7100e6790854b236244cc1e98e790ee600e40cf42af88d602041c383df071a1194086874508ea1d9c36b878b0f02097c07687710ef6061c15781d88f17329c4d692a918611e0634d87758aaa166c7ca42af8da20f442fa85fb1fa6076c00482af215e0f4c0d184cd0a311dc679f8e9b05b60b547a18fbd1e751d5e28c8751899a05da086c3cf02191ae69128d9d01fa08e435c81a08d9b061c366473d997601cc4dc466f9e421dcc93644a1806e42ba24bcceb13860a0c62143cd88d6020409043cb9f2a3d2479a8f971e1a1dd475f439d844e43da1abc39d00f2007a0ecc641030e076210bc075090d03fe12e80fe8353124c24b8495039241fa0b6c453224502061ef808081573b8c75e80ab1e0104367329101067902061eb8757035219bc38284870102111c12e84a108d60e2c1c380eb08c6190410b807b00ea0c3c20f839b02260f741e683cb021a01641ab83d30e7a4894129816d0acd1cf60e493450ea21cf21abc2b509ee0d5a3a8cf3f1d363cec16a84ea8e7b19f409684fd030e159a086c10d014a061c12981c9025919be0d4811324761d5c2238387090e47b407584750eca3ec43c087510cde1dc4223873d0f16121a3b8c23104f60a943b889f48f17118c32080eb0cfa14941cd83cb00b213f40ed931d246a1a7a337c44704ba03ac2fa85fb0cde076c34f839f246a479a3c0c10d014a061c6d585610592158c2a3839e8e0b15047cf869e8a6714cc382477b97da2f441088bbc8ee32f9476b8bd08eaf044c235869b1eda1d461c3846b0352118c320838b0ea209ec8c28679079a14940cc475188d60e2c75f80a5015e3c0a3a4c3d315b51d1e3d890488b37166c61e8ce50b4633422cdd0c3187e166c61b473d84ba48f407f473b871a0d122a1c5490a8601421cec39d003d1cbe6cc8fd507360f42318c63103cd12fe5f6873117a10f4e8cf83d30f2a3d4a253c2790f150e7605a830c845f40a48808fe4842f005c1ce871283531cbc91d8217045e109c21284bf03523432117c3d707be1cbc10b8113247629942298cbf06fa11cc3b28fb117e21d9c7d98cd519ce08bc6748f1904323ba4665422f81d618fc785873c842f1cbc91d821707ae4aaa10bc3d707be1cbc10b8d6b04d2114423887630eca173c3d78be52232331c3988c6c842f044c91d8a57094e1d943d7822f144a044c52c80eb042e4a84523422f894e1d943d7811304ba03ac5308731148e06f48ab9265045e3c2c51246b7830e3f0c39d92290d6d1cee09e91948e5f0f5c39d83df022611ac53284531882335400e87650ece3ec47d98d9117e233a4397873d98f23b5c665473b87ae1cea342c4250d091cee12e873b084e108c9558cd30102152c7e58be68e770f7c39d8d6b04d2114423584710ec61d9c7d98cc7186a2f942ea872318da1cbc66440ff81fe01ee03a807a8e770f5c0898a3914c211ac52d84230b1a46d45318a47144a1cbe12e80eb030e09cc37586991aee45bc2a385c88bb7176c2f644bf884612fa36cc1c302591ade03a801e8d1f0dfc36c4685814e32ca333ccbd196a3644619462186e60df465944bf884a33ea22ec0b504890f86108891c854b09748ae4193805e091c33980e508d600bc06a80f50e760e2c25f40e5822e091a017c0d5048e1a3c0728ba701ca035412386ff0d1a1a0c0c982a5022e0e1c977842908e62eb459c802f142d0a9608b8429070e0a345d69313142d064e34189e3022e24ec05389d081cb0354123868d0d061a3c37f827f01ca061c0118117054a31545418d291a4a27741248b8b0f761b5464b8283032618bc67e42a58046061c34686830d1e095415283e108ba152c790862f02720d3496484dfa142094c24c445d88524bbc39d84730eca1d9c36b845d1e5a28f43be8a6e88bb34041418c5a87c3061c341893b13c6199c0c9862f07c10a969778187054a10a422e854b1f9601b42bd84290eca1d9c3d786d70d0a03ec5c5824918b5117621492ef0e7611cc3b286b70f5e29bc39e8d531a010a9649d89df1346278c3a3899304ca1cc410881bb1f5a1ed40ab82a481cb091c13f80d50d1a1a0c34786ff022e304c97784df12fa10a43978a2d03de117421487650ece3ec436b86210126024442d8c19178e4a2497f80bf01ca032c001472f98264bbc3a4876508bb117423944df8e5e3c842a58c1325de48d4516897d08521d441c384de8ea3436c3a4c7af182a30643988bd68e5f304c977873b07c228b4239897d17f61d943b387af0dae0a0c60a8c19178e1cc400a8bd68d6f1d943b387af0dae0a0c35b8c5a8e3f0c5c90646ff8236091a25fc4bf014a3c0a342ca89149a2a122f5c4470bd518866c08c1889bf11d43b285cd183111761c38684832b05740ca42858b3e)) (q (ReplayFast.packedGroup 6 0xf741174011a16e008c00886931fba3f7c790812d87ae1722008c4e3216e09b4128801102d236740e281c3079e15aa008c25104da42dc271812d09fa00442a1839b0e560642096c1871dfe04b2008d0b709c613f42a6802304da061c1288ff3033a01fc09692770e56054c0088191083206a2096c1871fc2057c17681c706ad028601c80650046045c136818707be094423582b7025a046c375813702ca11dc0ed86930bfe094c0504165825a019401c84e302d242dc12882b7030e09b4375856b069a04dc1ef846b02ca15943498fdd0a82067401b871a82cb0e1c0328039216e094415b818704da04b4375856b00da155c1a6811b00460f7c34183d7206e11d43b3876b0f0e0b1c29b82130b060f742848164858f0f7c1c3812d07ae00e4341903708ea1d9c03282b704a2008c0c3834d08d60e2c85b826d0dd615ac03684e302d204dc08d83dd030e067487c92c3208211220c8c4630cd60f42096c03900ca046c1638477011e064415b8023022e09b40c383df04a211ac349812d0eb20e2c1c39033209a066c0e4849f1fbe12b4029876d07ba061c6ab904107a60f5c23a89c50eca1ebc24491a517160994640448994ce1224535444987a60592163c065007242dc0c8811b056e008c136818707be09442358693025a3f7c0e490350ad5064601c811b00ca0adc0118117030e094434181d9032211dc3ac904d066a12940e441918072046c3418065056e0944011818704da0ab423590b7058e40140c883d7089104de0b581368913215489a4477830e094425043998ca6150438942b78082034429b906084272c9c4a988031605064632084bc815f10942118cf680cb0f7401c924308d60e341c3806507be14840c880ae832f2bdc57d8731159102be75a80af1df9064655a8509155d04ee21384291305019601c924300c902ee23a86c3017504de300820a80cb0f5c1ee806508d60e32032c3df08d601941ee81a700fe04dc09d86931e42110c2a58773068611dc20a840f0e5e0f442fc860100a244cc0b3c141030104ee23192251b3a1b2c0e1816306ad04de032803907be069c03f806d07ba045c08d8251032204dc3418f210886152c3b98343082a103c1e89279027a1c7a09bc38708ea1da435887670dae1d947d883df0072064413f846b0d262764231813b0a0e027c36885191f6e12c424a839902e6159c1a985cf0e8a186430f81d1026e1bc438a821302ce3b5c5e141678c921474521413b88c609fc128818102fe36bc0a0877906ee059c15b813a83233c9c36941658c961b5c24b40658072069c37481ef00da046c4e283dd04fe0f7c128846b070e11d43b387690dae1ac43a480650a0e059434981910b9e17e430081b503b612c40a090b102e6008484286f10e2a0e643a286190c3e074410941918416082427b8fb7047207140ed819c82cb118c912809f0912420a032c6d7034e01b4892811b04fe0944973818102fe36bc1e990ad010a05040cb819102ca019437580510a6a192c24b86830ad1192e7d986d70a3a192a3a4c3dd07be1cba3a2cbcb0eb62602374c3dd00720f7c235811b0c36009c13f86e9093e1cbc3a284f309e213dc15b8353246205dc8ac8693010a0644096801703911d1608d827f04a24b9c0c08daf215a02140c88017202d1cbe81486d28e2f0dcc1be8c448dd3409c36846d39c921b463ab817e8d9705fc0bb84cd2105192e4c589c089433fcc250819c827704ec1e8454d8c86150c40044c580a605fa25fc18704a2446c7f9449b9f621d943ce42c784da061c1288ff3066a0b1c2a6441b883615cc2be8f82882f105c74980b31d99105e05780ad1d1d0cd60d084d303350b2637585428143061c05090a9000e066c0d090f509a61534296918a855b105c368824484df007c03d806a82770e6c36891e700a1020612582491375017614189b080730f5c040846b024204ec02e8039030e095c91e83cd02921b2a09dc38700ba09bc01c81cb01020eec235838b0242040491e83cd02923c540b98f0d017e0f741568ebf1ece010c32584c480bb0e1c04083df04de017407a84750eca1ebc235812108ca040401c825703960eec1ee838d1e2a3afc7a48f0d008602fc07186d30e2e450479a90290e5e06f425f913709350176235808104de04841ef80390c420e2c02e82c90ad2416c7c983dd02760ab4051c6e91d7e3d9c28c84f5014501760468745066a428c857818b0a5a017224dccd5137a339c2468ce88593126c65f89bd100633a2137c2c904dd0f3623284a684df11ac34c80390d2e16dc31f826f079a119413c91d10cdf473c25342c987be09bc235869b010200e43c9818708d604846a087450592469a2fbd31f0f71126e31089d908a211cc3b287670dae1cfc5f28be712ea0c545f142a7854e00f2247cbe5012e2892137c08108d6048401c83df0d321a6c3a2826f07ae3c842df90a306ee0f74086838d093509be1ef862107ba11ac04080390d320f5c1c5812123da44dc3a2826f08ca0ab485190af021a17dc09e817d091e37822fbc5210e91135612b8fbe8593118c2a085470592172c82e449b88ca1c9c1e8869b082a152c33742ad855a135424d43778cd617da19ac7450e4e023419a90a306ed0fee1fd801c8f273c842df85af0f011e2e221839e8bef17dc2e5435b889e0c0c1b2835a80730f7401c43158852) (ReplayFast.packedGroup 6 0x1f2024c427032211c2000c049000203e203ec46b02422894229842708e21d9c7d9825900fa455c2ca908f166214f491d8be280fb114c21384710eca3ec459881931c3a2f4200ac14b0626098c00a824f070e11d43b28fb1167e064c70e8bdd22be2ada00ac41902360a4c00a8c1513023084900842904d21d8c03e8bda802b0a4c20c811b08a61ab421484710eca3ec43d78015032638749818bdf037a0ff455c401588a610a423887651f622d0400a85f08d5b25f44c28387025d17c659c8e1d165d12be6d189788833046c1eb831d0526106408d83d7063a00445a08269236a1d8c2e7804b165d098e51985f1145a046c497842914624c043b287af052628d432b84af04c61b042d7804b26a249322f8c3d71456108c5188293146a11448da801d14461d943d7804b0b9e3f44514431d8852108c4bd431382961c4c51285f117dd087636b831d062603ec10e871c8be3052c123846b17da0e1c097847517e21d947d88e1d17a217c40908063837a096c0758487218a078c94b80630f1117c6235812124762cc214dc29b17e116463b38765049e09ac0de836f0b9a261200ac26b0029159606e831a88db3e8c98143f9884e108c607414b8296045c5de42759f4e2f0a0a5c11704ea2f8c212837d02962fc41fc8b310022075c1238bd125f617c21fcc14b17e2114413a8be306fa10945f68b310022091c23687650ece1ebc36b8113225a15944ba414b9662052c89b9159155909d608b811312ea09d41fc8bf108a22cc40eb819317a217dc6a243f984ea044c4ba84290d5a0fe45f74275822625d413a8bef08520fe6598819326021d9c36b8fb30a3a3cac6bf806d0b2a14dc0f58aac84eb2fb40898975085203b431f859117e246d45988bd11e4209d40de8db30dea16fc2d7850107f116465f6811312ea10a459881931e424c042ca87690d62052c89b8bd10bae186455685071fed125e2218496839316440e4471f82262622237c0ed08de39ea38dcf2b12b51c6600590ab1cc9052e12b814a8e2b1d9c2e8471380222cc2374c38708ea1d9c7d98aa3128a3c3c54e432d896e0cb2370c5d30891052e0a590d0851b183c14685d716d11b66221854b04791b4e1f4877a8d87109c21489988caf174c3b14653885210944e545f18bbe1d822d4c443100d151613b85ef202912760468e650c521a6a210c5470b7a1a7a1dcc5f11e1107e61dc84210a7e15142d682ed03f108f612d92d104790c2e0de928f04b609ec2df830a8897173c88c43b99c7610840f885bd0ac607e21d5c4670a7e151432984070e4e0bb432890ce872f0e5c29f85450f02172c2d783aa872f110c9608e3b0f1616fc2b1844a861716bc1d282ed20920c2c0b581d2866719b4221863f0ac2158c02d82ed0666022c1cb90590ce21aec1dc823b05f50e96221805b0616083217ac27b0cfe43541d282f504521274176830b00a1127633f85a920c50e9624e85630749194e29f8545041917d613d84630bea19f42b185610f16074c2a283ab0f0117d613084470bea17ec02d878106160f262a2878a82ab0984223917102a9040e1e490690205192e11c81c10365171e181861e8b671c64248450d8ca2079a102c67f04090d4e8178102821719fc085420584f6143420191850cf21584102415b86a608c494c410ba2ee17bc2e3840d0806158c2b0815b00a216cc08586568c931b8470e4129872612ca093c127025217920a4c149003d1896181855f0fa5187e22a9190807313dc01c401384b6004a2c1c583058912fe85b8dab206612fa301d2352539180612f85470992197a2fcc25f0a8e1b1a2c1c4ed0b0517a60c382730db1160e27d90290361000605f80008aef03ac12e81d88ad70dcc3c242bb85760af43a0456988a21b5436b86df0f5e1d9c3d68669256611ca2b2c21906a1153670e8b588a6b09c41b08ff086a7095c320867f0b6e1bcc7ed854106a5052e09e825704ee06f407691e7029608347328747067912260c684888a2f0b341bb41d7837a09d4076825723ce075a27ec2211869138e0b584ac83af47940eb912a8983088463644bd9362088631e83030abe3f4489a8359077a088438e44b7a51a174c63a44af9a8a288a252cd4512651286226844f1a25127e2848f42892f1a34403412d812e04b2244c273213d11de6b5896288bb35ac5a5444988a23e8c3314419981235ac61043cf889e0f3a137ca290abe28d205ac0b504dd0f3e2128754858f0e1c1634033806642e215bc44d056d04b61b2812c840b19fc102419584e606520c9c0110325056e2f4815a86ef061c1a643698c4a180a0f2c27303c90a8e26082a286a719fc28b42c788a612da15bc4230aed01ae035801e855b10a42128976853735ac5f2422f853a0a6c3a04213889e114c52c41c7884a1d820aac155006e121a0d4c5ff06d106463b381659f6643cc3a641539fa6117201cc2b50a3100460a98039002219ca0a9c3dd0072004408b80a508d60e340504137a5f212ba096c44f217d02c613586ea81434bc405c80b11d25019604980910bc50046235803907be01940508011022e061c128812d095a014c8548ff3066a185c1bb8352825b11ac01c83df00ca0284011818704a204dc34986171e42067426b8fdf025904de032846b00720f7c05080110356008c136818704a2118c33581370832082c156413787a2))) (q (q (ReplayFast.packedGroup 6 0x1884022808900620f7c235838b08fa0fc42c192a3033218d404a4045806216dc1ef825b04f203b423585a908860f2494c86bb047207040df864b0696043c16683e703d201146c3832907e218d41c3809587a62a6a021c4230ba20e4c3cf4031822e11ac34c8031048e010c071860708d60e1c1c5809481c7096c221865b0b5e0f2432e853f00a2058423580e3026f0e1c3038f971e6a3d240f9828c81c716bc1e4853f00a212341c64043822e11ac34c8043071602240cc4043870e045c235869904b6110c32d85af0cba00c412386070ebe03b4021810f008a0ca404acf491e2a3e5c0fa828c808b096c31f8481083e0a7c0a84043822e11ac34c825b0792197413c864b227e11ac34c84168063045c235869902020eec232923d094e01140a183dd071a0e1c7a48f0d1e2a3afc0b980bf0086038c3678ffb0061011608b8279203211ac34c875f04b603b40228387071602244e28ee503be3fb4159813702ca0252159cf49171a0acc91c903d09ee3e5c30a8f888567472429341df8472499418b404584f211ac34c825b0c7e03b422183c90cba196c29f81d3062e09140ef838704f240fc1dd81010566445c1ee838d1e1a3c5475f8f7b02e63e2416d80448567136c1dd83dd071a3d247868f1505663cd218bc46b062e361c1ee8387071a028c56d452780e62d72146cb650ba60a321aacfd70dc5017e07484710eca3ec43b38269228e1d8c6c09289044a149c27285d90782196486b835500be1c0a2c8cda3173915fe2278a128aeb157c509456982c2014207bc429235e03da1e4c493092a0f22286c5d315b111f612d875f250e1434150902d08f9128622884a08acb47ec16643e78b760aac93f83e7071a41e2177c5b905dd057e0af817e8a2319fc37942ef85de0bb4046450f8d0e0be226ec1610a1e05fa1a5d03f1da107862d581e109b90d1621386af211d0bc62d582b0846f3e747be83c31e2d06b60d881ad09e208da177c5b90b56188c1a5405984f2044402c840f05e20bbc1a245018a3a2e8a26ed03b056110662488418895f09e40768239040206ba24bcf1507863dea02cc15f00b112463b386d70eca1ebc28e8b671a8a2ee20d7c23903820bb40d741e784f203b488481d303cd12360b0851102fd0e0e1c1837316f910664ae896b236a25ba1a5c2ed1cc90c4e0d5920f20790c360b08fb485f3093c7f8418d831a0c3217bc50121e10bae341875e84eb0c048a94191976a46d45b3416592ba46d44b54123977225bc0918bb6826f273c4e591b5133d048e17b8ba4822b093422991a5026e470203ec42708522502025c429084624e200ac015177a052c510845300fa2f046b187651f62012c5e68803023625c2025c015177a052c51081151c3a2eec5ec804a80fb00541c38115177a01f4025814b1442114c074811b12e210a4239876707c62f3431d81230e3a0e4c1f58bc48247052c00a8a2108a60e1c03e8bbd023625c421484730ece3ecc02583e3179a3cac2ca86d70a3a01bc03687210a7214dc126863b022a1d947d88e1d177609ac18880e90602048c5e782691ad6137410741238d0e41cc2f7840322aa18dc1a582f9024504de00086d70dbe1d9c3d684730afe35fa08ac01500960f7c5e3407d802a2cb2025c0151796052c5108453165a064c5de811b12e210a413a87650ece1dac3d786d71f661cdc9818bcf05262f341c3930d100614747878d7f0b2a2f040368bc50a6e4a141f48297177e142405982ea802b00540a5807d062612340c88137084e106412781930096124408a920102c91246126826901d21144213863b072617448d291470ec6056486b876709ca1764294835500be1b5c11291990a761d3a025c193240209a43b185cf0096046c4b9448d832204dc20c8451084e093c0c9838708e61d943b387af1a8a288c08d836f125d064609b8419146a046c229842703260e1c23987650b223ec470e8bde826f10640c880e7085204dc246819309220e1c13492010ec2173c0258bdd172e2f52248c193072609a4228863d240246948a3876321ae173c1aa804b17a512362288a33092e0f7c5138d63145a13643b29249144504de0c88429146a308c24b83df1802306426c837d17be037409b4191883212342488191095e064a0c8c11b032112be211826924021d8c2e7804b17ba1bec4b9449194661bec497448d98461bec4c244198832281c24683eb166d123624684530bee2d043348d5309ca09a412680f3084e20941c385690ab211cc0b693230a3a431c2c8853b0056031c59780650bb5123608d89588833281c20c8429168235ac59a4419823626140c884231ad625e21fec3870ac90c6e1c980c70b2e0aec3538bfd0bc21242189c07d002a1a1c2ba419193062e5c4bd416587d62f5203ec07d02c9012612b804882cb052c8288b31002a1bdc5f74015832200540a581651462093c08d8981167a064c229842708e21d943b38fb11a9e38740de8bda82cb052c00a819106260c6c08d8193084e4c043b3824f02ca064c21393010eca3ec470e87671f6625cc8ab85950c9a0864257431b829600540c8831308a6093c21383fd0746046c4ac8825049a0e1c23987650ece3ec436b8d4f037a2cbc132831b000204221fecb37070e046c24689588627093c2138a0703264c043b3811b02ca24ba131c11b125d064600a807d8296) (ReplayFast.packedGroup 6 0x15d48a3410f804e048c0258a1b236a282c139810f13e1063e134865682bf4bcc5bb4123816e048c4b28423031e057c0c8418f824602dc0c7896f0286257a0c7c965084609a43b1844b02c9048e22980b7085211c43b28fb1024616dc0af84d9253244541188b8b16d238741ef8bac824702dc229842908e21d9409181b303a64bcc05b812308a610a4238876503a609b400e818f16d209942c841d3837a09cc08785cd154d06ce5bb8bb704da063c00e4123816e050c5b88b7702462dcc2d88b591dce2a62091c429024506b61ee8b6a831f1ebc7d88b8b096a063c0b081d32229057e13d867f0b6e47f42889107080619ec8d582ec82871a0c17c410d8aba0d7a06ec54d16e502fe0a1801e816f02fc4ec810d016e064422984710eca3ec401381ad01aa3874354895c816f02fc22989d908e21d9c3b2815f016e035406e81bd036609cc2e68b7a836706f4127826d06de17345dc40dd88a611c43b28fb11c3a1d9c7d9849116d22d9c039863d070e1c84795824d0976017a05bc15f017e114c4ec84710eca3ec408680dd016e35ac76b8b68816f2e6c05b8b9c82bf02fc22989d908e21d947d8810d02be035470e850f0d522d620d6c46b010604820c8c47712dd057e0418123a3da027a08acb7b1ad62dba06ec5f3223102fe013892d021a276401380bf143a09341278027142a1fac401838708ea1d943b387af0dae3ecc1b7851d218e03743278a0b00de0e9c25d85970a72143c50f8267228e44d42ad874f237d043e0ae924c821b27640d6845308e21d9c7d9810d12da25944b58f190432368c4b1410d93b206b422984710ece0434127810f176a353c0de815e821f27640d6845308e21d9c7d9801d022a048c77391b5021e064208ac1cb021a06b44ec845308e21d947d887671f66007412781b304ca3b5c5cd845308e21d9c074863b049a0a241128114836714d40878b66835b009c50a892d143a286c126857f051104360d689d908a611c43b38fb3021a2de20d6c0270426276423887671f66285450d892d1e1e28720cbc95d1dae258a0c6cb79084e027a0bac427085225b20afc0c317320afc5b241518ece3e9c509414d9b46275209bcb5916ee45445bd412b80ca0612087cb5f12ba3c3c5b2410d96e2257c7878b7681bb3cac49640bf804e414204fcb59057e2dba02cc26501ba1f141fb91c080670dcc04b816c80632dbc6d18ed7043231bc63b8f1918e900760198031004e11ac00e811b090e111c7d784a9046208e40e0809f0d3208f46bb833f0b7e11ac6d5833b21220a0417f8058813f36ac2b1856105da074c8d5839e803b00cc013846b024209b400e92870b82352c0f491150382134c8be9033036500760188027013e4bdc54e801d0eca1ebc5518aa70e622a5a023c04721da0b0204fc46b004e04841498033804e00c404f83d701aa11340958032813f2a6408d86e9154900ce23887651f6227c470e8a968063009c23581bd22d209cc0188033223101ae078848880b30e1c23a83d30eca1ebc0cb4033a16605ac8ab90d124ca161c0148291056100c612c878e804f00c40138045067a07a40898033063210dc28885610f6d01162d582ee8067009c018811708d602741ef877f06320fc4123871903560e1c1c6844d02fe2a6c552894507a64c346c391e28063044c018811708d6009c19e8033037a42cc0d5869b011900ce2358117004e00c4054846704f20114019805903da161c304809f06190166054833d013a026c166837f0aca439c7ea860904564842019c3d7021e07b480683691bed00c6013864104b600c401981e303d207042df82ed095e3992019c02700620cf4235804504b6027404d81430aca0dfc1f9848d03cd00c612d833d04f20c7c1cb83d707ba043c044810d254600f4018814d062614840d781e70bf6158c28240278226009c08b81bd24122a62018c3d707ba043c951924e804f009c0448033022e00c4035403388d64bd2013c027026e07b402c83110062045c23583f107d6486c2458697070e0e347ca8f491e1a3c547b380bf05461ca4019413780b20fac1ef8031022e091c25089d908e21d943d78aa71a8a2a5a013c059008a00c41f88027026e16ec2dc827901da13740f041378c66060204acc931a8a348a035c46b0d2d01660228031022e11ac34a827900b207b408782470c0e128404a91fb076a07a42b28145026e0a54061815100d615ea0a8c15f003d04de0ba81ac812b181c2358695048e276425084710eca1ebc04a829503d20fcc17e8175026d043e91e83cc80d70634036806a8187109c21489ea80d71d943d7849113da35144d3405980b210f48fd8031008a043c08b824708d60edc03583e908ea1dc420c806d249e129c207873a80b300c4022810f0942045c123846b02a201b41f981df00b2026c04e82cd06fe030c20284150b12485487f405984f204440c6840d0806016434741df82860a9a0a8c9d9083211c2087c27908ca406491e83d7079a148c8b2814307ba41941e8839b0b864a040c04095976e35145b2406b87d20e0a022c117153100c612d8031037a42cc0b581e6806300c40228095011216dc0f69299037e129c20192d1054240b42db81ed2532486c11c81bf0aa23634166852f00d5038e65f8d4518d5025601880450b6e096c35d853f079216a431881c109ba0142022c045022e)) (q (ReplayFast.packedGroup 6 0x2834229806316da10941bd90710ece021c04d806d24c60a640d6409b81360074031800b141a114c5b88b4516da0dec36e848716f1021e0318b6d001628345b88453003a2d1404f837b0dba2de45bb809b02aa021c5b940c9812e1bb205fc5cf230d02ee2cf86da813f018c005801d16da28345a2842508a60df423987671f66027c5bc8d9107d62dc204fc00b141a018c5b684251662026c2f58114813311342298a5c80ef0f3c37c8a7a80c701dc123806316f2002c5068453003a2d1405f87671f6636441eb8b7080ef018c5bc801d168a07c45b886270131018e031800b141a01dc1eb8b7108462cc404f85ff231e2a6203bc09b00c6002c1158261141a04dc59880bb0cda4afc24383a504a601da05dc00b141a018c04d822b16ee091c00e815516e2021e243806d003a2d141c384750ece1d2c1c9859f08460ebc06480cf0ed21ac422980e9105a11ac5b78231012e00cc04380bb0446435c18386a284630b3c284838d1f320a12031c00b00c62832115c2f51661084e1c39071172507c62b885d083cf334c0ef8ce483a733a466a8fd9188100ee21492a91fb21b5c01d8cc8838300549548be68357189c50d414f94a21c8c5294147935236444d040e586fa079a04dc00b20a102661f58b76810f026406d91a280b709ec1b0403d87d22952012c429084a24d2006c25304e6405400f400b822e002c00681d3067a03941f483eb08d60e24233864101da00741c385530d362cc47c7808d0136051c29981990766021c01b9310801b2cc4072843f03a60f5c1f583e9067a002c04e8719001a0094046805b09f215840d5822903e2154437a8fe8804b03940e9800b067a0fa41f5846702260f5c04e8719001a0e1c04d843f08d60e2432080ed1bbe00941d8841f061e125429781b50835009607283d707d6377c0e9833d013a1c640058387011211ac1f4838904564afc2fe82cd007a00940a784cd0835053e00e81b52386053a012c01d22f20574368400d870e10fc235838908ce19040768e6503561b2c2998521083e0ec41e98b6a8017045c072811307ae0e1c598800b03a60394235833d07d20fac04e871901520e3434d808d1ef63afc78684f9035600940cc86d11e6a42f429084ef0f220aac169400b870e2cc40e982130016039400684670c8203b423583e9071a070411583ab0bfa38ec1a3925901161054197422b9fd207d45b54213966203940e98e65001a158c19e83e903561b4454c41c181da0aac1d882fb076e129c0e086ba83eb028c0da83d283a7045c07281d307ae091a0f9c37d172107b6214801d17222d5c0f3c73308e5079691b844d139a0d8c4e540e181660b9a001c00301c1074e089811703ce074c5bd842916ee07945b741e7822e04041c381d31fde26c44dc855f260d07962e9815e83c308442eb84fe83a70fac07241c184524512072c11301ca045c5b840e581ca074c0e081df022e0f7c5bb41dfa5521b5c3b383fb096503960e980e50ba21d9c36b92a90381074e08b895e828b167c0a241c1822e06ce00e8b44835f4aa45ab4191937a35144ce418d933635144c3415f86e2157c22441458422207a093c5871d91012e674920118ed00c61fe8c6e804f257402c896a803b072c00a803107d6009c025801d016d03761338624803b037409380d5085200740258027143a286c506824d2602093c13687670dae3ecc6a791990c9a193c0de81c11422165429b8a0b03d246d40a28a1f035e38ec2b441278852012c0188027046a286c5068a0b05d646d450f40b7816e24b2083c9eb135201644f040018f421eac7d886b50001030e66d80c319c900060838fb10c7603a40848127000104de5bb8b5900b22dca06ec3d70061012e01883eb0095030e02c8c76817f128c5bc404b803a02fc025811b01ba0632025c259009600a486840bf826e007406e803108d6057c161869b049e0f5c06a80c321a201ac0de92c922d202fa061d301084e10a406180591351057e013846b02bd05d61eb80d482bf0be40904137803a3b9c0af80dd02ea1d943d7801d006204dc04f827b0ece3ecc3b28fb1049e0f5c06a8e1d16ce25747958d4f1afe16540e0853703d238ec0a2805102c206ba0afc7670dae007406e846b02be093c17c81910a6a1a4a0c8c0dd0ece1b5c0af82f90eca3ec401883d7005e38745b3895d23322d720afcb7912be46645b6413788d61a4c17c813681bb00c41eb875f005e03740a1c7650a9d03760188d4b0462170488a83d7046a3ec406e8e1d05d62e2c5b4412394a62a4c6a28a86809709640de92c900d645a4935801e806300c40258027016f046c5064031809611ac0138031016e050c091811b07be1bfc0af83fd16b1057e13d864104b203ac0de81e522ae49941784123809611ac0138031016e050c091804b0dfe046c5bd82690ec648042e7911916b1050e08d929082470f7c01840b7888e49bc243929925a210441ef84690901018e5bd80a716dd00c609180b708a6012c031810f08e21d9c7d987651f620074773803080c7046c37f8b7700b22d641858062824702dc8f684530246043c23887650ece3ec47d980318096046c0184123816e47b4025811b0bea4aac04f410f884e108c5d140b78096007408d8b711dce108c0af404b8246009c0258a1f016e050c506404b804e048c02580b7021e009c26c8a0b04ce) (ReplayFast.packedGroup 6 0x9c477980268457119c237418b822e062a0d3c95505062c120c5c11b004e069c00a801101aa0944313818b067226020c5c2510672004406a844d084e018c00a81f10c4e092c128827108d628c45ff8c0d070e11cc99187650ece14dc7d886d71c3a14741f48bdb00da468415481a10472062c1068208834f009c00880d5130600541c384290456303c0528429002a11341c384730ece1b5c3ad806d08d60fa41c681a68147028c3774235884a366c3bb8fa6846325d43168be6845711343e04213a06646220fcccc703f22962101c2230b8d05460a88ce70bae31e2100cc0d002a0e4c35041f998da07fc61a41c1838225d201dccd3007630fa0f9c0151fb22f9a0f6c45719c90786616805918b1073e0de926483930f5c65441af889a0d8a0d5c45108520daa043c4510852021a0cbc3530c21063e1f589b282eb198419641658472180a0a8c3bb096d028e86080a2825703bc2f4410b81da1b3207cc0151791031e06081c8816f18fc1cc40a384720802044c44d0ad50196321820280c70df48d69198804f002c031811b0112009c00e80b708a601946b187670dae031c8cc80a280cb002c03180650236009c04480b708a6054400e8961171e2d241c384730ece1b5c7d9875b1f8a0fac5c640c792da0a0c5aa40b7925a28744018a108147115c4ad408980ca0fa4013846b0712018c032811b0112095421f80b70d0640244088413081216f41388439172e18fc1c3855105423b942968531058a0edc7868ebf1f2619dc1228f7b014600ac10084e70f223cd205bc0b700c6019421f86470236009c07c8453018e09a40a8801d025600cc085896282a310a4212896081f3018c032811b004e2e5c05b80f90852114c063818f02a103e64b0896b12c625bc1b2812e816f018c013811b00160074504892d1422284c12483cf0ece1b5c1a8402782ca009c06a83d700c9009e03283e901f2059405b80270852018c00e846b168e2df45c18fa706e6189c3b38b810dca1a1c98a40f981f202dc013842900ca0fa40cb40f9816e019400580f882cb018c05b80270852019421e800b02ca05d40d584390d062e540198b3904ca07e45b041ab82ea114c2148387032e11cc3b28fb107aa164a0cbcb7d1ad62e120baca1707aa283a0b2c06300ca02dc013842900164c043b28fb101f238740b2868307d22d6c0fc8b3282cb0194031800b004e10a405b8b9726021d943d780f902a24c0c1f48b8481f30fa450740b780ca02dc07c817482a32e646b58bb681f3065c013801d00c6019421e84290c8e02dc07c812b0702114c23987670dae1d6c3b28fb102a202b46c0415180ca02dc1eb8bac81f3019405b800b07ae285a05bc02701f2019421e800b003a05440d58d390ed61cdc3b38fb30dae1d9480782cf003a11ac1c0838d02ca0934991851d0a6e01b41a384b9052e0d2405b4165859e11ac1c6838108522ed45aa8165173506ae50481ab1439054601380f900ca10f40058151032f019403182550cda0e04167846b071a03e421e84090d060edc051415187020b3c235838d1a721dac39b87670dae1d9480787af085200740a881971ad604bc5cc419796ae2e745db81658eb6025c15c850900da117c13a82e482a3284c50f847b143504ae5aa8b4b169e35ac21c8b56816f2d2c5a982b90fdd009e031811b003a256c013896d01f225ac8c087ab0e861b9c4b1402780c6046c4b1806300ca046c5cb800b016e10f4053896f08721a0c4b3802703f22562087c981045625f207cc3eb00c9020e1c0844d0f360782032c00b01062854229801d169a018c235838700ca043c5d1847304964cac9918767171214dc07c811b12c903e65a68ba31f661c8c5d086d70a020d240368dd3097103267d880e904d2360409585e480cb073c031825501060e1c0058a1508a600745a68965085209242398b370eca1d9c36b80f901f60314065806f01922e8403292dd174901963d78fb100c6020c59b826d00162854074883b0c7a09a46c086690e6201942ac8b5f030a083a08ac37d2359042e3be8b86818f25bc0f981ec8107073c041815108a6108c06384710ece1b5c7d992a91b2225144b6810b12b23c740b2410b80c60954229842308e21d9c36b92a912de1a0c7f88958818f05440418453084600744ad8b53070e0cdc00a8b55018e11745ab40c7a5be018a041c1cf02a2018c08580c7022a020c06a81f1026e25b208ac453084606bc109858112d9031e22980e90846018c00e895b10522d54126863b2656126c1c3847326461d943b3853b0a72403c36b8fb30a3a03e438d807100de031c2cb83a721ae04545ab80830d0e03545a58e1d0576025c5a192b706bd04566b58d810612024c353410b82a2114c21181150462042c8d792a88217018c04189670ba225643b2810b1f62065a118c151022a114c0d782310427108c6b5845325521b5c3b382128463108c23b41af884600744b791af035d0456031868d04aa04520a8c0630236002c00e8a09084624b495486d702a108ae229846c839f046c03141ad83a2073c15b40bfa38602fc8c74137a5521b5c3b38604822b3fc400a40c98d1a183204fcfef0b1a250204dcfef094a24ea043cb8b21b5018e04383d7010e002c506845300c62db41be842508e61d948078b7307d22db45b580c916dd021e00e8b45013e2ddc5b8859f0016)))) (q (q (q (ReplayFast.packedGroup 6 0x1d943b3900f011230d201ec015000f01f4045800701860384072800707d6038403e80270326030c0f8803d0396001c05280810ee21134008846b198222941c386e71bca1d943b3853b0a72403c36b8fb30dca4bfc3ad864d01960314037859905760cf4047809d06be1c642ab856f093a3d02072c3eb03e5038603e80270326030c0f8803d031e001a061c03d00fa072c0038027014a26ec1f5803a814b09f433f92cb04be081439385e70455022e0f0803d822600f41f58006807b001c01e81e5011502665f781f117cd022e03e81cb252206bc04c808b0ece3ecc3338765048e115c7d88a6319a6332407482031dd1022e0d782470ba211cc1be8cb480d3488c531403d807a1cb4013403d80fa17ac052867f08d618842478dd31e05001e04580c301c200f4003807d08d626e40138429070e064c2a58f21089a01a423940e1807a01f400380af835e091c22686531372039465d408b800e01f401e80839372334401392a90326011e36b8714807b044c02380c3007a001c03e846b13722984013842908a6097c0c9838708e62fb43b287671f621b5c70e875b18ea01b4070873c808f001c061803d04c201f45308027244e114c7b6806d197610946b187650ece403c39f8cc7025a15cc192403d80fa41440f28007015e01f40d7824726021d9465d8a6119a203a466382031b45001e0238083007a030c0038027070e11d43b486b11e4216b42ca825f0cda152c233807d02a638ec176808b1cca101c6b382ae82a7064c23a876b0e6e1d9c36b807d17ca25d40a984290eb6142415c80b381660ba20a9c3e917c101a63b386d7001f1d6c03686d2800f011c041803d018601f431084750ece1b5c013825f087e09f407681cb000e084405d833d257e03ec0c38166800f01f40d782470c4211d43b386d70ed21ac421f80270482097c13e846701da072c320846b01f607641c5817d0176031c2eb841f0c3a165432f80b70822001c007801700d2054c055417d830e097c21f827d01da0cf495f81678dd6027490881db0cbe126494e405d80ba32ca07dc975049248ba05dc99d050631aa041c387048a030c03e8047039611d43b386d7004e097c1dd86b9007a03b4041854b1e423e7c8d880bb01f607642c585c90bf2252a05dcf210a96110c12f86b30ace3994255820d067a180426b818900a61bd40be82390c5d020e03e84750ece1b5c01387690d62077c4d98145133a252c0a08974808f044c01ec027008e030c0f081e700fa06bc12382610396108405d8a57084a28940b38a47010600f20d6c5950f960c8a05dc07d035e091c31084750ece1d94807805901761084130816703f231ac212808882cf489c075818704f61bac1768daa817701f45f1842501122f92023c02700fa079c0d7824725564c043b486b1018607840e58705008e296c0a28a47090e27d413b823d041a0ad40b3404783ce030c0f0807d03961c140d78247008e01f40d7824700b2030c0e5870525564c043b2900f0ece06b404480bb18d62b742fc820c835b07e456f81418bf20a0205dc08918d6463c56e404780fa4aac02c862126021da435887670e961d943a9900f17c62f445f3808904ee167c1c9804301760a745568487047a173c1a7820d0c3218745fe814109c206b4023857d1d3108f680a919b00f5079e0f081e59eda009a0f0c07d20a1077e0ef8283196906be008802681f7061c1248fab01f503862a58333043e19b471d840f080d030e01380c301c201f400882470c4e11347b6845719750386061807d004e004412381f10c4e1134125842719a226e40318cbb198e0dcc37387670ed61b5c7d9873701f60fa4327864d00da32b429b859505724a1414b80e08187009c03e8011048e11ac0c593010eca1d4c0618113015233244dd85cf06e6079c1f48caf05722ff41ff82430679030e03e8011048e062c98087670eca403c53180c31eda32f4664808981d2113404b803301120c0c1ad8223077e1c72061c07d0022298c0618247031626ec0f383e9195e3324980807d17de1d9480780970c22069e2ab813915d1062e8bd8f6d0ee1053e13882590ac6138a083c427035d01f608b80270316008c149802704a20ce408d818b00fa009c1c3801101aa113436184730eca1d9c7d8810704a23f5c4988e1d130e14d44a34107804e004406a844d00fa0e1c36184730ece1b5c0c5825104e226646318a43189a07846d190d90a6a086412783510ac6377c12d8c4680fb045c08d818b00fa1a0c339802680fb01f491b818b004e09440088193089a0ce498087670dae0e1c0d381e508ae25040a78106834f1b5c0c5802704a23f5c1418d0914e60164643814fa1b2016c0d3407d8316009c1288193089a0ce411e807d070e11cc3b387691f661ac413a814f051a189c0a2808314fe0fa4534428d95223f5c49f4275847a01f40138193089a062c1c384730ece09440f782751fc20a0609c815d051d08f60c5802704a20ce411e8193070e11d43b287671f62387413a8d671fc2016c1408027032611d43b28fb11c3a00442358627191a26a409b8c9307d2160c1c68c7f0a320a1628487a284eb062c013823d04a20ce40c981cb04e2093c2b1866b04b609d4140cca11fae269a13ac62715ad096e129901507c209660c382511fe64bf4164424f830e12fa122c193004d062e0c58683047b) (ReplayFast.packedGroup 6 0x1c08d8a5714b201dc21287650ece1ebc80782208043001c007811302362992007c0271eda046c0108685001d00860078425000e01c2007c245001e00f439f920104d2113401380110016001c2358021070e4c4c43e847302da36942e781750bba17644408c6b0eca023c04980910aae15647d8928901ae00c434b804b08ae14f461283450b2a04d431b81e90dde0fc47db4031848a00cc1f58030806708bc14381ad0085008600782691ad6002c08d86210ec2173c88c8c350016009c0078269023618840b6808f030e09cc122844d08e61d940db816901d218f43b08fb125120f0439c83010066369429585cf2232035c2ec85dd0122024c01e8fb30e96195c02283eb0cce173480a8457037202d445d8cd3004208bc064804303aa0eb2022c1ed197500ce223812b01fd003e00780e9048a001c0198373012e3e9c11192610eca01141818071823632fa022d00f089a1ce41df8430801f001c08d8cca801709140078117008a01c4051809d001e002c046814b17de189c1f58bec813b0ab404e40a3863a11441c384730ece1b5c0e0409d88a2003c0a5838708e61d9c36b80fa813332d43be89b2811b001c23581a480c7001c32381af01aa11342138cfb00c6276a045c00712ad011e02392a88113001c4de9283197e10a408a875a80fb113400389bd19aa4a0c06680f680e3044c007403d88a61e5a00ac0070852108c4ed400f848a01f4038803d070e003c04480151466041c1f58a30811307940138387000e16d44978a31085209bc370407d800e003c51a4071848a003c0388015146607c45154071801e00f40138f210b2a0054515862d1eda24ba034c283128500f60078015007a289c512877d04c500f60038a34801f09140078071007a0c440f2813b070e480405382690c7a005422980e908e61d840b68da50eca1d9c04980910ab23ec494483c10e721c04184818500fa260c4b98975049609ac107403d807a003c0388387025e029c01385b5181100f60078387014e09a431e801500e20c4422980e9007a0fe4239876102da36943b287670126024404c85591f624a241e08739061201f408d806880fb1b5c12492ff044a1aaa034c015130607c44bd403d814e00f42118c02807b009c1c38007007a046c14d403d88a611cc3b3874b1e42165409783bb002a08c41f18201021d003e122800700d230440078c23000e00541c3810707d63082007c00700e2003c21481e51309003e038800700d230441c3801508a611ac23987670dae009c01e854b1e42003c4c24069800e00541c38453084611cc3b386d7255201a2038c453035e00541c380710c76191c213824b01aa11cc3b38fb30c9a193c2d0807d08ae017a03ec015000e115c600407180e201f40538bf880fb00540d7877d00fa1bfc4be407d8df21d947d89289070e09a4212816d1b4a1d8427285d90782024404980150efa022403e811b130501f621282690cae00543be807d172e022a03ec0e9084a114c37c87650c7a435c1828fb12512035c3b3874b002a1df408d897b0f8e01f2045c11b1301022621282690cae2fb41f580e9084a114c37c87650c7a435c1828fb12512035c3b3874b002a213c5f3807d845e0eb402180cf039a07540644071802a114c0038c011ac61d9c36b828300d300f44c24045800e2fc201ec00702362fc2003c641007a001c00e827b23a201ac03e8011030e095c235806901da119c7f680710112011433740898d3602a40468fe902e101c6003803d003a061c12b827b00d203b47f686410cea044c8e8807d0022056c04480710a960f2426a82ed059a028c7324071803a064c03887650ece1b5c39f894b15ba2b7c0398315046a147c570408984ae04f46b381db1b4d01a603e846b00d20482038c44d2602358c21489ae80d7095c03581bd21a245a40a44069800e007403e8193089a004412b803d0c8203ac91d8f0b00e2062c31084730eca1d9c7d8873f00d218ec0448a5714b214f499583031b36086c30f806d244e296a044ce1d18d631b404b853d058d01c6003801d007a19040758f0b04f6474435b807d2476064c0ad8071084a295c65d805918d501c698087650ece3ec480789f51c3a31ac0448c6c800f001c03e809d187e022c51c803d070e030c61a844f0dce1d943b38b45201e1d4c36b8fb30326032c4c487210a3a3cac86385370a7614e4036807100de01f40038c35089e0e1c61f846710d209ec23580d301b2309406d83eb186d036e227839306360af406f83c681a730d434d859b0cf6087c1f4855706021dbc61840cb800e01f404581131471030e003807d1866200c38f409d800e01f40458a39007a02740d9854b02163c8471d858b018601446b38abc8187152c12f81870d8e18ba04ec00700fa0e1c0458a3908ce03b401e864108d606bc6198c39084a009c089844d08e6029412f89890eca1d9c61a838b01ce01cc36b873f062a366c3ae8c370a6e0a5c10e843f0722197c20f85bd067a0fa4299809d1862410c0fa8e648117001c03e808b187e109c2298869007a0e1c2398b450eca1d9c0c98fb1201e1b5c7d98c350066025c10c8105058e4cac32680db01ae14dc29d85391866389c4c4851d218e01c403785e30d3a1b1406985970bda0aec086408b807a022c03e810108d6009c2e28120811701f40038453035e30cc61c84251ac6)) (q (ReplayFast.packedGroup 6 0x2c013824500220e4c0128c4107c600cc6328c2f0f8a045c5224025801e001c001899b048a34e43b3873f0dae1d946248315189d005613385df0ec5003600780071379000e00a8003001a002c0038027048a00440c380251a721d943d78031006e09b40158b8b00c500de12280251a721d943d780311a8a00dc31383eb18e900de12280251a721d943d780311a8a31da018c025048a34e43b287af1f62009c0088007006200ac6518e1d00c500c612280310c4e0fac0038ce68063001c6744025848a11340058027030e003c018802504da00dc21384710eca1ebc5c58d45022e24ca01bc11700850096122844d001e001c4dd8427004a11c2018c245089a003c00389ab13de109c23887651f6238747f7402b8016064c12883c51a710036018800b04e6000c00a800708d6009c122818704a219cc08b800d0852092469c87670dae3f5c3ad806d1fe600dc043877d005629ca01bc00b1fe609cc339800f000e11ac35e802b84b20ee430b400d8016009c08b8245089a09440c392bf04e6003c0158043084e092c0ac84710a6e1d947f9819d0f5e3cb401b82070aae198c99585cf126a01e40064043801e2504134814c806300541f5804300620054001877d0852091469c87670dae1d6c0368fb30016009c0c392bf08a218f4007808104e6012c0ac86271e5614dc05785950b424a1402f82ab14c20b348b083568097010c0188003048a34e43b287af004e002c67281a7064d010e00a800307d6091400789bb0c4e26e2018c01507d6000c0038ce7000e09143138ce88057001c00789ef048a189c1f589ec800700c4001802b001609b40138245030e010c2148d39010e1d943b387af0dae35143ad806d1fe6152c3be81171495010e01380110016061c13681170286003c00580070f5e2e2c04d402b802a00c4001800f004e09140158d390eca1d9c3d786d71a8a023405d402b848a003c003838708ea00963b287af0321000e0058031002a009c122825f030e00942148d390ece1b5c3ad806d00a210a41228d390ece1b5c3ad92ff018a00ac3b2800708d601bc00183eb0d31000e013808d0016061c12f827303de10fc235865b201216b40ed816b036e0e1c1c58f151e6a01340928002804b002c013818704be004400a92bf0062012c5cb8673022e0094790854b0c5e04e426f8376804b009c122800f00160e1c23a87651e5a24fc01280430dc1012e0138015011a00c41228451001e26bc212837d0df21d943b387af201e1b5c110805c8063005401880690852002c0038027048a113469c87670dae1d6c036804b172e3fcc2a582831a16322402c8ff480d3002c0188429002a009c122825f030e34e43b386d70eb601b403480519fe619cc97e83350a8202c4028816b095a47841054069804e0914226804b801e02340444031802a003c00382450a9e1d940188fb10f5e26ac70e8191022e250a018c00b004e00440078007137a2e5c045918f1a8e163c010d18f1f1a04e200ac00f0016001c00a89d90062008422884710eca1d9c3d786d700960924122875b255235140368095004e056429b8ff318dd012e007801513b2008422884710ece3ecc3b287af0062051c6a282448063003c00a89d90042114423887670dae00c4954804b0016009c0c3800f13b21144238876704e609440438fd7022e29fa025c00f002a2764010845108e21d9c36b803125523ecc66986e51f8a020c6608373008f001c23586971ba63d22018c021002a003c4ec845108e21d94005803113663cb408b89388063003c00580070b1a26ec7968117013d008600a80070042074c010800b000e009c1228251008e34e41e28d228043003c00389db13de07c41224015806200540258245001601a421480471a721d943b387af0dae35143ad8c6f00da008401340698a9e1d940058027030e0eec00780070f5e06441368b8b022e026a025c245001600c41dd8033004e3c8407a800b030e001c23580458d32188c8c7862e807b003c828401580620114122800f002a001c226803d08e21d943b387691f621b5c3588e1d0796003c003802707c603f40a28117150101160188245001e005400580070776113423887670dae0f2c019c255000e009c0c383e31e42152c8d8929d0d8e43c40ca85c88063002c018800f138a06bc06a844d08e21d9c36b8033004e061c3b287af1a8a3ecc003804b04da0114128814717163f5c031c1170245012e0d780d50066003c04c804703e226ea022c1af01aa1b5c0198fb3001e002c01382511e5a045c3448fd70efa011c67c4033801e001c0cf81f100c500c6122800f138a00c422884710ece1b5c3b287af1a8a00cc05d800b004e061c00789c508a211c43b2826d17161ebc6a281af000e045c04d877d149500ce0188033001e2714018845108e21d943d7800b004e045c5ec8f2d008a24e43be8a6c808b003c0058047127e0c9c021c557027224aa019c00f138a114423887670eca403c3d780990c42011c25e89ae806300c4019403d801e001c4d58047192900ce007807d048900c600789c5048a113423887670dae001c018811700d229d2018c00f138a091422684710ed21ac43b386d70eca3ec40038e1d006626ac5ec803101f900ce0038137050633ea018c00f0016001c4ed859f017e022a010c54b1fe5003e007802103ca0e1c122844d0226) (ReplayFast.packedGroup 6 0x1ee0018b0c80f3000c4bf40778006301a03ac003183501c60018a7880df000c625406980063452031c0031519017e0018ce280bb000c54740598006341a02bc0031a6101460018d2e809f000c60f404d80062eca025c00319e501260018cee808f000c5fa404580062dfa005c00b050245d47f0400b82ba002c09c8045045242ca005c00b008e08a41bb92090eb1011e09c837702ba061c30d9035215e126409f8f11098e05ea022c1871c1a3f2a021c43306ce0c0c1ac83bd080100fe13d9142807b1b44290403b800633b2005c00b054a06fc35b4039800625445808b230d922c3201bc00324422a3a014c0110dfe0f7c08e80288067000c5724029801a000c00886ff07ba0f5c005869b0d3200fc014804f0a4200ac1c6803306563cf474e82df1e8500ce1c685ff041640a4018c38507a500ae0018caa805305540bb80390301002e08d80110dfe0f7c08e8027000618e4006800b0b8a004437f80eb08c600ac38280290d3e151c2e5905d05da0e6c10b80b6805303ac12e81d9001a1944014402b80221bfc231827b0c7e044c0c3825d072a489c2928daa8053162c2e485f902c900460018011023a0e3a008c11d00210076139916904a608e40e286bf040d004608d80031876046c008401b8006092c5b18b9f1766168c216801a8023000c5ba8029003a000c008811314be092c32387fd006200ac0018c730c9237f2018c0030226297c074825d0c7615142f78253198a01ec9138ccf085a36443d0861f060600ae7b68cb88053007432380278d36003200ec113003a000c875401d803a00440018ce10bd6338a00ec01d0006198431c401d82260074012c00316e90076001920b0c72007400180110aee0cac0dc800318e6337c52f914b198900760018ce10022171400180bd0aee070c12e80eb04f6061c375801d244e108403d82ed02d23f9200ec3bb04ba03ac13d81870dd615dc0e183a10e0a111c2bb81c301d6121c03a807b061e182c129401ba496193200ac003071d004608d800a801f000c68c400d800602f2005c003023a2faa003cbeb00070034122801b084e0054006800f003611ac0038003003a002c01186470d2e10ac21381870022009413c8027048a113412b8c6b070e1c8423985370eca1d9c26a87af0dae3ecc28e8f2b00da16540d1802923a2129c6368403081e45547e880570b9e18dc0ba400f8036109c0068003003a002c0c38011004a09e401382450046003c00a899c80370034001801d0016061c008802504f2009c1228023003610a4015801518ed00ae00d8429001a000c00e800b030e00440128279004e09142268023000e11ac36c862108e61d943b387af201e351426080e280370034001801d0016061c008802504f2009c1228023001e001c23589bb133a1b6413385df070e071c4d7400d80360034001801d048a1134024401b800600740058023000e33a400d85b71d2e2baa00dc003003a002c0118007070e061c008802504f2009c122846b0ada181c34c81511f2e2bac00d83f2801b000c00e800b00460032013c25703ae38846d990c124990096001801d0016008c01e40218c7e04ac0354003804a0084013802b00060094013800b0062045c0108427001e10bc4984031848a1134012800b004e094401084270006003c00386a51335009601b8031004210ac1268245089a009c213863b004a000c00583871bca11cc61985370a761d943b387af0dae3ecc6a2851d1e5630940368595257e4a14155805f157a145c51c4021808600cc21480030016009c010803b070e21f498b403b804a00cc02180210016009c1288187048a09b45cb81170076152c7e5806d0852000c0058d39010e1d9c52086d70a36195a01dc00300860914013800b0042045c0198429030e09b438b9301035600ea010c245089a010c0058027030e00440198429004a000c0038c67070e2e5c23987651f62045c5228e1d185e0114790862f0b5a0082022c003000e010c08b8a450066091422684290006001c1c384730ece1b5c62483510432368c62740438066000c01b8c3f048a11340138429004a000c046871708e61d940218766806f000c01b4043a01e1ebc122844d004e10a4001808d0e2e13f46194037800e3102019c003001e26640078003004a00c45cb8997070e11d43b287af0006003c003899b048a4c0c0194031801e000c4c44025806e00c4012802b004d00960188037084e009422884710ece1b5c1268159218e3ecc7958003186e0e9c8df8529051212ec3b287af048a35141c38c370b2e109c32388690b3630d40af80470bba16cc10a40378062109c0128003001e002c4ad8387131221f4019c117126100c60188429004a114423887650f5e000c0058027048a00440c38d45006e09b40438043022e290c0198a3680870914001811700771d943d78d450ece1b5c5218a3b146e0d445ec8219225a290201bc025006210a422884710eca1ebc1228d450006309401b800b004e061c003846b007603d40228f20806f10a422884710ece1cfc36b8765000630dc6198315186900c6001800f133200942288003001e2644211838708e61d943d7800b000e009c1228011031a00c401989888063003c001845108460e1c23987650f5e09143b3900f131a08844c740258006003c003899b004a319c5ab802b18810096001800718a6))) (q (q (ReplayFast.packedGroup 6 0xe42b1866b04b5002e00686830d0e005408d8251001600b4874803b1fae200c371813f02923b5c080403b809a041a016c00d0d06002c343801502360944001802d007610b4023804d813a02640a2808724261c8a023cfd71fb21b8c0a18ed700dd00ee091809b01063f5c7e4402d84a23f84001800d0d06002c08d8d670d0e00541eb802f07d2160c01d8519071a011c0168fd70dc638740408285027500b604e802d0289011e09a809906aa3872021c033022e00343418687002a046c031814b01b602ec0a8800b025e07fc190802f07ae0432019c033001a1a0c0a94033823601e408b8155001a00cc7ec8687008600bc22c8fd9086a01d4087859d1f8a1e843d387ab1f621cd435886b50eb60fa402385090c3201340568104809b0e141e180b280870f5c0874033802a03e2016c10703fe0262014c0910192022c05d80bf017a3f143d08fb11dae01ea013d11b07390096307816d022e00863078015004a041c0a280a9013a00840b481bb0422354c05787b50e1e01e40fe826d02ae3eb4011402582d6183c00a802501fa017407f824902da009c36a82830202055400180ce804f1754133863d042206ec3d7870d0bca19940fe81550306460a012c025025a029c0404025804a4914027801501b209240b481fb001e042477786e300b21c1c7d98fc500ae017c12a804d030e3c842a58595033a04cc8b94025812e01dc307816d012e0054136806f1e8a003a010c145013217540544017802a03aa004c00d004a009c323810b0372002400b846702be00b4072807d022602bc0148021067a0384253808f03ba04540d4828b08aa00cc074807f012500ce12485790aae04e40194029804e005c0128647001a057c004811308ce042c31f827901da005405a8fd32272031c21f867d1e42107c299833c802f00240128027021600340b680170db23c8489c86231e42152c12f810b231e059200bc05f01d2044c03e80af002e005414180e0802f039c2af845b0c7a1b5436f87af201e4a84331835d026e010c04792a50515002601280270c7e09e400b80090256474409b80e100fa0dd4033846708ca017c0b6828b0abe4a842ef87b30dae00a405780a501d20e2c04280731dc63e8476f40a58b6a4aa408a4067804a009c085807d025604dc060863f04f203b4088808f00ce017c06e826701d21f24221870a80cf09e401280270216044c31f91d1018204ac00b825f030e003407680a5005a039405a8067012602dc0d0409384be061c0ad81a080cf09e401281110012097c85783330cda39941f48066804f009c08980ae804f0054079802707d6024a05ac015016903ae014812081a306048ad8176816b03840578137022a0c84072409381c202bc08a8fd901ed019e03e8375001a00ac1c681b5093d01862eb850c80a732b44d68ca7195204a4618404b89a20182011c95f023e02d200fc11f003e0e340118fea806f2b2c57e89f902062c0a011c23b22d2014c00f841d047e08b4075840b01da023c13680d10eb24b5433980231fca047c0208557000614dc7d68343033a43e4365868707be012c096800f032e00ba00fc0d1047e03c40778e41003e047c07580ed0eb24b54011803700ce18bc064809101760fa47ec809280cf03c40778e41003e014c17e817e806f010429b823f045a03c40778e41003e03ac96a819d004603b43ac8053083a102c1a190f902fe47cc2468ef08007003400a806700c6046c083825100060ce402e8fd70f6600dc001801500ce018c0a080be8007005403380630236041c07e826d04a203ec00182c31f8a1eac35a812501fe44c40a741259f8a1e9c384859d0492061c0dd821122e63d3409981250336067421e8dab0a6e0cc42a4867105da010492f414184a23f84140805d02ba046c0838fd70caa1ecc97586fc80cf046c08380fd04920f8c07d8f210b2a152c1288187253a067409981410f661ed438386b122e6019c07f8507238505061a0805d028200de07f8267006d050637e845b00e1019e1a0805d1e4216541f180fb00ce03fc108927280cf03d413f8f210b2a0f8c07d825124d2152c79090150412082c11c816502ba058c77f806706ad00b6016816d0066001c0138141004900b600a81668007000c016417180061c420b6c0030c7105ae0018fb882d3000c274416780060caa0afc0032021056e001878282b3000c59d4155800628ba0a9c003183905460018d2c829b000c682414b8006279a0a4c00319e9051e0018d02828b000c4d24143800630a209fc003190904ee0018c7c826f000c63941358006326a097c003193904b60018c9e824b000c53e41238006324208ac003199d043e0018c0a821b000c68f4107800624f2080c00314e103fe0018a4e81fb000c51f40fb80062a2a07bc00319c103a60018cb881cb000c66f40e380062d42070c0031875037e0018c5c81b7000c62f40d98006318206bc00316c5034e0018bb0819f000c50c40cd80062e7a065c003175d03260018ac4818b000c55940c380062a8205fc00313fd02f60018ad28177000c59140b5800625a2057c003136d02a600189e88147000c4df409f8006272204ec0031329026e00189d68133000c4f2409580062c92049c003162902460018950811b000c580408b80062c82044c0031a2d021e00189d28107000c68740818006322a03ec0031989) (ReplayFast.packedGroup 6 0x475e80471d81000600080491f0d00567b48ea700623d92009c03b008a3af2008c4850009003e2418004801714840058518801b14840058fe28013003c004400b8032132c26385150a2600743a890290036002c805800c8017006400e84cb0a2a1d4481484c70036008400580130cd600362b980111d71002e2668019003a05cc26484cb0a2a1d44814800b003e0034378878d0042144c258858503a2184c2d385a50746191c2428014804313340bb8019003a132c28a9029001300247b3400d82e6003400584c3003f3cec79f80391d35005600a8170803b1454894401b80363d7a008c0111ec1006e7b980391d6d006628a804a802f3d9c75f80011f11004601c80491ee9003e007803300863aa2007ceb300923d6a005c00b1eee3aec01c8f62801b05cc90c80351d41002e0058f5700863a92005c049001d002675f80391ef500160048003800a0f7400883e907e20fb4001800d005e03340658023002a04a40714005800a005c001801500160f7c1eb81590186038c06680cb0236008c190801f01ad002e0088005002e000c00c800b0526056406180cb003e0092005c0150006001c06a800d0d26002c07180cf019607fc06b4019802e005400683eb000a005c001802f0c561a1c34681590186463c071801b01a5005e08f80048023004437f40139eca3de401c8ebc801f3abc0198eba800b00140078009023a0fbc0098483090a4a0428c80d109e213dc09e8b310362415c0cc400f80120014007800907de0f9400c85190906121423f8691002d006600483ef07ca04741ec8247003a0064002816109e206c4249800907de001c10980d0803f05748e1803d09e613c4392401980120f64123811d07de0f9400c801d97ce2ef44ba812917d9006600483ef07ca00140098483090a005c2fc825f0a3246c48a7401780961dd2009c009000a003e1ec83e5090605fc0c087a500510016007800907b20f940028483090a07a473c8013017202841ed803909da3dea009cec703d239e475f8e951d5201341d48b08801f002408e83ef07b20f9455e800f048e2b84316894a801f2af4570859f15cd00160028009800e005a002c00707ca0f641f7811d048e120c242847f08f2002400c8607155a00148b28a99088203d42908ae10026008427d81b100a2023c01b801f001e3d92002c01921a62a643038247030e0014015801d005a004c16580550c36014496280aa803b03d42aa8257003a160c00940058a6e0104002854320fa0cc40cc40058a6e0104016816f0026097c0ed82cb0b5e0194002861b004d0066556803f024e0062004c3ef07ca002469e8a9902f215548068257039d00261f783d907ca2a6402980091559014e8d8855521a643c4220820b0f4a004a004c27322320bdc9264007823200240ac8003000d002608c8117001101460308ad50bbe2ca2027c0050915009e1198227004d00061708000809b0db4000404b870a0002024c2df0001011e16e8000808b0b6c000404385b2000201dc2d7000100e616a800080670b44000403185c60002016d125009500ae1148164805339e400940218a0613dc009401f86f20002009c2ff00620002007c299000300ec0008ca9002632bc0228cb10066007c6528029001e00846538fd923da30c2014c03b0066007c0098caf005601146588001195213ac322802d049a046452a8ed70dc63ecc0108f19194d008601d81c9000300ec0098caf005600cc00f80010a3a1b5436f8fb10f5a00840078e1d0085008601d8013195e01146588641005600cc00f82770a1600b45f08fc50051000601d802b00020114658850b04ee0eec009846100660f9402981bd090a19e47ea825716d50006007803b0072011c618806d194a11540158033003e004c6578435049a046452a8b6b0b6209940008f2b1afe165429b81eb0041011e01d802b03fe010a01cc03b007200aa009c03b00560f9401d802b008a32c43408ca7002630c40238038802700ec01580451962004c345827704fa00b40078a550b620f646544047807601146588033003e0c84094800f1e5232a2022c03b0056329405380438232295201dc11f00060112019c11d006500e61f7802c805330c40148b6a8067046c015402d995a047c0244029a3a201aa010cadb15363fcc557401f8146047c4d6401d9cf2078a007cc69023e04ea005c00d0006056402d80c28007045c0058003012a005408d8091017e0324062826d030e0fd45c580bb0daa18bc141808c8007045c001800f02aa029c03b400f809e000e006811b04fe045c00a8251030e00841a692c90272155c7ee800301b20174054800f0492133c02c801d0d26463c31491e1098a126200ec18704a20d3400f80b102ba48c409c92c90c7e10ec790854b05e63fcc24c801d07aa1b2a001c1390aae061c1a6808f1e3a03f4083800300e2092409881008043003408d827f022e00540108029000600b41f18051014e01a2016c117001a046c00a827f004200a40018251005a00cc09680571fae1b8c76b800e8067045c00183f5014e0222016c0a9014e021a014c18700521a340168107013a052c054809f17161e84974402d830e00b402c814d07ea0402016c80300c6015c06d8b8b0daa0a0a014c051026a037c07d8099028e09240fb82828017010c0198117001a1a0c1388687002a046c0058029049e)) (q (ReplayFast.packedGroup 2 0x1112000c019003600849848f7f0001007e0088025003e008c0218ec2804b3e247bd80451d7d004e11b8013092e008e01d801e8043006c00e8005800a410c249804e8027004c75880311ef1007e7be80311d65002e27a800a800b360c002401d87ca001200dc3d9000900661f68004802b0fbc0024001802a) (q (ReplayFast.packedGroup 1 0x6400e8003000a0064008800f000e012c00b4003800e000c00d8247001e004400c8012800f003c00880070032005400e800b0096002494992b52066) (ReplayFast.packedGroup 0 0x3c00185cf0002006400780150006003400f40038036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30659 : (runProg 6 (evenMask 217) (s30659,get4 s30659 0) p30659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30659 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4232,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1401,(R Z5205 u20 20),Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R Z5558 u23 23),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,Z6436,Z3045,Z3045⟩⟩,⟨⟨Z293,(R Z4469 u32 32),Z293,Z293⟩,⟨(R u80 Z1648 80),Z5297,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u108 Z2478 108),Z5671,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3293,Z6696,Z3293,Z3293⟩⟩,⟨⟨Z724,(R Z4647 u103 103),Z724,Z724⟩,⟨Z1871,(R Z5385 u20 20),Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z5806,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,Z7150,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z5112 u23 23),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u56 Z2047 56),(R Z5470 u22 22),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6058 u92 92),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3800,Z7803,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z35,(R Z4296 u20 20),Z35,Z35⟩,⟨(R u29 Z1475 29),(R Z5222 u23 23),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,(R Z5585 u23 23),Z2329,Z2329⟩,⟨(R (R Z3078 u44 44) u64 64),Z6538,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4523 u32 32) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1736,(R (R Z5322 u20 20) u22 22),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z5705,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,(R Z6840 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4704,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1946,(R Z5409 u20 20),Z1946,Z1946⟩,⟨(R Z2679 u120 120),Z5851,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3613,Z7531,Z3613,Z3613⟩⟩,⟨⟨(R Z1145 u88 88),Z5131,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2133,(R Z5491 u22 22),Z2133,Z2133⟩,⟨Z2964,Z6132,Z2964,Z2964⟩,⟨Z3873,Z7846,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4351 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1497 93),Z5244,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),(R Z5607 u32 32),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6582,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4548 u32 32),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1788,(R Z5343 u20 20),Z1788,Z1788⟩,⟨(R u49 Z2530 49),(R (R Z5725 u32 32) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R Z6872 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z922,Z5071,Z922,Z922⟩,⟨Z1970,(R (R Z5430 u22 22) u23 23),Z1970,Z1970⟩,⟨Z2769,(R (R Z5966 u68 68) u75 75),Z2769,Z2769⟩,⟨Z3675,(R Z7699 u92 92),Z3675,Z3675⟩⟩,⟨⟨(R u93 Z1287 93),Z5154,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,(R Z5512 u23 23),Z2205,Z2205⟩,⟨Z2991,(R Z6224 u74 74),Z2991,Z2991⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4412 u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1536 93),(R Z5265 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2411 109),Z5646,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3211,(R Z6626 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z533 u12 12),Z4602,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1834,(R (R Z5366 u20 20) u32 32),Z1834,Z1834⟩,⟨(R u49 Z2578 49),(R Z5745 u32 32),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,Z7013,Z3460,Z3460⟩⟩,⟨⟨Z969,(R Z5093 u22 22),Z969,Z969⟩,⟨Z2003,(R Z5448 u22 22),Z2003,Z2003⟩,⟨Z2828,(R Z6012 u68 68),Z2828,Z2828⟩,⟨Z3741,Z7744,Z3741,Z3741⟩⟩,⟨⟨Z1351,Z5181,Z1351,Z1351⟩,⟨(R u108 Z2279 108),(R (R Z5532 u23 23) u32 32),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3019,Z6372,Z3019,Z3019⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4243,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5209 u22 22),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5563 u23 23) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3049,(R Z6496 u92 92),Z3049,Z3049⟩⟩,⟨⟨(R Z297 u72 72),(R Z4483 u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5302,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z5679,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3300,(R Z6712 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z748 u16 16),Z4667,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1894,(R (R Z5390 u20 20) u103 103),Z1894,Z1894⟩,⟨(R u56 Z2645 56),Z5814,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3566,(R Z7172 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5116 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5474 u22 22),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z6068,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3830,(R Z7807 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4317 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1485 93),(R (R Z5227 u23 23) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z5593,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3083,Z6552,Z3083,Z3083⟩⟩,⟨⟨(R Z352 u103 103),(R Z4528 u32 32),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1755,(R (R Z5327 u20 20) u23 23),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z5711 u32 32),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3326,(R (R Z6847 u64 64) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4731,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1953,(R Z5416 u20 20),Z1953,Z1953⟩,⟨(R u49 Z2687 49),Z5856,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3637,Z7543,Z3637,Z3637⟩⟩,⟨⟨Z1191,Z5136,Z1191,Z1191⟩,⟨Z2156,(R Z5496 u22 22),Z2156,Z2156⟩,⟨Z2973,Z6148,Z2973,Z2973⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4364 u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1506 29),Z5248,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2381,Z5624,Z2381,Z2381⟩,⟨(R Z3179 u64 64),Z6596,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z469,Z4556,Z469,Z469⟩,⟨(R Z1814 u103 103),(R Z5353 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z5730 u32 32) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3417,(R (R Z6883 u64 64) u68 68),Z3417,Z3417⟩⟩,⟨⟨Z926,(R Z5076 u20 20),Z926,Z926⟩,⟨Z1974,(R Z5434 u22 22),Z1974,Z1974⟩,⟨Z2779,(R Z5980 u68 68),Z2779,Z2779⟩,⟨Z3707,(R (R Z7711 u64 64) u92 92),Z3707,Z3707⟩⟩,⟨⟨Z1304,Z5160,Z1304,Z1304⟩,⟨(R Z2212 u44 44),(R Z5516 u23 23),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2996,(R (R Z6252 u75 75) u92 92),Z2996,Z2996⟩,(R Z4134 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4425 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1569 29),Z5275,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2433 u103 103),(R Z5653 u32 32),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3235 u64 64),Z6660,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4615,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1843 u44 44),(R (R Z5371 u20 20) u32 32),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2588 49),(R Z5752 u32 32),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,Z7029,Z3465,Z3465⟩⟩,⟨⟨Z979,(R Z5097 u22 22),Z979,Z979⟩,⟨(R u8 Z2034 8),(R Z5453 u22 22),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6020 u68 68),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3760,Z7757,Z3760,Z3760⟩⟩,⟨⟨(R (R Z1357 u74 74) u92 92),Z5186,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5536 u23 23) u32 32),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3029,Z6392,Z3029,Z3029⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4254 u20 20) u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1417,(R Z5213 u22 22),Z1417,Z1417⟩,⟨(R u109 Z2320 109),(R Z5571 u23 23),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,(R Z6510 u92 92),Z3054,Z3054⟩⟩,⟨⟨(R u8 Z302 8),Z4504,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5310,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z5688,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3309,(R Z6740 u68 68),Z3309,Z3309⟩⟩,⟨⟨(R Z776 u75 75),Z4676,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1924,(R (R Z5396 u20 20) u103 103),Z1924,Z1924⟩,⟨Z2664,(R Z5823 u103 103),Z2664,Z2664⟩,⟨Z3581,(R Z7312 u75 75),Z3581,Z3581⟩⟩,⟨⟨Z1127,Z5120,Z1127,Z1127⟩,⟨Z2083,(R Z5480 u22 22),Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z6090,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3854,Z7812,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4327 u22 22) u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1489 93),(R Z5232 u23 23),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R Z5598 u32 32),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u108 Z3090 108),Z6564,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4534 u32 32),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1761,(R (R Z5334 u20 20) u23 23),Z1761,Z1761⟩,⟨Z2522,(R Z5716 u32 32),Z2522,Z2522⟩,⟨Z3333,(R Z6854 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5060,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1960,(R (R (R Z5420 u22 22) u23 23) u32 32),Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z5868,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3649,(R Z7566 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R Z1197 u88 88),(R (R Z5140 u32 32) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u108 Z2164 108),(R Z5501 u22 22),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2982,(R Z6168 u64 64),Z2982,Z2982⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4378 u23 23) u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1528 93),Z5255,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z5633,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3195,Z6606,Z3195,Z3195⟩⟩,⟨⟨(R Z481 u12 12),Z4572,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1819,(R Z5357 u20 20),Z1819,Z1819⟩,⟨(R u113 Z2554 113),(R Z5735 u32 32),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3427,Z6951,Z3427,Z3427⟩⟩,⟨⟨Z932,(R Z5083 u20 20),Z932,Z932⟩,⟨Z1987,(R Z5438 u22 22),Z1987,Z1987⟩,⟨(R Z2783 u120 120),(R Z5992 u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3715,(R (R Z7732 u64 64) u92 92),Z3715,Z3715⟩⟩,⟨⟨Z1322,(R Z5166 u103 103),Z1322,Z1322⟩,⟨(R Z2241 u75 75),(R (R Z5521 u23 23) u32 32),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3000,(R Z6280 u75 75),Z3000,Z3000⟩,(R Z4147 u32 32)⟩⟩,⟨⟨⟨(R u8 Z258 8),Z4436,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 Z1583 93),Z5280,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5657 u32 32),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3245,(R Z6672 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4624 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u108 Z1849 108),(R Z5375 u20 20),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2602 113),Z5781,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3493,Z7087,Z3493,Z3493⟩⟩,⟨⟨Z986,(R Z5102 u23 23),Z986,Z986⟩,⟨(R u56 Z2038 56),(R (R Z5457 u22 22) u32 32),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2843 56),(R (R Z6027 u64 64) u68 68),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3764,Z7770,Z3764,Z3764⟩⟩,⟨⟨Z1368,(R (R Z5193 u20 20) u22 22),Z1368,Z1368⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5541 u23 23) u32 32),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3034,Z6412,Z3034,Z3034⟩,(R Z4210 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4277 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1468 29),(R Z5217 u22 22),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z5576 u23 23),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6528 u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z318,(R Z4516 u32 32),Z318,Z318⟩,⟨Z1723,(R (R (R Z5316 u20 20) u22 22) u32 32),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z5696,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3315 u120 120),(R Z6801 u68 68),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4699,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1937,(R Z5403 u20 20),Z1937,Z1937⟩,⟨(R Z2675 u120 120),(R Z5831 u103 103),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3587,(R Z7390 u75 75),Z3587,Z3587⟩⟩,⟨⟨Z1141,Z5125,Z1141,Z1141⟩,⟨(R u109 Z2116 109),(R (R Z5485 u22 22) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2953,Z6114,Z2953,Z2953⟩,⟨Z3861,Z7835,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4340 u22 22) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1493 93),(R Z5236 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R Z5602 u32 32),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3105,(R Z6568 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4544 u32 32),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1770,(R (R Z5339 u20 20) u23 23),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z5720 u32 32),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R Z6859 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z5066,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1965,(R (R Z5425 u22 22) u23 23),Z1965,Z1965⟩,⟨(R u56 Z2736 56),(R Z5954 u68 68),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3665,(R Z7688 u92 92),Z3665,Z3665⟩⟩,⟨⟨Z1254,(R Z5145 u32 32),Z1254,Z1254⟩,⟨(R Z2187 u74 74),(R Z5508 u22 22),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2987,(R Z6196 u74 74),Z2987,Z2987⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4396 u23 23),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1532 93),(R (R Z5260 u32 32) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z5641,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3206,Z6614,Z3206,Z3206⟩⟩,⟨⟨Z529,(R Z4592 u103 103),Z529,Z529⟩,⟨Z1825,(R Z5362 u20 20),Z1825,Z1825⟩,⟨(R u113 Z2558 113),(R Z5740 u32 32),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3454,(R Z7000 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z5088 u22 22) u23 23),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1998,(R (R Z5443 u22 22) u32 32),Z1998,Z1998⟩,⟨(R u56 Z2789 56),(R Z6000 u68 68),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3733,Z7739,Z3733,Z3733⟩⟩,⟨⟨Z1328,Z5176,Z1328,Z1328⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5527 u23 23),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3011,Z6352,Z3011,Z3011⟩,Z4163⟩⟩,⟨⟨⟨Z283,Z4451,Z283,Z283⟩,⟨(R u93 Z1593 93),(R Z5287 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5662 u32 32),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3260,Z6682,Z3260,Z3260⟩⟩,⟨⟨(R Z694 u16 16),(R Z4632 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1856,(R Z5380 u20 20),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z5800,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5107 u23 23) u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u56 Z2042 56),(R (R Z5462 u22 22) u32 32),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6036 u74 74),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3774,Z7774,Z3774,Z3774⟩⟩,⟨⟨Z1378,(R Z5199 u20 20),Z1378,Z1378⟩,⟨(R u45 Z2299 45),(R (R Z5551 u23 23) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3041,Z6420,Z3041,Z3041⟩,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4234,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1404,(R Z5206 u20 20),Z1404,Z1404⟩,⟨(R u109 Z2313 109),(R (R Z5559 u23 23) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3046,Z6440,Z3046,Z3046⟩⟩,⟨⟨(R Z294 u72 72),(R Z4471 u32 32),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5298,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5674,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3294,(R Z6700 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R Z745 u16 16),Z4651,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u45 Z1873 45),(R Z5387 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2617 113),Z5808,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,(R Z7151 u64 64),Z3524,Z3524⟩⟩,⟨⟨Z1042,(R Z5113 u23 23),Z1042,Z1042⟩,⟨(R u8 Z2048 8),(R Z5471 u22 22),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6062,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3823,Z7804,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4308 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1476 29),(R Z5223 u23 23),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),(R Z5586 u23 23),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3079,Z6540,Z3079,Z3079⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4524 u32 32) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1737,(R (R Z5324 u20 20) u22 22),Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z5707,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,(R Z6842 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4706,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1947,(R Z5410 u20 20),Z1947,Z1947⟩,⟨(R Z2680 u120 120),Z5852,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3620,Z7540,Z3620,Z3620⟩⟩,⟨⟨Z1146,Z5132,Z1146,Z1146⟩,⟨Z2136,(R Z5492 u22 22),Z2136,Z2136⟩,⟨Z2965,Z6134,Z2965,Z2965⟩,⟨Z3874,(R Z7848 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4352 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1498 93),Z5245,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z5615,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6584,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4550 u32 32),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1789,(R Z5345 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R (R Z5726 u32 32) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3399,(R (R Z6873 u64 64) u68 68),Z3399,Z3399⟩⟩,⟨⟨Z923,Z5072,Z923,Z923⟩,⟨Z1971,(R Z5431 u22 22),Z1971,Z1971⟩,⟨Z2770,(R (R Z5968 u68 68) u75 75),Z2770,Z2770⟩,⟨Z3677,(R Z7706 u92 92),Z3677,Z3677⟩⟩,⟨⟨(R u93 Z1292 93),Z5155,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R (R Z5513 u23 23) u103 103),Z2209,Z2209⟩,⟨Z2993,(R Z6228 u74 74),Z2993,Z2993⟩,(R Z4128 u20 20)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4414 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1553,(R Z5266 u32 32),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z5650,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3232 u64 64),(R Z6628 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4603,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1837,(R (R Z5367 u20 20) u32 32),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z5746 u32 32),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,Z7014,Z3462,Z3462⟩⟩,⟨⟨Z970,(R (R Z5094 u22 22) u103 103),Z970,Z970⟩,⟨Z2030,(R Z5449 u22 22),Z2030,Z2030⟩,⟨Z2831,(R Z6014 u68 68),Z2831,Z2831⟩,⟨Z3756,Z7745,Z3756,Z3756⟩⟩,⟨⟨(R (R Z1354 u74 74) u92 92),Z5182,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2280 108),(R (R Z5533 u23 23) u32 32),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3020,Z6380,Z3020,Z3020⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4247,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z5210 u22 22),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2317 109),(R Z5567 u23 23),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3050,(R Z6500 u92 92),Z3050,Z3050⟩⟩,⟨⟨Z298,(R Z4484 u103 103),Z298,Z298⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5304,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),(R Z5682 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3302,(R Z6713 u68 68),Z3302,Z3302⟩⟩,⟨⟨Z750,Z4668,Z750,Z750⟩,⟨(R u109 Z1905 109),(R (R Z5391 u20 20) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2652 u20 20),Z5815,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3569,(R Z7207 u74 74),Z3569,Z3569⟩⟩,⟨⟨(R u93 Z1077 93),Z5117,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5476 u22 22),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z6080,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3842,Z7808,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4324 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1486 93),(R Z5228 u23 23),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z5595,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u108 Z3084 108),Z6556,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4529 u32 32),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1756,(R (R Z5328 u20 20) u23 23),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z5712 u32 32),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,(R Z6848 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5057 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1954,(R Z5417 u20 20),Z1954,Z1954⟩,⟨(R u49 Z2693 49),Z5862,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3639,Z7544,Z3639,Z3639⟩⟩,⟨⟨Z1193,Z5137,Z1193,Z1193⟩,⟨(R Z2157 u44 44),(R Z5497 u22 22),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2976,Z6150,Z2976,Z2976⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4367 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1507 29),Z5249,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R Z5627 u103 103),Z2382,Z2382⟩,⟨(R Z3180 u64 64),(R Z6598 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z476,(R Z4560 u103 103),Z476,Z476⟩,⟨Z1815,(R Z5354 u20 20),Z1815,Z1815⟩,⟨(R u113 Z2551 113),(R (R Z5731 u32 32) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3420,Z6893,Z3420,Z3420⟩⟩,⟨⟨Z927,(R (R Z5077 u20 20) u32 32),Z927,Z927⟩,⟨Z1975,(R (R Z5435 u22 22) u103 103),Z1975,Z1975⟩,⟨Z2780,(R (R Z5986 u68 68) u92 92),Z2780,Z2780⟩,⟨Z3708,(R (R Z7722 u64 64) u92 92),Z3708,Z3708⟩⟩,⟨⟨Z1307,Z5162,Z1307,Z1307⟩,⟨(R u108 Z2217 108),(R Z5518 u23 23),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2997,(R Z6256 u75 75),Z2997,Z2997⟩,(R Z4136 u23 23)⟩⟩,⟨⟨⟨Z244,(R Z4427 u32 32),Z244,Z244⟩,⟨(R u93 Z1580 93),Z5276,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R Z5654 u32 32),Z2435,Z2435⟩,⟨Z3242,Z6664,Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4616,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1844 u44 44),(R (R Z5372 u20 20) u32 32),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2589 49),Z5759,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3467,Z7032,Z3467,Z3467⟩⟩,⟨⟨Z980,(R Z5099 u22 22),Z980,Z980⟩,⟨Z2035,(R (R Z5454 u22 22) u32 32),Z2035,Z2035⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6022 u68 68),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3761,(R Z7758 u64 64),Z3761,Z3761⟩⟩,⟨⟨(R Z1358 u74 74),Z5190,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5537 u23 23) u32 32),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3030,Z6396,Z3030,Z3030⟩,(R Z4193 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4256 u20 20) u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R Z5214 u22 22) u103 103),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2321 109),(R Z5572 u23 23),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3056,(R Z6512 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u8 Z305 8),Z4508,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5312,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z5691,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3311 u120 120),(R (R Z6747 u64 64) u68 68),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4687,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1930,(R Z5397 u20 20),Z1930,Z1930⟩,⟨Z2669,(R Z5827 u103 103),Z2669,Z2669⟩,⟨Z3582,(R (R (R Z7352 u64 64) u75 75) u92 92),Z3582,Z3582⟩⟩,⟨⟨Z1131,Z5121,Z1131,Z1131⟩,⟨(R u45 Z2084 45),(R (R Z5481 u22 22) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6096,Z2942,Z2942⟩,⟨Z3857,(R Z7814 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4328 u22 22) u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1490 93),(R Z5233 u23 23),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R Z5599 u32 32),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u108 Z3092 108),(R Z6565 u64 64),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4535 u32 32),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1762,(R (R Z5335 u20 20) u23 23),Z1762,Z1762⟩,⟨(R u49 Z2523 49),(R (R Z5717 u32 32) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,(R (R Z6855 u64 64) u68 68),Z3335,Z3335⟩⟩,⟨⟨Z883,Z5061,Z883,Z883⟩,⟨Z1962,(R (R Z5421 u22 22) u23 23),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z5890 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩,⟨⟨(R Z1198 u88 88),(R Z5141 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 Z2165 108),(R Z5502 u22 22),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2983,(R Z6178 u74 74),Z2983,Z2983⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4380 u23 23) u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1529 93),Z5256,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z5637,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3198,Z6608,Z3198,Z3198⟩⟩,⟨⟨(R Z483 u12 12),Z4580,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1821,(R Z5358 u20 20),Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R Z5736 u32 32),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3428,Z6963,Z3428,Z3428⟩⟩,⟨⟨Z933,(R Z5085 u20 20),Z933,Z933⟩,⟨Z1989,(R Z5440 u22 22),Z1989,Z1989⟩,⟨(R Z2784 u120 120),(R Z5994 u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3716,Z7733,Z3716,Z3716⟩⟩,⟨⟨Z1323,(R Z5167 u103 103),Z1323,Z1323⟩,⟨(R u108 Z2269 108),(R (R Z5524 u23 23) u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3005,(R Z6286 u75 75),Z3005,Z3005⟩,(R Z4148 u32 32)⟩⟩,⟨⟨⟨(R u8 Z262 8),(R Z4439 u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1590 93),Z5283,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5658 u32 32),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3254,Z6676,Z3254,Z3254⟩⟩,⟨⟨Z671,(R Z4627 u103 103),Z671,Z671⟩,⟨Z1850,(R Z5376 u20 20),Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z5782,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,(R Z7125 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z988,(R Z5103 u23 23),Z988,Z988⟩,⟨(R u8 Z2039 8),(R (R Z5458 u22 22) u32 32),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z6028 u64 64) u68 68),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3765,Z7771,Z3765,Z3765⟩⟩,⟨⟨Z1369,(R Z5196 u20 20),Z1369,Z1369⟩,⟨(R u108 Z2289 108),(R (R Z5543 u23 23) u103 103),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3035,Z6414,Z3035,Z3035⟩,(R Z4211 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4280 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1471 29),(R Z5219 u22 22),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R Z5578 u23 23),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R (R Z6532 u64 64) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z340,(R Z4519 u32 32),Z340,Z340⟩,⟨Z1729,(R (R Z5317 u20 20) u22 22),Z1729,Z1729⟩,⟨(R u113 Z2510 113),Z5699,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3316 u120 120),(R (R Z6831 u68 68) u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4700,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1940,(R Z5405 u20 20),Z1940,Z1940⟩,⟨(R Z2676 u120 120),(R Z5837 u103 103),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3589,Z7493,Z3589,Z3589⟩⟩,⟨⟨(R Z1142 u88 88),Z5126,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5486 u22 22) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2958,Z6118,Z2958,Z2958⟩,⟨Z3863,(R Z7841 u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4341 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1494 93),Z5238,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),(R Z5603 u32 32),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6570,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4545 u32 32),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1782,(R Z5340 u20 20),Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R Z5722 u32 32),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R Z6860 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z907 u20 20),Z5067,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1966,(R (R Z5426 u22 22) u23 23),Z1966,Z1966⟩,⟨(R u56 Z2745 56),(R Z5958 u68 68),(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3668,(R Z7689 u92 92),Z3668,Z3668⟩⟩,⟨⟨(R u29 Z1255 29),(R Z5146 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R Z5509 u23 23),Z2189,Z2189⟩,⟨Z2988,(R Z6204 u74 74),Z2988,Z2988⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4397 u23 23),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1533 93),(R Z5261 u32 32),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),Z5642,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3207,Z6616,Z3207,Z3207⟩⟩,⟨⟨Z530,Z4595,Z530,Z530⟩,⟨Z1828,(R (R Z5363 u20 20) u32 32),Z1828,Z1828⟩,⟨Z2575,(R Z5741 u32 32),Z2575,Z2575⟩,⟨Z3455,Z7001,Z3455,Z3455⟩⟩,⟨⟨(R Z960 u20 20),(R Z5089 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1999,(R Z5444 u22 22),Z1999,Z1999⟩,⟨(R u56 Z2792 56),(R Z6006 u68 68),(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3735,(R Z7740 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z1329,Z5177,Z1329,Z1329⟩,⟨(R u108 Z2276 108),(R Z5529 u23 23),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3012,(R Z6360 u92 92),Z3012,Z3012⟩,Z4167⟩⟩,⟨⟨⟨Z290,Z4452,Z290,Z290⟩,⟨(R u93 Z1594 93),(R Z5291 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2470 80),Z5666,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3261,Z6684,Z3261,Z3261⟩⟩,⟨⟨(R Z695 u16 16),(R Z4640 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u108 Z1858 108),(R Z5381 u20 20),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2613 113),Z5801,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3503,Z7142,Z3503,Z3503⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5108 u23 23),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u56 Z2044 56),(R (R Z5463 u22 22) u32 32),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2852 56),(R Z6038 u75 75),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3793,(R Z7775 u64 64),Z3793,Z3793⟩⟩,⟨⟨Z1380,(R (R Z5200 u20 20) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2302 45),(R Z5553 u23 23),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,Z6428,Z3042,Z3042⟩,(R Z4223 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4235,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5207 u20 20),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z5560 u23 23) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3047,Z6444,Z3047,Z3047⟩⟩,⟨⟨(R Z295 u72 72),(R Z4472 u32 32),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1659,Z5300,Z1659,Z1659⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5675,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3296,Z6704,Z3296,Z3296⟩⟩,⟨⟨(R Z746 u16 16),Z4655,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u45 Z1879 45),(R Z5388 u20 20),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2626,Z5809,Z2626,Z2626⟩,⟨Z3563,Z7165,Z3563,Z3563⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5114 u23 23),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z5472 u22 22),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u49 Z2895 49),Z6064,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3827,Z7805,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4313 u22 22) u23 23),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1483 29),(R (R Z5224 u23 23) u32 32),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R Z5587 u32 32),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3080,Z6548,Z3080,Z3080⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4525 u32 32),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1749,(R (R Z5325 u20 20) u22 22),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R (R Z5709 u32 32) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3323,(R Z6845 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4707,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1948,(R Z5411 u20 20),Z1948,Z1948⟩,⟨Z2681,Z5854,Z2681,Z2681⟩,⟨Z3632,Z7541,Z3632,Z3632⟩⟩,⟨⟨(R Z1147 u88 88),Z5133,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2145,(R Z5493 u22 22),Z2145,Z2145⟩,⟨Z2968,Z6138,Z2968,Z2968⟩,⟨Z3875,(R Z7852 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4360 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1499 93),Z5246,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),(R Z5617 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6588,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z465,(R Z4551 u32 32),Z465,Z465⟩,⟨(R Z1812 u103 103),(R Z5347 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z5727 u32 32) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3412,(R Z6876 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z924,(R (R Z5073 u20 20) u22 22),Z924,Z924⟩,⟨Z1972,(R (R Z5432 u22 22) u32 32),Z1972,Z1972⟩,⟨Z2777,(R Z5974 u68 68),Z2777,Z2777⟩,⟨Z3680,(R Z7707 u92 92),Z3680,Z3680⟩⟩,⟨⟨(R u93 Z1293 93),Z5158,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2210 u44 44),(R Z5514 u23 23),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2994,(R (R Z6232 u64 64) u74 74),Z2994,Z2994⟩,(R Z4132 u22 22)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4416 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1565 29),(R Z5267 u32 32),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z5651,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3233 u64 64),Z6654,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4604,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1839 u44 44),(R (R Z5368 u20 20) u32 32),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2586 49),(R Z5750 u32 32),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3463,(R Z7015 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z971,(R Z5095 u22 22),Z971,Z971⟩,⟨Z2032,(R Z5451 u22 22),Z2032,Z2032⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6016 u68 68),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3758,Z7746,Z3758,Z3758⟩⟩,⟨⟨(R Z1355 u92 92),Z5184,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R (R Z5534 u23 23) u32 32) u103 103),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3023,Z6382,Z3023,Z3023⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4248,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z5211 u22 22) u32 32),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2318 109),(R Z5569 u23 23),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R Z6502 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R Z299 u72 72),Z4492,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5305,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),(R Z5685 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3303,(R Z6723 u68 68),Z3303,Z3303⟩⟩,⟨⟨(R u80 Z758 80),Z4671,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u109 Z1906 109),(R (R Z5392 u20 20) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2662,Z5816,Z2662,Z2662⟩,⟨Z3572,(R (R Z7271 u64 64) u74 74),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1082 93),Z5118,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5478 u22 22),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z6082,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3847,Z7810,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4325 u22 22) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1487 93),(R Z5229 u23 23),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),Z5596,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u108 Z3086 108),Z6558,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4531 u32 32),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1759,(R (R (R Z5329 u20 20) u23 23) u32 32),Z1759,Z1759⟩,⟨(R u113 Z2520 113),(R Z5714 u32 32),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3328,(R Z6850 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5058 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,(R (R Z5418 u22 22) u23 23),Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z5866,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3641,(R Z7545 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z1195 u88 88),(R Z5138 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2158 u44 44),(R Z5498 u22 22),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2978,Z6154,Z2978,Z2978⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4368 u22 22),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1510 29),Z5252,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),(R Z5630 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),(R Z6599 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z478,Z4564,Z478,Z478⟩,⟨(R Z1817 u103 103),(R (R Z5355 u20 20) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),(R Z5732 u32 32),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3422,(R Z6900 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z929,(R Z5078 u20 20),Z929,Z929⟩,⟨Z1976,(R Z5436 u22 22),Z1976,Z1976⟩,⟨(R Z2781 u120 120),(R (R Z5988 u68 68) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3710,(R Z7725 u92 92),Z3710,Z3710⟩⟩,⟨⟨Z1317,Z5163,Z1317,Z1317⟩,⟨(R u108 Z2218 108),(R Z5519 u23 23),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2998,(R Z6264 u75 75),Z2998,Z2998⟩,Z4140⟩⟩,⟨⟨⟨Z247,(R Z4428 u32 32),Z247,Z247⟩,⟨(R u93 Z1581 93),Z5278,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5655 u32 32) u103 103),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3243,Z6666,Z3243,Z3243⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4619,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1845,(R Z5373 u20 20),Z1845,Z1845⟩,⟨(R u49 Z2590 49),(R Z5763 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,(R Z7035 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z982,(R Z5100 u22 22),Z982,Z982⟩,⟨(R u56 Z2036 56),(R (R Z5455 u22 22) u32 32),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z2839 u103 103),(R Z6024 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3762,Z7761,Z3762,Z3762⟩⟩,⟨⟨(R (R Z1359 u74 74) u92 92),Z5191,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5539 u23 23) u32 32),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3031,(R Z6400 u64 64),Z3031,Z3031⟩,(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4270 u20 20) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1436 u12 12) u32 32),(R Z5215 u22 22),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u109 Z2322 109),(R Z5574 u23 23),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3061,(R Z6520 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u8 Z307 8),Z4512,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5314 u20 20) u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z5692,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3313,(R (R (R Z6763 u64 64) u68 68) u74 74),Z3313,Z3313⟩⟩,⟨⟨(R u80 Z806 80),Z4688,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1934,(R Z5398 u20 20),Z1934,Z1934⟩,⟨Z2670,(R Z5829 u103 103),Z2670,Z2670⟩,⟨Z3585,(R (R Z7376 u64 64) u75 75),Z3585,Z3585⟩⟩,⟨⟨Z1138,Z5122,Z1138,Z1138⟩,⟨(R u109 Z2110 109),(R (R Z5482 u22 22) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R Z6100 u64 64),Z2946,Z2946⟩,⟨Z3859,(R Z7816 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4332 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1491 93),(R Z5234 u23 23),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),(R (R Z5600 u32 32) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u108 Z3095 108),(R Z6566 u64 64),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4536 u32 32),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1763,(R (R Z5337 u20 20) u23 23),Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R Z5718 u32 32),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,(R Z6857 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),Z5064,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1963,(R (R (R Z5423 u22 22) u23 23) u103 103),Z1963,Z1963⟩,⟨Z2731,Z5942,Z2731,Z2731⟩,⟨Z3654,(R Z7611 u64 64),Z3654,Z3654⟩⟩,⟨⟨(R Z1199 u88 88),(R Z5142 u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2174 108),(R Z5506 u22 22),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2984,(R Z6180 u74 74),Z2984,Z2984⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4382 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1530 93),(R Z5258 u32 32),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2393 45),Z5638,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3199,Z6610,Z3199,Z3199⟩⟩,⟨⟨Z524,Z4588,Z524,Z524⟩,⟨Z1822,(R Z5360 u20 20),Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R Z5737 u32 32),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3451,(R Z6984 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z934,(R Z5086 u20 20),Z934,Z934⟩,⟨Z1993,(R Z5441 u22 22),Z1993,Z1993⟩,⟨(R Z2786 u120 120),(R Z5996 u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3719,Z7735,Z3719,Z3719⟩⟩,⟨⟨Z1326,(R Z5170 u103 103),Z1326,Z1326⟩,⟨(R u108 Z2270 108),(R Z5525 u23 23),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3006,(R Z6288 u75 75),Z3006,Z3006⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨Z281,(R Z4440 u103 103),Z281,Z281⟩,⟨(R u93 Z1591 93),Z5284,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5660 u32 32),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3258,Z6678,Z3258,Z3258⟩⟩,⟨⟨(R Z692 u16 16),(R Z4628 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u108 Z1852 108),(R Z5377 u20 20),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2604 113),(R Z5791 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,Z7129,Z3496,Z3496⟩⟩,⟨⟨Z1019,(R (R Z5104 u23 23) u32 32),Z1019,Z1019⟩,⟨(R u56 (R u8 Z2040 8) 56),(R (R Z5459 u22 22) u32 32),(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,⟨(R u56 Z2846 56),Z6030,(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3769,Z7772,Z3769,Z3769⟩⟩,⟨⟨Z1370,(R (R Z5197 u20 20) u32 32),Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R Z5546 u23 23),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,Z6416,Z3037,Z3037⟩,(R Z4212 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4288 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1472 29),(R Z5220 u22 22),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),(R Z5579 u23 23),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6534,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z343,(R Z4520 u32 32),Z343,Z343⟩,⟨Z1730,(R (R Z5320 u20 20) u22 22),Z1730,Z1730⟩,⟨(R u113 Z2511 113),Z5700,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,(R (R Z6833 u68 68) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4702,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1943,(R Z5406 u20 20),Z1943,Z1943⟩,⟨(R Z2677 u120 120),Z5844,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3591,(R Z7514 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R Z1143 u88 88),(R Z5127 u32 32),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5487 u22 22) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2959,(R Z6126 u92 92),Z2959,Z2959⟩,⟨Z3866,(R Z7842 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4344 u22 22),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1495 93),Z5241,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),(R Z5605 u32 32),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6572,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z406,(R Z4546 u32 32),Z406,Z406⟩,⟨Z1783,(R (R Z5341 u20 20) u32 32),Z1783,Z1783⟩,⟨(R u49 Z2528 49),(R Z5723 u32 32),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3355,(R Z6861 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z920,Z5068,Z920,Z920⟩,⟨Z1967,(R (R Z5428 u22 22) u23 23),Z1967,Z1967⟩,⟨(R u56 Z2748 56),(R (R Z5962 u68 68) u74 74),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3670,(R Z7691 u92 92),Z3670,Z3670⟩⟩,⟨⟨(R u93 Z1281 93),(R Z5147 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2203,(R (R Z5510 u23 23) u32 32),Z2203,Z2203⟩,⟨Z2989,(R Z6212 u74 74),Z2989,Z2989⟩,Z3946⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4403 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1534 93),(R Z5262 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),Z5644,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3208,Z6620,Z3208,Z3208⟩⟩,⟨⟨Z531,Z4596,Z531,Z531⟩,⟨Z1830,(R (R Z5364 u20 20) u32 32),Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R Z5742 u32 32),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3456,Z7011,Z3456,Z3456⟩⟩,⟨⟨Z967,(R Z5090 u22 22),Z967,Z967⟩,⟨Z2001,(R Z5445 u22 22),Z2001,Z2001⟩,⟨(R u56 Z2793 56),(R Z6008 u68 68),(R u56 Z2793 56),(R u56 Z2793 56)⟩,⟨Z3737,Z7742,Z3737,Z3737⟩⟩,⟨⟨Z1330,Z5178,Z1330,Z1330⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5530 u23 23),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3016,Z6362,Z3016,Z3016⟩,Z4171⟩⟩,⟨⟨⟨Z291,Z4460,Z291,Z291⟩,⟨(R u93 Z1595 93),Z5293,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 Z2472 108),Z5667,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3263,(R Z6688 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z712 80),(R Z4643 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u108 Z1861 108),(R Z5383 u20 20),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2614 113),Z5802,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z5109 u23 23),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u8 Z2045 8),(R (R Z5465 u22 22) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6040 u75 75),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3794,(R Z7786 u64 64),Z3794,Z3794⟩⟩,⟨⟨Z1382,(R Z5202 u20 20),Z1382,Z1382⟩,⟨(R u45 Z2303 45),(R Z5554 u23 23),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,Z6430,Z3043,Z3043⟩,(R Z4224 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1408 u92 92),(R (R Z5208 u22 22) u23 23),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5561 u23 23) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3048,(R Z6448 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R Z296 u72 72),Z4476,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5301,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2481 80),Z5678,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3297,(R Z6708 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R Z747 u16 16),Z4656,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 Z1886 45),(R Z5389 u20 20),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2628,Z5810,Z2628,Z2628⟩,⟨Z3564,Z7167,Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1070 93),Z5115,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u56 (R u8 Z2050 8) 56),(R (R Z5473 u22 22) u103 103),(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R u113 Z2921 113),Z6066,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3829,Z7806,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4316 u22 22) u23 23),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1484 93),(R Z5226 u23 23),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z5592,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u108 Z3081 108),Z6550,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4527 u32 32),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1751,(R (R Z5326 u20 20) u22 22),Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R Z5710 u32 32),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R Z6846 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4708,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1950,(R Z5415 u20 20),Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z5855,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3633,Z7542,Z3633,Z3633⟩⟩,⟨⟨Z1186,Z5135,Z1186,Z1186⟩,⟨Z2146,(R Z5494 u22 22),Z2146,Z2146⟩,⟨Z2970,Z6146,Z2970,Z2970⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4363 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1500,(R Z5247 u32 32),Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z5623,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3158,Z6592,Z3158,Z3158⟩⟩,⟨⟨Z466,(R Z4552 u32 32),Z466,Z466⟩,⟨(R Z1813 u103 103),(R (R Z5352 u20 20) u32 32),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2549 113),(R (R Z5729 u32 32) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3413,(R (R Z6882 u64 64) u68 68),Z3413,Z3413⟩⟩,⟨⟨Z925,(R Z5075 u20 20),Z925,Z925⟩,⟨Z1973,(R Z5433 u22 22),Z1973,Z1973⟩,⟨Z2778,(R Z5978 u68 68),Z2778,Z2778⟩,⟨Z3684,(R Z7708 u92 92),Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1299 93),Z5159,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2211 u44 44),(R Z5515 u23 23),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2995,(R Z6244 u75 75),Z2995,Z2995⟩,(R Z4133 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4420 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1566 29),(R Z5269 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z5652,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3234 u64 64),Z6656,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4612,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1840 u44 44),(R (R Z5370 u20 20) u32 32),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2587 49),(R Z5751 u32 32),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3464,Z7023,Z3464,Z3464⟩⟩,⟨⟨Z972,(R Z5096 u22 22),Z972,Z972⟩,⟨(R u56 Z2033 56),(R Z5452 u22 22),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6018 u68 68),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3759,(R Z7747 u64 64),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1356 u74 74) u92 92),Z5185,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2282 108),(R (R Z5535 u23 23) u32 32),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3026,Z6386,Z3026,Z3026⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4251,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1412 u75 75),(R Z5212 u22 22),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2319 109),(R Z5570 u23 23),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R Z6504 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z300,Z4496,Z300,Z300⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5306,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),(R Z5686 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3306,(R (R Z6730 u64 64) u68 68),Z3306,Z3306⟩⟩,⟨⟨(R u80 Z759 80),Z4675,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1920 u103 103),(R (R Z5394 u20 20) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2663,(R Z5818 u103 103),Z2663,Z2663⟩,⟨Z3575,(R Z7285 u74 74),Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5119 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5479 u22 22),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2934 113),Z6084,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3848,(R Z7811 u64 64),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4326 u22 22) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1488 93),(R Z5230 u23 23),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),Z5597,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3089,Z6560,Z3089,Z3089⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4532 u32 32),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1760,(R (R Z5330 u20 20) u23 23),Z1760,Z1760⟩,⟨(R u113 Z2521 113),(R Z5715 u32 32),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3331,(R Z6853 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5059 u23 23),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1957,(R (R Z5419 u22 22) u23 23),Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z5867,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3642,Z7559,Z3642,Z3642⟩⟩,⟨⟨(R Z1196 u88 88),(R Z5139 u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2159 u44 44),(R Z5500 u22 22),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2979,Z6156,Z2979,Z2979⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4377 u23 23) u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1527 93),Z5253,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),(R Z5631 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3182 u64 64),(R Z6600 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z479,Z4568,Z479,Z479⟩,⟨Z1818,(R Z5356 u20 20),Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R Z5733 u32 32),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3424,(R Z6909 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z931,(R Z5082 u20 20),Z931,Z931⟩,⟨Z1983,(R Z5437 u22 22),Z1983,Z1983⟩,⟨(R Z2782 u120 120),(R Z5990 u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3712,(R (R Z7731 u64 64) u92 92),Z3712,Z3712⟩⟩,⟨⟨Z1321,Z5164,Z1321,Z1321⟩,⟨(R u108 Z2223 108),(R Z5520 u23 23),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2999,(R Z6272 u75 75),Z2999,Z2999⟩,(R Z4146 u32 32)⟩⟩,⟨⟨⟨(R u8 Z249 8),Z4432,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1582 93),Z5279,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5656 u32 32),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3244,Z6668,Z3244,Z3244⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4623 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u108 Z1846 108),(R (R Z5374 u20 20) u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2591 49),Z5780,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,(R Z7036 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z985,(R Z5101 u22 22),Z985,Z985⟩,⟨(R u8 Z2037 8),(R (R (R Z5456 u22 22) u32 32) u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u56 Z2841 56),(R (R Z6026 u64 64) u68 68),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3763,(R Z7767 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z1360,Z5192,Z1360,Z1360⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5540 u23 23) u32 32),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3032,(R Z6408 u92 92),Z3032,Z3032⟩,(R Z4200 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4272 u20 20) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5216 u22 22),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2323 109),(R Z5575 u23 23),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,(R Z6524 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u8 Z309 8),(R Z4515 u32 32),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1712,(R (R Z5315 u20 20) u22 22),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z5693,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3314 u120 120),(R Z6798 u68 68),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4691,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1936,(R Z5401 u20 20),Z1936,Z1936⟩,⟨Z2674,(R Z5830 u103 103),Z2674,Z2674⟩,⟨Z3586,(R (R Z7387 u64 64) u75 75),Z3586,Z3586⟩⟩,⟨⟨Z1140,Z5124,Z1140,Z1140⟩,⟨(R u109 Z2115 109),(R (R Z5483 u22 22) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2952,(R Z6102 u74 74),Z2952,Z2952⟩,⟨Z3860,(R Z7817 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4336 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1492 93),Z5235,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),(R Z5601 u32 32),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3100 u92 92),(R Z6567 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4543 u32 32),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1765,(R (R Z5338 u20 20) u23 23),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R Z5719 u32 32),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,(R Z6858 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R Z5065 u103 103),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1964,(R (R Z5424 u22 22) u23 23),Z1964,Z1964⟩,⟨Z2734,Z5946,Z2734,Z2734⟩,⟨Z3656,Z7625,Z3656,Z3656⟩⟩,⟨⟨Z1200,(R Z5143 u32 32),Z1200,Z1200⟩,⟨(R u108 Z2176 108),(R Z5507 u22 22),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2985,(R (R Z6192 u74 74) u92 92),Z2985,Z2985⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4392 u23 23) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1531 93),(R Z5259 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z5640,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3205,Z6612,Z3205,Z3205⟩⟩,⟨⟨Z525,(R Z4591 u103 103),Z525,Z525⟩,⟨Z1824,(R Z5361 u20 20),Z1824,Z1824⟩,⟨(R u113 Z2557 113),(R Z5738 u32 32),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,(R Z6988 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z936,(R Z5087 u20 20),Z936,Z936⟩,⟨Z1996,(R Z5442 u22 22),Z1996,Z1996⟩,⟨Z2787,(R Z5998 u68 68),Z2787,Z2787⟩,⟨Z3724,Z7738,Z3724,Z3724⟩⟩,⟨⟨Z1327,Z5173,Z1327,Z1327⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5526 u23 23),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3009,(R (R Z6292 u64 64) u75 75),Z3009,Z3009⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨Z282,Z4444,Z282,Z282⟩,⟨(R u93 Z1592 93),(R Z5286 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5661 u32 32),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3259,Z6680,Z3259,Z3259⟩⟩,⟨⟨(R Z693 u16 16),(R Z4631 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u108 Z1855 108),(R Z5379 u20 20),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2605 113),Z5799,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3498,Z7137,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z5106 u23 23),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z2041,(R (R Z5461 u22 22) u32 32),Z2041,Z2041⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6034 u74 74),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3773,Z7773,Z3773,Z3773⟩⟩,⟨⟨Z1376,(R Z5198 u20 20),Z1376,Z1376⟩,⟨(R u45 Z2298 45),(R Z5550 u23 23),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3038,Z6418,Z3038,Z3038⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4294 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1473 29),(R Z5221 u22 22),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R Z5580 u23 23),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6536,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4522 u32 32) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1735,(R (R Z5321 u20 20) u22 22),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z5701,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,(R Z6839 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4703,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1945,(R Z5407 u20 20),Z1945,Z1945⟩,⟨Z2678,Z5845,Z2678,Z2678⟩,⟨Z3596,Z7523,Z3596,Z3596⟩⟩,⟨⟨(R Z1144 u88 88),Z5129,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5489 u22 22),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2962,Z6130,Z2962,Z2962⟩,⟨Z3868,Z7844,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R Z4345 u22 22),Z88,Z88⟩,⟨(R u93 Z1496 93),Z5242,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),(R Z5606 u32 32),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6580,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4547 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1784,(R Z5342 u20 20),Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R Z5724 u32 32),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R (R Z6862 u64 64) u68 68),Z3357,Z3357⟩⟩,⟨⟨Z921,Z5070,Z921,Z921⟩,⟨Z1969,(R (R Z5429 u22 22) u23 23),Z1969,Z1969⟩,⟨Z2768,(R (R Z5964 u68 68) u74 74),Z2768,Z2768⟩,⟨Z3672,(R Z7697 u92 92),Z3672,Z3672⟩⟩,⟨⟨(R u93 Z1286 93),Z5152,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,(R Z5511 u23 23),Z2204,Z2204⟩,⟨Z2990,(R Z6216 u74 74),Z2990,Z2990⟩,Z4123⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4404 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1535 93),(R Z5263 u32 32),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),Z5645,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,Z6624,Z3209,Z3209⟩⟩,⟨⟨Z532,Z4600,Z532,Z532⟩,⟨Z1831,(R (R (R Z5365 u20 20) u32 32) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2577 49),(R Z5744 u32 32),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3458,Z7012,Z3458,Z3458⟩⟩,⟨⟨Z968,(R (R Z5091 u22 22) u32 32),Z968,Z968⟩,⟨Z2002,(R Z5447 u22 22),Z2002,Z2002⟩,⟨(R u56 Z2795 56),(R Z6010 u68 68),(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3738,Z7743,Z3738,Z3738⟩⟩,⟨⟨Z1342,Z5180,Z1342,Z1342⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5531 u23 23),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3018,Z6370,Z3018,Z3018⟩,Z4172⟩⟩,⟨⟨⟨Z292,Z4464,Z292,Z292⟩,⟨(R u80 Z1642 80),Z5296,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5670,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3291,Z6692,Z3291,Z3291⟩⟩,⟨⟨(R Z722 u74 74),(R Z4644 u103 103),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1867 u68 68),(R Z5384 u20 20),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2615 113),Z5804,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3506,Z7149,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z5110 u23 23),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u56 (R u8 Z2046 8) 56),(R Z5468 u22 22),(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6050,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3799,Z7789,Z3799,Z3799⟩⟩,⟨⟨Z1383,(R Z5203 u20 20),Z1383,Z1383⟩,⟨(R u45 Z2306 45),(R Z5556 u23 23),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3044,Z6432,Z3044,Z3044⟩,Z4231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30659 ok30659)
