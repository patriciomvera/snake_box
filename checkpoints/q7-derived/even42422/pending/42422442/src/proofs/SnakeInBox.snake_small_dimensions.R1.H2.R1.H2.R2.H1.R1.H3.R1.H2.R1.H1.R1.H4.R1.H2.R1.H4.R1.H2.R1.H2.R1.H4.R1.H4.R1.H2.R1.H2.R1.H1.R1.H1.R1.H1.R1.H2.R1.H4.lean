import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664576181) (lf 828752501791981604) (lf 57349)) (node (lf 828746454143238280) (lf 900803493190197272) (lf 82473304375316) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 7379454319987958022172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 8855301946572114755638) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 1122313) (lf 3178765) (lf 1130533261996294212) (lf 1122313)) (node (lf 30239724216359) (lf 11678277678) (lf 11140464678) (lf 30239724216359)) (node (lf 8389107741) (lf 8265006123018195828766) (lf 8389107741) (lf 8389107741)) (node (lf 1843421) (lf 123153758814286) (lf 1843421) (lf 1843421))) (node (node (lf 25840603766799) (lf 3473717) (lf 7305586267904576503816) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 16107724912) (lf 8707755005684329529380) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 9298059825442386935848) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 1130484879725854732) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230220957885309074) (lf 3260777) (lf 90169349013516) (lf 7822230220957885309074)) (node (lf 62126769446957) (lf 9664315408) (lf 9003083072441500418116) (lf 62126769446957)) (node (lf 16175079625) (lf 810743598894448686) (lf 16175079625) (lf 16175079625)) (node (lf 13429788193594314407980) (lf 1130511268542185492) (lf 13429788193594314407980) (lf 13429788193594314407980)))) (node (node (node (lf 1335435) (lf 135805928128694) (lf 972868789379727398) (lf 1335435)) (node (lf 10478164998020038606860) (lf 1080949679992627228) (lf 8781388850795878055956) (lf 10478164998020038606860)) (node (lf 35737953443865) (lf 8855301932278463594524) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287234073) (lf 1008906380545622070) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92918464454791) (lf 3277079) (lf 1130538759688732742) (lf 92918464454791)) (node (lf 8486322021408760414342) (lf 12214362166) (lf 16509747248) (lf 8486322021408760414342)) (node (lf 4228309039) (lf 9298239963929923944478) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 138552827412566) (lf 8523604047) (lf 8523604047))) (node (node (lf 783713206245908618) (lf 3473729) (lf 7305649318299359805448) (lf 783713206245908618)) (node (lf 90673421238059478307602444) (lf 85771570872336) (lf 7969822193439333613606) (lf 90673421238059478307602444)) (node (lf 119310502125765) (lf 131952670539816) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 972862741059141644) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546408279781031942) (lf 3309941) (lf 882782497342357516) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 6420178589958019465240) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 109962840309806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574767) (lf 747682760361295894) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 10000343173) (lf 9335178535360133824700) (lf 138001863180336) (lf 10000343173)) (node (lf 855771350710796430) (lf 89620801896478) (lf 129752439291926) (lf 855771350710796430)) (node (lf 833265998702641304) (lf 131951865233436) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1008925627905638552) (lf 954868682575216704) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 7379454317793297612932) (lf 3522847) (lf 1130534364192292972) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 963880284506996808) (lf 130855172161606) (lf 31338833158153)) (node (lf 106115624304824) (lf 7084333443002902364200) (lf 106115624304824) (lf 106115624304824)) (node (lf 827427) (lf 698139315229851656) (lf 827427) (lf 827427))) (node (node (lf 9731940489) (lf 3359055) (lf 1071931485487235080) (lf 9731940489)) (node (lf 61026184060943) (lf 92368640737296) (lf 972885277557686320) (lf 61026184060943)) (node (lf 14564270217) (lf 810742499382820908) (lf 14564270217) (lf 14564270217)) (node (lf 9076870068535266164902) (lf 16845488142) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 91268994875406) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 8264925054926368129048) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 1008901982499110958) (lf 134705007206597) (lf 134705007206597)) (node (lf 1974385) (lf 1098963531296833558) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 1130512370469748792) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 783720904101576748) (lf 9076626829067826954262) (lf 88255274378863047984037892)) (node (lf 2056383) (lf 6715398556030482104350) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 7896161336625625464904) (lf 2056415) (lf 2056415))) (node (node (lf 9887652990688889487364) (lf 3391789) (lf 7231763262812585050120) (lf 9887652990688889487364)) (node (lf 128105521160357) (lf 963886881576763476) (lf 6789149506826970382372) (lf 128105521160357)) (node (lf 11953940559313576148996) (lf 7896026211044618059816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 891797947497889800) (lf 1892515) (lf 1892515))) (node (node (lf 46732801187861) (lf 3211609) (lf 8707836055084459556872) (lf 46732801187861)) (node (lf 1071961176664227982) (lf 9297942718657935556624) (lf 1108016358136594480) (lf 1071961176664227982)) (node (lf 1810573) (lf 9298113870836938735660) (lf 1810573) (lf 1810573)) (node (lf 132506789159081) (lf 1071934784021946382) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 48932092846089) (lf 107212048023568) (lf 8560036925811680657422) (lf 48932092846089)) (node (lf 31339772796967) (lf 8265096191712208519192) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 1080962874132250676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 13288824902) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 548871) (lf 1135041812513980628) (lf 972867689868099620) (lf 548871)) (node (lf 972878684850667656) (lf 13087473688) (lf 91269397528596) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 756690507761254428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 963870381587415094) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 40133852209157) (lf 3162383) (lf 1107993270875504708) (lf 40133852209157)) (node (lf 88859811120682653817520134) (lf 95665967882286) (lf 127554489745446) (lf 88859811120682653817520134)) (node (lf 16980123837) (lf 1008893184392675358) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1032270) (lf 16980353237) (lf 16980353237))) (node (node (lf 81604190059559036492267526) (lf 3178809) (lf 9127198728) (lf 81604190059559036492267526)) (node (lf 59926672416811) (lf 16913031292) (lf 8781623046772594769956) (lf 59926672416811)) (node (lf 48933166964805) (lf 8265096200508301541416) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 16845471756) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237015) (lf 3195245) (lf 108861046964236) (lf 1237015)) (node (lf 62125695639569) (lf 9298113855443775946768) (lf 9076770970644182138950) (lf 62125695639569)) (node (lf 5839167571) (lf 8264961095818015064110) (lf 5839167571) (lf 5839167571)) (node (lf 15906726061) (lf 1044920335634071572) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1089541) (lf 1024123) (lf 1062940781927301158) (lf 1089541)) (node (lf 990878240020267148) (lf 89620667678748) (lf 1098959680723877908) (lf 990878240020267148)) (node (lf 101717107974313) (lf 109961632350236) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691792317210304249880) (lf 12214845494) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 110512261111943) (lf 3473689) (lf 1071975468972752984) (lf 110512261111943)) (node (lf 31338833174565) (lf 900827140743299136) (lf 134152767569976) (lf 31338833174565)) (node (lf 8523341871) (lf 1134993975972691998) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 1080987064327864416) (lf 15101321375) (lf 15101321375))) (node (node (lf 9346855575561) (lf 3227973) (lf 9002749773083725561864) (lf 9346855575561)) (node (lf 130303739076749) (lf 7379409277394614468624) (lf 8560262118987189125158) (lf 130303739076749)) (node (lf 15638012103) (lf 11275321384) (lf 15638012103) (lf 15638012103)) (node (lf 7986798631) (lf 1062934733606715404) (lf 7986798631) (lf 7986798631))) (node (node (lf 87421443301511) (lf 3252619) (lf 1107962482066325516) (lf 87421443301511)) (node (lf 31339638579237) (lf 7084306412609045069848) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 1008901980485697582) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438291503) (lf 1130504671606538262) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 11074117765) (lf 8523849825) (lf 138003205521456) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 783718705078321192) (lf 738672805482364950) (lf 8191210140077751713934)) (node (lf 516139) (lf 10470015004) (lf 516139) (lf 516139)) (node (lf 761931) (lf 123158187999296) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 3260709) (lf 1108016360619688046) (lf 1006739467)) (node (lf 57728186064937) (lf 13423370312) (lf 129756868477016) (lf 57728186064937)) (node (lf 12953551032) (lf 8264925063722461151272) (lf 12953551032) (lf 12953551032)) (node (lf 843811) (lf 10402988040) (lf 843811) (lf 843811))) (node (node (lf 10134659219) (lf 3539279) (lf 7305739390291907379208) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 7379472327789397770256) (lf 1098986069003108400) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 7822284272944942678060) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 85221681004558) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7896026205551489900678) (lf 3539327) (lf 108861181181966) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 8264952076524132401176) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 11677974574) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211049) (lf 11007123492) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 1130533261190987832) (lf 4765048839)) (node (lf 95119098552453) (lf 900827139401121836) (lf 8707908120375079010326) (lf 95119098552453)) (node (lf 1400987) (lf 8264925058224903012382) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 9298239987019668127816) (lf 1728667) (lf 1728667))) (node (node (lf 10537246859) (lf 3359023) (lf 9002650693891923230728) (lf 10537246859)) (node (lf 1044936279962468516) (lf 14228676692) (lf 8781397866791225835556) (lf 1044936279962468516)) (node (lf 14295801989) (lf 864783492666884136) (lf 14295801989) (lf 14295801989)) (node (lf 1990851) (lf 1044920334828765192) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235091) (lf 3391835) (lf 8781695088973470040072) (lf 117108257235091)) (node (lf 26941189365777) (lf 100065222246416) (lf 8560172056890246201400) (lf 26941189365777)) (node (lf 1062970471896088716) (lf 8855446056262632734764) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1049465172316979368) (lf 1130538755930636302) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330573028832560988168) (lf 1080971122617221136) (lf 1044913185855242254) (lf 10330573028832560988168)) (node (lf 30239992635415) (lf 9298167903037351002136) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 116560312827956) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 15570526312) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1204357) (lf 9298262528114529304756) (lf 91269867372582) (lf 1204357)) (node (lf 1286299) (lf 756694358065217564) (lf 108861583835156) (lf 1286299)) (node (lf 31339772813353) (lf 8264952078723155656732) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603593) (lf 116560447045686) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 40134926082057) (lf 3375377) (lf 1044943975603830854) (lf 40134926082057)) (node (lf 127005338443943) (lf 12080930868) (lf 12348489776) (lf 127005338443943)) (node (lf 12684992669) (lf 86869874950174) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 131955623329876) (lf 16980353181) (lf 16980353181))) (node (node (lf 96216999387275) (lf 3391803) (lf 118756383326216) (lf 96216999387275)) (node (lf 26941055082509) (lf 138546921832515) (lf 828753594659766310) (lf 26941055082509)) (node (lf 48933166964745) (lf 954855488435683368) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 85221546786828) (lf 15906676901) (lf 15906676901))) (node (node (lf 30238650343447) (lf 3244399) (lf 134149814779916) (lf 30238650343447)) (node (lf 91882494649641645491159056) (lf 131951059927056) (lf 8707908156658962727000) (lf 91882494649641645491159056)) (node (lf 14430134419) (lf 7379562416274619760686) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091565) (lf 1071941933398343700) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 4630585349) (lf 2056427) (lf 1098969578946330662) (lf 4630585349)) (node (lf 1302559) (lf 819741998096760862) (lf 9003056024455457079316) (lf 1302559)) (node (lf 101717107875993) (lf 8265096193911231774748) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622509721) (lf 1008911876090347584) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110512261111941) (lf 3473693) (lf 1062977065811017832) (lf 110512261111941)) (node (lf 26940786663433) (lf 1008913531800387648) (lf 127556503011396) (lf 26940786663433)) (node (lf 12953575583) (lf 774711500119310376) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 138554572243056) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10035244958226898321416) (lf 3162439) (lf 8560036922513145774088) (lf 10035244958226898321416)) (node (lf 1062952877763674252) (lf 6346436645261274316816) (lf 9076897053841562697766) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 7822203208151649861676) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1098963530625744908) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879239) (lf 3449251) (lf 8707836057283482812428) (lf 118207768879239)) (node (lf 64325255864357) (lf 8855193843688383250456) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 95665967972398) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192090799) (lf 1130512368188047382) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 13221798021) (lf 8523620417) (lf 138004547862576) (lf 13221798021)) (node (lf 1351843) (lf 864783498371137576) (lf 828744798566744086) (lf 1351843)) (node (lf 1564861) (lf 7379454321087469649950) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 9298239982621621616704) (lf 680011) (lf 680011))) (node (node (lf 11476787339) (lf 3211559) (lf 76974940848136) (lf 11476787339)) (node (lf 89464347826477860678565896) (lf 117653516173379) (lf 130857453863016) (lf 89464347826477860678565896)) (node (lf 680003) (lf 783718702595293224) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 747682759421771784) (lf 1892581) (lf 1892581))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 8560172030501967134728) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 6715398548333900709904) (lf 1062958370958917680) (lf 105015105872015)) (node (lf 1663173) (lf 864785694911365164) (lf 1663173) (lf 1663173)) (node (lf 13282128667113555558440) (lf 1130511268139532302) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 31337759301653) (lf 878294295977984016) (lf 130851414065166) (lf 31337759301653)) (node (lf 134702322458773) (lf 8265006119719660945432) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 100067638165556) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129722695729) (lf 393243) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 1130538758749208632) (lf 13355786375)) (node (lf 125906229502117) (lf 13087637548) (lf 101166076067876) (lf 125906229502117)) (node (lf 4362575925) (lf 783713205037154334) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1008922871206674510) (lf 1810525) (lf 1810525))) (node (node (lf 10537279629) (lf 3522863) (lf 666607514862911496) (lf 10537279629)) (node (lf 1044936279962452104) (lf 1135024762163740739) (lf 972867685371478052) (lf 1044936279962452104)) (node (lf 98531217785703672605851654) (lf 105564391079976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 1071941932593037320) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108525703317) (lf 3408225) (lf 9003074032256896827400) (lf 117108525703317)) (node (lf 62125695688745) (lf 8855301925681393827856) (lf 8560262128882793775160) (lf 62125695688745)) (node (lf 12322920488879339945998) (lf 131952938975276) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040960235) (lf 16845537300) (lf 16040960235) (lf 16040960235))) (node (node (lf 119307280507029) (lf 79173293465616) (lf 7969876223440722624526) (lf 119307280507029)) (node (lf 93696104730989123407855654) (lf 1080947481909264408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1008905281033994292) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 16846274670) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204359) (lf 69826975031351) (lf 882796796832153638) (lf 1204359)) (node (lf 1286173) (lf 864780749122306076) (lf 130851816718356) (lf 1286173)) (node (lf 31339772715033) (lf 7896026204447548293148) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106505241) (lf 963870384271835190) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 79791760605869319544422404) (lf 3490065) (lf 1071965573368102982) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 900819985864613942) (lf 15570108464) (lf 127005875364007)) (node (lf 4362592311) (lf 123155906297886) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 14228111444) (lf 6510338079) (lf 6510338079))) (node (node (lf 96217938911367) (lf 3522875) (lf 134149546344456) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 7084234350616960499728) (lf 1062940778772693030) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 8855446054063609479208) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 882790748511567884) (lf 1892455) (lf 1892455))) (node (node (lf 47830836371475) (lf 3482023) (lf 7969732107153134878732) (lf 47830836371475)) (node (lf 7717969971) (lf 9664708624) (lf 9003074076237361938520) (lf 7717969971)) (node (lf 48933972254741) (lf 105564793733166) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980484269) (lf 10403102742) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 2483200005) (lf 1139548161054703836) (lf 101165472088112) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 1080950779504255006) (lf 107762206408726) (lf 10551960982613777399822)) (node (lf 106115288604825) (lf 8855446047466539712540) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311307448473) (lf 8265096213702441074752) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 110512261243017) (lf 3408159) (lf 1099005862830047336) (lf 110512261243017)) (node (lf 57727112241161) (lf 12885450816) (lf 135253084520516) (lf 57727112241161)) (node (lf 1581121) (lf 94569274638376) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 698134917183275016) (lf 843877) (lf 843877))) (node (node (lf 1225005488064790536) (lf 3293511) (lf 891787497708060680) (lf 1225005488064790536)) (node (lf 26941189349415) (lf 7379454313390888255504) (lf 1044936275599491120) (lf 26941189349415)) (node (lf 128107668906181) (lf 810742496161595436) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 698139315632504846) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782145171) (lf 3416479) (lf 675618012652552206) (lf 118209782145171)) (node (lf 93091568025198314593337380) (lf 9297933715856727310360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237781) (lf 117659421818926) (lf 121510599237781) (lf 121510599237781)) (node (lf 1080995317913796782) (lf 1130531059885998102) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1543577607) (lf 7584096321) (lf 135250333057072) (lf 1543577607)) (node (lf 1351717) (lf 1080971124227833896) (lf 1098960780235505686) (lf 1351717)) (node (lf 2056381) (lf 9297915704756752678942) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 1135012667670364224) (lf 2056413) (lf 2056413))) (node (node (lf 24740152582155) (lf 3326247) (lf 78074452492296) (lf 24740152582155)) (node (lf 101716168335497) (lf 639043) (lf 135255768875116) (lf 101716168335497)) (node (lf 1728707) (lf 98967321215016) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 828747552714588168) (lf 1876131) (lf 1876131))) (node (node (lf 29139004497941) (lf 3424599) (lf 8707754990291166740488) (lf 29139004497941)) (node (lf 855780147877691534) (lf 7895990169053459496976) (lf 1098997064119550000) (lf 855780147877691534)) (node (lf 15906463885) (lf 1008900880974069804) (lf 15906463885) (lf 15906463885)) (node (lf 132506789404841) (lf 1130522263255973902) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 48932092846103) (lf 878307490117713936) (lf 7969732108252646506510) (lf 48932092846103)) (node (lf 9002839869819446395028) (lf 109961363914776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 864790092957876276) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194349) (lf 12349300792) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 11208417415) (lf 3260681) (lf 1130522266879852612) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 107214061289518) (lf 127554355527716) (lf 8412490009117514285188)) (node (lf 4094074909) (lf 8855256897381701435422) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 116556688949326) (lf 8389369941) (lf 8389369941))) (node (node (lf 11610988677) (lf 3309873) (lf 8781316786604770230280) (lf 11610988677)) (node (lf 11611234443) (lf 15033172035) (lf 8560118002699601379364) (lf 11611234443)) (node (lf 118210990497927) (lf 7896107275837910876200) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 1107970729612066824) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108525670533) (lf 3342691) (lf 78074720927756) (lf 117108525670533)) (node (lf 35737416605737) (lf 7822320286348798918672) (lf 7969885260326791331908) (lf 35737416605737)) (node (lf 1646737) (lf 11543756844) (lf 1646737) (lf 1646737)) (node (lf 68727060930605) (lf 85222083657748) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 101715094446217) (lf 756694357796782104) (lf 8781541969884674048014) (lf 101715094446217)) (node (lf 101717107859607) (lf 8264852999531353325596) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 12080627764) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101522781798484) (lf 16509788278) (lf 13724936101522781798484) (lf 13724936101522781798484)))))) (node (node (node (node (node (lf 90117) (lf 139104664461525) (lf 882795697320525860) (lf 90117)) (node (lf 972861642219094152) (lf 900827138058944536) (lf 675621311187435540) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 8264898035527627112476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 105565330604086) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 22541129293831) (lf 3195149) (lf 1071964473856475204) (lf 22541129293831)) (node (lf 88858040197222780681601030) (lf 13087653934) (lf 107763280150566) (lf 88858040197222780681601030)) (node (lf 12953559221) (lf 8855301933377975222302) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 16107044942) (lf 16980386013) (lf 16980386013))) (node (node (lf 43432789811215) (lf 3506485) (lf 8707538817509052563464) (lf 43432789811215)) (node (lf 1417261) (lf 131952335110256) (lf 9002902910864219226148) (lf 1417261)) (node (lf 8486466154191170060422) (lf 900812292907139112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 698140415009931276) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230218758660702340) (lf 3309929) (lf 91268860657676) (lf 7822230218758660702340)) (node (lf 62125695672337) (lf 1134986279256702992) (lf 9076870048736472842308) (lf 62125695672337)) (node (lf 16174882961) (lf 7379517380278345973806) (lf 16174882961) (lf 16174882961)) (node (lf 13429788193594314358828) (lf 891797948303196180) (lf 13429788193594314358828) (lf 13429788193594314358828)))) (node (node (node (lf 1597579) (lf 1112522164304265398) (lf 1130522264866586662) (lf 1597579)) (node (lf 85837127663780156267462668) (lf 10940022812) (lf 9002758786880050085908) (lf 85837127663780156267462668)) (node (lf 94298575369917379513745432) (lf 105563585773596) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12691792317210438565960) (lf 131953610063926) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 110510650499207) (lf 3326231) (lf 1044953871208480856) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 13087719478) (lf 107764488110136) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 1080950780444147742) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 14362329174) (lf 6375989279) (lf 6375989279))) (node (node (lf 783713206245908614) (lf 3547567) (lf 8560027915313891016712) (lf 783713206245908614)) (node (lf 130303739125925) (lf 6198817656675055681552) (lf 8560118003799113007142) (lf 130303739125925)) (node (lf 128106595147973) (lf 9298239969427482083368) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 1130522263121756172) (lf 7449927751) (lf 7449927751))) (node (node (lf 87421443301523) (lf 3342709) (lf 891789696731316236) (lf 87421443301523)) (node (lf 16308953267) (lf 711652309242986520) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 900815591442022446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856700463) (lf 1130494776001740822) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 11074084997) (lf 8523800687) (lf 108862053597232) (lf 11074084997)) (node (lf 999886538786652302) (lf 86869874860062) (lf 130851950936086) (lf 999886538786652302)) (node (lf 864792845495894168) (lf 9298239962830412316700) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 977398781112287384) (lf 117660629778496) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 7379454317793767399558) (lf 3178789) (lf 1099008061853302892) (lf 7379454317793767399558)) (node (lf 57728185999397) (lf 1080973874818842696) (lf 134153707094086) (lf 57728185999397)) (node (lf 106115624304824) (lf 7379481348182792060968) (lf 106115624304824) (lf 106115624304824)) (node (lf 876647) (lf 1130484879457419272) (lf 876647) (lf 876647))) (node (node (lf 79724123619464) (lf 3408207) (lf 1098953083654111240) (lf 79724123619464)) (node (lf 61026049777679) (lf 756683910691487760) (lf 1044942872669356080) (lf 61026049777679)) (node (lf 15638012041) (lf 8264961094718503436332) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 738675560569667598) (lf 1908841) (lf 1908841))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 9529851918) (lf 7895918115861830975622)) (node (lf 134702322573461) (lf 8855220865286147522584) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 131953073193006) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 1130537656955863062) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4764852231) (lf 3260675) (lf 1130522266074546232) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 878297596391964716) (lf 8560181045397803286550) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 7084333437505344225310) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 116561655005256) (lf 1826971) (lf 1826971))) (node (node (lf 86321394720907) (lf 3440941) (lf 7969633025762309292040) (lf 86321394720907)) (node (lf 128104447385737) (lf 1008922877850550356) (lf 7969741127546529169444) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 8264961092519480180776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1130512367248523272) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840614172431630340) (lf 3277145) (lf 8781623031379431981064) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 783705508455759888) (lf 1108019656671526960) (lf 8781505959233624260750)) (node (lf 1941645) (lf 8265105209906579554348) (lf 1941645) (lf 1941645)) (node (lf 1080992019110461640) (lf 1071941932995690510) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10330428896601853558792) (lf 1008895936393117712) (lf 828740400520232974) (lf 10330428896601853558792)) (node (lf 31339772698647) (lf 116558433779736) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 12080234548) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986913395) (lf 16845946950) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135041812513980596) (lf 1044925283906158628) (lf 77978150488493595035746308)) (node (lf 972878684850651272) (lf 1134990677303123992) (lf 9932505108) (lf 972878684850651272)) (node (lf 9076653868811560468630) (lf 94568469331996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1008906378532208694) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 22541666230281) (lf 3211535) (lf 1130538759554515012) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 107214061682734) (lf 129753513033766) (lf 88859811120685952352403462)) (node (lf 12685058221) (lf 1080950779504345118) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 117661971955796) (lf 14832803997) (lf 14832803997))) (node (node (lf 81605370723237347941498886) (lf 3211577) (lf 101164197019656) (lf 81605370723237347941498886)) (node (lf 24741897609229) (lf 1335422) (lf 9002983975657512042532) (lf 24741897609229)) (node (lf 57729259987013) (lf 8855392010868080934952) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 738675560435449868) (lf 15638241445) (lf 15638241445))) (node (node (lf 17044108140563) (lf 3244397) (lf 118756651761676) (lf 17044108140563)) (node (lf 62126769446929) (lf 117657408552976) (lf 8781695123058330501190) (lf 62126769446929)) (node (lf 14430150867) (lf 8855256906177794457646) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091621) (lf 1130531059751780372) (lf 139104396091621) (lf 139104396091621)))) (node (node (node (lf 872488965) (lf 1040507) (lf 1130533259983028262) (lf 872488965)) (node (lf 990895282651873428) (lf 85770363232284) (lf 8707836061681529323540) (lf 990895282651873428)) (node (lf 101717107974297) (lf 1008892084881047580) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509781) (lf 1135007170112225334) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 84122371432581) (lf 3375389) (lf 1130534362850115672) (lf 84122371432581)) (node (lf 22542605918217) (lf 105564055650368) (lf 135252279214136) (lf 22542605918217)) (node (lf 8523341855) (lf 6420241649148895789096) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 138553498501216) (lf 14967038111) (lf 14967038111))) (node (node (lf 26939175854093) (lf 3260741) (lf 747672308155727880) (lf 26939175854093)) (node (lf 846771849111306380) (lf 86871082516496) (lf 8707836071577133973542) (lf 846771849111306380)) (node (lf 13490512009) (lf 1134999473530830888) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 1130533258238197772) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985504407) (lf 3277175) (lf 7305793435686459179020) (lf 100615985504407)) (node (lf 31339638579221) (lf 7379454317788934766616) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771155) (lf 1080959575597367342) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826438094895) (lf 882790749182656534) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 13221601413) (lf 8523849793) (lf 127553751547952) (lf 13221601413)) (node (lf 303139) (lf 878297596123529256) (lf 8560027923010472411158) (lf 303139)) (node (lf 1007679) (lf 6346436652957855711262) (lf 1007679) (lf 1007679)) (node (lf 1007709) (lf 9298167925027583557696) (lf 1007709) (lf 1007709))) (node (node (lf 80396297311661228071944203) (lf 3309861) (lf 1130538762373087342) (lf 80396297311661228071944203)) (node (lf 57727649128457) (lf 1135017065582231619) (lf 130856380121176) (lf 57727649128457)) (node (lf 565315) (lf 8855220874082240544808) (lf 565315) (lf 565315)) (node (lf 942187) (lf 16845438984) (lf 942187) (lf 942187))) (node (node (lf 12013707411) (lf 3375445) (lf 8560117987306438590472) (lf 12013707411)) (node (lf 96218744414351) (lf 8264916043329066860560) (lf 1107993268392067120) (lf 96218744414351)) (node (lf 5302214667) (lf 8265006130714777223212) (lf 5302214667) (lf 5302214667)) (node (lf 13282160193960349040712) (lf 137998239137806) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7896026205551422750854) (lf 878285499884830736) (lf 118756785979406) (lf 7896026205551422750854)) (node (lf 134702591025317) (lf 98966247473176) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 1135002772065714222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 11141341222) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 1071957876786708536) (lf 9597689991)) (node (lf 125905692598437) (lf 94568939372588) (lf 9076843001849941131286) (lf 125905692598437)) (node (lf 2056363) (lf 8855220868584682405918) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1080973870188331080) (lf 2056395) (lf 2056395))) (node (node (lf 11610988683) (lf 3408175) (lf 81372987424776) (lf 11610988683)) (node (lf 1044928033423917192) (lf 1135023667417153620) (lf 9002758795676143108132) (lf 1044928033423917192)) (node (lf 8412670170696942895236) (lf 7822284270745919422504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1130531058946473992) (lf 1990819) (lf 1990819))) (node (node (lf 117108525670547) (lf 3473755) (lf 9003056017858387312648) (lf 117108525670547)) (node (lf 62125695688749) (lf 7379562399781945344016) (lf 7969885253729721565240) (lf 62125695688749)) (node (lf 61028197523471) (lf 123156845821996) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080992019110232232) (lf 698140415546802196) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10330573028832560971784) (lf 10939924496) (lf 1062927584633159694) (lf 10330573028832560971784)) (node (lf 34638307581975) (lf 1008889887871205400) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 117659824472116) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 16846225512) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1335429) (lf 1135041811574325428) (lf 137999849750566) (lf 1335429)) (node (lf 1302683) (lf 878294296783290396) (lf 118757188632596) (lf 1302683)) (node (lf 31339772813337) (lf 8855247889082935050268) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 8855401025763917086774) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 79790579942186610048679940) (lf 3408145) (lf 1130531063107223622) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 12080144436) (lf 13153894448) (lf 127005875314855)) (node (lf 16980091053) (lf 116558836432926) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 9298239993616737894484) (lf 1826911) (lf 1826911))) (node (node (lf 87420906365063) (lf 3440955) (lf 127552476479496) (lf 87420906365063)) (node (lf 59926672416805) (lf 5829855753602429288464) (lf 882796790993518630) (lf 59926672416805)) (node (lf 57729259986953) (lf 8265105207707556298792) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 137998104920076) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836387863) (lf 3285391) (lf 135249326424076) (lf 47830836387863)) (node (lf 91882494649641645356941328) (lf 9298239956233342550032) (lf 8781695132953935151192) (lf 91882494649641645356941328)) (node (lf 8929188018558074372242) (lf 864786791201767470) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177901) (lf 1130534358286712852) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1409392645) (lf 2072701) (lf 1130537658029604902) (lf 1409392645)) (node (lf 10551816850382935736334) (lf 900806791725080606) (lf 91269531746326) (lf 10551816850382935736334)) (node (lf 106115288703145) (lf 8855392004271011168284) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441666201) (lf 1080969471202017344) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 92919001391241) (lf 3490077) (lf 1130533264412213352) (lf 92919001391241)) (node (lf 57727649128487) (lf 1080969474624847936) (lf 129755526299716) (lf 57727649128487)) (node (lf 12819292335) (lf 7895981175048344272936) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 16107159664) (lf 15101321433) (lf 15101321433))) (node (node (lf 1224988445433233416) (lf 3211591) (lf 8707610875103090622472) (lf 1224988445433233416)) (node (lf 8707709974640019669132) (lf 6420223621556246741008) (lf 882806686598234160) (lf 8707709974640019669132)) (node (lf 14564270277) (lf 8264925065921484406828) (lf 14564270277) (lf 14564270277)) (node (lf 15638257831) (lf 1130537656284774412) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782161559) (lf 3187075) (lf 81373390077966) (lf 118209782161559)) (node (lf 64325255864341) (lf 92369177608216) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 7896161322331974303790) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192058031) (lf 972862741730230294) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 7231862348606289805445) (lf 8389533793) (lf 130852286480432) (lf 7231862348606289805445)) (node (lf 1368227) (lf 878307491728326696) (lf 882787994900496406) (lf 1368227)) (node (lf 1548467) (lf 8264898036627138740254) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 1080969472141819968) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624270987) (lf 3227943) (lf 630578717843881992) (lf 13624270987)) (node (lf 101716168335525) (lf 123156241842254) (lf 134155988795496) (lf 101716168335525)) (node (lf 1614019) (lf 7379508369780556333096) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1130494775062216712) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 3539285) (lf 8707745983091911983112) (lf 1220629)) (node (lf 131404458746023) (lf 7084333429808762830864) (lf 1098987168514752560) (lf 131404458746023)) (node (lf 1941707) (lf 7896107278036934131756) (lf 1941707) (lf 1941707)) (node (lf 13282160193960348811304) (lf 891797947900542990) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 48929945346069) (lf 774708755769425936) (lf 134149948997646) (lf 48929945346069)) (node (lf 6936804533563976614036) (lf 8855301930079440338968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 8265006135112823734324) (lf 1761367) (lf 1761367)) (node (lf 7584194609) (lf 1269808) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 10134610055) (lf 3178761) (lf 891820488761327684) (lf 10134610055)) (node (lf 125905692565637) (lf 94568939765804) (lf 107763145932836) (lf 125905692565637)) (node (lf 4362575917) (lf 8264952079822667284510) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1080980466318344270) (lf 6510321749) (lf 6510321749))) (node (node (lf 11611021453) (lf 3178801) (lf 7305577260705321746440) (lf 11611021453)) (node (lf 1400875) (lf 117656200593475) (lf 1044925280483147812) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 9298023796645367906344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1130534357481406472) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516071190661) (lf 3490145) (lf 9003083039456151584776) (lf 99516071190661)) (node (lf 35737416622097) (lf 105562780467216) (lf 8707836081472738623544) (lf 35737416622097)) (node (lf 12322920488879339913230) (lf 9298239971626505338924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943787) (lf 738675560972320788) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094462601) (lf 107212048416784) (lf 8560172033800502018062) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 138548666662936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 131953475846196) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329415221) (lf 16846323828) (lf 68727329415221) (lf 68727329415221))))) (node (node (node (node (lf 1335431) (lf 13798700558169410289718) (lf 1130511269750145062) (lf 1335431)) (node (lf 10478020865789331144716) (lf 900805692213452828) (lf 134150351650836) (lf 10478020865789331144716)) (node (lf 35737953542185) (lf 8264961085922410414108) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 8855446061760190873654) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 79791760605869320014209030) (lf 3195157) (lf 1130534361642156102) (lf 79791760605869320014209030)) (node (lf 6715398561535624495238) (lf 900827140072210486) (lf 15838576688) (lf 6715398561535624495238)) (node (lf 4362592303) (lf 9298167906335885885470) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 1135023662786642004) (lf 6376054863) (lf 6376054863))) (node (node (lf 6420178585566483398790) (lf 3350935) (lf 135249057988616) (lf 6420178585566483398790)) (node (lf 90673421238059478307651620) (lf 7379382255796850196496) (lf 1071947978161651750) (lf 90673421238059478307651620)) (node (lf 57730333745161) (lf 123156577386536) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 1130511268005314572) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832446984211) (lf 3178869) (lf 8560027917512914272268) (lf 47832446984211)) (node (lf 12282405043) (lf 1134986279391297552) (lf 9076870059731589120088) (lf 12282405043)) (node (lf 64327403610133) (lf 864786794422992942) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368016167084) (lf 10067337238) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 4630683653) (lf 1139548161054703804) (lf 101163324604464) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 10940039198) (lf 108861718052886) (lf 86441664369572064459407374)) (node (lf 7084382990303170461848) (lf 123155772080156) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 123709622395033) (lf 8855392024062220468288) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 6198790635083801870468) (lf 3440927) (lf 1130537662458789992) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 13087801408) (lf 118760544075846) (lf 31339370061861)) (node (lf 4362543153) (lf 774711503340535848) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 1130480481410842632) (lf 876645) (lf 876645))) (node (node (lf 79724190736521) (lf 3342663) (lf 972852292208689160) (lf 79724190736521)) (node (lf 26941189349391) (lf 7895963147455695224848) (lf 1062950674377408560) (lf 26941189349391)) (node (lf 119310502109321) (lf 8264952087519248678956) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 698140415144149006) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985488007) (lf 3473789) (lf 8781325797102559870990) (lf 100615985488007)) (node (lf 93091568025198314593337364) (lf 774702707247513624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 8855446057362144362542) (lf 134704738771141) (lf 134704738771141)) (node (lf 131957436268718) (lf 1130533258909286422) (lf 131957436268718) (lf 131957436268718)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 138005219033136) (lf 2617319431)) (node (lf 29140078370853) (lf 11275624488) (lf 1107967979624464406) (lf 29140078370853)) (node (lf 1564851) (lf 8264916051025648255006) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 1080973869248528456) (lf 1810587) (lf 1810587))) (node (node (lf 24740152582149) (lf 3424553) (lf 6051171642093026263048) (lf 24740152582149)) (node (lf 128105521160359) (lf 138546787237955) (lf 135255903092846) (lf 128105521160359)) (node (lf 1613893) (lf 7084369471799921393704) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1130504670667014152) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 3473751) (lf 9002902895471056437256) (lf 46731190542357)) (node (lf 1071961176664260774) (lf 8264925050528321617936) (lf 1062977062656868400) (lf 1071961176664260774)) (node (lf 1810629) (lf 11543363628) (lf 1810629) (lf 1810629)) (node (lf 128108608430249) (lf 1044920335231418382) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 31337759285257) (lf 900809545336029200) (lf 8781388847497343172622) (lf 31337759285257)) (node (lf 9002857884217955877012) (lf 10201186328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 7896107282434980642868) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194345) (lf 16845832248) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 1044942876092203076) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 963865983540813870) (lf 129753378816036) (lf 8412526037914533249156)) (node (lf 8389107765) (lf 100066161770526) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 14362001486) (lf 6241820701) (lf 6241820701))) (node (node (lf 11611119757) (lf 3375413) (lf 82472499068936) (lf 11611119757)) (node (lf 15772000427) (lf 15033983072) (lf 7969876235535350530084) (lf 15772000427)) (node (lf 127008023044231) (lf 8265042157312772997160) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 1130538755527983112) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136348821) (lf 3178857) (lf 7969633027961332547596) (lf 117110136348821)) (node (lf 26941055115281) (lf 7896107262643771342864) (lf 8560181070686570725444) (lf 26941055115281)) (node (lf 1974497) (lf 1135001672554086444) (lf 1974497) (lf 1974497)) (node (lf 13429788193594314408036) (lf 137998641790996) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 119307280490633) (lf 774708756306296856) (lf 8560262105793049591822) (lf 119307280490633)) (node (lf 135802102669479) (lf 86871887822876) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 1135006070600597556) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781798452) (lf 16846340214) (lf 13724936101522781798452) (lf 13724936101522781798452)))))) (node (node (node (node (node (lf 155653) (lf 139104664461493) (lf 891802896575283236) (lf 155653)) (node (lf 972878684850667668) (lf 10939990040) (lf 8707538824106122330132) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 8855193845887406506012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 109963377180726) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 40133315338247) (lf 3244301) (lf 1130534361507938372) (lf 40133315338247)) (node (lf 88859811120685952419553314) (lf 95665967710243) (lf 108862791794726) (lf 88859811120685952419553314)) (node (lf 12953559213) (lf 105563719991326) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1135039055815114830) (lf 15101304989) (lf 15101304989))) (node (node (lf 43433863553039) (lf 3359031) (lf 90169080578056) (lf 43433863553039)) (node (lf 26941055131685) (lf 16912769148) (lf 8560262117887677497380) (lf 26941055131685)) (node (lf 1035945575395639430) (lf 1008898681950814248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 1130485979237498892) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230220957683957892) (lf 3342697) (lf 9395634188) (lf 7822230220957683957892)) (node (lf 35737416572945) (lf 79173293555728) (lf 8560262136579375169606) (lf 35737416572945)) (node (lf 16175079569) (lf 819750794927980590) (lf 16175079569) (lf 16175079569)) (node (lf 132507057873069) (lf 1130512368053829652) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1335443) (lf 135805122822326) (lf 1044926383417786406) (lf 1335443)) (node (lf 121506572181645) (lf 10469531676) (lf 828743699055116308) (lf 121506572181645)) (node (lf 11511025036863824265240) (lf 9298023790048298139676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438565912) (lf 9298239977124063477814) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 92919001325703) (lf 3375385) (lf 1130531064315183192) (lf 92919001325703)) (node (lf 1384489) (lf 100066497904694) (lf 108863999754296) (lf 1384489)) (node (lf 8523341879) (lf 138549069316126) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 131956428636256) (lf 8523603999) (lf 8523603999))) (node (node (lf 783713206178758790) (lf 3178821) (lf 8707601867903835865096) (lf 783713206178758790)) (node (lf 103915460010125) (lf 6420178585559972954128) (lf 7969876236634862157862) (lf 103915460010125)) (node (lf 110514274869385) (lf 1080956278002286632) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1044920335097200652) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615582834835) (lf 3162487) (lf 972854491231944716) (lf 100615582834835)) (node (lf 8929043885775664726162) (lf 8264852997332330070040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974708232082422267924) (lf 954858784151945262) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826438324303) (lf 85222217875478) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 13221568645) (lf 115457101795695841518534718) (lf 138001997414448) (lf 13221568645)) (node (lf 999903581552459926) (lf 774711505823563816) (lf 135249997512726) (lf 999903581552459926)) (node (lf 864792845361676440) (lf 1080949680932519964) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1008925627771322520) (lf 963875881829974080) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7379454317793767399556) (lf 3195173) (lf 1130537662727225452) (lf 7379454317793767399556)) (node (lf 57727112224777) (lf 13423108168) (lf 135253218738246) (lf 57727112224777)) (node (lf 12953567420) (lf 783718699374067752) (lf 12953567420) (lf 12953567420)) (node (lf 942183) (lf 698140414741495816) (lf 942183) (lf 942183))) (node (node (lf 1204243) (lf 3457359) (lf 1107960283043069960) (lf 1204243)) (node (lf 91276186993368266130636814) (lf 6420241635954756255760) (lf 1062957271447273520) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 100067101294636) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454243881) (lf 747682759824424974) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7896026205551489900690) (lf 3473791) (lf 101164599672846) (lf 7896026205551489900690)) (node (lf 103916265447589) (lf 95667712540696) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 1080959576537169966) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211053) (lf 1107970730551590934) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 2617434119) (lf 3293443) (lf 1044936279022436408) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 8560262110191096102934) (lf 88255274414894044026257412)) (node (lf 1466523) (lf 7379481342685233922078) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 123158724870216) (lf 1728715) (lf 1728715))) (node (node (lf 95117487743115) (lf 3457325) (lf 8559928836122088685576) (lf 95117487743115)) (node (lf 128105521160329) (lf 14228414548) (lf 8560036937906308562980) (lf 128105521160329)) (node (lf 11953940565910645915652) (lf 100066832859176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925315) (lf 972862740790706184) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657363) (lf 3342681) (lf 9076770936559321677832) (lf 86321931657363)) (node (lf 26941189365801) (lf 8264952072126085890064) (lf 7305793459875714990136) (lf 26941189365801)) (node (lf 15906611397) (lf 8855401020266358947884) (lf 15906611397) (lf 15906611397)) (node (lf 1080992019110461608) (lf 1130534357884059662) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10330573011789929414664) (lf 1080953530431176720) (lf 882783596853985294) (lf 10330573011789929414664)) (node (lf 65424767508519) (lf 117657945423896) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 98964502855732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 14496784472) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1106053) (lf 1135041812513849524) (lf 1062939682415673380) (lf 1106053)) (node (lf 237595) (lf 89620399243288) (lf 101165002326036) (lf 237595)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 12214452278) (lf 1777753) (lf 1777753))) (node (node (lf 40133852274697) (lf 3244303) (lf 972886381565771846) (lf 40133852274697)) (node (lf 100617059377319) (lf 900818886352986164) (lf 130853024677926) (lf 100617059377319)) (node (lf 12685058205) (lf 10603839518) (lf 12685058205) (lf 12685058205)) (node (lf 2072797) (lf 963886876946251860) (lf 2072797) (lf 2072797))) (node (node (lf 81605370723245044590043142) (lf 3277113) (lf 107761266884616) (lf 81605370723245044590043142)) (node (lf 59926403964965) (lf 1032259) (lf 8707908128071660404772) (lf 59926403964965)) (node (lf 40136939708425) (lf 116559507521576) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 747682759690207244) (lf 16443613413) (lf 16443613413))) (node (node (lf 30238247673875) (lf 3309933) (lf 127552744914956) (lf 30238247673875)) (node (lf 91882494649641645491191848) (lf 123154966773776) (lf 9076843028238220197958) (lf 91882494649641645491191848)) (node (lf 16309199059) (lf 100067235512366) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823917) (lf 1062934734143586324) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1409359877) (lf 2072827) (lf 1071947981182058534) (lf 1409359877)) (node (lf 990895282651873420) (lf 774708756708950046) (lf 9002983966861419020308) (lf 990895282651873420)) (node (lf 106115288719529) (lf 1080949679992717340) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441764553) (lf 109964048269376) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 92919001325701) (lf 3391773) (lf 1130537661385048152) (lf 92919001325701)) (node (lf 57727112241189) (lf 1008911880586788928) (lf 108864805060676) (lf 57727112241189)) (node (lf 12953575607) (lf 7084324435803647606824) (lf 12953575607) (lf 12953575607)) (node (lf 123160269340830) (lf 15033417824) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 26939175854089) (lf 3293509) (lf 6789149491433807593480) (lf 26939175854089)) (node (lf 1062952877763674276) (lf 9297870661063897497616) (lf 8781623047872106397734) (lf 1062952877763674276)) (node (lf 128107668906183) (lf 7084333445201925619756) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 1071941932861472780) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171548823) (lf 3309943) (lf 8560172032700990390284) (lf 118208171548823)) (node (lf 29140480991253) (lf 7895963151853741735960) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 11677581358) (lf 119311307530389) (lf 119311307530389)) (node (lf 110621361578709332567834670) (lf 1130511268676403222) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 11074183301) (lf 8523751521) (lf 138004279394352) (lf 11074183301)) (node (lf 319523) (lf 810740302842593320) (lf 747680004737122326) (lf 319523)) (node (lf 417835) (lf 6715371534432717832222) (lf 417835) (lf 417835)) (node (lf 778323) (lf 1008911878103760960) (lf 778323) (lf 778323))) (node (node (lf 9597722763) (lf 3326245) (lf 1108019656671526939) (lf 9597722763)) (node (lf 57728185999369) (lf 109959619084355) (lf 135254426697816) (lf 57728185999369)) (node (lf 581699) (lf 95668786282536) (lf 581699) (lf 581699)) (node (lf 942115) (lf 738675560167014408) (lf 942115) (lf 942115))) (node (node (lf 14161191059) (lf 3391829) (lf 7305793433487435923464) (lf 14161191059)) (node (lf 131403384971431) (lf 8855211853688846254096) (lf 972886377069330480) (lf 131403384971431)) (node (lf 1925323) (lf 8855301941074556616748) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040680) (lf 828747553117241358) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1253401) (lf 711647910458277904) (lf 127552879132686) (lf 1253401)) (node (lf 134702591025301) (lf 8264961083723387158552) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 7896026217641687826484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584210993) (lf 11141079078) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 1130534360702631992) (lf 10134560903)) (node (lf 125906229469349) (lf 1080958479508570156) (lf 91270471270436) (lf 125906229469349)) (node (lf 2056347) (lf 95668115193886) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 138551887888456) (lf 1663131) (lf 1663131))) (node (node (lf 86321394720901) (lf 3457327) (lf 6051198663690790535176) (lf 86321394720901)) (node (lf 8560118005452542083208) (lf 1008923977362178134) (lf 828752495148138532) (lf 8560118005452542083208)) (node (lf 1630279) (lf 8265006128515753967656) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1062934733338279944) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321931657349) (lf 3318163) (lf 9076842994153359736840) (lf 86321931657349)) (node (lf 35737416622121) (lf 864770298527350800) (lf 8560181064089500958776) (lf 35737416622121)) (node (lf 12322920488879339946054) (lf 9298167914032467279916) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1080992018976014504) (lf 1130485979774369812) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 84122774184073) (lf 9664225296) (lf 1071934784022118414) (lf 84122774184073)) (node (lf 65424633159703) (lf 131951596797976) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 8855446060660679245876) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880243) (lf 15838961772) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597573) (lf 2023543) (lf 828753601303609382) (lf 1597573)) (node (lf 1269907) (lf 774708756574732316) (lf 127553281785876) (lf 1269907)) (node (lf 35737953558569) (lf 98966515908636) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 117659958689846) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760533807327459983364) (lf 3440913) (lf 1062958374113345606) (lf 79791760533807327459983364)) (node (lf 127004935774343) (lf 1135006073083625524) (lf 13288128560) (lf 127004935774343)) (node (lf 16980091037) (lf 117658348077086) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 1080980467258097748) (lf 6510338135) (lf 6510338135))) (node (node (lf 96217938927759) (lf 3473723) (lf 129751499767816) (lf 96217938927759)) (node (lf 59926672416781) (lf 6198790635077291409424) (lf 972868784883105830) (lf 59926672416781)) (node (lf 57730333745221) (lf 8855401018067335692328) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 828747552983023628) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 3309935) (lf 738667307924226060) (lf 47832447000599)) (node (lf 1466419) (lf 1080943083862753296) (lf 9076843038133824847960) (lf 1466419)) (node (lf 1744981) (lf 8265006131814288850990) (lf 1744981) (lf 1744981)) (node (lf 16980484325) (lf 1130537656821645332) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 2483134469) (lf 8389566573) (lf 1107976778201088038) (lf 2483134469)) (node (lf 10551960965571011592206) (lf 963857187447791646) (lf 10066722838) (lf 10551960965571011592206)) (node (lf 106115288703129) (lf 117658213859356) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493385) (lf 12885540928) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 110511187435657) (lf 3522845) (lf 1071984265065775208) (lf 110511187435657)) (node (lf 31338833174537) (lf 1080971125838446656) (lf 130855037943876) (lf 31338833174537)) (node (lf 12819292319) (lf 8264916056523206393896) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 1135039055949430896) (lf 15101305049) (lf 15101305049))) (node (node (lf 1225005488064806924) (lf 3227975) (lf 9002758780282980319240) (lf 1225005488064806924)) (node (lf 1062952877763625100) (lf 6715371526736136437776) (lf 891813885987192880) (lf 1062952877763625100)) (node (lf 15638012101) (lf 8855220876281263800364) (lf 15638012101) (lf 15638012101)) (node (lf 16577847527) (lf 1107970729880502284) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985488019) (lf 3219847) (lf 666610813397794830) (lf 100615985488019)) (node (lf 64324987297813) (lf 8264916047727113371672) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237829) (lf 8855392014166615818286) (lf 121510599237829) (lf 121510599237829)) (node (lf 131957436268774) (lf 1130522263792844822) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 1105927) (lf 8389533761) (lf 138004682096688) (lf 1105927)) (node (lf 1400995) (lf 900812295390167080) (lf 972859988790083606) (lf 1400995)) (node (lf 1548459) (lf 8855193846986918133790) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 138551351017536) (lf 1827037) (lf 1827037))) (node (node (lf 7453250302387237781643) (lf 3260711) (lf 7969624018563054534664) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 131952334995534) (lf 135255500439656) (lf 92919941079177)) (node (lf 1630403) (lf 7822230227550390878248) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 85221278351368) (lf 1990885) (lf 1990885))) (node (node (lf 15944596496403) (lf 3359063) (lf 7969885227341442498568) (lf 15944596496403)) (node (lf 131403384938639) (lf 7379481334988652527632) (lf 1044953867785797680) (lf 131403384938639)) (node (lf 1663117) (lf 8855337969871575646252) (lf 1663117) (lf 1663117)) (node (lf 13282160193960214593576) (lf 1130512367651176462) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 31337759301641) (lf 878297594512916496) (lf 135249460641806) (lf 31337759301641)) (node (lf 9002857885867424759972) (lf 105563317338136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 8855301945472603127860) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161841) (lf 1007664) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 11208351879) (lf 3211529) (lf 1130512371275055172) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 864786796906020910) (lf 108862657576996) (lf 6641602578041397330052)) (node (lf 4362575901) (lf 98966650126366) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 14227767374) (lf 8389402717) (lf 8389402717))) (node (node (lf 95118293049477) (lf 3211569) (lf 8559955857719852957704) (lf 95118293049477)) (node (lf 3154485291) (lf 15033172003) (lf 1098968476816900132) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 864783495888109608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 1098963530357309448) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108257235077) (lf 3514795) (lf 9076870015751124008968) (lf 117108257235077)) (node (lf 62126769446959) (lf 9298023783451228373008) (lf 8781623057767711047736) (lf 62126769446959)) (node (lf 1843401) (lf 1080958477025542188) (lf 1843401) (lf 1843401)) (node (lf 9224444023324234301610) (lf 747682760227078164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 119307280507017) (lf 702645109250031640) (lf 7969885230639977381902) (lf 119307280507017)) (node (lf 101717107957927) (lf 10201579544) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 9298239976024551850036) (lf 135804250415255) (lf 135804250415255)) (node (lf 64329148440629) (lf 16509747227) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 1597575) (lf 135805928259798) (lf 891803996086911014) (lf 1597575)) (node (lf 10478164980977407000588) (lf 963856087936163868) (lf 135249863294996) (lf 10478164980977407000588)) (node (lf 35737953542169) (lf 100066027552796) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 123157516910646) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 79791760605869320014209028) (lf 3277077) (lf 1130537660177088582) (lf 79791760605869320014209028)) (node (lf 8486322024707362447522) (lf 963877534855512118) (lf 15972810800) (lf 8486322024707362447522)) (node (lf 4362592287) (lf 1008893186406088734) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 123159664394326) (lf 8523604055) (lf 8523604055))) (node (node (lf 711647915559436422) (lf 3375425) (lf 6125057697579801018376) (lf 711647915559436422)) (node (lf 90673421184014633310388236) (lf 684626313432203280) (lf 1098969576328527910) (lf 90673421184014633310388236)) (node (lf 12101460469257547055112) (lf 9298167911833444024360) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986815079) (lf 891797947766325260) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447049751) (lf 3195253) (lf 9002749775282748817420) (lf 47832447049751)) (node (lf 12148170899) (lf 8264843990133075312664) (lf 8781713156148537688168) (lf 12148170899)) (node (lf 64327135043605) (lf 900815588220796974) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 16845553686) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630814725) (lf 1139548161054572732) (lf 138001057775664) (lf 4630814725)) (node (lf 105014031999119) (lf 10603749406) (lf 118757322850326) (lf 105014031999119)) (node (lf 864792845495992488) (lf 9298167905236374257692) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1008925627905638600) (lf 116561118134336) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 7379382255801213173892) (lf 3473695) (lf 1108013062084804712) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 105564056043584) (lf 127556637229126) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 6641611585233067819048) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 698136016694919176) (lf 942181) (lf 942181))) (node (node (lf 9731956877) (lf 3375433) (lf 1044909887320358920) (lf 9731956877)) (node (lf 26941189316623) (lf 8264898028930557345808) (lf 1107986671322202160) (lf 26941189316623)) (node (lf 128106595131529) (lf 8855247897879028072492) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1130485979371716622) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171532423) (lf 3506557) (lf 9076473702282449567758) (lf 118208171532423)) (node (lf 93091568025198314593222676) (lf 7084333434206809341976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307415701) (lf 123156980039726) (lf 119311307415701) (lf 119311307415701)) (node (lf 131957436235950) (lf 1071941933532561430) (lf 131957436235950) (lf 131957436235950)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 1130511270958104632) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 13087604776) (lf 7305739397988488773654) (lf 88253503491431971867082756)) (node (lf 1564843) (lf 94568603549726) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 13422411848) (lf 1827027) (lf 1827027))) (node (node (lf 24740957921293) (lf 3457321) (lf 6124958618387998687240) (lf 24740957921293)) (node (lf 128104447402121) (lf 10939777102) (lf 135256305746036) (lf 128104447402121)) (node (lf 11953940565910847266882) (lf 7379517376979811090472) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990887) (lf 882790748243132424) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 3539287) (lf 9076689871766028861448) (lf 46732801155093)) (node (lf 1071952929991475342) (lf 8855220860888101011472) (lf 1071984262045827120) (lf 1071952929991475342)) (node (lf 1941701) (lf 1135001672419491884) (lf 1941701) (lf 1941701)) (node (lf 132506789388457) (lf 1130531059349127182) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 48929945329673) (lf 900799095143686160) (lf 747675606690611214) (lf 48929945329673)) (node (lf 9002857885867424645268) (lf 83571340066840) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 109963242962996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175177961) (lf 13154607172) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 1130531062973005892) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 1008901984982138926) (lf 134151425392676) (lf 8412526040113556504708)) (node (lf 4094009373) (lf 9297978755151535980574) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 15033172046) (lf 8389369885) (lf 8389369885))) (node (node (lf 6346382602072256233604) (lf 3391797) (lf 6124994647185017716744) (lf 6346382602072256233604)) (node (lf 11745452171) (lf 16107462768) (lf 8560172045895129923620) (lf 11745452171)) (node (lf 1035945575462789314) (lf 8855337967672552390696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 698136016963354636) (lf 7315693605) (lf 7315693605))) (node (node (lf 6641530511650192507012) (lf 3211625) (lf 81373255860236) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 109960827043856) (lf 8560262135479863541828) (lf 62125695672361)) (node (lf 1843345) (lf 8264952088618760306734) (lf 1843345) (lf 1843345)) (node (lf 110016824881924623630630956) (lf 1130504671472320532) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 119309428007061) (lf 810731500307120152) (lf 8707836058382994440206) (lf 119309428007061)) (node (lf 135802102669463) (lf 6420223628153316507676) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 7822284278442500816950) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724904574675183108148) (lf 747687708499165220) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 90119) (lf 139104664330421) (lf 1130512369127571492) (lf 90119)) (node (lf 7969822186296669536392) (lf 10201096216) (lf 90169885884436) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 92369446043676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 9298059833138968330294) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 40133852209159) (lf 3293453) (lf 1130537660042870852) (lf 40133852209159)) (node (lf 88859811084653856798556166) (lf 95668451393582) (lf 118758396592166) (lf 88859811084653856798556166)) (node (lf 12953559197) (lf 109961766567966) (lf 12953559197) (lf 12953559197)) (node (lf 1810645) (lf 16912449614) (lf 1810645) (lf 1810645))) (node (node (lf 43433863667727) (lf 3424567) (lf 91268592222216) (lf 43433863667727)) (node (lf 26941055131661) (lf 16912449603) (lf 8707836070477622345764) (lf 26941055131661)) (node (lf 1646665) (lf 1080956277062484008) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 10403020812) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309060) (lf 3178861) (lf 101164465455116) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 116557896908816) (lf 8781623065464292442182) (lf 62126769446953)) (node (lf 131956429357200) (lf 7896026214343152943150) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980484331) (lf 1130522263658627092) (lf 16980484331) (lf 16980484331)))) (node (node (node (lf 7158066364012550996100) (lf 1112522164304265398) (lf 1130531060959739942) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 1134996726765027356) (lf 972858889278455828) (lf 846763051944411276)) (node (lf 106115288719541) (lf 864776898818342940) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691760790363645214744) (lf 138550679928886) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 110511187370119) (lf 3424537) (lf 1130533263338471512) (lf 110511187370119)) (node (lf 26940786663461) (lf 100064014393398) (lf 127555697705016) (lf 26940786663461)) (node (lf 4228243487) (lf 10604232734) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 9298240000213807661152) (lf 15101321431) (lf 15101321431))) (node (node (lf 1187857) (lf 3195205) (lf 8781388844198808289288) (lf 1187857)) (node (lf 130304812884133) (lf 7084261372214724771856) (lf 8560181054193896308774) (lf 130304812884133)) (node (lf 14564270279) (lf 138549740404776) (lf 14564270279) (lf 14564270279)) (node (lf 7986798663) (lf 1130531059214909452) (lf 7986798663) (lf 7986798663))) (node (node (lf 118207768879251) (lf 3211639) (lf 1098955282677366796) (lf 118207768879251)) (node (lf 1482805) (lf 86871619387416) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 963865983540903982) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826438324271) (lf 137998776008726) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 10000375941) (lf 8523849841) (lf 118757658394672) (lf 10000375941)) (node (lf 999903581552459918) (lf 878296496611885096) (lf 6125057705276382412822) (lf 999903581552459918)) (node (lf 499755) (lf 138548935098396) (lf 499755) (lf 499755)) (node (lf 761939) (lf 8855446067257749012544) (lf 761939) (lf 761939))) (node (node (lf 1138699) (lf 3227941) (lf 1130537662861443182) (lf 1138699)) (node (lf 31339370061833) (lf 13422362691) (lf 127557845188696) (lf 31339370061833)) (node (lf 12953567416) (lf 7822203205952626606120) (lf 12953567416) (lf 12953567416)) (node (lf 843843) (lf 1130485978969063432) (lf 843843) (lf 843843))) (node (node (lf 1543675923) (lf 3490127) (lf 7231952413996934955016) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 7084324422609508073488) (lf 1071964470836232240) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 9297978762848117375020) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 57731139051561) (lf 1130494775464869902) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7896026202252887867526) (lf 3506559) (lf 107761669537806) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 783709906502271000) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406084) (lf 138550143057966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946225) (lf 1130538756467507222) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 1130531062167699512) (lf 4764917767)) (node (lf 99517413531813) (lf 864785697394393132) (lf 8707836062781040951318) (lf 99517413531813)) (node (lf 2056371) (lf 783713201815928862) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 131954818023496) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049483) (lf 3506477) (lf 8707502788712033533960) (lf 95118293049483)) (node (lf 828755251310133384) (lf 14227767363) (lf 8707610890496253411364) (lf 828755251310133384)) (node (lf 14295834821) (lf 7379562412976084877352) (lf 14295834821) (lf 14295834821)) (node (lf 1925283) (lf 1130522262853320712) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190675) (lf 3359067) (lf 8707908112678497615880) (lf 99516071190675)) (node (lf 35737416622125) (lf 98965710602256) (lf 7969876246530466807864) (lf 35737416622125)) (node (lf 15906414733) (lf 117659287601196) (lf 15906414733) (lf 15906414733)) (node (lf 8855486620552901755048) (lf 1107970730014720014) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10330573028832560988180) (lf 1080943082922860560) (lf 972855590743572494) (lf 10330573028832560988180)) (node (lf 65424767508503) (lf 123155503644696) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 8265096207105371308084) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 16846094424) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1138821) (lf 1103514964915290292) (lf 1071946881670430756) (lf 1138821)) (node (lf 253979) (lf 83571339976728) (lf 107762072190996) (lf 253979)) (node (lf 35737953558581) (lf 8855220867485170778140) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 1135007169977630774) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 40134926016521) (lf 3326223) (lf 1130522267014070342) (lf 40134926016521)) (node (lf 96218610196615) (lf 900827139937992756) (lf 135251071254566) (lf 96218610196615)) (node (lf 16980091061) (lf 1134993975838097438) (lf 16980091061) (lf 16980091061)) (node (lf 1810589) (lf 123159530176596) (lf 1810589) (lf 1810589))) (node (node (lf 87420906365067) (lf 3359035) (lf 108860778528776) (lf 87420906365067)) (node (lf 33538393350181) (lf 1597566) (lf 9076897052742051069988) (lf 33538393350181)) (node (lf 57730333745223) (lf 9298113868637915480104) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 1130494775330652172) (lf 15906676933) (lf 15906676933))) (node (node (lf 17044108140551) (lf 3162479) (lf 129751768203276) (lf 17044108140551)) (node (lf 91882494582086001678942224) (lf 9298167898639304491024) (lf 9076870049835984470086) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 819750798149206062) (lf 14295916691) (lf 14295916691)) (node (lf 16980517101) (lf 1130533258775068692) (lf 16980517101) (lf 16980517101)))) (node (node (node (lf 2483101701) (lf 2056435) (lf 1130534359494672422) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 810734798842003486) (lf 8707908119275567382548) (lf 8117414155484147122316)) (node (lf 106115288719513) (lf 10469621788) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441764505) (lf 954868679756595264) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 110511187370117) (lf 3440925) (lf 1130538760896692312) (lf 110511187370117)) (node (lf 31339370061863) (lf 1008911876090257472) (lf 118760409858116) (lf 31339370061863)) (node (lf 12953575599) (lf 7379472340983537303592) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1135030259856408672) (lf 1843297) (lf 1843297))) (node (node (lf 26939175837705) (lf 3342661) (lf 7305658325498614562824) (lf 26939175837705)) (node (lf 1062944631225090188) (lf 711647914417700880) (lf 8707908129171172032550) (lf 1062944631225090188)) (node (lf 119310502125705) (lf 7379481350381815316524) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1130534357749841932) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834823) (lf 3342711) (lf 8707754992490189996044) (lf 100615582834823)) (node (lf 31339638464533) (lf 8264898033328603856920) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 1135002771931119662) (lf 134704470319301) (lf 134704470319301)) (node (lf 110620845065368920025317422) (lf 891797948437413910) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 13221666949) (lf 8523751489) (lf 129752774836272) (lf 13221666949)) (node (lf 417827) (lf 819747494782369827) (lf 7305658333195195957270) (lf 417827)) (node (lf 94905178124558540946620442) (lf 7084306415907579953182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 131954281152576) (lf 1007711) (lf 1007711))) (node (node (lf 13624254603) (lf 3162407) (lf 1130538762775740532) (lf 13624254603)) (node (lf 89462576903014139050622984) (lf 109964250038344) (lf 129757942218856) (lf 89462576903014139050622984)) (node (lf 614467) (lf 9297942731852075089960) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1130493675550572552) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161207443) (lf 3424597) (lf 7969876220142187741192) (lf 14161207443)) (node (lf 131403384971407) (lf 94567664025616) (lf 1044943972181000240) (lf 131403384971407)) (node (lf 1663115) (lf 105564659515436) (lf 1663115) (lf 1663115)) (node (lf 108807456308923179341512744) (lf 882790748645785614) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13745439023113) (lf 756694357259911184) (lf 129751902421006) (lf 13745439023113)) (node (lf 134702859460773) (lf 100065759117336) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002017000365523092) (lf 8264961099116549947444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194665) (lf 16845684774) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 1130537659237564472) (lf 11208302727)) (node (lf 99517413499013) (lf 11544059948) (lf 11006246948) (lf 99517413499013)) (node (lf 9224227824150015983770) (lf 9297942726354516951070) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 13422805064) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95117487743109) (lf 3506479) (lf 6124985639985762959368) (lf 95117487743109)) (node (lf 1044936279962468488) (lf 14362001475) (lf 891802890870849572) (lf 1044936279962468488)) (node (lf 47834058006599) (lf 8855301938875533361192) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 1130533257969762312) (lf 1876069) (lf 1876069))) (node (node (lf 99516339658901) (lf 3375457) (lf 8781713103371979554824) (lf 99516339658901)) (node (lf 26941189333009) (lf 8265006115321614434320) (lf 9076689898154307928120) (lf 26941189333009)) (node (lf 12322848423038629232654) (lf 1008900882987483180) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449976939) (lf 10403086356) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094462613) (lf 89619862372368) (lf 7305793436785970806798) (lf 101715094462613)) (node (lf 93694038668630720082395158) (lf 9298239960631389061144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 123157382692916) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056519836713138) (lf 15973179502) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1138823) (lf 69826975260759) (lf 1130504672680280102) (lf 1138823)) (node (lf 1269899) (lf 783715955829489692) (lf 129752305074196) (lf 1269899)) (node (lf 35737953558553) (lf 810733703289798684) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348761) (lf 9298122883533751631926) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605864921497911300) (lf 3457297) (lf 1130533262130511942) (lf 79791760605864921497911300)) (node (lf 100617059360903) (lf 98966986276916) (lf 14496235568) (lf 100617059360903)) (node (lf 1564735) (lf 8855446048566051340318) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 138552693194836) (lf 6510338127) (lf 6510338127))) (node (node (lf 96217938911371) (lf 3506491) (lf 130851011411976) (lf 96217938911371)) (node (lf 59926403915789) (lf 6420151563962208682000) (lf 1044926379994775590) (lf 59926403915789)) (node (lf 48933166948361) (lf 117659019165736) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 1130504670935449612) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650327059) (lf 3342703) (lf 7305649320498383061004) (lf 30238650327059)) (node (lf 3691421747) (lf 138548129792016) (lf 8781713147352444665944) (lf 3691421747)) (node (lf 64327403610181) (lf 8855301942174068244526) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590573) (lf 1130538756333289492) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 4630618117) (lf 114852565098911132447113276) (lf 1130538757541249062) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 1080953531370700830) (lf 101165136543766) (lf 10551960982613777399830)) (node (lf 101716973658265) (lf 963856090620674076) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622493337) (lf 105561572622400) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 110512261177481) (lf 3359007) (lf 1130534363923857512) (lf 110512261177481)) (node (lf 57728185999399) (lf 12886237248) (lf 134153572876356) (lf 57728185999399)) (node (lf 12819226783) (lf 8855211866882985787432) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095064) (lf 16912466044) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1225005488064806920) (lf 3260743) (lf 882780298319101960) (lf 1225005488064806920)) (node (lf 1433647) (lf 7084306408210998558736) (lf 972878680487821360) (lf 1433647)) (node (lf 13490495625) (lf 95669054717996) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 1130538755796418572) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171532435) (lf 3391869) (lf 82472901722126) (lf 118208171532435)) (node (lf 93089501971846011145191444) (lf 94568200896536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007239381) (lf 116559910174766) (lf 134705007239381) (lf 134705007239381)) (node (lf 1080995317913796782) (lf 1044920335768289302) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1006706695) (lf 8389402689) (lf 138005084799024) (lf 1006706695)) (node (lf 1466531) (lf 900827139132686376) (lf 1062931982679670806) (lf 1466531)) (node (lf 1548443) (lf 92369580261406) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 12885934144) (lf 1810643) (lf 1810643))) (node (node (lf 1155085) (lf 3309863) (lf 8707493781512778776584) (lf 1155085)) (node (lf 128104447402149) (lf 1335374) (lf 134156257230956) (lf 128104447402149)) (node (lf 1663171) (lf 8264952085320225423400) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 137997836484616) (lf 1876163) (lf 1876163))) (node (node (lf 29139004465171) (lf 3408215) (lf 8560181037701221892104) (lf 29139004465171)) (node (lf 131404458745999) (lf 783705505234534416) (lf 1071975465952673840) (lf 131404458745999)) (node (lf 15906463941) (lf 109962706092076) (lf 15906463941) (lf 15906463941)) (node (lf 132506789404873) (lf 972862741193359374) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 48929945346057) (lf 864780748316999696) (lf 738668407435853838) (lf 48929945346057)) (node (lf 9002857885867424759956) (lf 7822320290746845429784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 105565196386356) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 2056240) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13355835527) (lf 3227913) (lf 972885282054144068) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 900827139535339566) (lf 118758262374436) (lf 8412526040113757855906)) (node (lf 4094074925) (lf 8264961087021922041886) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 1135023662652096590) (lf 6510321693) (lf 6510321693))) (node (node (lf 10537246853) (lf 3244337) (lf 8707529810309797806088) (lf 10537246853)) (node (lf 11745468587) (lf 15033720928) (lf 7969822192339821985828) (lf 11745468587)) (node (lf 127008023060679) (lf 7822320299542938452008) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 1130537656016338952) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136316053) (lf 3162467) (lf 9076897037348888281096) (lf 117110136316053)) (node (lf 62125695688721) (lf 864770301748576272) (lf 9076770962947600744504) (lf 62125695688721)) (node (lf 1974473) (lf 138550008840236) (lf 1974473) (lf 1974473)) (node (lf 1941613) (lf 1130494775867523092) (lf 1941613) (lf 1941613))) (node (node (lf 119309428007063) (lf 711652308504789016) (lf 8560181040999756775438) (lf 119309428007063)) (node (lf 105015777091751) (lf 1134990677437808664) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 138550545711156) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 16510050422) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1204363) (lf 135805928259766) (lf 1130512369261789222) (lf 1204363)) (node (lf 10478164998020038606868) (lf 1080953531236483100) (lf 8707601874500905631764) (lf 10478164998020038606868)) (node (lf 31339638497305) (lf 8265006121918684200988) (lf 31339638497305) (lf 31339638497305)) (node (lf 48933972287513) (lf 9298167919530025418806) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 84122371432583) (lf 3162391) (lf 1107994370387132486) (lf 84122371432583)) (node (lf 8486285992611741450374) (lf 12215148598) (lf 16375513136) (lf 8486285992611741450374)) (node (lf 8523358271) (lf 131951999451166) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 131955757547606) (lf 6376054815) (lf 6376054815))) (node (node (lf 783705509597364358) (lf 3408193) (lf 6789140484234552836104) (lf 783705509597364358)) (node (lf 90673421238059478307651596) (lf 83572547584016) (lf 1107976775717486630) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 1008898683964227624) (lf 13490512069) (lf 13490512069)) (node (lf 7047274567) (lf 1130512367516958732) (lf 7047274567) (lf 7047274567))) (node (node (lf 84023517546404981246148614) (lf 3277173) (lf 747674507178983436) (lf 84023517546404981246148614)) (node (lf 16308936883) (lf 85772107743256) (lf 9003074085033454960744) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 8855337970971087274030) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826572574799) (lf 738675561106538518) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 9463472261) (lf 1139548160517701820) (lf 107762541953072) (lf 9463472261)) (node (lf 122606218043535) (lf 1134993975838007326) (lf 127553416003606) (lf 122606218043535)) (node (lf 864792845495992472) (lf 1008892086894460956) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8265118743802991411352) (lf 9298113881832055013440) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 7379454313395251101828) (lf 3490079) (lf 1130538761970434152) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 109956397858883) (lf 129755660517446) (lf 57727649128485)) (node (lf 106115624304824) (lf 6715398561528040243240) (lf 106115624304824) (lf 106115624304824)) (node (lf 827459) (lf 1130481580922486792) (lf 827459) (lf 827459))) (node (node (lf 9731956873) (lf 3457353) (lf 1062924286098276360) (lf 9731956873)) (node (lf 61026184060967) (lf 8855193839290336739344) (lf 891820483057057840) (lf 61026184060967)) (node (lf 15638143177) (lf 98967589650476) (lf 15638143177) (lf 15638143177)) (node (lf 15503777959) (lf 10403037198) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782210711) (lf 3359103) (lf 90169483231246) (lf 118209782210711)) (node (lf 101716973740197) (lf 783709903281045528) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 9298167915131978907694) (lf 134704738771093) (lf 134704738771093)) (node (lf 131407344877742) (lf 1130534358420930582) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1543626759) (lf 3195139) (lf 891813891691561016) (lf 1543626759)) (node (lf 88255274414894044227608610) (lf 92369916510248) (lf 7969822184643240591382) (lf 88255274414894044227608610)) (node (lf 1564827) (lf 9297933719155262193694) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 109959619133512) (lf 1827019) (lf 1827019))) (node (node (lf 80999653353768227677749252) (lf 3375405) (lf 639585917098639368) (lf 80999653353768227677749252)) (node (lf 101716168319113) (lf 8456355907) (lf 747687701318516772) (lf 101716168319113)) (node (lf 11953868501719538221060) (lf 819747496393097256) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892547) (lf 1130511267736879112) (lf 1892547) (lf 1892547))) (node (node (lf 29139004465157) (lf 3178841) (lf 8560262102494514708488) (lf 29139004465157)) (node (lf 1071961176664260750) (lf 95667175669776) (lf 1071986461069115440) (lf 1071961176664260750)) (node (lf 1613965) (lf 116559775957036) (lf 1613965) (lf 1613965)) (node (lf 128108474212521) (lf 1062934733740933134) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 48932092846101) (lf 900827137522073616) (lf 7969741115451901263886) (lf 48932092846101)) (node (lf 1499191) (lf 7896161310237346398232) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 1008905279020580916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 16845930564) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 7305658333200028598407) (lf 3457291) (lf 1062957274601717828) (lf 7305658333200028598407)) (node (lf 1368103) (lf 1080959579020197934) (lf 135250937036836) (lf 1368103)) (node (lf 8389107757) (lf 864777995108745246) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 1135030259721961550) (lf 15101305045) (lf 15101305045))) (node (node (lf 1171471) (lf 3424565) (lf 675614714117668872) (lf 1171471)) (node (lf 15772016811) (lf 16107044931) (lf 8560181053094384680996) (lf 15772016811)) (node (lf 963880284776317062) (lf 109962437656616) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 698139315498287116) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822122132367603810436) (lf 3228009) (lf 675616913140924428) (lf 7822122132367603810436)) (node (lf 35737416605713) (lf 1080943082922950672) (lf 8707836088069808390212) (lf 35737416605713)) (node (lf 1974417) (lf 98967723868206) (lf 1974417) (lf 1974417)) (node (lf 13429734148749317144620) (lf 882790749048438804) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 119309428007049) (lf 819738699561877528) (lf 9076870019049658892302) (lf 119309428007049)) (node (lf 135801968320663) (lf 7084306414808068325404) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 8265006136212335362102) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 90170355744804) (lf 139104664576213) (lf 139104664576213)))))))
set_option maxRecDepth 524288 in
private def p37735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a0e4c1c910ae214469541c99a3a212c68f41c5839200640e25501883653ea938d50124e249e416092a6a4e30b141669270aa03444c88582c3220953fe8759119076a4412a7ec251009209d2a7dcbcb0842375a409c14902f9203640986d5101953e600f80e9279d53de2a086b6937726ec472c99911c953d638f8750a9e70bd41a354f18e2e09f2a77c5b10cdd53b606680fca9d71f9440554e98fca1c4c405424788ae11443548246a9cf12cc20054e58dd6009aa71c1490385538636886d30f6d537e48d898484c3092c01a831704c153760a48182904b033408d482190421b7441254db870635aa4efc21313be19ba151c2530e7a0a8a4e4c45508ba131248cc9c9089e248c48c54d99386241e4d88906a9af207c40e83ff0c0553561fe8602845b0844116499d936a2672a69c0cd02390be612a82f9004d52a602e94a8a9a34ed421c817ca99f0f9414454cd895e12faa65c01b0dd9532639584f1899a13c2a63c4cd00d213caa62c05b00d2456a4cfc993133d530e1cd846ea983115c234832aa97f094c39c86eca97b0a24a5dc7bd10e5053e0a785eb0b2552e622b866ea96f0b6439c806f053d52d604b88c5918a52ce4da8874a96325fc47bc9a911ed52be3a794ad850e52ae3de897a91e726cc47954a9899a13c4a53c097294b24c44d98872a947006400f811c929f26c44a754a189a614eca4fc04509d55276376882f0fd619baa4dc5390ec552663968764a92f092ca08826489c3132c27054959186524e4d98930a9235244a499289054e49e2a49c2bf056649b2a48d26f25320ab4940548f84960982a46c06d0179522e14787b8a9131cb43b15485905e5212a43c885118d52163f3866ea9070ebc37b803904c5520637a85150ea151fe21288cf13662422a3ec807107951ee0a4817ea79b12d49e65479841e128c0c88236a8ef083c25381070471200e40187ff0dd9091610982448bc3178443588ba9d4f3a94723c8471d5920fe41f8e4d1c8e211c725483f907e3aa44258ea6907f213c42a8eae89931a3441f4187905a20f441f87e50e1a1bb20c0c1810022061a263c25100861c541e582df04f503162648451098d030e062800d018551d643a88618016218442f450580f61412453c9b1114d141626a85ff0e761412a39c70b05ae1d9aa38c25307f20b6c150546f8f961c6c3a9400980ba04bc0049294a8db1bdc1304009825e01640049234a8a71354a294009825e016c02a92810e7e512428f8009252517062d785c10cdd51661ff9458a8d70e8c23754698736100aa33c04f0305519642187c91d6524364d9897a89ff05240e3408593262432041c4d509fd002639f84d5025e020c042805528ae141494c85ff00124a82a31c4d304a2014401354618b1619ba4d0c52328a9226e4da889a931f26cc4c7486790ce2682a2fcf651ec619baa2ec96d1259516e4da88c4a8b31f9441144ff8be6149c27f54578a5251563989448a8a717cc2938502a8a316645eb544f8292513602683d1030523362f8882290d321a446640d5842e03524b1c99312c5512e26a84fea893135428054478e6e511639f835aa8731354a1c5443909a21246b9544184d2009aa18c45506bd22dea1888b6a87f15bca1ec86d117950ee3b887b480131c7400454398e7e1402a1bc73d054150d612982a2a86705240e053ab8d0a4eaaa18c9c112dd05ae0bc816b004d05d60b48175004d50be17b835e84571a2c115542d8d0e1722a15c4d50a0950a626a873f0a0950561089414a84f094c39f82a2a84b121c2625423925222164d48884a8431224262541f97ea10e469454138422504a4a0c9c1128122764c9889c931726a44c5541d8fca2022a0dc683091e5066416883ea82f26d449349598e7e0a824aac9c112a9251644c897090db21b44a248e193722382435c86b12b1501e1089406a82b1a3ca09c48704595046496896d1195503e24293eca75b1a3c9d6540d91fe26c445754078d22501a004c00900021bd427087512817249c4da897ca813084c10b811ca80f125411654058e6a1ed2a01c2f706b5500639787628edb1b4440f476b8ed61b443b653ff8dba1b8c3da53fd8da21b4c3da49bda75226f29fdc735103d4fe60459108a7ef121425f53f5887212fa9f9c43527654fc607b822ca7df095412b846ea7db0bdc19853eb8a9e19ba9f4c45506b54f9e41684930f3221029f2c06b017e003c08e53e390da225c09a48ad923e22664dc88ac90df21bc44c53e1887e4a429efc26727bb122c19549df829e091247ec9b911f9135e26b84d90cdd276e4ef89db004d4f6e23f867d274d4f662c485e0a7af0e6c9eac2f7091611ba9e9c20d0cfa087a9e8c48d02de4e8a9e7c22d045212340c153cd842606ac12253cb8e0e1d8a4bbc71309d523c646187bd9366233a3ddc7bb0db61ef2091c101238504860908017024521c643888f090bb21744bb86cea7932714476c99911d94f1e702840f1bb923a64e088e8a78b052401353c38426091a9e0c58b0b9526de4dc89b6a77f24749dec9c1116d4eee4e388bf92ea22fa4dfc9c1137d4ee606b8330a76f114c20153b588664ece24184bea763122c19653af8d9e25ec4d98976a75b084407d93ab892208b29d4c86f11654e9e10680dd044204d49d2c8ad1372224a115c21102e208aa9d1c21104554e863ba84690cdd) (ReplayFast.packedGroup 6 0x520a9fbc4af27ed020e03d8082a8a701eca2954738e6651ca9d5c2112755054610a81508fdf20bc3f7430184aa0c0214fc253053d0a76129829c844f08441134229842208a2117c211045d09f6128827c84f7094413d427784a209da13cc25104f10a6e129829a8eeb20c43ba483d905a20f241dc82d107520e641688388a07135428143a584ae0e922c9c4d90b2509d612882748487084c121424984260922120c213048121064168840a86f01e4a1b49a98e7626a2a38c07928e1509e03e9426a7cf1a349f3552f88c6117420155118346009a4d7c7c10f690cd628a89ae85131c8412695eb05110cbe19784550669542e2929448934b019412695bf2a16544242fc5152a5d1b364be897b136a26cc42f89a500161b3440d55f7807654baafac17d003e03f2a57c2b3295d52de03893d78e6e5122486c52f09aa17c420448cf8e3e233c48694f4916712cc9eb434d9166113c4ba891685430b640378253296e1ce41a68353054157ce1d38182ab8701bc16c956691b3246c46c49318592570a35fc2b70d7d233e12684cd119e24c414484f307be174c0e342a1854257c61fa846ea95b0acc126946f067e52b2ae9c2b32ba5067e3f185db07da067aaf7c735103952be126833f0f9652baa55d4ab0e9d547e069811e935f00eca40940b2a5d228e15b951e833f067c40d89af114557b615b809d2bd752ac3a855e98176579e007811ea86f094c1ff9436abcb1bd4a7a55e390c224caaf0c25307f61cf414e54f98d1e53e2ab3c2532acd541639d9504929b26e44a655d5874e058aa97c4cb0dea54ba456c8ad097953be26695d4a85301f4a1445c38b8653baaefc24d06860a1a271c4cb09c557763798750abb7093414446bf849a1c8435f55d98252025a4acc25312b1575e01681dd013157562eb84f2aba71f543a95539849a54e24acc3f912b15746390954cab9f01dca1555cd8dea1c6c3e5874eab9704bc04b55c98de653d2ab5c7e50e2655aaab3c73d2acd571e41a8eb0a9bf21f4a6f874eab8b537c43e55c38fa21d3aae0d4b3013156fe0a381d3033d56c60fc95b0ab7b52ec049557d8bf655f2a8cc8d90d9e246c4bc550f80f654622d6c5ad0cdd26a626a807b0bfe140a4cbc0652a1d264634385ca911f1cc4280c4d500e21402086c33d0e560934266856b2b7a26444cb89a9123624d4469888f09ea0a2c0ce810cab7b15ac3b787c70f5d26264da8988ab771bfc2ce87fc911326cc44455b993522642ac4c3150df65622adbc8f3071d56d600f8124aa1b0fb42ed950d2aa50e461268390ab6707ecad8c041018156be3d788d91236265aaa7c7092a9d268e46c87fd1236268aaa7c5bd2a9d243e4e0890f089d55a63989568ab5b07742cd8626aa9b0934158954cab571f9440e55958bae5652ad4c7230ad613c2acac4cd056a1cacaca95a787c6554aad2c1fb2b47010405e55a1926226cc4af8626ab3f135439885310a0156761298958ab37206c4d788d8ab3307b406045d18b7e19122e6c5cd0cae1742493c069124d565e242832a92cb051c2cc819f0c4e228c48d896489d7134c2755595aa8213caac9c4f1111b042c4468934ab231a2c114558f88c60d621c8c287072223ce47988ceab1b12b42008453097d562e39982dd2ae314f4ab849ad924a227e4d9889e8d831b0435c86bf87c60a2235ec6bf0d7a1ae42ed952907ce24e44d6881a924f5524aa0809d849a0272314c9270b3226d44b08628ab131dbc3bf5587879a0602ac2c147033d546639884d50a5a5462ac1c6df0dc2009aac0c337023d55fe26683ed2a52554caa0d541127155a63849568aafb17dc337557b936a249ca4f557980ba55224d7c91b135d55de3d18eb2935b25b44d6557584a60a82496c0310b2e527c3fc886790ce24b2ab9c9b3134955c63848768aadf20d475b556d90863acaab5c5c5079a203aa67c24d00b6027639494ce8137026c000809caad3148c3b1556787f60a82ab2c4cb0062138aab1c1ef09fd55863eb872d0f71557e4218d28aa9f134caa7555d8bfa19baaadc899117152cea598926aab300c4a4f5557849a1ca41f68288aaab1c1c407554f809e553aaa9c24d0e560a22a38c73328e1554625d8b72aa9f14e427554bd849a07541f194bd0135553619e8286aa970cdc0925549899a1c9c2ea84f2aa8f260c3a84985930a2362a8fc3e3076651fca8f55458b7a05faaa1d417126555064b688d6aa7724e4a9d874aaa7f1bc43a8553d8e6a209c2f7c6e30f7d17ae2f785eb0cdd54ee4b68982aa730cfc143549f89961bfc2cb84e28c131354292949e8c0f181c32e8608aa6f01f4a1c55358c5e54ce2c58604aa631f9438986ecaa5f1664271552d8e2616eca50497789a625da002c059033e001404c552b87da547a4c2c91b130a1d32a94c7270bb613caa93d4f500ba260ca92c09910f725b443d552383ea01b406044098e7601c42814407880e116c20455218e0e1da2a41c24b2905547e1269510aa3b09341f282b7051252ac3a9551b8212234c446c9a9111954662f98502aa2f004400681c0aa2b00340e15513849a0ad414394bb013154463908065051113f626a84fcaa1f09340a381d107c60a24a86c19f2a172354450c99311415426172854501850f7603b850087b30f7422983d892b301f44ac5507835a1aac30255058be213f2a81c5350e12)) (q (ReplayFast.packedGroup 6 0x5be63ed9502adef0af438083b501265bd64628262ad8f0134b6355f38e0657cab79c2d704f55bc62838762874b1fa41d256ef8e2e0144b3056ed80f20fe4aba56eb809a1c541e8827a98a3255c2ee45218a423142b74c5fd28555b9e37b9690acdf21ecb3747738e3e144c01786f72da50c063b98300adcb00c404c56e38f821d4ab70c14d0b251b8e37186d3101d5b7e37b871b0f9659c4b4856dd8e361d42aecc02b00ae5762b6dc1490792060ab6cc2d312b15b5e2f985212a255b5602884eaada7537c04b56d18bda17a43375653aca6098aaa3c87b2a8d5b3e43d898328dd5b360f0809aad971bd427056c980a2598ab02c04f2c09598e16b9662aa731c94a9c56c785c21c2cb62c3c904f55b0e03e89a0ad831c944d556bd87625af2b5fc07b28a95a8e39896a2ad631c9401581292d615af63808262ad771c0c27056b98a6a1d9a3bac54d0ee95ade1cd8404ad6b01ccac05653aca6058a44ec89d11a95ace38485390ed15ac61a196af812e5ab6a5d8286ad570a943b556a98e665a9e3858768ad4b14fc3b556a38a520f72296c7310a5a1da2b50c7330ed15a7e03c9662ad3b1cfc14f569b80ae56a4a528094accb0f14b32569980de0302a46c1f529195a5e39696958fb61d8ab49c06b02760334ac05691806a0c44a47568f80760ebc131568d8a8a010c1719522ad1701941f195daad1317ccb0156878e2a09eab2ad65512f95a161cd84b3080952c61c794b10ea55a0e32a8604ad031b44a24567f89164fb2b3ec1a702a159ee159833d198559e603681f3018159de171804300de598ab3ac70b04f159ce25793b4ace3516c4be874eaa171cfca85566f93061d4ab36c03d0e0659a41d7966b925e21a413156698b32138aaaec5f92ab9599e030833d0e420e42b32c32504e9598e399870b2cc355d414f827b116609e2594c71704f52c6e5bd8b1b03262ca2b2fc0450a6e02fab2ec71704f1596ea7785d72b41578e0a380c90066578ab2cc06d03e602eaaf1c4cd2bc653bab2bc04304e95956a2d8262ab3f01c4acf5653913a2322670c40d080e0f8c67056518b7e060ab27c16f091a1a3c9d1564d8e9e592e4be941709c157ce01e84e304c61654af956498e420ae414355d780b60ae4aeb56218f7a5604aa9801f2c41560639580690f7a5604143551d86aa1ce4a1a45b986aa54722d6c5b90b5953be03394eea8b31cf4a2c5647885e12fab22c4ad0981590e472887e911b018cad48341111959061cd83d2ac7f206c48b8980ac7b176440d563b92fa1d2ab1cd40b0e9558de25884c4ac6b165432054238df6032401b831501c2508c27056338b8e060ab18c72d0e0a1f5c3b2562f8d1e5842b16c683107158ae22a822c8d7f019435f5629879a171a314c6291245589e39b942aac4b1bd43a8562392f653d24ccc771133158861ef81c6ac3f1bfc271561dabb65504279561b832a13ca628c5bd09d52eae5d58cf903263142b0cc6f52935585e19e8286ac2b114420556138e5e1da2b08c4872745583e2588240ac1b369c0ce8d84ac170b7403780beac131cbcad55527aa4e4be497082b325d9550e34782288eab550c27947538eaa1ae43a956078d52090ab02c5c512ed580e038944aaa1b01c4a8656018a9e0352803d005200e19baaffc463081557f643288d6abf71c7c27855f980c20cf43908286abef1bd43a755ed92f61d32ae9d5412aa554a6a9494c8aba31bcc3aa40e381c6009aad3d3fd291156569ff95eeab131aa49e1557f8e5a50eaaa6c3df104d54c63428228aa5324ec46c8286aa4f549c97982af25c9549e15b82c925bd547639c829e8017227400555138e7e140aa86c7310a0525960e98964a9af1cf4a6b410d80c20432496c51712595406390951ca97b016ca8954af8a26549aa56c2b529794f3e10893cea74f11f49d3549b8e4252ba498c6f1126151f639094aca8db1c84ae953f18e4257b29d0c0692a191af603386bc938301a4aca49b990624e824dac50f2b9126ce02b95d093631f1cac449ab80b65532360c0650d8126662699530932701a4abf4979899a54a24bac0692b4d25ce25c950092db092ca36496b905a51f24b4c7092935087e106821e8467083c1194239841e08e24b3c68f27e120de414883684bf092c12f42658496099212ec24b04b9098e1258262844308341104223841a088a10dc20d04350876106821c89bb132c26e44df8996137a272c4cb09c908ee107823a846f083c11b4235841e08d2145c24d05150a0e126828289e713342794287849a0a1a142c24d05092116415884489eb133427a49238a2a57da460c923118122d649188b4928f25d44b9491b92ea251a43ec91b10f921964b68864927325b449c488792da221a065c999019524fe4cc893e91bb266446e48979332225a47fc9b111fd236e4d888da922726e448948639372218a48ac9c1122924164e08904922f264c4d54883936a220a42dc9b310b51b3e4bc86ce8ca725ac329491592ce194a489c9690ca5113e48b844e9223244c227487f922a113a431c911089d032e43f80ca8017218c005485b90b6002a432c865001556461089590ab7f1cdc27e55a980c656a2a84c1ff2a11554e03495528813135420455798a2255e21eec4d507b953c612894f084c31bf4130414f89b2053aa64c0692991132641684c8a8ef1a8ca3b54838586) (q (ReplayFast.packedGroup 6 0x412c3ed96b8ad2b19b410a865b042e5a5284acf0d1dfa3c2c19e831314c53d7e10a821721293bb6776866d042a196c10b8f5f06260c547859695a8c615a2aa5c21704260494a048337024e5aba7afc66d0cb63d7c2b4509584f2094436b80269ebf115c23483312fca085410b84d328c6009c84a8f5ea16342c415382bd1da142c67fe82b11d99425629a853705d6291483fd07f057e0acc7fe507fa0160a9c8124f5f88ae11a41988217042a134c01394631dda5f9422f90b12a96291483f8f0d1ebe0bac7c697d7212a3bf2aa5c6e10db20a9415f82a72e1a4092858c217042a518c7e45095867a298a83fc217042a134c0138a45042628b453586e70dc2518c22f86fd04c2231ca2d898b12fa3d7c1758f8d2fae1ee453187c1020e1dfc7ad90298d861d327c6c13f28113d7e37086d92d293bb622b846906625f9410a82171e5240a4776802704a21b64370900d06220a9c5228f8d20fe430c84a954b1ebe2344a2d96e72d2a42c2aa5c2510a6a14dc17550c3a892149429182ea9f1b19b432d84db0ad13d7e10b82130e5601a47af4eed88ae11a419897e520523ca410b821309a6135483f9095006e1cac0348eed201a0c4438182a7291e430c4614eeda052135484a80690e56134c83f80370dae085c109827904fa0a947c690b105c63bb4097850d012e21cc861c7bd1ebf585c143954b1ebd3e36152902909aa4254269907f006e142c37a8f8d21865f9ea2e84e0a18701a439582170426235cafc82871ebe0cdc09f811a9f1b134c83f84d5212a142c3a182a5205201a401b8eed05de04bc1e483cb012e3e348618875282e587abf2c66d042a196c10b8253004e134c2b457e3857e59c44b657e1a8b625f43a64a63842a085c5318a61004d5f7e1898f0aafbb049ca04409b842e084c04d83eb024e047477e55a1832608d24b5c689091e25aaaa4c5d52b425522b77c73f00fa5bbabedc3cb04ed5f66146843105dd136626c84d50c055f5e12a825306b15f5634580d3019a19bc22c822cafa719dcba257d1a80e011cbcf57cf836e06f401357cd8b1618b42e457cb87a20d82be4c2fd06bd201640088050dd95f1e1bd808b02715f1625a86ab037e0912be1c6dd0da2203abe0c6772f715efe25a81ab0481256e2b7886d12b55ef635581ad04895eee25a81bb0481111e1bd808f02710c86389960509d603dc117431d8642111c18e57b988fa037411057b7851a0d72bdac49510795ece2c486130b455d2e348974aaf3f1a44bcf57af88e60d9cbd752e7a24a4c3415c92e686c31c5413e416f8d2205ba1aec36108ba0d72bd8c1712b215ebe17a831eaf5b0bbcbd282e6af570a342034e638b2e398abd4c4b3051a54bc1ad57a783620822bd2c70b04f95e8e34293d082df05bcbcf57a181e2501abcfc49527455e7624a94070ac61322bcdc7ab068d5e660788228af2f1a0ca0c57958fee0eeabc9c4af27e95e46243912eaf1f1224897578d891250629ddc6a5095620649dd578b80ea0a6abc4c71104f121c61a388710ae15e1e08391ec8fd71fac2c9578587f201e4a19578389065cf29ddc19d108a4eec11d5781aefa0d1abbfc71104ed5df645f88eeaef7120c897572f8cfe5cbabbcc44d07715dde146835a8447239c9d48222aeeb09dcbb9c7150e222102bb8c0f128295dbe17a836b063d5d2e24a94188f171e2c2aa974aaedb125411548e391fe238abb5c29729cd1e163c687850dd95da621684beaec3124cbb040e581de0392bb3c7330ec503960728026aecb0e6c1eb470f8e1e13aabb1c90711755d863419750aebf1ce414e495380ea0d7a45ac8b512a55d76195871104f55d6e13383d4aeb31214b9e57578b16180a1f8c28107e15d5635386310d6d5d4e03a8026aea31e44a0c572d85be5cb2a1ed43d0ae14f3635493cc923320ac40c839712315d3e244973cae6b12dcb9a574d8e7613f2ba5d485101d5d26351819d09de50fc11d574790323a7aba2c159043d5d0e25f974188ba0cb2b9fc17b2745246648c8844ae7b12bc262573b8b5619bab9cc6852c215cde0ca83f2ae5f1a9cb975735822a5622b99c67f0d6d5cc621c80c4ae5f18ac35b4949a7fa1cb43b3487190e22522b96c04301815cae39d8500ae531c5413b53b3895a109c9d95727a81a0ef2b92c04d04e95c8e1468358ae4321b42b756518e1609daa09c6852825591e342822ca49f01eca25512f895a591a880c897117943f6927910100d2019c87e5101a49e44bc0329100a49f016402d805d249d529602d85110e560264a5284f2963b1c0cb484b13963a2c5c0838b12aa1b1c2c43fc04304f1152e298950c87d7015c0968092861f076cb4788c5013508960a481f1008e59420cdc047030a0844112866e8197092c266887510e6516c3de9493291e554c27884f3061e0c141f583e9033621fc430854b01954f1603993c4ae3f1cac14354b5ad2204bca5a571d90f6026ab8dc0752a395c662df944cab6b01ccada81caae2f00bc09794b52dcd5c56a8e8355037e0492b89c1e100130264004809aae2301dc9eb570f8e5a1c2cb86c7db0ecd570601881e12b82527ab0fc59d2c3d58762e983df2c395c2ea0b970980625b2a2dcc0750b715c1e43d89832e0b1c843a857038e425202b80c487097d5bfe5f696fd97e6211c5fa56fb805a145cb34425d875e0972b6ac7172da9) (ReplayFast.packedGroup 6 0x324095856b1119561e0319592a0630afcb73405380a640c47ee50c982aa151c81ac737287540c62ae815492b31f543a940539fa6014c0aa44db89b61ce439a903489b7432439e902c866b01742794053866a0b2c029887510f6505c4c1875330065202029c335059600c4b8986f500a6505c4be87532b9a5204bfb94f50f821c6439084db12b23c7484c909f203a57641fd971b1ea5256630686630cd2085ca158959206a18148648f352e2a57647b349598a0a50ec79697fb1f79136ea1d906a80a70b2c01886f509b6248c271949f0b2a3f64c04812f0012025c0e6805300b6084481895871ee9014ec04812f012e017400481d7039a085410b825312b20b4cc028f8300a6601ac02c21104266012c04c2111dfe3cc41e68181039a07bc04c80591e0525661088213025e002404b81cd03ae01744ac9805af0a06041e68fc092b33e0c4ac8f6aa9630854108804d02fd0cd6b8986f51d723b6401b8335054a0afc1598ecd1da252c4491949f1d825bac77a54b1aace3be438e860d0cc619a44929417292625f43a587cb1de21ce4b768ec50c0a53bca158ee0866b0cd438c871b0e3a1c847788ef91da20fecab394352e360b4c19b8ebd1d9a04ac18896e72962232ca2e9802866b00dc37a821504221d4419a897d1d82505ca2d84e3293e2c742ca8ef51d9a0f340268184ae271bd410a821105925c4c3a8833512fa260ca0b945b10f6601475c8ec1006e2c74271949f1d9a165477a804d07a20612b89c2c90e321c6cc04887512fa5c4c3a989af8ee226bac04c7210e3e0b2410a8217282e516c49198030ea6260c43d98051d723b847688ec1163a094c766804d300f1354013580580620784004809aae273bc479680312e25600e38d87190dea1f04c00943b1de1600601884e0afff1dc4a5f57fd855a3ffab14c2150422196c334817f2c5205f2bfdc1d700115fe610a82130be6070abfbc71d0ea15fd6137832aafe7017402d8059208640444ac8fa4a9cb0a9416682c520725b147ff46e9842a085c37494e4afe30ed454857ed80ba0b04bf657ef856a5fb60f08098afd71f743b15583842a085cac1492d8dfe24b2bf3c7dd2d495f963ee876aadf3212c6fc56a18e1214e4b5056d38f861d32b4ac8c50125537eb7c826082ab3f4c0aa8fec945b149c9eb496980b2073c04948f9819204ac0704155945a05544b48ec891eb3f842858fe882ab3c1c47c8a2d005204bcb4a88f500ba055484a8f5b209e0cdc1aa902505621cac143954b11a21434a2d907b04c20144805509580ba1f4437882cb0a261c7cb69415580ba133409783150052032484a94df20f60144027900b1f12092c15e82611186231c465885b110a21ec06f81550125537e097850d284542563e886f10596144c38f94df2bb123d601497e5025e0c5484887d105965f9c43a88d111ea0e3c19b9095009e3e0c8278f532bf20fac80e81cf03b61ce4a1a8faf20bf0fe482f57e78de219b410a86630cb619a410b941728b60984803946320e6146427057e58cda196c39b94490a3e15a2beec7d11fd159beb3795d8adf3232c43d8008ad731cb4b7c569591f21cb4336865b0fb6540c2b4500189c252cc04b49b9842e084c1aa812491f3196c3368a2d0cc619a44dc846908be5ae41ad88f9054a5a5415e82cb058e40042b456afafce2632800c013002a1194334805120165f74800569591f20a94234845f2d720d6c32d86630cda19a44dc8a2d0026005423296af212a136cb4a82bf05763ba476c97dd8e661c24ab386ed0fde14d4a9050958cda196c2b449698cda196c84a48f988d2117cb5c835f066e28b410b821311f25f9401489690f8e5f7475c804500863c645318f0b0df60e3ca4797e9a8b623d2beec7c7062a0e3c47a898928b626c41309695ad2a01440228eccad2b3b74021900292d319b432d90951de123e6234845f2d720d6c1af8337145a00a4b4a8a6311f21bf4a4788c711ee5f741c787c10fa21f1c85a8f2d0e665a8c84c805d296a144428690a912d2420abeec46908be5f741af57e5824e04724cac939132923e6014866d0cc6196c3348a631e16403c09787c72fca0e3c47a88f9131221ec4d89003009e3dccbf580090126141c02e97e8afd7085410981cd03b6073c8008f9f07f20702b5cd6952d723f22bf4c3dd200d5f9638c873f0e664014805805d0de2144cb6957dfab8a025ab5cd6af2d2a5ae415290b1057a0afc14f87331dd15ae6b5c96951fde298c3e38261118e23dc80682170426049479f56b9ad5e28b4b4a8fef14c63ae43b787c71e161bf401482bd291e231c4c5877eab0b01640e79584ad5f196c3368a2d212b01142b4500d868204ac1c74f298e660a7a776c5f1080928b6b4a8a2c94c74034bef8f28945b3bb4516845708d20cc4336821508be196c10b856909a6009c129835b209e430c531900d212a3ca2806c311062a4032861d0c306820cf481650c38cda198c32d86691e8a0cfca2f504f842e084c0924eed945a115c23483310cda085422f865b042e084c8278f1120a63ffc18b856909a6009c129835b2022298c1a181251e9128b622b8469066219b410a865b042e084c776904f1e225a547ff83170ad2134c01382530dc228b480896af054a430c130904311861cac03487bd050e0cdc0928a6b020e3d22b57c25320221b8436c8a45055a)))) (q (q (ReplayFast.packedGroup 6 0x1f7433686630cb619a453c87190e661cc486194b113aa0ac47668cd1199633143cf945e94f3521c7e981252e2611a44dc845f06be085c10a845716d60caca318ed904a205543ee87050422196c33494a713aa0a7c8618a79004e09bc02685c929620ac402d8bfd197a025c663887302c21ef47c896c11e7152c6786902d203a22347a24a79a186292c53c82b1205a40742b58f4493ab26e40928fd32e2611a422f835f042e085422b8b6b0656094413482d7004e430c4ea54a784a2085410b84d50a52009c1348766a90f05543ee85070ed6515e0aa87dd08ae11a45b5832b13723f4c092947321865c4c22f835f04a2085410b8269004e27560a189d49db300ac0188f18824b115c2348b6b065605543ee870513720492366c7331db1049610b846908be084c09286cd06b534c62cc954896d705547e9855d16d65c544dc81550aba2dac69887dd0e0a11a422f94572ece0d6aa3acfdd0a1a3f82a2bd45708ae117c2625457a09e05543ee8fd302863642698c1550fba3f4c234845f0af234c41af971328ae36466c88b4d168e0dac5b84b4d86ce0dd45a64d91968a36445ae54579fa65c4c234845f06be115c5af90c30e660a7c16d84be9b230e045a94d2f9a5e367c1c08d90a8133c2c8079005025e1c8ca544ed985b61d92766c0571356235c43d945728ea025a5b5cfd3137205545b58eb89b6b521c0704d318af250225b5cedd1de21f74382846908be196c3348b6b0d9a3b441ad833f1d9a0b84bed96c71dea3b042e7859d1a6236d41be8cc69d9b1c143ee86cd1da20cfc76c845708be13043e684bb1b2d1b3639986cc96d73bc43ee87051d9a2dac76687190e661cc476890b11dc20cfc0348b1d11e20a1a5b5d4a716d62c72a53c703006e232ca2e96f109c151d6a3a85110a1a41daa3ad0730a2e4232a22c02f00563c2a864c2bd16393e0e02697ca9373014c4dc8fe89d8b0174a53957896d70a943b24a898e5a1ed2542c7d9287526e60aa89598fb255fa366c2d70ec9014e0aa80530d9a157428393d712b2146c28c85132d9d2566770850b1db91b3602985071fa6055436689590a32144cc0189b91fde026c165855d0f96400c7a783112dce5fa480649b9859619b4331865b0cd2401c84c86f72dce1f2c38d97e092b31b347e98eb91de23b343e5871b0dee0afcbf096e68d9b014c2838fd308d2085422f821728c6256475c8ef11dba1f2c38d850b0a2a3b84772809b1d7a0d7c36682a505665a7476846cd842e085412884d5004e013476080c928c63b7401b86f509965414041944b28923be476285d30e7e017c0a38ed10e9a0fb43664959842e0854a3182510a0e3f4c234845f0a360b2c28c851320ee3c648419073005604bc26a8027009a3dfc04d835f1e9e032402b834109aa541404190891f56210c4b4814715122a14a3a409b88d2117c10b8213024a51141ee40539fa6085410b80531d920b2c04d9463137200ac097895916d63e0c02e809710f6260c8645435ab9a56a47a750c99fde57347ee4b6b92b23b247e9805305963f94234845f042e084c2938b6b28921cfc1ad905f824a050a7c1c12f0056085c10a94630596084c84c90732b9a1bd44be8983282e21ec2718009012e16540e6805b00b252c480e8faf1f0607040ed905e92b3014c04d89591d923f4c4dc812f00560554a1a82cb219228b4a1d87190e72407402d954b012e3d4c43987bd1365432602994350136256410b821528c61d0c84690c927ad5b7e39b87b4ad9f41dc516907292b33b247e98053013626e4097802b0596017404b887b130625624dcc217042a518c7e98f211e325b3c4dc8f2cad9f3f4c0aa87cb2dbe5b3a4dcc031145a5b7cbfc8f1c81373f4c764805302aa026c3e589b91e423c2c796802f145a3c74b6f97f93007157478c57f980ba0b2ca8ec097287321d4a0b96ca93733f4c04d87cb1d920b2c02989b92a3a0174b8b8fc893733f4c4dc8a2d1fdd026ea1a8fd31d920b2c029874302aa026c015812f2ff25474a1c89b993724022a1cc52719fa50e417557f98e3e01743b9809710f6260cafb855d2005026e7e982cb1e423c2c37b802f01365fecb6fc12728125c4a04dcfd3059628b47968b6b0e36049c3a795c50135547616587430cda198c32d8669200e5c5cb6f805b00ae016484c901d1ea63ebc2dc951d2fbf0fe417849b985965c5cb6f805b00ae42a481089b91ead026e04d8097039a0164bfc56cf85965b3c26a8215042e09443889463004e3c64014804d1dfe5f7c04d8969039a5fe6bfc8f02afbf21d443d94171306587cae695f71e623cb438e87210ee23cd478687e5297d5b3e10a82171e3a5fec38f805d28c63c6401897df2bed50d67648fd3286a5b3cb8ac12f1e0d5b3e0aa87d90f823f4c165866d0cc6196c33497152ff65b3c80396df21315b3e01587c1059601743b980972d9e403abfdcf0b1e3a1dce02e8772ae2b05543ec8fd30596085410b94632e2a3c647968f1d0062573402e97deae2b085c10a94630f820b2cbfd908321321c7cb8a57fb842e0854a3187c105961c6c7ee9715805657dc4c1887b012e01747f054359fa63b2416580531fca05543ec857f16d750242938fd308d2115c22f846506be5c4c59c8b5521861cfca1a951328a617c420282d3085a0cac5b5836716915c4e096812f1df9564e034949a911b) (ReplayFast.packedGroup 6 0x5bb47cf8fa5057e3eda7afc3291ebd58a633186690a6215143004bdf97be578e006907f807e014a804c7650f2603f26d3c5db1b4d400e83f904b2ffa40427bac7350f713dce29e87930ed52f7e5ef814100a6028c03782a52fca34ba5efc55d03120a94331865b0cd2030c05d85070a82150c295805500d601bc30196290b923dd47b9871104f20ca4801907b1f1242445ef90a2a007093439082b31e923c4482390432bc63de27b9c6690cb6172433181890c063dcc80197eb17be402415690a2afd742441569004a007400c156907a9ee73e241568f729eeb19a432d85c90cc606243019021203a40647ba8bdf8bae16640e98bdeafd30cdcbf4500180ba00c480056538e020ed4b2957e98f7a0a1abe5c2e10a595c56158833d03aa0f8c1f594bb05055c4e06e8a60ade323c4a4756e7828200fc05f56cf842a085c129807d004d5a76385852cad2b0aac04b4ec1842a085c76046c78792172a0cbc24d11121ef4143828302121b1c0cb885aace318ec31884fcab7b560ca2455b78d4a08e2ab0c1270241298e53183171ffd552e37882b90e9d55165c68ef1973221445b94caf995e1f6477854a7a1323ef4816815521513bc6234845f00a601d41ad806b1d9201dc10987dd1552515ca538cc31de23f4aa53c5830241515e7f485190a2641ce2ae9072a0ef412c2899042995f1f64234845f0fba014c04d835f195e41dc79f9457028615740388ebca8af014c04d94a71d92515c7f454a78aba01c406181ff10bd515e28c9457290f157481f545785962ccc1a08fee995f117c234835f0b02160c6578fef1e7e515c1a08fd2a8af2d6c4288b62a0ef11a422f835f1fa63cfc7838fef1fd259ec4468fcb202a3f82832c5190a3641da80ac07d2d393b4630c81931f6534be7e98fe905663f2a657c213164e2d4c5b681071e7d2b0e10a82112a892aa6554901105964092554c2b10572412a547d7fb1e4929a644188f89493312c0838cb0948f0b1c80a4a03867e56dca9c49db88020abc1f18cbe8017002c0b149d98aba0cc24e7d40b2bb9272e3828766938315ac6d346e98a2227020aac1d70bae5292058c7dd0ec9026e0298fd31e0e04ac0978f3f00d63b22029c09b00a63f4c783812b139d026e0aa80530aba026c37480b701623f4c234821508ae085c4e5802704a20cac76889d29397014c374852b02aa157404d80b9016e150c28382a51fa6272c7838fdd1fd23f8437a8a47054a115c22f82d505be3f2c25f8fd900d2276420b82888dd30554029855d013611a422b845f14920cac135826904ce1e2412882e305be560c37486ed09aa29a425f8ebd042a085c4ed8a8f15523f64059841d140529a60aa80530aba026c22b846914920cac134958304d6094437487890dda135416f82e30f263f4c22f84bf1d7a2b0c1c58aa894930554029855d01363f4c10a845f042e2924128871100860b54171827d004e135465793b51d7a2aa41bf8a68995f13542ae8215042e32bc75e89da995f11a422f813f0afe3cfc1ac93b51d7a3f2c19e8d2e94ab1c14bf54a4982aa15747ee8fd300a605542ae809b054a3c1c01b8fc906222c74463888511f2273a523cfc91fba284e01e870320ca2c724e7cf8d1e7d23d625f8d9090bf23d442f850b0a2a423247ad07320f6143c83b485fa94e424204dd48728ae014c7e9846908ae026c1288253065641fc5228ecd10be0c447c682531e1a117cbeb8efd067a292242fc21114221b841288f0b01ba273c2bc94492a96295204dca4708ae11a40298a1300860cac0208029290e515c7e995611e0e3f747b783112062231c46588f728ba217c7f28541195e23d49eb809b1fde3cfc3e5900caac3010c7e44a4780a6284c02194871fa60afc7e44a13a90e014c7e98215042e009c50982c9057e0accab080bb0dae291aab0d4871fa6085c10a802714261b5c02985792ac155fe2cb8ae8aac30acc15f82c9148e0302aa5c50b2009291eac18fc91f963f6413d842b2ae9284e36b84d528ae284c13d8a4713a215e452b8ebd91ea3f72523c0531fa6117c09380bf017615dc52c838b1d79284e1088a1309aa521c7e9846908ae0cac5238ecd1df2142c52b8f0701ba15e44e854a78a12428aa43cfe928af014c0aa87dd20d7150c3b55065a8221382827d0310dee59c27afc0431ebd3e46792831120153b367668f189e733f2415d8fd89da33b447834ef98cda198c32d86691e3a0c448034ef19f960cfc7f74ee59eb60cf48124ee18ee2558276ec215042e134c02280269da30c447e44ecd8622400a760c2510086009a75ed3f314a5291e10a8217148a291c0134eb9ad2a09726d9c7050fae5222663c7330ec932f6807906b2d8e3e425fed6130c092dae04b94bb2a7129e602d95bd2a7104960a18b3280a7014c0928fe893ab0854108804d079207f40be49b9858e4192092c9b91fa60554234845708be1c143ee8b6b0656049475c8ef113aa529c770876505ae0d6cb78888d209e3af24eacef1042e0854a31846908be1ccc398872f2b063b441ad8269009a0cfcb528ec11df23b8476e86630cb619a477286010b9216642ea8db2824b115c2348b6b065605543ee870513723f4c22f812506be521c4ea853f28ae51cc3b390c30e62330c15894b093ab521c7e981252e2611a44dc845f06be085c10a845716d60caca318ed902aa)) (q (ReplayFast.packedGroup 6 0x52c43ec87ba824b014c02a809b02163fb48258f251eb600ac547809710e61ef40928fb700f240940ccc72b135504967f6904b1eb63c940298a8f111a42d404d81250fde02040c4807f0e72066419b84f083333fb40068a8f111a42d439c877100aa1c440cc830304f21f64a4541999fda00ac085809710ee23dc4d7838e824b1fbc02980550136042c7f6846908be084ca60944528ae025c43a887328b6524c4cc84cd024a0cdc1ac829700f20a3c42d904b20163c947ad8fb7049652d418880c910c21ae4625819909e5216e266809b00a601540859445012e21cc44494930e3e13cc4e08f431e163e7c064810903320674527885a9383026c02980550216025c43994930e3e13cc266888910ea092c4e08f491e223e940648861033204224e0c6f702163fb4b8b90013005266684890431df225b4802412580a6049404082eb052a026c02a810b288a3fb43f79457012e21cca49899914922cfc3b989c12e2e1f2c7964a499fda13c63b884f09333014c04082eb052a01e404d8055021651147f687ef28ae025c439949310ea516c00d904b20163c947ad8fb7163a52d4446897920f61c0485a90bd133242e24dcc51920e50496a2294c10fde026c0858fed042626e44e08125151e3be47a98a4919552a3e289850d0aba41ea092c10b01361fbca2289b9138219b433180812982014c02a865b0cd2025c4399493155204945478b3f200d2a3e04d805300aa511404b887528b6270454787a306d625b485a4a8fa982014c02a809b04262a3cb8b831114923d6a59fcf432b52403a554d44519623314a04831106d62a3a4e0d07720863d2482590530e3615aca5449b98fde511402980550136042c7f6855d137241dc825951d207d26e60408fed0fb2026c08581252982026c040814316620dac59f47ef8102014c03e87ef05d6117c03b846906b201540858fed0a6215744dc90251ffa404478689c1203126e602980551372414c85a900f1e5a420c4e0c5192e2d26e6a2294c100a6015404d89b311ae21ec04b89c1068632ac4dc8ecd0a323e424dcd04b0a3240fa4d9c7252a720a1c1a18f488fdf117c029807708d201f41ac807b00aa026c040810b1fda1fbc17785310aba26cc829903f20223d248258f110a325ac24d9c10b137226cc7b18f5b1e8a58647a749b392a621cc43d87bd130627544d996c121692756812902d2b9a40624dcc10b1fda157476c89c11372146483290191f5627544d98f7f11ae21ec4b449b993823b647928fb7204a3b9483d80c90a2e26e24e0cf5b0a323d3a4dcc197214621cc4ea89691f11254eaec8f068fdf254c8258f1100a601dc7a4807d202201540858fed13725ac43f7905293731464a43495380a6117c03b846900fa0d6404d808102161fbc86181248fdf117c029807708d201f41ac8fed0a631dc439b84f18fb21ee2085cfed054a27042988aa90fde2594029807d054a270429887ef12ca014c4dc8aa900ea01e4234866308be19a427882cb21223edc7ad8caf0216254c1af90b50c1642f41a08da6995f42442b58a69216913c64e0853115520a943f7896500a601d403c90431e9213c42b5905314d31ce454247ef8fde412c1628ffe8fdf0b2c15e900a8a6314c4764410b8ee2270415284650cd22aa439c89b92dda13c416582bd21223d6c805805d025a1c444b280531e4a0074006802b019252fc13d827907960c0c3f795e1066e042c534888a89e327044dc82a520ee3e94821904b2fe60b1438f8fff09e21c444b2893b00a6026c788887d001a00ac04a94e5039e3de24dcc9b9059a0b2c81c49b99372412a523d4b120212706704873308be115c2628531054a27044b28ec9148e026c657876b0aea15e4aa24a479d82291c8084ec185620ad481c4e0993820a944b28053001a59d438287930ec925960248964938314c470482a51381254e234845f2bc2254cab34e09a16240447ff82ab1da934c62ea88431d4534be3e48e909587013c5614bfd90ce56ea5efc1ed01752596388832904f114c64b28fcb00de14c41528fd300a63d7c79c49658a623f641578fd28a630a94331866917be07340fc81ff03e6382429882532ace3b7430289c112ca544c42f8f991fc23f947b78fdd1fee019c698496584a63b740f981ff03f2085410b8507015e560c013957509aa0f7c7cc8fe11ede019c7ee8fe50bae25924e0c70501631ccc058453197be07cc0ff82a50cc619a44e08d2f0e0a14c45fe854a9a5f38244e084d51d82400a4e0ce091f1a27024e5c13b00a527067048bdf054a34bc4e080b5015e560c3828211042e402402949c18e0a07cc331866903fe180c234845f08ca584c2058f6b0156560c4e587d706b227027b5d07f017d38265ef81f303fe0a94053806b00de01c469786630cd2180c234845f08ca1c14b18961306c6102c4e0c9c11f9638247a9909f213242341a183ed0bb2361a704cfef042636947ab8f670bae0fb46c38e090f5638626d2c3430ad6583463349c18cc611a422f83630cd2180c7d98f3b1f423ebc7de8fc50baa0d0c4e04bdf854a11a422f865b0cd22f7cb14806b00de01c403683591f423e9479d8faf05660a9c19e8fb71f3e58c4a8696c7098e3ef47b98f6b1f82173c2b58fab0b3a3692b14cbdf054a08541098053007e0304ac18f5f2fca3e640e181c107fa58a2bf2c2a52006) (q (ReplayFast.packedGroup 6 0x1dbc3d6495b8d4650fc11a43a58d3616244ad85de8297052c1d24a5580b65922527c6f52c725562524c52b2dcd291e388832704f1272ea0b945b2be526e629e888e936700f438184e2933301b40a481ed038d21de43b899905960ae48ee4999a3d20ac48f04877a1ba437c15990e490bf064c0ca8c7a884733341b98cf0824b085410b887682170ed413140a9a9560a1a051c3e30511026e03981ca80ff01fc04d8ec8814310e4173409b8136028403589ca81433fb421180a1133201c42ae8fdd1fca14247f040a18136108c0858fed133211a4331845f0cd2084c03880a300de01b4050809f06b2180c6618bab0249026e7f689990136108c0858fed0cc619a4038806f0152029c035806d0c0626e422f846906b2084c5998b1516462cec0c9812594923e9204dc4231fda198c334812500a6026c038806d0c0626cc52390431f4a411c42f85d716f5291e0858423024a014c04d845f00de11a40358359148e26cc03886630cd201b43018fed0426217c5248b39014a2c6a524cfa1067a3cea42fc55d10bd291e03886630cd201b4301821316aa2ccc5ac8b25014a3b4458b49b3824a014c03886630cd2108c036860308be01bc234806b06b2026c0858fed1b6626cc8618a4705c62cca4d9c45f00de11a4035835900e2410c8088a491365291e029807100d6117c037846906b2026c8618a8516aa2d645ab84ef1df126ae381803d1355108e527842300e214bcaf195bc91eb02f405f81ff05d1108e03f8ec9148e23d42118fed08d2117c2ae85631372014c037806b06b22a3c52a8fd2951f01ac79f4a5580de3af47e5967b067a02845aa4a4788463fa24d7c069135d26aeb0f83b52cd523d62a08a4e884701fc21185451d91108e7f6870508465d9c2118fed0e0a52242118fed0e0a01fc085846908be0d6c52389ab149e01ac861812511ea2954542c09b08d2115c5a28b3305c60caa47ac09b08ae117c181876b01420b9447a4a5581421daa527c07f1d91275601e8703291d26ae7f689ab1fda108c38289d4948f11a422f835b1daa410c8088a491366014c01f89d5ab061d8a4d9d04300d2414c109806b00da3d244d98fa50ad60d0c46b8c67198a24e405284f503262efa211c7dd1fd901fe7f6842300fe1574a3a49b98ac6026a03fc4230a0e3fb403f88898e622952211cfed00fe1c143ee84230e622222211c4231fc121e635c84e088473fb4211855d0ac63b62211cfed0ac6108a364c2d712c919b600e94ca88473fb403f895913aa0174085809b012e21e4042887329261ef443a8053099a3f4c4dc8fed00fe1c1433684690cc6117c32d8669149e0d7c523873300f22a1435c86c90e463cb4a2f8fbd296a032459f886105ae5bcc0a3829d074e32f41ef81d50976108a542c05d012e21cca4994a909e62a147de85d70a7e42a2542c56b1e7614fc2eb8f56949f017404d809710e6524c3de805300ea01cc52484f3149e54e47d0853f0bae4082527c05300ea01cc276853f294d2926391872b205927567f6807f1b660174085809b012e21cc3de8fd30e0a1f744ea9767148f13b452390c32e3d275602e809b012e21cc3de805300ea3fbca9c8fca9383254c0ed9525119526e64d58fec935f1caca9449ab801a26662b1805293270774a28430f8e060c3a4a9c7032d1d2226294876290ef094402480268fdf04b404b44db80620e3eae6824b8dea592a03fc07f024b158c7f6407f82163fb4029809b00aa1fbc03f80750496515c09290111e1a00ac04b887b130615744ea41258216014c03f807504963fb43f79457071e01cc02a809b0e42136c76c802b005a3c4478e8f03024a3cb477f9593295a1bcc78a956b1e61136e390805300aa026c0858fed012e21cc43d87bd1306592426d833f208652a43d1855d2bee40fa26dc05300aa042c04d809710ea3fb42ae970b21050e3e02980550136412c7929025216a00ac5b5424b8fde3fb4a2b807f04963fb43b8805300e601d43f780550136042c1c784db1e3a40747d7802b012e21cc3de96492a560cdc7ba909e89b7042c04d805300aa1fbc03f807500e63fb43b8824b071e3c1c085802b012e21d443987bd29263e647f6877112f2136cb2483371eea5c2c2ae908889b71e747f684db28750e3e8488f25204a3edc015872b1326025c85e88732fd23dd2125c7d91fd904967928f031e1a3cd4289899280ff1fbc03f90911ea6410c0858f1d1fda26e4aec88730f7a57e480e8a691e3a3d4c7f6909913721f2c085966e80ff3fb43f7805300aa026c08581250a261c7c03f824b0056025ca54887310f6524c4c188771e920e3c7b1855d28690e3e03c8f3b0f3a0e3a43bc05300f23fb42b5838f14d23ef242dc7390fb21ed21c7c05512f20e3c13f84db1fda15745429082871f042caf2424b8a26042c7f68efd12a621d4a0b855d1db25b2c78c407f9fda01fc2ae8ed880ff117c23483590102014c03f871f0a26015404d810b1fda19b4331865b0cd2084c04b887310f61ef4a49898309e6174c1258f491e8a54e4aa9945f07be1dc40e2838f1ece5b8c7ba438f812e21cc3de8ec5013a3d5c0fb8f4c8497144c38f805300aa026c085809710e6524c27985d30f7a117c2348359010201fc7f682132b52092c82990110ee2554c3ec83df1eea071482c8ec5013a411c0fb90388497042c2898fed2bf2) (ReplayFast.packedGroup 6 0x32246b5561f89624fca98bc2c3262d537ea6f8404a263129c2548c9ca25b44b488e82c32261586662d80dd17f1585e33386590b9134ce699836906de32d2699ccc906f634cab06d4451d5957e64a685a2abe70f34bcf45e18b121a7c2f055d98cf65762af4cbd1183e0f34403920b02b638e2805cd952012402aaf2c4a3195d578e4c5897eabc319ec23a95d982b6087aaebc06b00de0d620d7c1af2ed556f623183c10659552e21980c4877f122c1df954aa877056cbd94c89a8763222372c6df0dca1ed2ac1ce8f02b630ea0dec6ab037a0922a53c0170535322685894a7191212bc7245567aace22ea9e9c7ab23a140260828e30a00712049e94c89a1623924a5384ad096203142198d1b1b7a0dbc80194a7095a031421a8dbd0866346c80480c5086a10cca5384b1095a346c22e81270102560c6448e1cab7716242f055a1820604daac1c48b2a1a5fd405d556b873610021a4c4a91c3a39f41a48e9caacf229c0f454a7a162529c7244c899b7a32241b782812ab201ac8ee555986de0a04895554b864611ba9fcd143106a44fa804d00906de4fe45e65529848a01cc9e15525817654340208226aa3b0aac68d5513a502470c1a1929caa230cfc96d550d807e02eaa82d4f91db60b2477554f99dae40f4166904ca9e340f480982b51dad539601f80bc915304dc44b88a8a9bf1cf403a829ea98301aca6080baa9971cbc40f54c1801e046aa5ccb3b274a04c2a5ac7a31d014f26120806b2bd10d2640c87ab0d420d249e48844a96342c472454ad80da071aa55c03f0655529e24584c4a9170a641ad5489896212fa8f3c06f2ae913d63d184f4a34b469489d812923cd4f66a8b96589f571e347d5468b8c264f621a4c7ab069105ee345817aa90f1a94a3c5475801a0a6a1a4c1050691517e4258eaa9c3f040c3518cae97d32fa46df8c9b1f6e387a9dfd3bf1c3d516647288bca8af1e84bc054519b7a401c64c4783a162123c75693d528891e06456821a8d771e0c35d8780a88b213c752543b891e2aa2a1ac8150f3a2112327cfd9020642321f4d3bd02020fa43278238a8470c7c3bb84c8a81303748c253e39b4e3a3a801d78b200542c68588eaaa7ab1e3c26453bf9a3a0a046df53b980d601cc10151e983ee09128f0c49d1fb1430e0d884f90c0d42f632b86650ad108ce45c8232a1730dfc6b550b584b20f621f4c20f277a23a41f4890ea00f1a9480350b190963ab2854c1a92a21428e03580bea13f4ee409a5043a08636ea07dc0fb044d42665fc8101181942461b9907ea11b4f8c45e508990de239a841c20b040a01b405f507f8242470a83dce7d020a36f283bc4a7047141ce10a839d27a940b608c902ca0cb03747d797af20b3239445850538502346a7ffd3c3019a3ffa825ce9d0c263a3a3bac7610ee9411e24d849d18d1410e0808c96a073035c59d502d822e009a812c167004d277e12289df038d2ff65fe8f30a04351dc253978087d30d141f48232a03b0e141bf8cb4a033382c0818c76a0230dcc1bf8d32a01f20d494f500b9b2a33b41b791c319da36546ff978b20130a041b79280873f0e7c2375007820208e2802c19d0465208e36a86d11045400e8e18c89991236a40818c68a003346c0458be6991304040828c889fff09149e18ffd80e6047a7f7d3bf09793f9600f81c69fc301bc14d4fd982061a8c11c4fcb89ce18e42e64fc5877e11ba0bdc17b045d1dd614680b905dd0bee17d87749f831a7c11c4fbd892203ec1984fb7820206441194f21891a3c827d9c19d0d3e08da7d7c67d2f713eae24582711f4b0bdc1964fa18f621ecc3764f9f89465d227ccc2bd29693e4601c96f69da31a347684b7b895e2dea542c50b1509293e28d8a4e9327145c4c94a79856229e27c6c05b2e293e26390954a9eff0844bea4f7980b65fba7bac5112fd93dce01a94de9edf0afcb8b4f6b8566599a7b3c2d72d3d18a628a86289ec7003ca7c4f5f8de65fda085c70102152d361b98b4c9eb71a7cad04969805a25a27abc12b28453d4e23c9744801300ac0044f4f856e5c0a7a6c48b2eb53d2628d95d684bb00e412e4773858a1dca7a2c03b2cd13d0e0309616914707444514b3b89022cea524c07114913cfe01e96ba9e7701a4b8f4f398e2a5f6a79ac5172ab13cc601d961e9e5b1cdcb744f2583de5e12790c68b2e7d3c762fa94588a43013c2904f198092599278ac07b2dad3c3615995f89e171354a82497980ce25e2783c4b12b11259e2b587c70e460d043b787ae8acb08444b3422b890e08aa1e1c7110ac9052e1e1814a9e071354b674eff80a2597277ec4892f2d3be634897b49dcb0b8ca864edd80fa544a76cc05129e13b46416855d0aa252e4a0c4ecd89625ef2762d77906313b0635486370d6d3af633c815b0902087a704c28d29cd36ce239837f09790c8634783209b4f19ecbdc4cc585221ecca014cbd9e463c8433745e18bc208da658c451065932be11c9101026d002e06480330015312e34f8193046d2eae1c193a696f74fa42604b6b89665c8a5acc1ab096a100259fc35b06be0334ba94b3b8cfa0882592c45d08a22c8e3c9833096371a3c1164aa98f321322547c26705e10f8624c836705ea12f422783e106891596024832904f9155e2ab85650cdd2a1601886f5295e1c7c37a94f5006225f44bd94172926138c30983348f5b))))) (q (q (q (ReplayFast.packedGroup 6 0x113a482c0c5049e37bc2068439085a35ac5f38c3b08fe20a4109820d01ba3ebc45588af120a23fc7568e1d17820e5c48797172dc65cdc1828e8f061a1aac2c591851fae1a1c94d85590cdd5cde74e87832e6d537ebdf81ab29be2d62badd66b1a095d4e14b8358ae930e84237574580925cfe385827a91b7236c44a57238e160cbab8fcdef083e2f9ab8bc1612f295c5623c867b02c2087ab81c04102f93ece2518fb2adef1b4440556f385e60cc2b71c47b2dc63ebab74c05116515b8e0ac96d7915e23fc1db43f3833a1a7c1f99763046d373eb6b8dcf083637fab6bc411082a374ab67d40d0775052e0a5846ead83004400c80baad770cc4196969f80925a1aadbc04d28f5560e024804707a5549670e8ead0f07206474e424f849e1e9c8048782849f093cba78782a9cf1ce43da5409801a05fa9ecc35f06b601d4a6953bf8046005407e50198d4a12ac11b4807891e201c344884087330e64a694c89895656da46fd58317cd1e0e75596692d3e093c3c18127090610d421993bf11be2ed48009108976b12dc80c48dfa77e5a7c21984351912049c68d8be7011644245da88dea77f5a7c2198c8929cd199634385690cca173a80cd525023201b41204c1ba77e010c1e94783a9624ecca58969f086610d42418c89024e35aca7393d90f06442460d952500d640648e14c1b8f0644240938c1b176a50229eccc89086a10cca738c991a362f9c0938191011648d49ec9108ad3f5a7ca5856b186fe3922b4fc24f09065332b47c7cf1ddd59ee77b88351ddd586624c84bcabe7040c73e55e58d46040caf255e9914e22eaa73cd1b06f635aa4ddc77913755306316858b2973139ca16546186f633b29f1c25504a60d6a9e4d76307dd4efe1e9901104f1402e388879a85230a441ae4e4b9032211268cc34b29cd30fe2c5862d0d0e139c2e346db82061b6a119c86304651b6e8468be883771b6c3cd41b5837606d40134be989463f625e0cead094a38721cfc82f073d23a64748cb507063462474c37b071235a21a4c35f06b20c0639c9574849f23a41278301084e10ac1a448e9849e0c0421394b091bf2f348c244378d0e51821ead113220e0ab4882430187aa10dc18083499912093cb478349091e1a349ea883d2c1a57a21eac24f086610d4180848f19125a3c4b583491b7a0f5447488df28122f02474cdbd07aa049c2629109230a12c4b0c81012982470a1eac127176a131488484b127c6237a1a4d5f31df10c06180848329610c061a494b081a30344180434986920f542588c89049e5a3c21a843311d12f065ce808b180523a66de8d6b05ea2f0432a9529278603fc474868f179b2f346b548e9853636f4800812721a2460c0989525277e2244a5c88e9187e59ac73e4bc19ad608b45e08bcd81ba30ea5e0d001024e43447f093c92306596403693bf0022071c35593c301fe52e461d43d599120f546b580dd282a30ea1a4c34929612ed6a86803f002e03f246fcbb5011632d23c1cbcd0116338a1a4c0d70f0612c4127843319125a3c0938dbd1ffe1aac7568e1d1a360a041a447839912093cb47840d07aa10dc3c190472cf611cc6d9891d277a2f045f482f507d2212c64e4783acd2392a21bc24f0f0610dc80543d59912093cb478435086636f46b58be705ea0f5423f88df19315a3e6998433068d59a6756965d90963922b18c5910cdd515e17a913128ae3262b14c15303c9517e45d81e7914e079a5e0cc691b822f04a438d88a8a35144756501187a61c541eb424f9d5a4044a22945f049e12349ea545f9d5a517c808c0c51c9126ee23f831f137620da1a3d011068e3652addc2f52cb9515e0808ead2cd25df480351eb8d3e184cadd507b8202515c803500f917e113a7dbc0d72829078e45d88a703c53aa68f5831723ad326e8038fb71c41237e080913107d2346c448808b02610f568988c9b1d5e3474803810101164404098424f849e30ea1a3c37306d2352a127c20d049e123c1a38c89201e36f4b24962908fa037417a88df07aa0e541cd9665121e20ac3258ea92f7222c4472976f0eee20ea832c68d1079403e1279009891e4f526dfd059063d30aeb2e8c2a849f30ec755824f1b7e322480883472c52403c8324e31882e12f2127c20d19120e9c7188e4b1b2a352c24080dd1f5e40241274e31ac623aaa46fc47d1156237c10d8e3106310f5623e83d507ae09640a9907aac6336f4241820d068e20a4240962901ba0da417a8faf115622c4472831904b20f541ca839b2cca243a85ac2f5063141eeb18821a9c63054c85a4aaf80d602ea412c6ab04911ea641588291d5d0d1e1a38c3a8f4f58347244347868e201c06283a71b7a58a483d80dd08fa08347478da7049f093c75643e1904a0e6600694ec868f0314644967b2d1e38c475680dd08fa08341d3824f1f5e3aaa127c4a910560bd41b488ab116222649d488e9121e225c472891f068e0d141278131063e0c643d487a700b60aac37e802f04c6230c3de95db07320f84557885c9c630314b4781051c623a044258e7ead1f36546dfcdbf10963702b3dcd4b1ada212c6b7566f9c6259ae25481052f3559a67568ea509521e841a356678d5606fc1245665894212a4710565d8f4640829f1d131193230ec17a836908fa0fa445593e287d34ef41f490071c4159261bb83691ad158c682c8318ac53) (ReplayFast.packedGroup 6 0x54c1de81e31202063c0c588dd10ca0b3c16888d70e8a0a2a5dacd6b061623a46de966f28ad241e2438bb52209239e00c818291b71294352819103c7078c11b486f91b60c74473886f2f8d236e3e782d111b65f1a471c25b24dd0c361278def1d4e1e9c244830d061623a464d8e1d072e104461d8bcd1ad611e412d89071d1e1a24bc6883d0eee1fc418e88e30771326e1868c3b179a35ac12d8479091213243bb831d11ce4ea410d8159225e2f9a483c47902c25b5c6d3430b854a5834185422981ee08a2448cbeb0fca5bda19cc73b29390c2e1858e49061a121c9ea83388f530fa445c4339861a121cb9e833887df128c2558e2086731ea4186966f090e31a41279665018a10e46de8be71bde0ce464c820f193622e470e839707d21e4c6b543e985ea11dc4314339890e31a4b3780c5087236f45f3840d2cca0fa46b5824f1bde32647568c9b1176241c45e889711720404107882b1c3a0e5c0c88eab07de11ec43182f30672427a1f4c24f1b7a2f9c6f79665024e0bd41b484771a3e1e743ef82e1193204041f48891026a04847544d1f86d20bd464c81012f02326a64bc7931f7920de23d88368db71b742f7430b9d4e5ac43d3830d281a3be424a8e1b192e12bc260840d08723ab41278def0fe2326475294db1c3a2f9c1cb84ab041e20aca4388b911fa35ac73e84770db6218c18583b8992f386c7568c971b7a347c64c4e1b892a31a26f6d089063d347e68f82f51ad50eee20983ba9b77003c00f8182992f093c6f68e1b072e325a6b4c6ad0cdd325e415824f1ad236ec8218ded192e11dc17a91311912083c80756b1861a3a9c72484952c6d59be2439636abc709a4af156698f3a2ac2b33c49308dd2d66146843116b15926389880eac871f2494c507f81ae5bca488c47920fe5c52481c0210036046a47dc479041a23ec481890f2752192c7a943b782b211e410695fd076e192c48855fd88f20564b6b8f52abc703e4195545189261e64b5d883a87c339241f08e1c95630a342599402861b0c34a288ab1092652c23c1c7831c3951461868aa9156252c29fac6e10dce1ed2558c30d2eb22ac2753cea71d5542c620983b69563346c558940d0619347e1bb8d1e9c971a747254ab195620c347568dbd2c8642c461d8eab1c9219f489884851d4e326480388b911322cec7a980d717ce2c949fa54238eee1fc441b4ab1861a2ac4a06c49315512ac655894b0a7b30574618533babc61dfa84cc25104a60ba283fc1612d9d41ee13480f9065d411e3cf8da8a07706040ad920c9fa312c49fa4ab1861a2ab62588905890a131246fc78f10710c361868d6a87c3103c6f7434f899a57f21a3c499093e3882186cd1b061a30ea18cc40f069d0c36482868d068e0f847e8878f10725ac43f8824f1c920c342068e1d09320d3c48f929b1bde23f423e83972ed6508a186c24f1c3a37bc24c80dd08fa103c6d9903b2676247c18c88e111fa0c347624347849e0d1c6f7439988aa4f621a3c3e1024e24141a388df0d1a12cc14680dd1fa24f543c7845510722dac1ad83990f621ecc8c2918f06fe0c4c5588aad2302200c7c18e3902c245f27e8c3e10f4d237e06e87a7024e1a34259828d049e4f543c7845308aa20e45b5835b0f621ecc7e884312d6246149df95f529da482c009880311bd3f46259828d1c12100c0df95aa889b0ba422682ee9757193c5d58135089219244488893128223842b887c5063d37c60818f5a985705649054beb8fca207a1f0c9052e9e0d1a1d4d40d04350d1e6b583471b790c6606e820d06310d1e5f58c2b068e049c1d4909920fd0ea61a381271faa3f4417a824f01ba46141f091c3020231cc6409047063359a448f8db307520c62615c90509124f546154c69895a5da2615cbeb1be231a46154df1870659246dd4c6997d6093c6348c731bda35f417a8df11a3f129c83d4c699a3e2fac63480dd1b8212ac3278da89a671cc43764d1f85ea2fac8989423117251425f5cd6b187636f4b218beb068e347c69982f52846247c06e847d041a12f418c83a910563ab2699cbeb068e0bd468f942311d634cab21c24f1bdd508e06e88992cd2192cbdc431981ba11f410697b90436192c18c4d33acde39321d5c4b52ccd0c661d783ab2c860c621d4c4770751347e24d84a91c992fae5f58d6a999312c4a10491191fe24425f5cc3b049e03745f58cd7199234cc68f82f5105612a4b3488eb2eb52fae48294231b7a599406e824f06d25de421c8def09120bd423e8beb1056083470e976f17cd5de62449488accb59946c484a51b815dbe0ac8397069a086aa11c905091212c4bb44beb88fa2fac0ac821b11622394a11566988fa083444c88e12cd2218a482c9051d5559a610d83ad875a0c62afec0692bfa3ceaaf9c4ab0d4a12bc146842d2be622fc4e384c108a61154201943506b524164828c3aabe710b425586a5191208dc07f8189187359a45b54c2b97f2303484c82f5185630e2482cd6b120a3ebc64c95f31d595dae18683b8abe722ac9de95f319115d9e1ad84312cd3118c70441e783ce22ba482ceab120a59a2afac0472be95d8e1d08e08869f12646d940d1869e0342482c9051d555cde21680c4ae2f12843d0869d12310ea645588b1121e23941d4444d80860d821d4c44d07520c62b71c04729d92f060d5958c920b241468d444f860a)) (q (ReplayFast.packedGroup 6 0x94426987170dd91be637c859709b95ebe19b87beaa0320c4335882f08da198432c82512a021354ae8871706721bb438c87372f5e24c4bdad46f2c4b157486055d19062574480b905d0e425734afb906d0f825b7aae8c4d5106220bc12895d10dda1c6439b962528de4212af7d0c12b9a4202ae8c7110e2a57bc390902b20661f44ae855ef926257748625501af6a5f4cbf597e9066e5fbcbf295012fda41d2a80c82f00d23f9446b8939298e174cbf687d52a0257bc84557efafd64174bf6c7d52bed5fae38f8721203d5fa63a987c10f755f9680f955920355f4e418882f04a2134c38b86ed0e321cd4be9901712625f6e2ae902aafa75f4cbd789312faa249c2ae9096afab157496c57afa0e25fdc37897aeafa75f4c83190712a5a3d7c83757d392625774bcd952d2f8f157486257b5af6a51bc84d57b58e3e51bc8368931218255642ae9084af5f1574834579b8aba429a4d7c33f135d5e5e7e78fd71e1a3d02bcac6f50de6421abc2c5752da95e06244883caeff01bc16c80beaefb0c4ca475779930a3c32bb7c06f00860b5405f576b8d6a5b42aacc6f50a1653d2113c487044d1dee3e0857b2ab21deabb4c5d50e4e206abb1c7310ed102a639080a8a4db0f5416282b924d9079e0ad81e72bb156ee08395baaeb71aa42588244ae8700c437d84e2a92f1c0ca4b426580721c04132490786260af4483569f87965a7ab6bc63d0b2a1372accd65b0bae1b1431387fd133a2582485c06d00825662484c8c52d791b061f184251212242c3de86c09217242c484899d0f7a5b5a232c46508be10022fdc5fb2e995cee36287fcae3f3d0c47c888511a551fea3f955291e701a419f953911e60e32b8bc06b0179572e01582b12b955a560179694ade7016c1588096a98f1caca6356af806e5abc4d84995932a259ab6bc7fd0d8a5a2ab58c4a702021a64657567d8d0e171aa4bd49709c9502600c9408accb1214ba1565da82213929e0c67f0c564f02aadd0032ab608dab10cf532ab6312ab06c485225d56f624493d4aad71cc427e556788f2087aa6cd4d90a32144c99f4bc1885e2f02aacc8492cb9511642894448eeb10c43ba4f75805e3dd27b1c2111ec540162519004877b10c41de5505890e5222760c67f1d81042e01c810a8d9b1c1c36654fd88f25f4a796c07b1e5953e6234807f0eee115c19840cb80d2032a467c069119d3b160399620967f4f8c59f419788ee3b1202fc05f032d2466252891899c30624670419f80d2067aa6dc4a30956363a803ccab200e4c528d2c47d04412b8622884048c37185430d8ae0873b059c1ce517b893a312a83bc10120ed448e39f86ec91d323a489190d9025e45e2871cbf50c4239ba86ad1a521aa438c097917aa28f451c2859148a9b34d0c286934ea2ab4da4286936ca29f4de48a7915522bd527689e91370a1644e2281c6d10a054356095812d21a905fe0a6817ea7b309449ec54578d2221029bec2b92025292e52594f882f712340bd4a53a2124a6415c92809497541416382cb20cd27465298a4b06e6274297cc33f25f14de69bc937d0a1a4e129ecc255065945562859154a6f3144c28c9378a6af1ddc03f532d849657da1cec59107393c8e8478f231dce429c7de90a4a5f31c941c852e58e1213aa71fc6750ce638fa970c8191c85495623a84731815489e24595bc94a329141bf8a50a263123c4028840a25b0f94672487f8e2221fa1cec39d2cf916de2db973a87b7116c22883daa04b010481280c0a24704b409590d0a23f01c402180bea13f22dc11b4fc58086428a1e2c3c51f894226844911f213e0ab4162912ca23f422416682b72259427e88f82b925c14226844909f05520b04896509fa6460aac8a55089a5f24b9415a9122a0871c4c4044be596662f943078be29c433884721500f8dba164a68fc07300ea55aa598cb311a3d392e1a0833d2519347e8078d1f1c9632b2807cd2d19820dec5a94cab86820cf49964b3199562cc2803c34326ad400636e86d110112c6e0788b1a9fcb0acc79d4fbd805604bc84a4ea79c7a186c7164e4b86ca0da459b4e218c1e38f270dc08f2ab12d1692a913b039e489a599c6170c3a3a2a598cb31168a0de45994cab86fe0dcc1c28caa9b9f023428e4017802e3f92598c36706da2cc268fc36f06ca2d1a64ec49f093a327264dc40d01892f363f8883c976b53f4b92822687eb11bc1fa835895eb064cab34aa98e2a202a4e0c0311381241e04c88c5291d026e03981c2803f007c04d49019b9e338c66b840f19d923a68c291090252470a46ed68704f61c4441d486f801e003408e4745808602ea00fc01f0032046a1f9c4a307e50fc625288191c9653641f8466585363f8403c8200845312b4262416d8d1e05b411443bd834a5d8a1dcc2f52e2d0c6e21780c481f7124407d40d981b23ab2186c41b1c91036606c87a68617129472542d1820232ba06cc0d9090a2aa475342cf8952401a0f1c15927b1063e355953282975ca4bbf94fd1db25c9433240dbae525dfc41d40d9849e0c346f78ea72e961ddc127830b1df25ca43f88691105a1e9c2438d1b042223a47528d6b08ee096c5da84af01b238741cb841107722404472831d0636035c179814b045d036624383df225e0cdc12d847715f22bd4243824f024e2f9cb8f900110de241c06b80db01b2326411784ab0d4a) (q (ReplayFast.packedGroup 6 0x3ed44938fb08a430f8c5514285806205520e8c6610cce1354305846708c2100454d8ac1159e2064838903707c63f1a07dc0fb1dce423c286907881f703ec76f851120e903ee28485171dc502de41794ca813b0a9416a82df016e141c2978285013a5cac07d846708c2100433086670c0620820cfd0630a1e418207dc507121a03ecbe996d52a5a16f40cf9061203e385c7d8419f921a03ec2de952d0bfe1cd4bf5846708c2100441085d30c5e067c809903d1ef6265c7d3419fafd61fcc22c846707ae14840cf8fa31eee40cc0e883b31795148680b906d2ff254e20cfc06912ea3e9ca9c8fbe81f7119c230840101f6142c7d6901b20ba0f8c820901b08d620bc23093fb06b63cf484240fbafd6119c230840120c2411480f8fb120ea1afc37a87bd12f61d3441787cb27f6426a04ec2850a5e02dc28382df05aa0a9429097eb013a03ec0cf9061208a407c7d890750d7e1bd43f9c7bd12f61f543a6419f8a163f7a07dc6610cce182c021845908ce1c5cb6a952d0b2a16f41eb827d01f6067c83890371f8e3e5c45190ce833f116423383d72fd6118420087f3202e3ea48308f7d20de0fb42ed8147033e37340ac8c188fe75fac3f98fa3203e3ddc81983e70bb60ecc6e647f387ca1fcc7e18f6d1f621bcc1d987e31346554a3f9c6bf11aa245c3f985db1c2f42744518f848fe70f9441689971c2e373440d87f31f29027633086670c165fac23384610802360c04e908f20c2407c7d890a107c6176470a4521850a02dc28386610cce148430296029b170cfc6c3452180e21354142852f016e141c16a8043054a11ac335866108c2119c3338251145a0d6c29095a502a20914013812101aa157c7eb8ffb2f2e3fc47ef871d0f7a1f2c37a95ec8ba318c4b01452180e228b426a82d508ce118416f8285080214bc05b850700860a94235866b0cce0944059813f02820354013815128921c6436885211b161f042c285d12f2a1d344bd87bd2f2d362e22c8461097e3f6c6c587d52c671f2482a4d8b97da1be671184171c9d0a1605b85070df20a144d4c5f3249d0a1605b85070df226a4036852f05be0b5415296331b161f04bcd90230e424f5c142579b8a2a3f7a6c5c5072f3614549eb8d8aaf37119c23084030a0e408c8249063215e0f9471187cb296e42aa6c5c46b08c20d6c23384032116406c82e9041210a0f943e5833f1b150a16811904920c642bc855907907ca0cfc37a8985050958ce23582d508c21be4be9873706b60b7c29782e308b215742af84bf06621f7c7eb83678faa35c46e183671c9d54f61f28f3d867e363237cc2df016e14bc79e86f91fc53cf628380432a7a5b54a4685bd1e7954f67ef95018a163f8a79ec04308d6116423387172a5a0f5c13e80f313b1027628790232092418c857979b00d2027437887d11309360e6c1850b0a1e41e26c1d08f0a2a41d237cc50f1fcd17fe37886f32f8e5e52297c2e31fd502de17180b70bfe14bc84945ff816e0b8c15297f30f7a0b54813904d292601a479d9553298e54e419b83df300a174ca9e90b68a5f02dc17182a52fe61ef416f906705aa409c826852f1f7220bc37c8f5d067a01847a18283013a1c641ef85ff217d1be617182d505be02dc82682a52fe61ef483390270a5e3ee4021846b08c25fec1ad8d828a5f20c4032968b07c654e438c82832f5e42da05bd7f329261ef416f82d5054a20c423084671fae54044be9417016e1004bfe87211e1a14bcb19882f0cc2199c7d48f3d1f6a01acc018fc70df23ec43018069104e54e439a8fbe8df320c4335846d0cc2196412884d50e760ce4be987110e2a3eb47dd86f91f85600e7da86610cce20541f289270c0a0a147d8833f2c4e3efa297cf0d0e42600c7d48f3d300e3f1c1f29553050a3ec419f852f2e223efac03c90d1f6201a479d94c72a720cdc2e9953d1f7d600e39088312c670194b45952b050e54e48369071066e5f9205bc2a505aa0b7c7eb950112fa505c05b87190e4258ccbf540b7854a5fcc7eb87bd105e02dcbfe95db07be6014c01873b0bff17fc4135803a9260a943de95392bb60f7c1438337104220c42e984f33005601616f8fdb054a5fcc3de809d1ff55ff616a8fceac67119c23082d505be5ff420184d5008620c441786590cce0944be986ed20361c5413690331e623ddc4cc81ed029217ccb1957fd89aa20c4335846d0cc21964128873b121a0ce4be990230e221c5480d902b0df240ca05bc0b70a0a5ff2c01d7e521355ff616a97fc816f0b5405b97fd9fc601a47e757f9a0c201a480b40b785aa0b7c05b97f91f9d5fee2959710aff33f6c1f28ffa9b0701b409f852b024202f4bde924e816f119c23082d505be100cbf98fd70f7a20c423580b706b2360cbfc8f0d067e13dc7b257f990623d1c1a084f7205d360e2958d82816f0b5415297f30f7a02dc1428fce816f0b547eb8831066e02dc81b833f219613de39b87be816f0b547e782d505be5fcc7eb833f066e119c230840300da55ccbfc80b9016e1354418882f04a2047c00b85d309ee206c37687bf0fc61c5486357f985aa0b7c233846108063812b44c52f2d115fd60f694dcafe70b5417182a512f65fcc82697f520255fde2ae9050afeb1c843a8953f0dea41442ae9040afe70b8c16a82a505be25eca808feaafdf1b4440e57e58e6a1efabe9c831105e) (ReplayFast.packedGroup 6 0x3cba6d1c831105a4b6479b8ac18652402a551c8310f6a03ec8654a9baab2410227bc7f306ce144c13687bd12f602dc1528d9f09ee572482b44f78fe609b446b887b0f7a25ec1b3851300b6572c54587f3016e0a94a7a86f31546368a1b3c26d0f7a25ec46894170fe602dc152836709ee367c54d904120923cd482b4a9baf2a1c84b82874d0a3614643e58ac094131bd428c956489ef20bc4168a9b0aba13dc504851f2089282627b85070a3e2a2c84b44f788d6116432c86672daa157c2e5833114110d9e13687bd12f61fcc39080b705c20a941288d9f06ce134c38b87410a66157470c84f70fa21d3227bc46b08c2425c4d7835b21821f7c3e5833f1b850d9e05b8d9f04da1ef44bd88d1282e1fcc39083670a0e149cb84907486cf5e5415283670a321d421b3d795054a410483a89af210a1f2c3a6426d80b61fcc05b82e1054a13dc28385190a26367c70b826d04ce10cc1b3904120ea54e470943678e82134c52a833704a215742af8e1906ce26bc84b8f1f062a04bc3dd857f169d0d9e3ef83669c331c8412688310cd611b43308659208a415c8288339135e416c82a87df0fc61f0c486876f15fe4eba70bce171b46410270bd5391b4641d4709c9af2109368e76c852f88d6116429747418de21bccbe344f7816e20bc4168a9b0fe61d046d18e1300b60a9405b87f30e823f5c4c1887b2b9625eca4995391e1a1c84aed83df14aa0cdc8428f511e36033470b952b1f5a01cc27b9075298e56042e981272ac6025c0168f8089ef20c427b4e17a10a20c4bf2908a9c271fcc3a08da31b9b5c2c4be4da3af2a0a94b824d9f905e20b454d47418e823f5a551c3cb218a159c7994a9b87962aa23a0c2a500b654e43f98f0d2fa6295419b8741130621ecae58a9b0e6e1cd45518f5521423c7ca95813d019a3ff47d84aa3afa60a943f987211e1a016ca9c874112f6260c43d95cb15361cd439b94932bb60f7c52a8337016e0b8404e94c70f761f645518d9f0a66157c79b88191cdd367e78690af1e463d64a95813d019a5ad47da4aa3a98e174c39094ef1e9255e47e38f971ed201ccab14a9b8abe3cba3a0c2a500b654e4be987f3016e0b8454587410e6a58923a0ca8b00b654e4be996250e6e1d02545c7d11f111d06be98a55066e5fa43a04a0987923b624d7c83108d6118439b971106b21efa4cbc7c714051fce05b82e11fd514be2af89d88a4314842af8f268a4311ac22c80d713b103ee417881d103e174c1ef8da2816f02dc04e82ee816f367c4d7809d016e1d64397875b0e5a03ec4168e6d1cde211c7334285a78e38b207dc46708c2100c128870b1a6603ecb6a8285132e4282142c46708c2100c22c851109821484aa785bb07ae1fcc14290131eee14bc81947f3a0b63e5c867852f89760ecc6eb4521a15e0a1481140fb88ce118420184590a5e1fcc2608284816f09443858d331b3e26bc05b809d106220bc23084672fa61bb45459075203e00c450480fb1536100c29090a0953720bc7094a09854a20bc54d881d103e17d40d98a09211d2a6e80f846108ce100c85094cf07ca235c54d887b1ef214fc8474a8b954614345458b0f105a2c244238b00941307845044da3aba6531a551c2a5105e406c3958aa32116207440f85d30bea0f7c07d95532a820cd2551caa32035367e6e689af016e02741288eeb0e16368cbe98d9e9b473b4c76b846b08c2119c397872d08063bec1ad953d1de5367e6998ee31da620c441786ed1b3e3bec6d180fb1c2717d440e4da38e5601a4152882f103a587440f4d9f9da62a8e2308467102a0f942018aa29a6720c441784d51a6529de418866b08da198432c908b20ea135419c49af935e4174be98dcd20ce1d64397872d207a41c483687cd2ad926be04e82ef013a3b6c70990610a1a405c152846b08c20944385903d14ee1d643ad872d06b641b419f89af1b461e7c6cf4a77a07a405c152883108d620bc23086ed1c2e0d6c836833f14ee26ba70bc6e515171d845644a77951629dc3cf87611601384e418882f04a213546e690670e1634ca6e6c09d0e860bba6c5d7db2035306602d93f0959f20c4b6f4ac1a11e41e485587372fa52a7628c96e4924f016c26a8831105e0944be986ed0dde1c544938a9d159e209c2f88ac0959f028c7e34ac1905e1984333881f0c092a76493882f1f7242fc83e90bb03aa209c01880990be221d44d1d0a5282e3cd2493c82f124e42fc83e88270a2e17c48524927905e146c28c908b119a41e2486c6f12da5074641a86ba816f119c2308401013a11ac330866705de02dc0e887590e5a1cc41ad860b121a41c481b905b1f8e432c1f18f3c921b11842338401121a249c4cbc46b08c20d6c822901f2a7a426a493c46b08c20d6c4938fa3205e0f9c2ed8d8d1c321e84709492787ca249c7df8d8d067e3e9a493c3e50bb63852486c46b08c20d6c2338401207a405c7d4906120da17fe1f685db1b150a161f2882d1c06389c4258e2883a30944233846108020274177870b016e20c441797d30dda0bbc14284d508ce1184200853f03a214bc2ff87f39df64284286908a8bff2a8c1f283ed1f5114be769901f0a1a406a290c3e515450a1626a846708c2100415285211db6405c7d4906320c20a1482e45218cc2199c26a860b0a423e8c80f9023206e17541f38a9c8a43135407d85211f8e)))) (q (q (ReplayFast.packedGroup 6 0x360c0cf96d5098e1b1a0a8c00b08c201ac330806d00de089423584670cce0d640a88feb0e5e1cb4297c40b0c16118433082491f9e3d047f88da51f390f0e7dc902708c2119c4ed906682a31184235800b00d601bc1ac809f003a0274418882f04a21bb43858271209a4fcc598400b80860894283809d08d6116400584d30dae1b7c13c827b2dce0cc40a88d83034a4294849850920f906963ee876682a3141c06086df08b2119c6d195211fd654042698fde8017141c04e8043017e11ac335800b2dce384a005c09d0086141c06081cd017e0894418846b0cd620bc22c866108c21964233866704a2009c0a283c32dce04fc29083a7204a05440f981a5183640441a483310dda19942ae8d830016423c8529049197a41e47ac906320461cb4655803701920abc1a7c24d069d002e297901f1e3e3d5483a8f85049a01842658599001514be2848f1b1ea2406c8208f8120ba00cc064824d067a0abc1a742258a0e0894297809d008601c4060911f09aa11ac3358251149204fc06a80270a420e74b014521813a11ac22c827504f61c4419843c3aa4656cc0a84225878613fc112907d09fe02742908efe844b0f0c283851b0d9e089416582b90e8254dc80d474184a21c5c19490128be301f4516422589aa0274418866b08da198432c8251044a3bfc38b96e92fa65b54181832906720e9c38c87370b2a17c43a090ab219616ec86387e30ffa266c3de952b01063efa3a0d7d30e321d043a6890d0f965fda3a0c09d1dfe0c0c4be897b13121ef43a0876f0f861dfa3a0c66109aa094432c88310cd611b438b83390aba4b64853952b01063eea2f8cd8b205e1dbc3e1933b1219089604e90790e82421c112901b2b3a01f476e83df27ae174c2f8908521161c6c3a387e32c7d089613f872100b626bc842874712f61ef4aed83df010608947d683ed21151d1e3a687cb20811d0626a84ed013a20c4335846d0cc2118432c846704a21c546cf8329067229dc201905d225a406a367c3c309aa13b4283809d106219ac23684590cc2118432c846704a21bbc3a386f106520ce46c586cf2f2a29dc6cf840320ba130482083e50976336a367c09d08c2119cb7496d50e820f2c2dd840320c644b4857452f87863b7c27dc09d0a5e3bfa1e1c4d5106211ac335882f08da1984230865908ce09442658ac10dea1464367832906721bb438c87370786015403d807700e213ec763840b06c63afc7698efb1de60fb41a1824d1b0e36146c7828b0f4a205ca8c43c39582146412886cf0652141c28a8a031da620bc41884d50dda1cdc33086590cd611b419c8efb1dce0274230846701063b1c20583ed1de63b4c235846106b63b5c15983c294070944417883109aa1bb439b8329013a11ac33584670cce010c88f82790606280ca9195b302a2009c0728e13827e0352501c127215604fc7ac904920461f2c15980611405368ead981ff07ad1b3e56085150a32141c136c7150e221b4437a84cb07ba5a0402a807b00fa01c47638ed31dce3bbc77b8ebf0e4226bc779876f06861b3c1368efa8d9f09343f183ed0d9e236646c828a997f135404e846b0cd611641288a49018203541988027073a09d2560c4ff1fd52a8e12683a701820734265846b0cd6119c333813f02823d7479380d500c2009c812814502a23e2c00595230b32429227fc2510e1634ca1e1c33f197d0896417873b119902deace8eed1db9027605b809d0a0e54dc27f409d89fe089404e80b705ae0a94128873f06521c441e14a8b80b2075454e4827a07a3e9c02c81d50ea6571454e43c39fd6209c1e1893120a10f0e3e088310785273e82b94530ea64124abd897c926320c43e087c30f6a4152413cdcd0ea50f0e3e887cb0f6a4302112cfdf044a02dc12883c289ff08947f143c38e2e3f8c194c831105e1354891409d813a3b2a14ac831105a402c1948ebb052700dcb654225813a3b2c11280b705ae3faa112c0b7054a20c4417871f0a2608942698717297e0a4ca9f97b52fed0a4e1e180b7044a5f4c14a8293054a3f5c289871f12f6524c19a85d3130621ec02e84ff0056157c78444ff8132025c0e681db03aa04bc2af8f0109fe3c121e1c0b7044a0b4c81e855f0aba3c5c7de9068844b144c38f80b705a60a94112903d20ba3734bf642258a260a94112803104965562112c9cf210e08940e681e103b6075483c8f811f5a16fca274225939e421c82085130e3e017415283c3044a0cd21e1c93b127221f44c18099001224c40168f1b21023e041e883c2844b174c4e790870e2a02dc82085130e3e01741528a8b1f5a209c845957920f22a8c78d8ac1130621ec04c802d1f020f441124ac1906220b4498875321021f045604aa38a2620bc015812f0012425443d908113061d4ca3787c1210a1b94bff4827905e1cf41ff88269517174c41789791516422a4e7cfdf054a273c2899708953720bc54549cf8a261c7c4e74a8b8e7a20723f9c04d2db509b6417826c89ef25f43a940b79f9e027405b8eca86cf142c798426d8e7617c440e40b7816e367c3f9826d0f7a25ec1b38513054a13dc54d8a8b11ae21ec02d95cb0e4220c441697950e9e1f045518f5f1e662b048624aa38fe609b43de897b054a0d9c28987210e9e1f0402d80b709ee2a6ca4d8a8b11ae21ecae58939298e174c5518da310421cd421495ef0786) (q (ReplayFast.packedGroup 6 0x339c6798581109233b23d2d07d20ba1b1c04e8d288d8f0b2482046bd80d24fc226cc04320f21bd4393800b0cb2199c26385c7215a1d2c4be897b282e524c1b389791f0e3ed41e497f4844b13640a88225214a42dc826815120fa1af485988310d8e539c81346c78fa6054404e8d210fa6002c41682b1055e3bac83385411b3e39a441a90ba8d7b002c04e8831105a25948058f27209a0c0c01b86bd09c224a43638885204e23e42dc8f5c8d7b4134005809d08b2118437f90bb1b3e419c26084bb0d7a3ee43a38a4b19e11b1e034904d013a2594793800b124a24bca49887d12f2572c7dc87471dd5089626c8727001602743d290ab210a1bd436390c112ca3cbc82a80370faa0892363c6f50e4e002c04e87cf0e9625f44bd949312f23efc3a386c71de51e96393800b10621eec3da83370e721e944bd89d120361bd43a587d520252746005809d08d61184a36899b29ea0ae476b904906b2150409f8fc493371bd482047a58016524c4bc87bd0f4a3f9452a8ed7209202743a38fa68f4b02748118fa30e8e3b4c80987d5059634823a3c0430a82548a363d41730011366a3284d889bf0134b6244d982a24294005809d1086136485989651e4e41343e68e6b0a8215e4775812f1729136642187c51d650896b1c84e082a305442bc81510a7e089438584ed00160274418882f0cc2118432c84670cce094426c88150c0219942e3874109be41e485686c71f0e5b1c83182c71a52345c52e88190dda339439984028d8f16747988925292625e47da86c71a19137e0a8853f09b2089438586650e8219842768667102a1804005809d0baa55e44998937282e258c3a384df1e6a56b482e96c71f01137e04e822509b2198427681510a7e199c40a86010e1619943a085d50e8e55e449994170016421c83784df2d8e16647ca4747858e345a26fc03109bd1d0633386590b8e198427688150c02410482486cf20ad1b1e15882c7204651c483144d982a214fc112870b0016027432c866704a219942e386c7006213643a0905b25b242bc86789650fba3cd479b8cc7125e04bc81b887d2de51d06418882f0e5e1bb43b287dd214e55fc86246c789da20bc33086672082422c39794d70e8e406a26cc1510a7e199c32c870b0cca171c11284ed00160274418846b105e1164330846104a21b1c397881f103a535c376876509b21f6c1fe835b09821d04abf903320ae1d1e15880fa8e83412481182b113a11b1e3bb81510a7e199c32c870b0cca171c112809d04a2416c85790cf0b2e1d1c39687410f8e1b1a3a3c831105e2ba437647418eae1ccc68582b1206d199604e882f105a5bac33246c78016027484290ab2182432c01886fb2af224cca0b949f1e8a19b686396eb1f25067e7c796eb21890546112866d013a1dac04e800b19fe1f7404081510e661cbc363905129e2416c0cf8d9f20ad1b1e397873305620b1c8159037202e067c6cf90328cdb027438585211fe114be29787a30f5639aa297ce5f0f42396a112c52f0a8608943ee86c68a5f08943ee88310d8e14fc544870b013a3bcc3b28ee709da1984333872f1df6180469842258a5e0894777452f8e1613b404e883108d620bc330846108ce199c02185431dca14842ff8fc5017e01b4bb783630cda1cbc29746c7813a1daa2ffc46b08b217fa112c70b09da027433086590cce3b7c11286c71dee1dac3b2853f0e5e171c77386011df61b3e2cb85d51d151b1e385809d105e20b4b7596a50ccb585c40442259dbe1bec385800b013a20c44178659105a09443ed8ed71de65abc75d9745044a3bec39786ed0cca5bacb0487692f9a2022332c82d2cf62c22112cedf0cb220b43338843044a5b1c1e585cf1d863bdcb3d859d1d35089676b845908c23b6c26084bb1cad067e421882d2add054604e96a680170544283809d00161dac2af819e8017002c1128fe31d9614347ef45218e5a5c320cfc09d0cd619640cf8eff0fba15a20cfc46b08b22c8a0a8cfeb044a002c7f185131d95002e1128507013a11ac22c804300160544b9f82752dd209ec388819f2126360c29080c30bff0504198452180de01b47d8901f00d63d54330846108ce027c0ff866520c1067e04e81512dd2010cb9f800b00d601b403785070a4205040618fdf08c211ac1ac850b0a1241347ae9027214a0cf40ff83c282a30894283809d08d611640a880c302823f8c0cf850b1fbe276477f419f844a002c035806f00da054404e8507018605047f1846b003a11640cf8fb91dca0cc42ae8fad0a125f9c7da419f9f9e3f8c230846b06b220c4417866108ce199c128819f1eba3d2c38586ed0e5e1cb4205860b1ed217fc7b2419f9fc61184235835908c219841248831105e119c33382511fd61c2c376872f0e5a102c3058da51fe10546230800b00d61984036824900de0074112883108d620bc2338251013e05447aa901f1f62067c849870b0dda0d64822872f067a102c85083ed1b0a2d440818c60833f002c03682251f6201bc80f806b1eaa027c04e866108c2119c332906103fe067a332c249081a0adc1f18401166a31340818cde82a3002c0e683a700da01bc0a8850f0a161b1c20687410d9e11642338fb50cca3eb23a0c45908ce408c80d866583f61992367c3e3056e51fa363c45908ce067c0ff81fb20ba1996a9683d6833f089428386590cce) (ReplayFast.packedGroup 6 0x1bb439e873520364214a6487ab1e75000604e96eb0e2a1c7c005882f105a20242ca84e314120004014803b006e13cc13c8ec31e02174c2a089652dae18dc3d2460b945a1c7c07d800b0c161d44033c09d2dd61c5438f80fb044a002c417882d0eaa41c482e8f7d007620242ca84e3124a524c3a38f1d15363ea42e9806709e51d1e38f84ed0016027423084672ff2405c27982b90ba63b6c410874708011d561648fd68c17002c83787510beb0b2482b40fb844a05440058d9f0bea42ec867871f2f2a1d54819860b12f618fc07d874f0e6a1f24863463f8566415a305c755206601a438f882f292613cc2e9881d0e6a431cac990568beb08947fd860b1b3e0544005809d0bea1d5431f9027103e3e2c26f83c903fa5c9436887110f4a03ec4738eea903f41f43aa902700d21cac32c866702a6167479885cf124a1ef4a498979298e532439a85d3216e20841ef828b0f563a6231fc63f1f9e1d56417873d07f6207a31fc7c10c7d1af61598fd68c7f367cbca871f001620bc35e863f298e174c40e88210e6a0f7c53b955305663dec820963906cd18febca871f2a7517d63058d9f02a2002c418882f0cb2199c35e85cf0c7e1c7c4ec881d103e174c2fa83df07f61d54034899d298e1edc49d833711b11d5680d8f771f463cc4033875493b3002c0a8860b0d7a19643338d9f0b9e18fc39e873513b2406c7bb902f0b3a34ba4ecc7350c16367c00581510d7a196433385cf0c7e5e5438f899d07be20842e994c71272260c4ec499d9b3e29dc03497950e3e002caa9899d056657ec49c89832c661d2a53bd7950e3e002c3de897b13b31d2ca369632933b01a43058d9f2f2a1c7c005955305160ae4159899d0e9625f4a0b89d91cce3cc42a08ede93b33b0c7c985410a5d26763d190548c7f41f47c58f310b3a24943de949312f21c6439e8735204e42dc03494c72992174c31f882092f320bc40e881f0ba60feca6390268d7b0544005809d09be0f240fe97250dde1b44388844107fa0fec3d286bd1dd6409c07d88e7856241323d2c5410bfe030a35ec71f105e20742e984ed21fa13cc49c89830e965a3c35e87cf20551af615c80fa8c1708940a884ed0016027441786610cb2199c8529079215e1c7c6cf85c7215a182c35e8f8709be1b4440e94d5103d1af6276882f0cce1984a6b902300d23cc42ce89250f7a524ca6494c70ba6565441090ab0c7f0f7c14587ab0f463a52305cd9f215a41e4852800b0c1618fc35e8f870f4a3b9a3fed4d720451e96005809d0cb220b433396eb0792171c85687a50e4f340467b87f719a51af683c800b013a19643338043098e171c856863f1f0e56c41e481f911cd18fe3e086f51669182e3e09079214a1bd4005809d0cb2199c2c18547098e171c85684d9166a3e1a26cc043079207e4b608182844b054427682250f821af431f860b214a13642a3460b8c7e1af411287c10e4e05440058d9f0a821ff43058eeb1dee1bd43a5897d12f6505ca49836712f23b0c76381fd0fe61654591460b844a1af431f87fd0b021c9c0a8800b013a267426f81fd0dde182c5eb897d12f6505ca49956512f216543f98f9c8c17027426f86ef03fa2054276800b0cc2199c4ec860b1f7225e449994172c6a55924eccd9f2176027426f86d1079207f4b768ae9204e249422087bd07be41341589552933b089435e863f0ffa367c2c0872702a2002c32c86670b9e267485d8f8b1e622494a498979066a3ee42e981f70c812676018872700161bd4b258bd68ffb15046cf85810f821c9c0a8800b20fa3b7cbca874b12f6524c4bc83351f5a174c0fb96350016367c0a8907d2f2a1c9c3e0874b12f6524c4bc8fad03ee150476f83350ba61ef44be899d210e1f8c2c086590cce1ff41d389d90b9e19024ecc1f7013a137c36896ed0882406c1ef82b92aa518fe35e82250f821c9c0a8800b013a196433389d91b3e18fc83e97950e9625eca4989791f5a1d1c76f833514ee173c26f86d12dda406c15c8cfe94ef174c0fb86428c7f367c3e0815114ee07dc31f85950fe62de47f94bd78f82002c3a54b798b3a3dc231fc63f0f821c9c5914b35ac723cc2591c00b0ff31bd43a5897d282e137231fc1510f8229dc0fb809d0e8e367c393800b0cb2199c85d8eeb0dfe1f8c57489251256524c4cf83350ba62c8c31f85cf09be1c4485988350ff118fe67b8bd70c7e022c2c28b78964716542ce87f31f152ba637f800b1e6255947c585950fe529de7f5800b0e4e1bd43a5897b292625e47ce49d9844a1f0439381510016429483c86f513b23ed4a9d897893b341e411287c102a2429435e84d91dce002c04e87a50cc213b440a86670c021c9cafb8d0319f225ec40c87bd2aa633741fc90228f4b0b2c82446bd844a1f04393815109da002c04e87a513b2429483186f50d7a1d2c811897d12f6505ca4989791f6a01e453b8cff15830b248244a77801602742c185470e8a07b47c38f31145b42b4332c7150cc9280eb578f2693a3274467a49d993b2276e0a88fea93b31e9411286f513b21f04393815100161d2c4bd949312f2276c52549d9813a276469449db813a1d1c7ce49d98016027422c8461105a2764680884b0986339a4ecc09d08b211844168581039213044e8cced109233ca3d2c22502a2002c04e845908c220b483e905d0d8e1e9426090410976))) (q (ReplayFast.packedGroup 6 0x505c441887b0526138c0048097060616540e6800700b2037c7d8821902b656dc7c24349a08a02744b28f1f0e22002c418882f04a21f741a48ee3025e0d9c80f873328e61bb42bc86e513c227a44f9879f21350d9e09788310562016cb7988730f7a54e4544909a86930274835419f80160274418882f04a2135427f819f20fa42cc4b287111e4e0ca4376904d006e409c38c8737216e0cfc19c8eeb008601c4295911f154609ea19cc2b1025e016cb5696f2833f135404e8831105e1964416866704a2067c39b86ed0f6a1c4438a9081218a0a24293852b0b02429c2e3859706ce0a566878d1110923422144d537135d09cea4f940b2901067e128819f04e60ca438895370a560d9a139cfd7040f0acc7e7419f8512081c0cf905104e6502c149419f80160274418882d033e43044b2900b10fe3cbc77985770afe04bc59c419f8016027438d87cb2b9a25f44c1941710f60a4c0cf8031006e3bbc5248f2a833f0a4c37a800b013a138c0cf827904ea1b4438a90c51e62527c7c790a70792149ca29906904da2a2c7dd419f8016027422c865900860134024819f1dde3e3c1178f2b0a4e00240ad8c008527002c04e978900525b2a144c00b013a11ac23082512102421482087110652406c1ad833f28fa330c02d852b1dbd081e26a800b106219ac23686610cb2094410382732bde57343888329067257448658d9f1ebe431a139c6f500165b7482a4207801602744be9417040e41444b282931e25081e4bd87bd12fa505c26a800b013a20c4335846d0cc219641288207218225943888f2f06520ce401b902f219654ac7df80832156248ca4f866c840f25f4a0b86f50016027438d87cb040e33f4293852b033e600414a419f813a429c7778923149e067a103c7cb0e3625f4a0b86f509aa002c04e883108d619ac417846d08b2198432c882d04a2081c39d83390f0a1c541388331218a29247778a4f2aca429c2ca85270e4d081e3e5897f11ee0c0c04e846b08c220b4139835b040e40dc19f8cd1199e212c1c6427389aa0274235882f08b21984230866704a2405439f959d00fa0ca43c282732a6e50ac1988b3f0a4e06e43024207813a557a0ecc6f51e622ff4a0b86c52c750216418882f19fe1d5c0424151806e1382042ca5d0dd90006000860d0cca276c38f81d9000218340a884ed001602744178659105a199c12885c72f2a0f2c843875112f626043de9493010a53bc7d682070b363e0414485471dbe1c9cabc8335074e0f2484585d30c2641743a384250da25532103d0870c1a199c32c85c70016027422c846719ee151c02182891f020d24103905c869311ac23083492cb204fcbcb43cb93b607640008a850c1a199c32c85c70e3e002c1e585970b323bdc7ca828929023f0c4bd949329dd0f2e000860d0cce19642e381d9013a3432103c3d7076633520ecc0010c1a0544276800b013a20bc41681d90a8e130c83e8eeb00ba136438a96eb2c2e3e2c408899303ba16641e582072a92419c85f82b5286e409a26cc151098641f40ec80010c1a13b42a3800b0cb2199c2e38e632175130e0ec84c31dbe0b2c82044c382a2000430681d9013a20bc4168a4b09861c54b7583cb2c2e2042261c0010c1a199c32c85c702a2076427685470016398c77b82cb20ad0d9e77782cb20a10766000860d0cca05440ec8fea851301b4021809d08b219640f6874528f6050411641d98002183433386590b8e010c005809d08d6118438f979503b2421c1b394ef1f860a241a4863f20650a260ec828886cf002c49994171e8a3e5411282898bea41ba112c09d09be0f2426c87110bfe5c920ecc0010c1a199c32c85c709da19840ec82250312175c30182890002002c38f8367202e406c2cb80fa844b07641128367202e0b248094367856e0acc81e4225844a3e8c1598fa6844b010c005809d08d6118403681f32cb203042c1813f02820d643dd86bd1e1e3d1c809888d205d076600097950e3e183433386590b8e002c04e81d9044a53bc49b891706ce165c2cd908b1f021f8cbb483df07ce479c82e86d109bd0d9e2eb866109da183433386011d15089633084ed0002183433386590b8e5e540ec8601008602742358461044a0d247e385d505110d26037965907f204fc1a48fe0851320b47508e8b0fee165c2cd8deb07923e02112c0010c1a199c32c85c72f2a076414482c904490a2633084ed0c1a199c30090710d9e4172112c74120b5076638f800100160274ae1943703b253bc11241d9813a199c276866100021834a1b86032b861c7c00589371272258c4c1874b05120d9c2cb81d886cf1b1c82e4289813a50dcae182259f520b247d341d98bae3a34426862281f70764b2d40018016089407d800113b6130c83c90631582418c85786f30e3e13b441786610cce57744be897b282e1ef4a49836730023e1c77387fd00d21afc14494c71f6a182e1ef85d31331130e04e84c30c1620b46948d271092211c68d85811a41182e261854101f6054452541c983922742261c0fb08b21184261800b105a39bc736884b1c5900064ed80fb013a116423080010dea266c82e82c900cf130425d8cf08003182c4be897b1306505c43d8a2d1fe6524c07d82250016027412887152dd6019c000908b20ba3e043a385411dbe1d5602e802d03b602623a3d4930f7a20c44178a571a06) (q (ReplayFast.packedGroup 6 0x524cb0d95da852b1bdc3a74289805e0754160809884f31f6ca4c426d8dfa2624a2d877d04be20cc1d3880a844b121cb9e41d98d521ada0e4d297222204b48e541b9a9b252720a8c6fb02a105160a28c568343068491d85d9258906862eb85d52489067e0cf920f0b2e486a0cfc59b0b324ada0a2c749193d037e68d8ea50e92399205bc6832f0102a602880011e065bba04ec7cf2b8d000627d8000810b2064694406781e63bfa005c05b0562265a003c4df132100160ff80c080030004005809d000e1ddc0028067010a424c83e8eeb0df63f5c5248a0301bd021604e870b09fe3b8c2a18ee50a4217fc0cf909a80cf00140038001001620c44178659105a199c128806720ea424c26586fb0e160214b638d9f1f0a173c84e8f310b3a249405486ed106a2baa054c7190e5a1cbc399909b2142407c3b787e3049a2172042c001013a11842339061010a1cbc39990a1203e100c15a912c810b0004830870b000e002c04e8831105e094437680a9208a021452c87c70f6a426a054c001058e4112033c4ff000a019c85b907d0062001c37d84d500160274235846104a24134b578f27009202a405b90150e7e567403e832906be2cfca1583df28921c5409e94d3028a174c0dc8527217608c47dc90a500b206844d68f34816f419c82690b708d61184813835b0e4a0cfc1e194bd0106078485240a9800a02a427f904d00ce42dc83e800b013a11ac2308d9f04da42ec813835b00b60cfca9c8cc311a2149c4d140a989fe41340408a4b056209b48134067800a13fc83e8031000e1bec26a800b013a20c44178659105a199c12887370dda0a243da904d0e2a149c2c187c12176171c8528597106a527c4968b891a1e24a4365837b13161df2002c0070002002c04e883108b2118441686f1000a019c83a9085159e037c39b87c11dbe0a243df90410b020cdc16581c901521304136901a80cf00140038067016e1f440ec80df1dad076600381d9016d081e0368bde816f1d0c00080b71fc60274418882f04a2135406f8ef30e6e1bb414487b514961c542938581044902de04e88311b3e02dc06f8ef30e6e0a243da8ed704da16041038527044b3bdc32c882d0cce171c77385970529037e29594b71fe102de00386f10002002c77180df282e25f43a5871d2fd6570c8504067800e000404e80b700ce367c84e882d208a0b2c41a8d2680cf000483082cd20c2027422c846100ce41120ecc0010fa2411205bc005000e1bc4005809d016e367c0ec90c7044a1f4482a422580621bc4112902f04963e22112d59d07be0fec865871d0fc61d2c527897b215655cc293881b0ba63b72054c2b90151076641887370f7e1ed419b87c104da0764165937c83b3002c7e780a980b602a205bc005000e1bc40ec85270512149c3a1800b013a1184233906d059a0894a2980b708023efc8178cdd07ce249a112c73f0e7640bc60c90ca83b3135404080050e86001c005809d106220bc1288a4b044a1c64390871d0dda1c5413c87d10692505c3a9898310f607648319023215e2a2ca1b8fb486931d0c0408a4b001613da13cc7430102292c0188931139e209a112c7430102292c003800b044a505c4be953e844b1d0c0408a4b000e1bc4005809d10621164230882d04f21f443a7898310f6076485587370f6a0a242c084c10391076600580311e6a248c0ec8f79044a3fca13cc4d5106220bc128905520921cdc79a86ed0e2a415a002c0051fad089604e82510e2a5bac11241d9813a4174831906f12465bac7be419f80861e74005809d08d61984230976f214602fc80f8f5506c601b41a18d9d16aa09240818c64800b001c3bb809d033e001402180710a56447c09f85ff197e140c13c4005833e135438d80070f861e74378800b013a11ac230825103b23b7c165874f12f626044c187bd113e258c43d82932036405439f959d00fa0ca413683df289250ac38a905d0a4e174c84390792b5a07847c08009000a013478d8fad02922cfa149c33f14a909b604e86610cce1cfcace807d2db20feca24942b0a4e18120ecc19f0e36001c3e186f100160274b5781d905263aecb4f8ef72c721c6c005809d1e623b0c26f826d0b2e1fe2136cee70a4e09b2149c00b0de25abc38d87c30eee027416595cd12fa505cba1859505265a7c7f9800b149e3cc47b8800b013a20b41e487270a4e3f9a149c00b013a11ac22c83311e723ccc7988f0107925c920ecc1d900161d0c52595cd12fa505c00386f109b907660058743149657344bd898f12fa505c0cf871b000e1f0c3b7809d08d6118414983490f5a1ebc0ec85271dce248c2cb8ec32dd63bda1a4c337067e405476942938016136a112c3291eed07663ce87ab2a6e0d6c661419f80023f8a06fc00120ea001c3bb800b013a196433384c7213a3cc47c2822503f20f242e387a52e49001e000800b013a067c83a909712ca1c4478f9045006e0d2484980071dc6010c13d83a701be426c3e582930592418426383c9213a07647c24293813a259478f80370692424c82280df2136002c1c740df813a001c771887f0606259478f80370692424c822800b2d9624a4a0b888512fa23e47aa85b9203e5fac15997ec800f02744b28f1f006e0d248499045001620c4165812f000e573484d885b203e5b2ca5996f2800f1bd404e89651e3e00dc005897d1306) (ReplayFast.packedGroup 6 0x4c7a1f2d25b07ca4932057c0d913c5029e05780a7004d2ba61589538803f007c11f951f0b812b8e37a805b05725c1c54e46bd80ea1af2070c31501c12b3e066804700292b2628b96cc95834f0c228822c95771a0c35484952746591cbe89589048a033400a4ab5888a4a42551c2f71962500a3f7c0570fdd1c4e0e78712953701dca254a8b9e1a52ec1f5434980ae00ac1a4413182624e941104a898d32427c358432580920c941e78360834b1c140d24015802a4f12541c015226106d600a81b494ef00548544a71802a40b252ec015167d296600a97fe8f0b00543c24a57802a3e82529c0152f9d05d600a8174900b0054402416b802a05aa072c01501c90be600a82f8949f0054a5f4803802a200a0c3c015030d1bb600a86ec804f00540134a4b8e42016c37b82c1005e292caed8a4f0132104cb2a9704949f1bdcaa34a4b8e421bdc16095ea945b04fc8514a038de65cecaee49f3809a598a4e5c9cb221e142488649cb8a2e14449564713805e016404c4667829207b402089ca8cb320bc32c882d0cce202c40687130b9127a640694e90b91278603782dd2b65276e02d969493b31c7c14a49d180023b3c1898eee939f1f4437d803d06265f8a4e0c14129c926be22893a2843b056c10e49ad802a0cc419680cd2881268e00a84b305ee0e6c4599073042e53e4ac180271a3e5d4a136c31304d92676231845507a50c760288eff2cfe2ca2076c25b0639038e00a80ed01c5266e5d98cd9083a33c24ccc61d0c26344a4c9c0150e225ffa092c015024a014a001d587000652a24c4c0112a2922de52988b722260ac494448b785960acc88344db88565a1226bc5db2575135608a97be802b135400a88b715f5005600a86b309b61a0c41684d708ae4d5ca0c4979a77a45ea27bc6ab09ed16fe2df8ef8928b25ac320493b8582270226dc4d509b5217607f885c9273176c94a49378712022c09b4929895a24a242ece4b2a25135642e95bd09a924c623e95d89253109cb5b49078956312a154d52705520aec15f82a726450aa648382a9262d135626a892915f5217626a885d15f524b6244979292532c044268b0e924f07fc0f9860690b71becb5744d58d02135477e8777105a0054359885a89ab15ec58084d51611136e26d8aba920f4c44156933891e73fbc8bd48e7890658da46cc48511a75d0448248b795762144587489f890a3f42442c435291113de08a84f690bb2c3c4248b0890b701fc26b482780fe5f747e9481f800211ac22c832c9023423411c4809871604da3d2c6770f49079e23a81e68ffb06742f047f9882e48da3e3c7f10e891ebe30b877b22f51eb633b93a68f4b1ac44a294fc8ef722dc3584757872e57f2168c4a705a11d2e00096608e8f12549ea474589261e4441d474189265d421bcc25b06f24bb22d1d715116a168a367c6cf22aa452a393c2f5020e408238ec7911f491b9624a822e8dbf109cb2245038906140a36bc68f2f311b3e8a385130a324d92365d2a52216144c95346c78a1a444a335d2f525d60ac4894463f886a0312311c6890b91140e1cd842707ad13fea0b8f3e89b72c3c4258b0889b3040c8e840158aea005226ac847161d134e0d0923c80470afc1539328803b1a9c30140159592136400a8023003a143c28484d32561005600a80c4871b4d449778317234500761c68015003a031455d438d89aa0e3226cc01d1575135601185150c450e3626a84d32559005627f82e50029007601184db003a00541c6401d8c7e136200ac50709fe0074ad880152cf202fc01186df0dae135426987672a42584c2c285cd0c0e140a31fc5150a12188e26a92bc89b7008c27f84d5071a0b9426c85090a2a4af226cc4d509a64ac428792ac87271a1435b438d804613541c692a509a6142495143918dfa5df21c6c4bb09a60e342849292871b135494a40238c7e188c15284ff09a6136433582e305ba0b9494b802326ce4c849b992f70d8a01a446187bd2a721b1c9ba4023a52e188c27f866b05ca0b8c26c863f054a00742698023071a01a43958393260e4bec3e986fb09761b2c3ed9309067e54e43b788f30722234446984db06060c5409389892b7215ac8cc87ad23b24efc08e95050ef51b2e0628ab48d8f1f6c3724393a52e188c27f866b05ca0b8c26c84bb07260c4c55d966514e10e4e94b84bb071a188c27f866b05ca0b7426c85070dbe1b5c3b18abb0fb62dec9cb833f15050e3694b84ff0c4619ac16e82e309b20a9428386df0dae00742698023264a4b8c99583130d8a1f4c25d88c711ee0e4c1c68127066e1d8c3ed9007023e477a362c31313a91af61aa811e8cdb12dcbde461b930a0a1a26dc72309b5136630d84d90fba4b1a26cc61b09b24b1a335d2c70c3718fc269861a8ccb12bc9f4463f89aa4aea311c4d52576141c36f86d70ed2134c963861b8a164aba2ffd3790a22146c28b937a8beb142428791508b9f00f4a4b45038c362bb43088ae289ff13fc28185110a12134c886459b8a2a455a281c4ff0a06135426985172559140e26a910e89ff135426984fba55e4aec286911089ef12dc9e144db80d20cfcad7953889b3141c36f86d70ec5130e0818c8888db22bc4a785a0884b120c26243f78b3a13921e5c5191b990f2637e890687870fdcaf8438f828254321b3c06f2b610d2609480928513016414443298f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc38e80fd23091c76249871c8667049c009802113ae02bc26c83330f7e240c0828a7510a22a1a481caab10a22b723dfca7d020a2b4a199c333024e1b9c370801b04a200843c7811f239e46fc8bc83170f7e29cc53093d314d50cce12a825109261e4419940af815e333c01247b782020ddc3d091ec815f02bc4168025095e336a057c4d9024e02bc4f787b71482213451b47b793de281437386e10f6e049c48182530202285e8e091d1067e470a506d40d14d92816543884d14fd0f9e1f380d893f70da408287ac87cf27ec1f38ab293f721644268abc93f329441c2837b14cd279606e940d14cd014e66a805289b315ec4f293f51616006c0108127023a2b5c51d8c6109b127964f289ef842620b466949e5956e2c2c4278afc904f094c94e91852a265c4c41349d799aa03f24e9c57902024232413ca17143e1e84514479b8b12168a3bcc42918311bae585884b16091b9662b918f0cd731346589180889f214458543e790a22c0a119c0dd043507069d4844e82371a5c35840a18d221b92029c0531986274c1c089e480a7275c559838314cd009602984ad0236028425784b1003600940628433086a0704119825314b628ec5408a050502064492643e58cd60f9c1f2925087cf0fb41f393108cd74cf41f3925a84672a04537836514b5046e02984ad153d028602980a1096228ea050c053095e12b4258825300360944010866b152e29cc5528a8704661bac52f80a108721de408d89ef02020da48eb91dd23c60f8c8dc83af03da46d2375c25304a20d94140825b25bd08ce02984af150e29cc17a8a9708ee12b45528397041e12c424b801b004a070450681910dd61e6c07f8f9b04651e6e2578a87095a2a945068191004a006c25881c104a648cc19e91b68dd712b45528a0d0322009400d84b1038248d2335c0530cd612bc540466b8dd6014c256866b153d1de605980a08cd7014c24b8a91041e19aa375c053092e1a9445c8239095e1b9c37082530f7e217236cc7ab020e4eea335c82b072e0fa453745798d3241da029c05308b21312029c66b04aa095c244846f2b7a196c03f87771082014c37086d90af24f2a36cc66b04aa095c244846f2b7a1b644138a6c8db3291403f466b8db21bac3cd866b018a29bc5268483090e2a54405801304a200845118a270026006c50289f913f61de457e8ae50afe02f2572c5370a82173254ac66b018a29342438483144e29bc3cd86e10db2094c375825103fe10e44058a9514b627e42e6957129212a5636c86eb1016004c12880211447288c0a080fc949b29bc3cd825504ae11bc522c2511f920c4c7e94a27802600940fc817c93f7094454a89fb144d288e5118317062a4bd2511d19d0626469a335c79b098a19ac0624a15a33e434c15591948cd7121c2418a15144619aa4fdc15913f519ae36c82530dd60944405866b14b5285636c8013004a1bac05094d110160944511921b142a4a7c189927c944720d458249fba4160c4c90349f9960a27ec548466b8cd6334498e82ab22851e6e03f93ef13f21e6a508d22324520acc91847d7a5c60acc982479b89061e6c54886e1054a1b64128825329221d9412a8a6f04b649ec93787d706ca0d6c54049fb8fee2b923cdc79b14b6121c0628a23090e120c25c8013004a0b9421c94d1152229bc129825113d628140ac920b2412481c90a83110faa45f47b5813b23651e6e24384830db2094c00980250dd6094452d82e705d60284a68880b144612e45028a910dce1b64129825129fe05649059209242e016c3cd87d70f824be490c49f980fe4fbc243848300260094010812701fa337467b8cfd02fa27ec6738a451422293465589f899cf33dc24380130042049c07e86e70db2094c12882e705d6339c3ee879a93f70094009817d04a609441bd89fb142a022c87682a721dd33f6129825504a2028452d838906f60dbc5368a6106b61f6ca4840a184a609440504cf799ba33dc52d837b14dd33de24380130042049c07e84830db20094375825119ee4264a68880b183645f48c897f1230133de17280c499cf121c2418013004a094421c94d1231e485c62b8a1499bb121c0098021024e03f460d918480a7004c00d8021042203f40294cdb84aa095c24293d926ae11ba66ac79909264f62669c4b109124fba668c2bd054e44d2667c4850f264f624e5c459274513ee4e584fa87ab49b41ea9289055649e2661c37f071629b265fc10302690fce40c83f2997b1a7c0c9823699630c4c8c24a65842220b424a93ee942b29944fd8159142932ae0ac917c98cb1a6435286a31d01318656b879f15f9315e626927b06224a6a626c317062a49ba522ca4501ba284260dca2301ba29ba60cc28d28d1298e03f877714c530061af8a5906b12ff62fa914c97bf0d7c9f18a7097af0b548f34b89896e56222b9c69b09de15ca5bdc4b7022a09025bcc4b7161d2d5605e910a967f1c1ca0e4b29890e1a14b238b2927452ce606b8132966b52b4008948c96535d6c5678f06964703746df97c0929f5ecc4a78c4a93270bdca17835927da264c1954b0f8d52562400a8244846f1274a2f82369613123c41e45a38cf605842d14b01832647aa4a7c94f11752bee01782ab00b65bc4aed432786460c9c2374aed95da211c4278cf295db34ac42a8cf495d733bc69289e39096348a1f3c3e707c6) (ReplayFast.packedGroup 6 0x27bc94782b1243a0774016805b0c1a1c247fd8155294a144492285d3013221cc3de89e11e76554c96d833707be56d411e823f0a6a1484170855b0aa2082c481453180a20b8c29e8a2c84bb4874174928f2542157cb51853523264b1429892cd04ba446c16e8045145909761888039057a04bc0ee805d0a223e440498f7325ba21d496c945b0fba097436692aa8a630c4401c958b22360af4097805d2d420b6c9558eb9066707840ed92cd2a9e4872174c05f254109b6292862f1535032e18992d880bf017c88d80cb258a0ccc95c89b925aa1c8437b82a712324b6c3e5826d2ef24752136c05f2236032c962891925b60ccc95c855d25b21dbc4dc92d50f9601142928071054e096413f8a2d027e0f7417488f5017a580c36e86d103f207cc30492450b1602bc4c8826d11a10cce19991d5007a017c88d80cb258a0a9cb51891925aa4b6c298896d1186516c3de897d015e573492285152d124b32298c313062225d2199c03d00be446c199919300c2032c96282a712324b6ca9c88d128b620c2199c703054e0ca6188812b01920cca02fc0cb258a00bc19492b90a624b5439887bf0a2e4b34a2996a3248a4754335812d00be464a3dfc53125aa0ca495c8703005e016c06592c50f7e464c33589da8a630ca495c870300b6032c96287210a32273c4d9949b25b20cdc29892da8653016c06592c5054e0ca496a8a552a723c3496d91d50a3e5c4252ac02f11a2516c528d0310722293e8c9856725b12936b5192c493b75a8c8ea466b81964b14153866b10630e4441849b380b60a9c390851914aa1ef4527466b867a016c7fb8ffb1186232c3de887b050e1fbc38c85070a2e4b342aa84fd0ac25b4202fc03d067a0a9c58e80c900be230a194c0cb258a5a8c8ea82a71372157c88d9193005e0c44194860bad724b6a194c7252e3d032e153806901960ca4305911b0a1a4ae42af9193062204bcb5c92db132e5f52305c3290a0e032c3958069054e182c95c803d0e06142496689b32a124aac33588d128b65a441c88975a32620c62b192d88cd70a1c7a1968b066e4754922806b2bce5232305c0cb0e120ca42838069054e15742af92d92326098446187bd2a725a5c96d432981961cac03482a704b20ca488d89b30a86182c95c855d0abe4b6419791930cd609845a488c30f7a54e414392db06ee1f6c6aa460b81960ca488d8543136613b415389750c164aac17281f301850ca6065872b00d200bc19491930f7e04bc19c86fd13b60cdc96c8ee125b50ca606582a70abe4ae419489251e7d0ca639580690f7a54e414392db066e1f6c3dd40cba5aa0ca439582a7019620c43e892d90aba284c95c4329a5aa1cac153825904fe141c289850b0a1e446c95c92cd1366032c02288f5206201ac46191d50f7a3d0a065d2d52326032c285855f2571032e8c986f70e5601a41538ff51ff2293488d802f149e1ef40cc8a5523aa0cdc09e80cd023e01cc922832901960262527c02f0dee21cc461897b012e523c1c1874e949b1bdc1539623148b1ef4b498f0d23a926ce39582a7028204fc8c991d5062200d4b8f460b8c1648744a9966d1186232c966949328ba531c4d985d30b2a07d4321460b8e5601a433388d11266576c30594c692eb4b14153897505ca54249668607034233e24bad245054e4aac4ba84ff11a1276e4ed94bb13c12906a4994c6947707740eb921d159e491251bc49528ad28a638387051071289e2178820944713ac50fc55b0aa216a43374a198a2e570250bc011001a071a506c0432d31001e26382df000d20c615f904e81e712ccbeb82f706b20a5c072883101e653e4237848516d633c425997d705ee28345b58d2705ee2dac4c9c84b1a5120c625982f706b250bc4178831103e293c3c693fc81cb12cc22983a1074603944c94a0d89660bdc1ac8297105a124c50680e5042a5d22506c493105a12cc17b94f928d6264a051c06501450c9e0008326843b19ec10e49f3800227ca1fbc03b07ed17d628885f4940b0dacadd49f980b6572a486c71b121927be00096c893d700047b349e58002598a4f0c05b15d1277e06b8a62840f010410349d794ca2aea2a2c54513c10d9e16c83668fe707bc3f949878e0e53aa132c3b504c91e26000967685f71e2417d49198a5652da065c2a70195240ea9489de87eb12cc1fa43b988ee0ee2051c2b70145217634e8918904f09fc67043bf80020efa3dfc0351f310c3e160830e878b00041e246e7895a5082370cd21109a34a235dc6bb0cee5e7460346bb8cea349a26cc36913a5006e249801a87cf20b4b334333806a36d4a47425790ba285a057c0652a724b6ca9592d080a72bf4029884d1615014e57b80138afa004a010c7d525a1004e4f584d9015e004c3a383e680371e449ec4013815e0ccc0098a19143e213c5144013824e004c0108255105a006c37084b704ae084c237849301fa1aec057833300a6461406e89e510b22832370c6bb024e02bc19980530dce216451b8a1f15aa1274370864e8dcf02bc55b46e181ba283200dc127015e0ccc02986e70dc2006c010811f0f7250340938013004203f441346bb89b22bda199c0af0666094438e81270026008407e83370f8220cc370825300361e3c3df89f9054a306c8c1918f0cd61aec4c385770f7a512479d91888f7f0944199871d1836049c009802104a2)) (q (ReplayFast.packedGroup 6 0xcc02792cd0146146c287911b258a01c42ae891925b24b6c48687c312f625fc3de88f70d7e49140f680bd138204fc8c992a123aa0c5480640a380a21d0c0019605251e1c8496e80330de6013c7fb8ffb2bba028c562897b248a1ef40a480c7223601b40f68027119e038496292a11e1a47542a78a9b0bfa170a063c40d19fe020417740518066000cb0292dd0de64aac063927f04a25b5402885950b7a0b7c16992cd2542446c947851b00b65c14a4d897b1302260c96d87bd12c621ec78689f923aa464cb888acf1476068431340c7a55600cc001960525ba1bcc02780c701a20ba494782d92542446c01780fb0b7a1c3c96c83910fa20c4c463945b131625f43bf86c30e9d03ee06382d9223600bc95080d100064b3407d924500b2075c7b783c9149d03ee129804f02923c940f7807907f2071c01386ab01c216c4a9b860081c3013c7b1947a81a3031c03382d901c2446a063c0c722360ba494780d101c3144c05440d1806633fa063c00306ce019e174928e8067000c15280332556014493f82c5055a446c1b3928e80a31c5c26f4033854a000c02782cd05860adc88d927f251e283438b96d502ee09ea001c003254100b6a9b928e800700b429b8002803f131c955400380ce4b140aa92d500064b34287801f0ba600b4019927f0e2e4874b6a80e10b2a001c95582c903be33fc31382d512be2904947400380064754016803324fe01440aa92d5018e487200fc02d006649fc028800323aa055496a921d003e031e29d952d25ba28b409f82df05aa5234955928f11464912002c2a50592001200fc02d0a6e019c962815525aa4b34287871f005a00cc93f871700a2094400191d5243a3fdc7fd96d50b2a1a1c07085cb000e4aac16481df01f6491467f82d5251e01a4a3e92db01a23b649d6806b17b230a46ee80b302ae057c00f833727ee0d3c14280c7077a009a00fcb7d1b42007c1b9960d1c590346b6a8cff00d60e9c13383cf078251fc0688bd908de0f7c0598357003d0386019927f2daa165403392c502aa4b54966850f00064754016806b0e2e014490e858f0b5e518c96e80cd0de6464cac880e105be59e413d80c1248a0e9c0e6959881c34b5496692dd25560b240ef83b319fe2f646148ddd0166099c5be80dd1aad019e016803324fe000c8ea8ff71ff61c5c304852500d60144516813f0aa20b7c05e960304da08142fe858b0b822642016c03324fe000c8ea815525aa48747fb8ffb223600b4070823d258a019c283851b2daa4b342da85512da22a6a033d28f22364b54033825d0e6e4b6a11ed11b02aa4b5490e802d0aba08f496c425d8e42016c19f949b06721bc452740e182aa4b5490e802d0aba4b6407092c5047b4254097806281c3000c8ea873f00cf147c1ee4033800647540aa92d5243a00e4019825d25b2019c4be945b2062159c8c94067a236017c94792d5057e0384962851300ba019c7b787cb23264b6c066813d0d79038602f928f25aa0afc39f80e1047a1cfc1aa84f084bb446c02f928f25aa0afc01c82590fa20e44465945b10f625f403392c50e7e038414a87130e36491496d85b92fbe5c6a070c50707b9019e28989d88067017c94792d5057e00cca2d897d0aba4b643e8806701c24b12033c0752a1500ce15f8a50800700cc00185372235000e0198507000649fc0aa92d500ae04b47b78067149d08f696d871b0f960a52070c6f70e3e1d32033c15525aa000c93f82bf243a00e41c888cb10f61f4402f928f0fde25a43b9851b248a4b1478a92cc8067000c93f815525aa487401c805f251e019c8c98033015354dc9624067857e1bdc19440338e3e0afc37b856725b21f44bf0839080074874001803300c7157c8c940038e2e01440aa92d51fee000c88d80e105aa01bc054874b258a1ce403192db0ad61f2c1a080670a0e57ec4468935232656e44b2896725b1019e16a976f00ce15742bf831d1b5503860aa92d5251e3c3446888830aba157c96c91930256032407040038e2e01440aa92d5243a3fdc7fd812d059608f40ed81cf03ba4aac92292cd00064a3c78688d710f65bcc283851314464b142f6924e80070fe416996d900f20a6caba92c5066e1c6439c8513000615ac96d423d847a097428f92c484bb08f428382cb15164a3c09690952d364b6453492da847b0b2c545928f025a54dc96290952fa9055690e815523aa4a8411e92c50a4626e488d802d025a5b0c947805f056249fc02889a12daa01ec2ca9245039e051c7c68969255621d4170889b2baa5cfa11ed2a102aa475490e855f232600cc0b1c163251e157c8c980c9025614d4384855d25b203844408887131e232c4b392db0a420a9416b826124fd058e2af9193019204ac29a87090e56157496c831501c25c7c44082a5131e14844b392da82ab487411e807300d601dc03a924522364b1494782e924fe4a840168147039e015400682b102aa4b3429c96d50b2a0ccc95582e12d665cfc39683a725b6058c44e9538847b48747fb825d24fe27bc94792a1047a0b8c170911b25560cce01683330abe464c0978a790c1508f612e927f00a208f4966853925423fdc4f7928f13424b140349675060619ac96d85310abe1574516919325b2446c09789968a630abc15885308cd71cb4b594531a236001600292aa847b268496292a104ba49fc298911b1fee) (q (ReplayFast.packedGroup 6 0x5bec966853f00a1028e03180152236000c95c8009243a00ec7fb80750b725a8c96d92c50a1a017404a8875282e3cc496e80a325b20f2442d927f232601244f240a38e0e02c2031c0152236002490e81db039e4aaca389244802b002490e87331fee1e2493f80152326018c8ea8543034a4b64950831700064ae401d88f9110e232ca90826525b9018e00a919300064ae47fb878924fe1c0c3998009243a16e495092db0a86069496c89b1131a5174028d52107ee4b7200ac06f0a865b9a004c0090e66000c95c8ff70152446c01880150a0e14fc29492cd258a068402e947100f24aac4f980d103c249fc50c809925ba21d4383945b00b21d9200ac0a9223600242e9873300064ae47fb81a51dba4b64962850d00c64b34a9092dd0146491400a927f2d8e27cc95592a100ea0b1c02891d4802b000c95c803101964aacb52801528220162065c28905822422051c0a92236000c95c80090ba63b74962850d28e24aac0688cfe80c702a488d8003257200242e98edd258a143439981a525b2094c7fb81a128e201e495589f300c603440f0927f23aa3dcc05140a98012174c2a285430a964b3448581a080130024b63927f0152446c2a183668153000c95c9471248a0054495892f12c621a402c96a50d9a4b3496e851703ae165c313405980064ae43ee92a125b20af43624015a8e2491402c800325721c0c01e87330056005496c87c10fb64b6c950876f057a0c4c36288c713161df441a92dd2a42141c29f85290b0255941e492cd0c0e266200ac00325725a9400a402b80064ae43ee97e7002b1b349668f3525b9002601591d5002a002488d8063a55603440548733034a4b64950805180064ae428680310fde21d4439945b29261b14ad4927f2e1e4b6a015c0150012446c955873300064ae47fb80750b7227cc95092db01a249fcb5181a5258a4b64286805d0e461b14a4a84f2802b005429492c4802b002488d805d0a0e000c95c8ff7002a01d42dc89f325b649fc39184f309fe24ca00ad1d50012446c28392ab0a7e4b3400192b900624a8409682c7159221d44399417292621e419a40098012150c485400980de3ca439991e709665a1420285430082094c037873323ce0e840138f291fee1e2493f8545259a000c95c960b0222039405484ed0a12181c67c8ddb04b6354a001c009223600ac96a80032b164a3a001d2a1002a000c01592d52a9e4b34004911b0a7a014448581a10c0e491402f927f2d8e4aac157882680a300ac96a8009223600ce17180c68057002488d853700650056004911b1372149401992d48013014496a80cb248a0024962807b13410026001805125aa018c93f96c725563fdc02780cb248a27ac94782b50292553c96681e104a23fec28880e123aa01cc56780152326034c0158009294a21cc2e987bd2aa60f7c0e5823f0b8614d4b6a40e180c649fc02892d51fee000c02780cb248a27ac947954f259a1444b6392ab056a07849508199025a5c7446b40cb8006014496a954f259a018c93f96c72556078404081890412032c962860703421ba494782d7175a034616392a08197000c02892d52a9e018c93f96c70102062410492cd25560784384804f0a462684b61960509d6006494792dd0b2a0ad436083a71db24eb40be406380a24b5403192c52d86019a031c0cb0006014496a954f259a144402e802f05d24a3c031924503ae026443a887328b6524ca77872325b603448ea8163254103461aa92a11dc20e4496c406385d24a3c001805125aa553c96694712556018c96e85352c09032e15e92a080c71c040178f7507620b04b7a40518066141c00185330abe1574966919325b2014493f82c51ee607340eb80d12489014602880cb251d0146019850700061c8415c805100c621d4439945b2926139c299851f0abe157496692c523264b64a778261248a1fcc93f40d18292013c273855f0ab64f3ca3d40638066141c95089f900c5014695080330a0e4aac16687430102000c2af919300a24a3c1778721149627e493f887b2dd60382028c0330a0e0144962805d1ede49fc065d2a105960144962805d0e3e094c019850700063fdc38b80d12556032c96d855f232600ac0979095012e4b6443d8a591306577496e8f830fd20c9c3c983530f7503864c195dd25b9032e165871f0066141c00180cb259a0784a37897b1306524c43d94ef2b52002492280a323a9034616984de819714cc01940a3959e464a028c51f006500d616592a08067000c027960525ba1bcc0198051014600d488d80cb24fe00bcb5e945b12fa034438792d9121a4b6c07094f5258a01f49eb40e18a36144c96685f125890346065927f00a2000cb0292dd006600d488d802f2d7a516c4be88c9133e0ec42ca85bd1406146c96640cb806a446c05182530006581496e805100661bcc02796d50b2a16f4a9b92cd258a146c0f0871f2cb652bc5ec9245005605a40bb80792326009c0758ed8806b028c001804f00de00d493f87172daa0b5413d8177018100d606892cd0146014401980032c0a4b7437980e10006581496e83b12d7a097c01a91930ace032c95040e1a8b625f44da80a881a3000cb0292dd00a200cc379804f0b7a5b5438792a124fe4b643e883130762097c463945b131625f4814877e81474a3c00180a30b7a5b54063c2e924fd028e947800300a2) (ReplayFast.packedGroup 6 0x145496685070dea07fc4e092a123261f2cb96927f003f5a4402f8311118e4a3c47b873f201a0f748ea4005a542007c88d8003257200c4002800904964b52002c033251e00ac00492d500064ae4ae692db0e72001496c877100b21f0402d83550f71016e00492d500064ae400f911b006200ac8ea94390fdd016601580090ea64b52002c059259a00ac00492d500064ae400286f50fa21d3c38f852725890166015800925aa000c95c95cd25b6016496c87d10ea501660048003003e00143068547006b1f6481a4033803e446c00492d500064ae41e5800925aa00ac39080032fda4ae200fc02b000a002496a800325724a84019928f00be49fc2a0852b259a4b1401a89b51e9e007c96e4035800a14ac962800925aa00cc9478721254200ac00192b912f600d45228037232500ce002800925aa00cc38f805a80674a8400492d50faa00cc01580032572002499692d4806b000c95c800925aa1bd44be941709c616544bd9493005600142a0852b259a4b141398f4529de4b7490e924503da199c0a4944d24fd00ce01580032572002496a86f5254200dc8c9803d24fe0b544b292d90fa21d3c4be941700764874b7592dd000a13742cb8541259900ae019802b223500ce004803525a900ae00492d500b200ac96c8033251e01bc02e92db054a002496a8ff71ff62594388804310fe4a848c9827b0e96291c19182c90e7e4aac96283bf078622347f0835123a900ce004803325a9017695082a500124b547fb8ffb05960acc15f82c922364a3c93f92ab0086291c150402b854a002496a800325724a8416582b3057e0b2488d928f24fe4aac01591931eae216c8ea85b925b500ae26392dd00de00147fb8ffb1e320a8496d802b00b714ac962402b80124b5438d800500064ae42a0838f259a07340f985972cb64912002c00925aa001488d803500b64a844c1887b12f61ef401592c500064ae4002911b0062002496a87ef23aa5c441ee92db0e7e0a4c947402b80064ae4002911b00124b545429559259a25f4a0b8a090b2a00aa02dc0032572002496a86f529ea1d44962805180124b54390802c80571c7c02e897b1306524c43d8335153a174c0e68642800b00ac0028cfe8057001402892c500564a3c16a927f00124b5400192b92ab213fc4be400580124b540028059a4fe0afc9504005854a0144015928f00de002496a800300864a84164800525564b34263967906ce06842e6819f0c0e398202bc2bf000a010c93f4051805a00ae00492d5005600ce15992a0805700ac96c800925aa000c95c86f525421c842b19193006e1f54b26402b85d249fc021825100124b54390800325721bd4015874f12fa25eca0b87bd02a2464c01992c514920b7c95092ab1e1a1afc8ea924502762b3ca46921d12464b32019c0032572002496a87210dea00ac3a7897d282e05448c9897b148a4a82015c00925aa1f44950401583ea2cd2004c009251e031c028872d25b600ac88d80332b3e4b1402180150a8628b43b591d525421f74ad4899525b10146015911b0a8600ccb534015806600ac88d80032572141c00a92cd0a12223c96240338056446c0048033251d0056283801524fe1c2c028976325890146004928f00a24aac015911b002a49fc021870b0a0e148451692db23aa15ac02b82af2541015e004802b22364a3c955968d248a0f8c2038cde80a3002494780c70056446ca8481270a0e0b940ff8009251e1c2c021968d0a5a1da40609245258a1cb403592a125b6475408697e725b100ae004928f00064ae401592ab00a2143428b92c5259a4a8402f927f0e165f2a028c02b255600249478051002a49fc38582e12542278413c92da80a3002494780c711ae21ec468941700124a3c01592ab00064ae4b6382e1243a3cc496e969f232627e4950402b80124a3c02d8003257200c415a801524fe014401588d111ae505c43d8f7901324b340e681db03aa487492281492e324b7437f84e080a3000c95c803100124a3c2868517258a4b34a8796a300ae4912015c009251e0ad402d8003257200c40158925125e524c43e8f790132025c96681cd03aa049c02892452a1e4b14a6385d31d8900ae004928f056a016c00192b90062016435c86fb050e00ac96c40598006138495c4057a5423e348ea4051a3aa04b4950402b866e00249478ee12a224a8200ac0670013000c95c873300120a9416e82d705b6446c93f92a1255600c400a85070a1a145c96292cd2a1e5a8c92291d503aa0fac43a945b2d7a01649e592dc802b000c95c800905ae49fc00a84ff10e9005600a921d00064ae400482dd223600c416d92ab25420b5c93f82a504a61fbc14491d5248a2b3c5099192802b000c95c800905ba446c01882db25564a8416b927f054a076c02888cb10f60fac8ea8a4d0a1a1d52004d2a100ae49fc0158063002a446c00192b90012487401d812d057a4754b5192c50a1a01741e4893b13564b6495592dd0fba1b3202bc02b002a446c7fb92a1025e04b48c991d5009201d44f240518582254a015c063002a446c00192b90012487401d92a10146475402b802b125e21f41f58095057a143428b927f258a5a74966402ba542028c03180152236002490e873300064ae402892d9034a00ac283853f2556082c18782c7162a49fc364814280a3005488d8009243a1ccc00192b90df6)))) (q (q (ReplayFast.packedGroup 6 0x9740c38611052609542d0859f031220640a981610fe25d6c5188503145d061e34e882b030e255c15b82530aea28ccbad8189052609cc3098a99279a280212ec25f0d3a20ac129824b0cf608340c388b9050622ac15b85750956312c12e8a011f665c5454c977b1519097612584ab04be1a7441582530cf608340c388b918960a0c4a5893d04320adc26584d1099a184428e829304aa16840408189033a20540a9816105ae080421a8a9284972894340824b04be1a7415b82530aea132c26880f32c225dc40a9825d1466273430882dd0b4227dc174895084bb0adc340961102a65dc4125825f04a615d426584d1041e0a0c4a585a10c222afc12e89dc849715ec56c825f0d3a0adc26684cf0496252c4a0856f0ada03fc3cf8f07144228e4bb882648497097c12582530cf215d43088acb2f3a286a125c2530cf219c415b84cb160e02dc3f8824b02a65844512425f90560adc12982790582287412f830b0cf25e74578430b84f20adc0798a35041e504c0c3894301e215ec1328ad0858320ac15b825304f21334267820d0cf60b040c3894315a215bc2b680ff0f3a1eac53d84af28625cf2160c27905810b7615b8253099613442669611090e054c89785a11296255414185dd041e206451842d7856e094c4fa89ff02c224a44fe42c79052205412a42c384f22bba141c4d1099e20ac34e891484a7094c586425589a21334163425384f22bbc15b82c30506095412f8ae70aea08ac56382d7147a094c50342c384aa2892141c25505060ada12fc2790d3a1a9450e80f31469095616182b704aa09e426684cf15de097c56c82dd0f3e211c2b68b0710da5e3c4e2830b15410b762bd8afe858709547608ae684ab0adc106882b04f215d45638aef140e0b7434e8255147a5d6c6648189160e19f414a429390561a7414a42798afa27b4194862b15ce0ca4318860d04f20a4c13c83290c6218342ba833312a224fc50382c3158d0cce33d82b7065218c430684cb09a216842cf815b0fe202dc5054279944a09e415b86812c22054c194860d09960ccc12587f1016e2c1a199c1271296250415b80f32f3a15ec56d8a3f04cb1a8c1324279856e1a04b08815301e60ca4318860d0996134433c85a112a224fc13c82c3140d09e633c85751466083c55f825d89a21334267827902061a8c225825c86531a9c191432787da269212fc25f14790ade15b8ab8852b1344266829486471a0435b402d8d4e00b204cc099004e13a42e4430f90d6177a15bc57b056e2bfa174c93f05850b7657782d78c32281a16ac6030e760f7207ac4912756039c9d180f502190b3634186b685970034b404279820609e2163c18718a10b0e26584cd1b9d0b063508ad0856b0f7c15a42bf9042000a15ec475083a22b47a942b7909e2c3215ac8211032000a149c293140d0a8644c9038852b061c4ab85de852719f426584d102b611b475e4289916a5762142ca4301e628aa141c0f3144909e626684cf0d4650fc11c427389a2133440c85e684db1a944224265899a133c2b6856f0206279c3cf89f084bf1a8c3528ade84bb5c8432942558d3e094e129895d1182241a129c4d1099a064c2ef42518fe202da0f5c08b083e07aa125c5a50c8e169a11fc23f020a0404645423f9b56040c635423d87da2bea0e3d4b1038e076e42b88511d6d071ea5881c71ca9008e01187d683ab0d6459841c79092395a0dac2f708a60e8419693ed0092009a0cfc9731335061e26784d1122505d695192a70a164a92070c0e10826105c6eb40e19796103c5ea40d581c258ac06a416b9bde3a3c3fb8eaa818f1aa4063824482c7327c74181031721057e2ec85d524b9055e08a835c82ab497493085d524bd05465768aea827f0cf4030828282771f8cb1e401380262b3a053c013014d04360098b7881f7004c58740f380262ca2072c0131345038e00989ac81c3004c07140d1802634ca065c0131505031e00981b48183004c53b40b1802629c2057c0130f0902a60098a568147004c5294099802605d204bc01310090256009816a80cf004c401405f8026061a02bc0130dd9009e009802680a70194aab40518caa0912009c01300a6014200dc7ab0e4d004e02880130035009634688de8037014400d802500ad01460288025090a4f642b1805e80c7074c0ee90fe80bf0954128959700490176973805d265e0aac8b3405d858a0ab4899405b891e203a02cc48d1635015e55b844f15ed01463758ab680670e5c431402d8b1618ac302402b820e2e0200fc4b707cd00261358fa4800b3bfc02685cc80074a8400f800925aa000c95c80050a32446c28592c500e21454966850700ad007e00492d500064ae400285192236142c962891925b6141c02886f525421f2c4c2800925aa000c95c80050a32446c28592c5003e49fc9508043123201c428a92cd0a0e00ac2f99245015e4a3c39f976f05aa0f745eb90150182136c07996568057002496a80032572001428c911b0a164b142839602803f00ac95580050a0e000c95c800925aa142c96280510a2a4b3428c911b003e07d40fd9245243a520c46187bd2d1600b200fc0050a0e000c95c800925aa142c9628519223601c44e091932542002496a80032572001428c911b0a164b1448c92db0a0e1bd43e5801e8057002496a80032572001428c911b0a164b1448c92db00e2) (q (ReplayFast.packedGroup 6 0x5dc0758b3f218505a6319940d067e30fca6084e702d203ac27c90c3130e151a19fc6670a5a5c542f942a38b4e17bc2bb848518d250342f88121275a552c4e487bb2bc6134436486bf23864744a60862d0b6a0cfc0be88132382006415146bf898e1ae433386730dd616e40c88d8c8bdf169cb9885a7090a14c43c985ef0df61f7a2f7c5310f261f042f881210b4e121463482a5281a0314aa5890513922c942f786db065a000c55482df05a60b842af86bf099a1bc486c91c123a647348e3808d00621ca437f964c8df7031417088d28b6b16d46e146f59d06370c3d58eb28ddb1bb46e446f18202040c6d646ed9092371a375c5b929b62a22374c6210d811b5e69488491a4d1b365d98bc5179e386c5ec46cb8b3e36b40818c6c8d9308fc42685ae8d8f2ab409046c38eba015a360ce6f109239b213dc0c5090a09ec46946bf97e62124a0f45efa7f61cd42f746bd9d12212474346b989c621245f9861d1d2d19c66e388531b8519aea0c883b0d125f0a333ce9710a63a4232fcd2110a6349a139c43905dd049614b8273024a11ba139c3a3053209ca1e2c3c50655194e3cf8bbe8c8f0e241b78dc28c47162c31146278e0a5c8a13dc043086a249c13d860b8daa1db2051c3ab28ea028a304ca49223e0cba133c2670f264ec2302c267133a4f7a2fec58b0c0a17f405e4605808a01042e445fd80da01c4bab453585de14d417342f9825a471a071c2f901c514b62968c408be737cc296c84d0a590ab68e9929f025a4462011c02325e24c5415693548b8704042e145af8be604042d745f39922041463845f1955a169a2f3c2f72bae02fc02194aa8b87040c6d742a3a84e0a8c30345c1820204145d145b98d321dec2bc45b590a621341bb8dca8b5f040c6d845a78d5e1696a0681c68b3f04140808c8c8ad71abc0e343bb872e05641dd45678ace216442888571d69159e2b38849109a39422b3ce5310a639622adce57109a393a29cc55b0a7231fa2adc103020a318a2a2cfc507a505de0bb94c08a83162c300807b2a6514fe1c58373070a332a065c68d019514ee33a8677184914e60808d928a5b37e42968e9885ab06b435582d52a0d14d638587628a631abc2c3401f85ee007a296d715189114ae295852d0a161b1a296d2bd0a32443a295d2ad2562144c8864527842a58c2292c045009e080a278c6cb008a05d2075c4f101d6009a291c073286508f63948703047914761b9838b178508de0c8823681c314740708e028a430e2c1b98dc28a3b03845e7841d1ba1140e6eb8e550fee38f227fc6572d0513ce5c38b970fee2d9a278c02705f25802271cbf50c3a3a6226fce750c3a2f6a1f3c3a107cd02c635584b7278609140db80b089bb18cc86144d1994a214c64f44cf973221245cb44cd994e212465240a78c66009c05397a68997132c5cd88531729132e424884d1725131e2638bf110a62fda263c849109a2fba236d40d0529113ebce82948897344c1bd8d62880b15646b443f7a36a46e40e790de87d70064006818287c73a7c4268ea287930a54ade82c7858e15ec1e443cf883a05643c043c987923a7a1e5c0dd0c9d0f26721884f1d450f0e25b89d686675214b2442c79d3a0b1c72142fba7ce1c7438a84930f1e4fb402482f704260ccc25b968707ce33143f480a905f6015a1d6c8e108e2126c17a83ad07d10f063d194f2877f204c90643b18242474a1d2c3a519660e0c68a43a587120dec6b2439f9b720dbc68b422188f208821c7c4511ffd0d9e3ae80ad2fb10d5e0b6941486a705ac406929e869f214c06c4295852a3a821a0c82f28d503d634280f484ab09542754187830e2192194c18710c10a5614a857b06510ce62298e08866b19e43fb8836866712dc109879309160bdc7d5967f073e207c07c80a920e62f7a194ce9f108e3a8a190c2e501850c2e64482e9a20204ca16ed08d19110b5e33e8f52858f214475142c381ae05ea160c80d26b10ade2198a8e852b3a74142c2851d450a4e08084a701160dbc657428590923a82141d78b053601e4b0741a3896e2e2412281a3016109e634296472746011c063c4b5018e0334ac44273815e06d212fc4ad085a5c0212ac0110b25001613a97290009092e5da926e830f097c12595bd161a09540c3424b8496061a132c68900ce20e212fc1871572214458640ad815a0ef4052802681471aac0518248845b13e40b64113892a08b41908113014109760d8940702db03a407b802681e31c1c3828a3681ab1b5c078868f02da059406a4255909a2bfa116c04f2c0a1c3c51b41138ace28da06ac22d08a2044c1208ac10352035406041138226043c013425392e21ac2128c1132f75092e5868849160d035632f80d480a312c40289610830f2be413c818715e609441258187056e094c2ba84cd099e2b345158285090e2c6c56f89f102063e7c1d28aa7032644bc5074251830e094c2ba82c30c222b32125c2c3030e092c34f825504a209740c98a0e84bb0adc0c3824b04aa1a7c128819d154e12b40c482530cf60834217912f2f1e114c58882c708090946129867b041a0adc26584d1099a177c14a89571052253458882510b3d095612985750c222b1a125c575158e094c0c386111486061c15b8253099a133c783975b01fe06241d28ade830f0adc12984cb09a220ac12f869d0496083433d82831296) (ReplayFast.packedGroup 6 0xdae1b583c08f731b74b7b448f891e20c42bf848f0f72076c5568dd68f731ee42478b668f73123c41f87b903b659bc6ea884d1bb120fe247885b091e20fc24393d5104d01460f981f900a1216e6f18c1513f634fa41fc48f106f076c6eb48319bf221346f948279bf221246fb47b9904e21343dc48279bc2304c4fd8d3c8d2f0da417a8697020a53cc43888ef0c92251c08d48139c861854716439d8f560e72403c81918391f7e3ef856a900b1e8c71b47d190322da2247c805091e1f442479636900b1abc47381c69007123c9ea81768fff123ca0693d50d8d1fce1b485f08fdf363415a8dc884a337246dc82b51b19043e25a839b2f7e10ac0d594df04a2043a3f4c57f0ab51f7e804855a8fb355dc74444b990a237220edc1db10a237e20edc1db091e12e43e847d790a22fd23e8d3d50ab51f2e42b8c468be30bd42f847b99a82305c4fd8de48f6b127447940998d0e02623cac39705023ecc0ce93c88397114cb0a4011802200340e5476fa42648040eb90ea857345849c882b926551c7e03d81c28c97316c3258c7280c72d14031920303ae43c237dc00d02f916d622e84630862100227bc6890ffe16d21fac6890edd028ea0680a285ff1a7438f416988ee0bd43dc411182225f220abc4ab277a26fc644901901fe0624bdb94350df5028e2bf80a31d49045612d9220814735ac3d381150f2a12c49da81570f0613dc05187bb1c3a05a494690531b7905a63e594b51b81055e08a93b30f4d045634687950f4e1224109882d02d2533427b811516f61e0c1fa8c6907f20bfcbba81570f6a1cb4a488d1a82d31eec0b487cb253a0dac6de41699b823a041b581688f071e0c75647959ad632643d3974f0f291f2e3d090468f870bfca02464b84b6314a1d6c899234a086c32583ac8f7f12e40b9c1731bdd1e566de8a051cf9032e3ca80ca85e3012417846fb89661bea205d58f0815012624a86912ee601223c1c8210f06000a3dcc7ab10b9043e08780b302ce08023d7c4b529bd0c3604f802682e70c3468d416782ce05cc01347898ca257e22e0c5c1177e040c5d0478590322f3a3c0c84717e51dfe315975684df09bc01347738ee62fca3bec74f17d903b61bd905901d91de61c287788b9719fc2e545a38fee168a20ac415179d1de620a84bc8eab1d5427e43f3872e0fca3b9c84b17e91dc63f88196804300843e696428043008494e476f8926210440396ba8edb489cb5d4769a52e4a6428a92928013124c3cb80088eab2a6c39b475187162ea21f3c2f709660f9a329c7510ca62f1a3a9d14f0bfe2ff239bc7372a6e0d720cfc19f17a91d463d187a117b91d3e5ea884f17e91d363a68bbd0a3a2c5a3a6c37506ee2c6223dc7a10ca500ce23d80328e73251491e4237882e08da395c96b1d211c9e622884918850386070843f246d0d961b290b48e3f065440c868a8e0310b46944491988e212462440e7896a124410982f701cd109e1ba837317250cfe19f8d9087af0e0c6a741b5884e5902092c2fd0e010466231845507ad039e07383410f1a02bc054948a81cf0bdc25a849104224fb4196881f01ce04942378359023206d238dc8150be50fd61fa80c48e334b847014717afa25374bcf4715811610640f446db8db6329a148c7b305211c4e6bc88511a9d0d3e3579443069d1c46ba786be8d8f35e44268d708d7f1afc363470f9af221246bb47018966530a37dc28d2bfe2daa378c0010249156e357855b288a216475946eb9336107ca7d46cd8d9a3122296c191094614b236dc84d193d1b364268c408b5f16bc6e1434f9af60d3c6ba46c986ca238a363ceb310a63ada1a6c20d2f7211f41a646bf909a2124758466797e2187474a465f985a303c3d58c448b5f21346e444c198ce1e7c63842298b5e08a219fc4c1024e0cfa1ddc479077509760d3825c833f12e40cf42b58ba60ad22b3c567107d0d3e3e0834e8c1303ac236460185ee2daa2f9c4b30ef10f169fb82f7095e53e424283c4807300e4b2945f188fa2c8a072c48b01c917be34f87ae8b6b124c3c888408b4f126c24f849d18e114c642b8e868a5b0564aad433b8676243a268c8591b85131e5bf8b570f422e12260c4c11b2e0e0c69644c186ee0da46a6439d8f4238ca19fc38b169a0dfc69a42a3825e442a024c27d009a0124050427b8a322b8a092c2f7024908a65b18b2f020e2e12015c02b165503aea0680eb099d081e398860081475e2c051402b80562d7a0bbcb99109a2e420b4c7a32539028e1d594a7014503c6078876281d7169cbac80ea82472fd44268bec81f32fcc4248bf481d703ac36385a681d703e42bb8123010203e4075940d0b4e121432f867102d20dbc35584b11d9a092426084c70312081c20694c10d721af40f481051151048e07c80eb281a169c2bb865f0ce20dbc0bb8ecd024613420bbc65f0ce20dbc263808b21be041435e40f981d650342d3848501f202040618ecd225e05dc0b4c65f0ce213441b796b081f303aca0685a7090a14c43c98229225e05a406284c511d21b5c21a845d01f222dcb9f832c8453169c07585310f262ab4a068485045205a436b86cd099a022c37890d882ef1e4c304827a82d30a74baf87330fbd03aea0685a7090a17bc2bb82a31d9a10e49d680b90c660484260845b08ba125caf184d10d921a6411c88b9113205a41ce8f4d056e))) (q (ReplayFast.packedGroup 6 0x133423b825b0af222e44708fb706c90cee33b97b929fa1a5a195c6950c2a1ac2149d5bd050212443768293099a56f42488aad0e1e27ec35e42938cee025c2bc88b911325ee4a7e97150e1e03e414986090cee0e9c2bc88b91132163436086150b710bb63e88b988503025c11c86af2b7a551211cc097099d088642c8b6083d722bc45381ea83b7040c09a91010469070e03681c281df110406240db88e2106c1c284bc815711c4b0c409783b61fa404b857f106215fc3f480ab2e621afc09184892ee21a3463486cd107a14c423c94fd02b21fc41cb84132d9d025ebc18096815702ac06287e8815710342bf80ab0dc21fa435f848902465dc4a06868d0d9a1b1c41e847929fa056412d87f12e4d02ae2bf86e10afe0bb4bd087e9085e0f8c766974f09120e9c262845d092e1b6c36685310b5e0a0406d822111ba003c00680ab01de417a110c531072e11e433b8699041e16bc195832d01ae1e5c11088ab277a08e4a3b833b2ebe331c0108e8286774a047e6833a81b70e9c06d86c90d8d14c6714884d1c450f8e0ed83e2882315dc3108e2c856b15fc26a41db8d5e15fc0ed871109a9076e2bf86730d2a0ad40ed86cd024620c430b87a4856b1fa42bf9731056a214c42684112c1a44bc217845309121ebc3388ca91af6281435e44118fd215fc208863f1061104615a884d1b921fa4b988d290afe38a435f853108221b6a298c3a70912372455682830f76036c29842b58afe1fa415a912f09121afa15ac57f1c460ad4759460f8c1e1e6a301c45315c1104620886028d2f2eec4248bb88c07129c3ca42b3a492491c159924a8487180c72b4241a896493c03b82408183030412145a38b12168a343c79b1c7919cebd086728ceb214469446738d5e5dc40e3456d8ca215b2260c85b098231aa1face53073a2012072c42b01c90fc63c883f485ab0e5c1f8409985aa02620b3c42b02cd199e231876c8c3b1f043a646038ba61c622ffc8531c8d156e33d943a8aaf2ccc82544d58ab61e9a1f3c49d0aad043e26a810e842b08541f3401f8426007a2fac1631af9076e1d381da812f0e9c04b45338a66288a2c6c63909ce559c110815301ae16347e5870d0a9d163631c8fcb2972163440545f1aa6e52422f7d59f0c0d130642d84c084bb097410444dd89ba05b22e0d37f245616749cc459baf8628da1ccc4510731155e25584a71b350b5610b82d486f3106c1bc4145828a321a2a7d0bd28590b56343866f0a9e02620d6d4210529019e317858b0d5606b430195350e76084c41684370a9a019c61f967d05aa155c41284511075163e2c7899087e310441f845319af21f642988d288b07131c3d5879f16b9159e21897aa8a77201c624453184b60a04974452f8aee204a271c38509bf0dfc65c43d1ab3a0f44aba4167873606bc0b38125842e04921bec37d169d13661bd83851a9d13461c0837d166d12e625c90090d5e071c1d3978303b5132e4268e8289730e9c0ed97830ab50f4639e860681971b4436980ca8137528c04d4387870e0df45a3434f87120dec6b84345a29e1d4c2ff85f50b3509fe3c28bf4817701bc05d4253aa360a2a0edc09702c6076c129827f0ba603e44b58be5174e129c9d98be3179e12e45fa42858b822c4a13fc25309061b7c04b816303b6094c42e84a7189622ec45381930c2e09fc161828505db15fc35f4285899e1c54aa586d684ff076c04b85d3038a094c42e81930c2e1abc39c425384a61f5c5ea82538ab6025c0b181db04a609fc79090090c2e1ff43e5867705da14c213fc83f2012215c74b86730bdd094e41f82530c2e064c79084a7201214ec5444253907e129c8048617032638fc544409784a6025c3ef95bd0509094e1f18097812e18fc3ef40978fbe218404b977102c6094c9d9827e858738a44248e2684ff56f42c182c301f21244387827f0cee11f445c8899043e054ca6086e905da1af2161d5bd05850bb634c877b28ed0b0e07c84910e1e09fc45c889912620a4e74b88491d31094e0b197710246094c14981230c3a138c4268e9084a7094c149c96b0d7d094e34c86bf0d9a1ffc33b82931262226412942938526281474842939ce6213473c427f8d3251dca3c8e0c812f1f7c0b1809702c656f413f84cf2b7a03ac38786bd13f61364161849084ff56f407584cf2b7a0a4c13f86750ce613446b086971d350a4eade86b884ff1a6483b93bd12de56f408d86bc845f0da4a79409781d6025c265834f0d7a1a6483b88b911325f04502827f1e421c9a04bc4830d1a1ffc401978d107a25ac1b487770f0e025c2f8822f0d9909fe1b48a050036159c33385b8845f0bd40808369094e1a6483b88bd11da0d1413f94f30246120c26f85b90526274c65786bb01ae02040468433045e14bc1e8875b05d9137e26f801b09c50c36055830c90b7216c3d587a31945216e42d8c908d2f12a43d5869690c31f7c0ed88610db5217642e86da90c3076c42ed5bd0999216e3d08c8a90b3041c0808b82907f40243fecc8510ae32922c1c57f0c11159e33a86731d25134633a86731ced12e640c87fc891f160c31e43c1897236620b1cd7f02c60f042d7416382c615fc2688d9882c7058c8048d9910ae371a0b1c6af02c650342b3416383b60cfc09091c302c621646cc41db83b6123c2d741db891e076c1e0d5bd0dd9076e24781db1b31) (q (ReplayFast.packedGroup 6 0x2154425857b1d6503062e9810100d601449e680f3275a20cc1d38821048606a40608171101a140c7208dfd1a9238bc86681688353040402893cd01e6174c035824310424eb441983a70b2a1fdc40693630af60cfa060c6850d5254c41c793a280a3019c035883302020e9c2e981c7155a5414243822b144e10bc21c8051101a05ac1748283176a45dc998951d261d01ae0358dc702020304079806b074e0e746cc83391b9103060338dbd00d70dac2bd81b306d60de4035832b1d6d01ae1b98101279a174c41086a9074e5e7cbb694072fa20e740b293ad0aea05b40748049022606a4060807500ee01ac1d883e505ce1dac0dc8e048763501cbcf816502da5f4435480e9018201ac03a93ad009215d4bb680f3279a10f417580f10ac6166a1cec6850d520844bb694071df21e2cba5437986d604049e685d3104203cc1bc437586ee393a1b5c06706d61d1c755436b80ce03640d9d79d172d046e1ba8b908203046c0d981011096329a080c11b0b4e06cc34f839d06d65ec406b83b102020dcc408436b86d60ec64258dc886d70e9c419880d0202212c1b58e98873b046c0d9884b17310dae3fb83b082370dac2bd811a86f3090c001436b842a019c2e997910f050d060338103020236a219dc0671b790ba603395248237046c6e181b30503211c6e4411b85d20a0408d8341193e4eb4a0980d7045606cc1bb833b19250d06642811b85d20a0408d8341090e3acc8978e230db23a0a1a0c1b3275a504c06b822b06ee0cec4238e9886771fdc33c833b108e35e219dc2f51375046e1748101275a0cfc3dd812102360fd48f642e983662e444238b98836706cc1748dc683670ba465281b305262e5c174c74705d10c661bc8b3c85d306cc17483190657213c75843199d6e0ba60d982e906320cac19cc84f1b850cae2d384952c8e035c6e28b6318e20e2c3278db08633019c06c8b5a85d306cc1748319109e327a18cc1b3194e0ba614982d597320b0e4278b908527040484842818472088603380d88367088414095bd1b8e06cc11082812b7a121c897829318fa323c3d582d52e623162149c487225e12a4415820f01d64eb471386d9072e40143d48d5c833b067440c91bc85035e746e381b304420a4cbce93ad090e44bc09087bb05020b0c6508c5f012e31f47b083b885870a0425480eb2776383c6a38e2506d615d44778e07123615ca149c06704420a4c06c8b8e85271a3cb088165282a08ac2e9882d04223be4ba584050fce164a140c7a10f563a12137c0671d1d08e60338b8c844306cc11087471ca908869d6833f023704843dd811b23da14e459387bb16a62db42c19786842b019c72441b3af3a3ada0d7c0671d01065e0338e4c82ef019c755416f80ce3ab208dc39d023503e6416821501f1059e320921282c731043cf8c2e8013002455884f7015104964278df282472d0c1c58d24815f0bdc259834101520bdc259834128060a6437880af0659046e6cb879f1b2503e6245842b024a059c1cd9641035e09ba04bcb2d012e31ba075c5c30441025e0828101191d00ae365802a80cf025c35784d501d6402404b8067106d03ae2b58097812e046c24180f90db6221425c4097823603ac3ff80f9012e05dc08d806701d612e40b786cd2f8222ac9de857902c659cc370837b0f5a040c07c84cb1d11046e033883101f356f4075c0eb0c7e12e2075c82700cf1abc03380eb09a903b6399840681d7019c35f80eb2f3a1b32075c0670d7e1224075868d107a1fc4091809702ee53f407688af0dc223fc1dd8c690a6103ae08d806701d64eb436340eb8236089423b80eb0236501c06b974b0eee03e42448067098a16bc25882f506d21b6c18f94590af1046e03386cd023603ac244979301f2019c37080ed80ce1324a0687770d8e037407697c08237019c36680f901d6122403385af00ce1324a0687770fe61b1a07cc067012e05da075c6bf00cf019c11c80f9281a1c4a033c0f90e8e019c11c83e90cee046c07588510aee438a075c41117a9019e11c80f9012e019c38980eb0c121d143c887410fe25d2c34483e90782183c4288e988237025c77883e92f8222644b8811b094d019e04b82391de203e43a383e90cee5f044558899277a25c4253811b032e21442618c850a5e019c2bb8ea6832f025c11c8ef101f21d1c1f497c111320a040cb83e3074e0c0c012878f0992114c22881b3123e38a418c8e56836710c41468e09080611340d99608832f025c11c8ef101f21d1c1f497c1115e23fc45888e5112e037401287f104b60dec0cb841b0aee111c716423985025d3c07c423582060ba45f440f98d5e071c140822501f215acbac828081f31abc0e38239046a124404b84cf01f21af419d889912e219dc08d85770dd108d624882951d9a0a0438784cd0d7a19dc04b84cf2f7222ac9de869902062fa43d6823505860dec0c4912f085e0ce436b4239892208e433b870f2f7222644b8832b0aee1b02140c281281a0a4a1e0ce210d0e308a149c2930ad502ae20780aa85030a4c1e082930d5e071c3a3828105261c4c1f489fb094f3a244288e3487d3308c4288c4887c719d467843658a7630d2149d5bd05260d943764293a75a0a4a1b2c293090e56f4140836518d259bc38784cd05860da410784a70af20e5c45c8fd507d10d96149966f05260a04ade870f0dae) (ReplayFast.packedGroup 6 0x56f41eb43bf87ae0efcade8176877f1a5417481c7032208c41eb80c105ea0734070843f2a2e01ac1df874703650efe0e6821902b20efa3a0c0d30b590eb610684710759155e884855724150eb606e83ac83831294192882b0382086a39cc15901ba482cafa91848e6f118c68c45018e6e140213fc85f04fd1c9e172876a8e4b3accba38e228e2b1b7c6934713a88e5122388cca7108e3292387c1810b5a5cca378c6d52fdd1bb62be86e08dd30d643e1835c8dc315fc2ffc6950bfe0f5a36fcd0d0fee336236dc7b92a41102e259840a8db320b414146c3905a1b0a36bc7252bbd1b0e5c886c310aa213c5cd45eb972217ac5b946999be6056434c46c396ea211c5bb45eb909e2e62254c7590d85126e35a85ea873b0e741f184a9032d0e7624f849b073917d62fa83730ad91b3e0ad85788d9b028c11c4545905620a41d842018a8a0802364c91f11321b1eb8a826e8d83213c62446bf9996341c3d58d24884b109473346bda596445c0eb924283bb0774678415f82be4dba35dd40d05051ae62ea85d724d51ac69209115039e485a20cc4210832380a0eec421082e33920e9c76f03a6073c0ee923c83a744440e990fa8d5f36b43cf8dc884ab1b7412a43cf88ea0f3a355c4990ef11a666f9815d186516462c5859103051a5e3418b088d2b028c0bb436d90320db2346c7a10fb1090e38c82431c891a1e2be832a884b213c73740ef884a03ba33bc6130ced07ae0ac81eb200519de20e815d197919d66b8865b9af2211c6bb43a9824a096c035431f81e659bc0d9422388fa088c18f432582b20ea419245b582724e9410d45a5a41a442c2abd6c12e05119e2248dec83771b440dd41958326065463c440d8eee196c22b88411dd2027477a43e181ba0b721e9c9df1e210ece233800107a50e8e2ab853a86cf15dc1104325872e056485842d186ee0b4217ac2f501820f8217ac6770a760854060816f047201240d98475041a088433a806b0b4a04941bf80dd064a0cec17a83ad11d659ac1dc4325824a03741bf8475081a02a48c280f30d4a055c4558faf043605dc1d983af27aa4a7c192926e815312cc14681ab16b230e42da83a3022e5ddc1b380a88cef085420e806b049e0a7e15a82388167027c059829e8a7b14f402284ea83bf077c31441e3839a086481d406780ce078a33ac0670f7d028e03380a28897019c225416b80ce05aa06fc06701bd19ce03389008ce3019c64e43ef80ce0fba1a3c067068d0f8603383e08c53019c314464b80ce2e9231fc0671879189603386248c43019c6c4461780ce37fa30ac06717c1183e0338e388c13019c6b145dd80ce3a722e1c06717f116e60338c768b5f019c63945a780ce32022cdc06717a116360338d3a8b0b019c5e4457980ce379a2b6c0671ba515ae0338b9c8a77019c5f3453580ce350a298c0671ad914be0338c5a89ef019c6ac44dd80ce352a26bc067175d13560338cd6899f019c65a44cd80ce314a265c06719c513260338cec8973019c68e44a780ce307a248c067182111360338c30888f019c684441b80ce300a208c0671cfd103e0338e70880b019c70543f580ce34121f4c06718190f8e0338d9487af019c75243c180ce377a1dcc0671cf90ec60338eae873b019c6e0437980ce35ba119c47d046502be3bb878d00fe02ba1b8c68527a203c21b6c69b108a270c4e2886b10da15b42ee43538d5256247bf80fa863311d445695e085e30dc41b68b70859b14d43b542a3a5220a8c8c3425d8f2641ea127c067049d08b603387828367019c61d41a18342135c001417382e615fc141417380ce15f4051416580ce161405141138d4e18c416640f18092033e34280512eaa113a02fc1b307ae393a024c1c700925db402f80f11df1017ebcf81652eda501c24a869100a2017c22740a780ce0d4a024c1c72f3e01240fe976d014e044c9d68215065608e41b587688093029cbb6979f00a2113c77c974b0e1a01240fd81ed06f10126028844f04ba014422793ad2f3e0594053976d02265f4402494070d2220b410882f102e608b436796d1019e009c03e9089035108b6033927119f5017e77c97c30dc6017c26e40a780a2113c319979f02ca501c05381f9045a0e72053d3ad0092014422780a701720c62053d4072fa25e7c0b280a7019e18cc348882d04220824aae839d8abe151a18cc173042a0c641c792908633019c5b28319169503c6be1874701e10e3e033901c86f35f0c40787e50a02181a1b5c06721710cfe033864a8673019c6a5946116dd05ce03381728657019c73240d980ce0362174c0671c390a4e6fb8df9108e37ca0d1cdf5109e37ea0b8c6a903450146028822502e25e742bd828385060a4c42a884b1d650a4e72788471cad0a0e7588eb7109e39520dcc7ed0f6620720d9c38b06fe35c20b8c0670ba605c43c141a980ce346a0b8d79106d605a641981c6824b019c6b54101851a5d9a06cc74101b103ce0338c9880a3014408097a31afe0404bd18051024a03cc2438c751bf2378c89786d91ba1049608097a300a20494b7c8170824b04040b480512f4605c46fc8df7073a04920b4c10100a205a40d481012f4601441498c7483535e8c6eb417182025e8c0288dd682d30404bd1805116cd0406028806b0183019c1278b8c80d7019c6f7405180d6014408093cd0fdd01ae060806b00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x580c18042f1854e008c0f981ff05e10c0618092bd258e1424958430d8bca2d02180c3010a1e14549564301a576142c95742f1aeaa195c27f972b00390ad68e591c90a12471a159c57b00450a9e2ba8022853f4c1497f850925f905062be802282234d0c9a7850926a9037e9a0850f267d027e04f80df166e0bc45a940df8b060ddc660409f99de160c5c84023813e08e4011842f042a06a41c2842b00d602040b7849f01b6247449093bd112e04dc07f97bf016b03cc8f083b8813f008c21782b4804707fc0d4843d047202d4051829f054210d4b2b836b004620340b583a90bba09bc29e930a80470dac21e8239053e10d415080b5035207cc0ff81f908ee173404f80df004615fc3b540df816a580a04fc1f903fe027c14d8301095e04442c7830c8047595c01180df2cae0504153855d07520acc8cd930d25e6175c18a8608854f4d3c99382a725fd11de0d4829f054210d4b2b843d0472028c3dc91e7016a0f4636d949081bf15fc06f436b887a08e405a83d106d607cc0ff85ee87a310f411c81f303fe027c1e8829f086a06a4150965729210a7e14f843d887a06a41508477086a0a84b2b84e183520ea4937443d849e10f2195c50709c10226044832a8a2f145c19545e58e920caa28cc5190655145628a832a811f023c1954087810e0caa2a0c619065514f6308832a8a27144c19545118a220caa287c50f06551436286832a8a17142c19545098a120caa28dc51b0655076e35181da813318bc04c438f8bfe17921acd44706b10d4e315838e82f305e41a94339824e0ce226ec1cd0dd50bc61b782f088a7114c33344d5905a071a030c0610dad0dc60938370889b049c07843b388b20eca20bc7090a790fce34b84d482af1a940ab40eb80321bea04bc0eb012d0bfe33c867d089904d65c8823f026a204444986a3113230b459d8e8483cf187c19540e18506393c0708eb3290e22ec435896b1d220bfc0f38e9e81c33acc6f98e4f082e0fcc0708e9e83cf0f5c35384170d06064426e8e910d6e18340f3979d18811376b9783d681c306441ef81cd04620f5c1d384dd087e0384a8b972f039a1c5ca3d86992419016ea0c805b1071069e163978d052902662c585412a66069c04c45ff8d7249942ed939489a7150c39341a18342134a237c2f7090a12bc23745f5af0a0cba2f2d263270a17649c644c7898e2e42046c08d0655178e2bd8bed2826158c77e96fc8ae715cc195431f84320c7a2dcc16b255101f639f807d0d4e50aa2c1c3850b71131e2c184c70f462d8a2e1cccd16820ddc69045b987120dbc6cb45858e4a000a2b5c15b1c7914ae37a868d0d5d13ee27d832a89e332144278ca689df37cc26ec41d1c9d135605180c080030004b6a84cb8aa210da1acd4292b9e0d62253c4ef0655128611085ff047112461c18389099d120e0d4847786f6049221dc4ad12090e3604581a8815f0bdc3c680af022e30020dec4b7288e1c4c3aa83dd03790bb674c87f71bf103f61768b8a802f35e440c8d4480274f0c1228903002e004c4e54017802e285c07e4311871a0c448cb8313235d0c46188831526011096174853b082601aa20cc1690161105618e832e83bb077420c841517a907760ee8bb281230244195441f80f6589a1fac52b06550fa6b9a86e0815310c40544345868a0caa1dfc5e50c9a178a1dbc3a903510e3e353858b1da2188a1b5c60b2c250d7e21d910a86570cac1af8e2c86570cac1b5857b1ccd0dae737832b06d60e3c7368cc9190e12aca068d571cba0e0c32780d701ba504c614438f908e39ba1b5c68716f90d7e212857b06550d0626a841b0f36111a19ac3350842107c2b643358992107426a406780ce15ac2c281610c29019e03386cf092104062598100865b0494150c2a1059f1b8411c42a184420a84bac833a85432ab4242912f065a1f04058816f01e60b3c48288b905422c92196d3ad03650b66766822c836b120c0da4293ae2a26f419a425b867e040c1fa83c104b613da148c16b0af60a4a147c57b02d507066f98eb10fee3a42058c0b1038214ea132c2650ada11d4248426588e211e425341c182ee50341eb81c102ee099409395bd049e19cc21e8339252109960bb83d702ea4f5422897bd045905d60e0812707ae05dcade824f01e21e3c196817510de0094a0694ed06c21b940924175804a0a44ade812705ea1e3c9ea845108aa0d7c3d882650fb60d6414785770e260cac0ba82d911d2157c295417582ea13c44bb432d8382049c1eb81772b7a048419291c30437086c10a4325868203ca12cc33b06d2049210dc373067507063668176816305dc36686950162070410a420d849e01aa0e0c24f00d6093c20e81cd27c102c60bb8695077e0f5c34881c1041a0e141b98259043616e431080b10995096612785af0bea1354058c0b10e39086e24c87910926086c12c83250b86106c1f480b184d202c4116421b872e12643c884930e3a0cb41f482f311f61f1c1dd420d8f22124c12786170b4e129c2b6820d08f205641cb82fb07c612841928259065a0cbc17980d7043622ac487882b032d0c961cb841308f20edc83f83248383093c1c78745072e0dac26e84a708ee083406e81590382065a348c6910e9b0dac10a47458ada0dfc2c646918d2203621c7c61706fe14d219cc38f06711a5634a81768a5f14bcb378c0a8d2b) (ReplayFast.packedGroup 6 0x2941f98aed0af6348208cc01706d618c407c808f0232442c215838e82330b2415782bb2226441cb54910481f30dac1b886310c6e029400b860d01f2046404791188233336407c82c71a1a1e6c60340f984ce03e4678838b09be5d8469040f984ce0e141c4837b1a9e5d8472740a586d606e431b80a5101a5d8404f82f728a102961d286310c6e03e480080a503ee07c41d980e5071d03e607c838e814b18c41c780e509b620bc40e4017824e07ec0fa81ff002e029431b863104860ecc08e81192002075424583a50bce117c17e43a58af6027a17ec8b3071d07560938b31071e56ac26d4119824e0f6408c8fc52ede0bf4228848b03a90bf6bb2838e8487029431b80170096049c08e880d04ce090c9f291d2848704ac8c8855f1492090c2bd876a84cf1c541c2850284874adc961850b25a504760528017024e047404f9761166104760528631002e04740dcc57b02e1047609384930bce12cc1c740a586d6005e0938017023a0bd4052411d824e18bc17a81b9018204720dcc83302eb012c10a838b02e904760ff880d0b7102960ff81f5246e005c16380a508124a9425383b8814b000c2ed9603002e049c0ff82f52549005e00b8631058e07fc0fa804b0af6174405284a702020e2c7414101894e38d2052c57b254a472425d853918720d3a00bc017009607d43189561069e0404aca8566802f012c0fa81ff014a18dc3189561024e047417e81b9002e5d84133880d1042000c121828f09764aa20dcc1010ace06e4704421b9662428c7e294aa8097012c2bd821a84a32084128800306e6090a025c04b074a0dd21d4d111025e462a1bac52106ea366204fc1270a7e027a1d2c04b155a097612e836906ee35c212ecdc3070634da116c25100060dbc042421b809608b4150821a845b0964025c22d0096024e1eb83830716024a025c4b72f7a012c12e889f279a08b41a7c8210006090c1c5872484bb012cb9884b72f7a4f3400b404b896e5ef49e6804b071d05c61a78cb907060dfc677404b8aea12dcbde81710d5208b4120876b04ba4fdc8f48301009613a42ae85f484bb0d3c65c83831a4108b625b822d279a5ef412e83a50b0203149f9974f144e008c760880d052a000c042808f051e44621d2c25d045a12dcbde93cd071f0b1c410800304860e14042c08519c9097611684b72f7a05c49e6973104ba005e16388210006090c1bf801686130c241a6422d845a02a41b5c127020d0aae15592b10a1a4af2155c5130a324ab2143d1890a264632116c66d0459075e1c48cf0831f0e24627412982520e2c1c28d0a825338ec1c48cea820f06a411c838506f6024e196821480c70a1cab585d3050e0e3c398926f28925afc006809325ca041c89b803d0e0604a487880630b32189415589608253041c3989449001a4b9489b8703007a54dc89596bf21fe0064b51818f025245141b59143079a0614ba5880c825344ac86f94010fb645041ae8128831f041c3989449001a4b9489b8703007a54dc89596bf21fe3b5c76a87072286165c0eb836b031e45121b5c59707da1ca409d89a70557505c27241d7a27e189c86983171abd041e3989449001a4b94a9b96bf0ba65a8c28b934524a6410481f91e52626041c0eb82ab031e468413088c50691063e2aa85612af904a61a1857b0675041e017934524a64c4c9a586fd05560fb4394805311a22354a2d891704c604ec40d83a726921f84aaa4093850e1cc4a2480552a6e5afcb51838f2212145c1d2818f005a024c2af925323ca4c4c083934a812700b42ca85d3065e0dac092926f005e0c5c754931925b2495c09482ab03ae024ca5d805286d728548cf91a922fe014c0eb836b11a90e96143838f22121cc42fd83a50e12157cab480d1065e15ec26583d302490e9628b9041207e162cb3e84372a421c1c3f2854d09525002083c3ed077203cc174810708160cea1c7c889050f4a542888509226e157494a85110a1244dc2af926f227e0cbc2888509226e157c86983170e125ae48a08723071e50046b887630ed6451439982a50baa44ac130806911861ef4a4984f5050d0e3e2bd812486d7258c31243238d4e10da18ac0b900450bc676e840685db014c1f6959a85670034275415f84fe000a0aac15502be4dac2ed937682bf175c0af429188f62fb20fcc08f011a135a0b0c0d701ba505431f4113901a4462011c0230aea0076003802305661dac178801d062a1794089843503f207fc0f9836b101a5ce41488323071e31241768e9902c248c2148c80d05224b4a1c7c1ff03e6044c21a81f906d65ce442383238646311a1b5c67f2782162c4f4802c86473a5c0b09214862b0074011800705e2044c0e6941f061b211c693401d800e008c17882b30ed607e40f981ff061a5cac00e86572ea90c36b9c8c411a4210d46f981130d4e10bca998607101a0704748959d02c22842178c2b3000e07cc0ff9603144e0bc40d082a685e3001c0ff8a272c060acc3b581f3071e008c3408007056607ccbad842f0102325470a8e7b0afa069c14a8b8b0f320e94af242a79d3e179468b4271861a2e420a0d60310420682003c2a705661dac15382f1008a0acc01181ff0aba0504bbf83150abe1974191832f0bea5ba4138800686473bfc3729491195a32dc4278cba862b008c0ff832285e30bc415982a70ed50bc617882a703fe)) (q (ReplayFast.packedGroup 6 0x39c1c4838501c601cc01f804b00ee3944341801f092603d203bd7611ca9012e3c9803f01ce0e241c287991ca100fe0398213007e20cc02588b3015e0a0a025c101009601dc07380e3023215d40f341018af6038a07ac4531081039e678837f19720e2c0398213007e049c073839b1166007c057812281cf038c03980f50716012c03b80e7180a37cc20e81011a461a0c00f8493072a2f34488410190660542073d7611326349a025c0e3009615ec08340e38096038c26b83850b35038e09380c1067201dc2ca8073009600fc19a80e309920e2c1eb80e7083611140f140e3870a085203bc077070a08540718077070a012c5ea8073023a0bdc3548077007e15d40de8101037e1dfa080c08b070a0404163411987120e14039811903d637ca080c03f00e604a417b81bd024e012c0804129842622cc36c80af896a116441780ae823b136403bccf106fe32e408e812900ee5d846934129823a01cc19c8447099212e417b838b07e20f5a08ec99319e102be057881e8203030c22284dd0202452208cc17101ea047201fc03f0aea046208ecbff0712308208cc367007d041e083838507122f4a083c7511761038e71e83851a1900fe08380e3007e049c08c81f901820d7a08cc57b00ed041e01f81dc81c7049c01f80c280ef01dc69083851c9d01de1c581d680e7108c1c2836f1b3100fe07180930af6012c00b8093000a0dc401f807700e6041c0b880170c4e1d9c39883a9023204bc28b85112355041e093811d00ee041ca51886f075205c404f82f70252051c0ba85170b32165c87a916b030a5bac9ee4175a2a204bc8d641478a36044e28a910c820f435408390e10a2a4392071c04b002e024c002803f00ee049c9f280e3013e047428082b480ef15740dc832f063a0e92039c093007e00141b88017009615ec0b8940d00e6054203ac76b07e901ce1c28389028e320c6108e011ca22fa433e8481117222644db821f02a6153ca1185cc807f049c089804b10de044c0258127012600fca69807700e6157c2bd894907e901ce002804b01260dc42bd85630226049ca7694d30032048417b807300ea03fc06b839914ba2a8c22d817503824f9ca2896eb2d3e08020e0c12703820e2c091c9e3024507066798cf5108e33ba0bac3850712023c641830b1ca500fe01f90a28227024c0028017009605d4089418f9c6a040c6424175824e00fc05f807100de15ec2af809f023a0d744a4817523e247d428591fa82eb05d48f7851523ed05d6284850f23e5044e0898093000a012c2bd811d82ea0e2c1c2811c82eb051c081818f1905051e67483891c650476683810318a9046688785092219044e049801721b215ec2af810723e214643b591fa820f145c28d876b23e503e6011803f21050016b98800481c715ec0494005812615ec00240998e2a0ab2002c00500cb049c32385c2800b0314bac84390046024c257942127e6005c07c820300ca001408386590f722facb7680e30d4e0262071c09328424fcc3dc8beb000610e414a80e3010a16041e841078cfe172c32e86b680cb03e421c8023095e50849f9880d00ca005c025812722320ab409793b929a6464207cc43900460894257942127e6049c0f7810701f2203488c82ad025e5b8c8c840f983de024c00b80f8820f024c257801701f20192071c2951042038c00140f9895e5084b9e972f08aa0a5441083590341019621c942127e61c541c480648127024c093810700a20a84092805101f20cec25784392e0206cc3e081190162044c7d788ab277a0fbc7ec83b8823303e4089805106760dacaf9816e8227012c07940f986d20cb4028c36b02d205d200bc127002e18ec31980390366005c31d8127018201ac00b863b0c72049c3198051058e1834083826f0b4605d2028c0170c760a8412c80f9002e18ec1508051024903e600b863b0c660a8414a892d089501461bd8127002e18cc01c804b0c76030431c82a101f2183402887750dce12e436f834080a31f0408980b0802f005c02880c482270bfc4148127018206cc092826f00d603cc174829307de0e5c184405180a2049c00b8439020d03e61eb83830249014600b80510189038e04283890e49014631880170c6e07fc02840a589d60fd2028c435087210bc0288a27000608b404284af0712023ca10880d2232019614781c080a30a540629421087212bc1cf403980a2113a00bc0390af6029400b837500ca10c414697d9059a1cbc39697a880cb00e4318834e807308843a6804b024e029406082a5002e1f0417a84d501f210c40fb80b11066038c87d8039221e04648899537220e019439081130c5e047488c86f3042a0dcc30d411d8f7213f2089c16b022500e60fb90fb03fa43ac3e08431016220cc09380c1039a00e4889850b221a0474169855f0aba0cba08ed1130a16443476482eb04d209acb6a85330c5e1ab201cc147054a0b6c1709107220a4e840018987223200e40b540e3814a005c02581270e9a0bd407c812f01c6047416d82e10fba1f6c551812104ae0cea01cc59500710476143855f0555038e096874d0096049c05280170232038c47491cd0a32157c8e340e387ba01dc090886f294633143c9845101c504660528017024e0bd407c82db2d461f6c12b835d067503e688582a3025a47142af92a30a1a146495296a3254d029608c80f906d6) (q (ReplayFast.packedGroup 6 0xc606980cd0ad100be0628282805b12bc25f95a727d1002e38282e5005a0154005802f025a4452017c055005a00c419e802e80631c1400582db251500be383870500164b5c01d82a50dde1d7c38387050e160b94017800b2d7e55ac2e982db005a015401e80630062042c27289250f7a3d0c394811082170a943af87070e0a1c2c17282db005a00bc01d8055001655acb5f86d1289200f47f685950b3a042c7dd9267240a07f41f594090c8a0f1cbb585552c8d042e01d859d0b2a0a943af87070e0a1c2c172802f00165afcab585d30eba0b6c01680550da2512401e80630e12048c0859307243e3c2c09a81fd07d6502496c8429078e0fb458d8b508247230c3de805302234b6478592c88217165401886d1289200642e986ef2192098c1d387f500d24b642fd8f0b0bee429c2e091b10aaa066a034c72905d9018e881917122c23c2c96c80618e521f8c176403d8daa1bbc28b91252266440c8b8803d0b2e139449287bd00c204fc029916f07be4fec96c400b80aa00ec017802d05b60b9438582a5001601a488291070d8a23c4031406980aa00b4096806880c71b4436a8f43027e1ca41ef88cd0005002e02a803b005e00b416d870b0eba1d7c36980630a2e04b493b92870626002cb6f92ca80c700ec01682e50e161c1c37782a5220a444488c8597007a018a034c02d0eba12843e9857d1721015601d802f2d461d7c02a8517239600bc088805500d25a8c01682db0e1646fc8e083130016042a088d6a30e0a473a085c02f0ebe5afc02a803b2d4600b4385875d1e1604d4a7091db237647fc189823c80ab00ec01796a3005a0b6c172870b0e0a1c1c3ae875f0da20a9486e90db21ce43a436288c30f7a512402a9539026a0442034c02f2d460b9486c875f011a00ec28b802f2d4600b417287050eba473c0e480170fa62fb201dc02f2d4600b4384803b05f200ec017802d05b61c2c38487050eba1b4c959927325060c4c00596df256900ee1728709221900be3ae84a100760b94384910d255a1c14384803b25661c14383962d00761c2c38492730eba1c1c384802d007601a4152802f06260e4446187bd1e7627840cc833702461f4c41a810a824753849c0410b805a1c2c38487050eba35cc31388d91ca2109c09e91c680d30b6c941403b8ebe00ec28682db250a1d7c01d850d005a1c2c152810b04c24b0403488f113c1042e382875f03c600ea034c6c524e900ee172910f0ebe142401d806905ca0b6c883403b924a230c01d802d05ca1c2c382875f0dde0a94085803d13aa1b14131969109ca27448b083a721ae16540fe83eb030236ec02385550c86191434280270d66149a085c2e5220901a6152875f0eba1c1c382870b05ca00b408580690f7a3ceca9c833729c2449c088c02d05ca1c143ae82a529c245bc18986c5118e262c3e981d0821701a41019171007a048c1c8403b805a0b6c172870b0e0a1c1c3ae875f054a044401d810b0406456c89a917107225314091c8c30f7a3ceca9c833729c245ca088d0f321de43b487b8069007a0e4446187bd1e7654e419b94e121f1042e085859d005a0b943858705224245641da83130b9d042e2ce803b005a0b6c172870b0eba1bbc15284e5124a24bc3de8869021644740348f3b2a720cdca70912680c759741c8402d805a0b94385875f00c64a5a016c14308c2117c3ae875f02221b44a24813529c2003400c8f0b2ad6543cb5182e5094259c4121802d2ed6581c2198555044a061409141438eba1d7c08886d1289204d4a70800d003255ac2f68f0b2a1e5a8c1728249094259c4121802d08661314112818508ae1164bb585550247050c09183f700064a744218228814758b40518586826b5a8c16d95a706b904461338259054a1d7c3ae82e505b6095c35a8a2902221c14a7082830d6609a422f8461092e035c21c8433096215f435986b50cde04d438785ad029a0fac1ab4135ae724a7494d84c10f8a04d2134c283087210cc26296ff08ae1164243870f253a4a6c3e28df31856197a133c2570d6a28a416d875d04c20a0c332973c84c31d7c3ae95a684b30a943af875d05ca0b6c12b86b51452044438487050ad1044638587090e0a1c1c2aa86272526096446187bd0222099c130913e84cf143494a4261a2564fe489c8f3b1ae60cdc3e294e12281044693783110a1a044212cd26f13aa0c44286913f04c2434a12bc75d0941090e3ae87050e0e58b4141422daafa5d3208dc37516e6046c5af422588720facb9c40a3ac5a028a101d3030a1a44a2100c4710f6907ee4b58e9883e3102417841efa9760d220f5d1152566078e28692be83af208400183d5010b021468b41d5a222143c8874113a226044c88841c18ad6308a0dfd2a52546142c95341bd82b208320dcc4a70a820efa0bacc6909ad051e4068067030248b2094c53b0af604a45ed412f8d020762094c12f094215f425085e317da04a458f8bf5174e2e7c5db810307060f82097cbf519921e045f64129a81a048cbac804a8247048414287bb17ea0a448e84075818601d208ec61d172214745e94119875a247a088d0d3062e44fa06fc11101be142c28a934c820f12ac0b74101a84205da07ac1030771039e3e08418815f13341bd852e80ef0c141a640738d42040ca1e84c280971dcc5ea403f89c633c41bd8d4e803f039c1c2837b1a9e) (ReplayFast.packedGroup 6 0x994028812705ea025425e891d277a02d204ac67100120d1a040c08d027101e6a51817c807b1c4464f4027815e049c01380390a760d9c0464027824e02bc0608027015e00f4115862d015100f601e80af01025e740b5880d055900f6057979d049e00f411580d4807b02bc1278027024e121cb37962f0aca00f4046862d00f100f62438565015e093cb1781272cde192c01e8079a946060a01ec027015e049c316801f0b0d00c617382ef009a5e92013c027015e4ecc12f8030804f02bc040979d024e121cb3793ad282a58bc2b280d9012a148ca19807900f6038c01380e70392110406f83610b8a0bac11087610079039e2438095275a0364b17966f01c650cc03c8565015e039c1b381f881cf0204bd640e3815e093a04ac0af024e030406c84870aca58bca0a80af2f3a59bc07480df101a025407184f90151038e448860681bf1644040812701be0ab4a5181830abe59f206fc16b187e02a206cc0af2f3a08acb2780d58126029a057c127015e033c2f140af8aea0232018d3ad015e00c41eb8491076e121c12540af890e59bc10c833f015e092a013d4152c5e1594074814929ba009c0d8803881a7023465740c782e22d3c2688b9081671dac218800b009203b43b1406b8862008a024c76b00165002019c6a50a5900c62bd801e804b2084018401f8afe08e463295bd003e024c1508033004a06bc1bc810300924f6c40881b32f220fba012c0250771012611c80d701ba50540d940258afe08e4ade801f00660a84049810305ba035ca0a8025036500ce150809308220ec4298810302c20b7200fc57f0472007c45c816f09860ee200fd5bd02ee007c231810700d5007e44c857f006615dc02480b3020e5cdc00f40b38afe08e42bb80a9811a14ea035c0330afe08e42bb845500d6023c046817480d700cc22a857f0aee01ac634801f8182319411c80c3090608c4657801f04b649ba035c45508d611a42bf8c65047208c42378325067632bc1b781a918d200ce2bf80c12b7a15146328239041e1f0405883ef0a7602cc45c889901520124179806b00660ba2054c57f047231941f7853b016622e444c8577011a1f0405880c1015213dc2c6853506f20b5c11a841311b606cc06b8153044d02ce7ec9479080902a63e080b108fe15fc1f780c12b7a151410780a910c601ac1cb82e8815314ec2bf82390aee0234054830702de03d418540a98aee15fc11c808d07de319407a8cae80931e4c2428c97066240e40d94025a7b60492007d23b247e142c91c400980125cdc004843b0dc203040078239076e120c937400f82960122004c16f0dc208e41108049001e08544258177004a0dfc1b9812500120cea012c0490dc2009411c80c100d6085405481b3109605dc344849f079e037406c812481531b8411c8221042a212c06a4059818e0882007c025039a1b8417a8239001e042c0608445071a1692012c6e105ea08e41108049038e25ac344806b01b205bc02c800f01c606cc10a8125076e127c06e8db3123e009447088fd0ee101660b781c70dc208e4024868901b208844b5806b05ea14ec10a812501260164054849f03660cec08c8db280b33c8422640498942037c059805901a620ccbe2804881bf034c9d98168816759bc0b480d280b312d4bde8059021e587c033405981a606ac41984b501be44bc2178bc10c0650a4406816b0e7a02cc11c829501264d4c92c85d700b215dc31e40b383560fa4059848f0411037e0b9806681a7034c0938067096a0402069c23902ca05da01bc6130cf6056c2c4869d032612ac48396211602253c45c88bb102e22644a688a710d608742d081e50bbe1bfc01b850d0656219c3fd4067818201ac069853b04de039c06980c100ce057406381812f8a0b1c309816681ab1d1c0bb40d3842a030411c8093089a0994069806b05ea0e740d986c90979034e0b7821500ce030411c844d04ca06cc049849f01a60bd425e891f11320bec36385791b4e1632069c84b02ed019e06081c7018e09940d9823905ea019c04982150ce212f448e891f277a226406991e107825c5420740d399265c542d740678f8220cc05882650366019c0c0920d088a034c079867101aa087c33d826e81ab1f0441980b1115622649de891f23c212f41b9833b02ae06ba069c56d0c1e169c0cb97150d4a22ac9de815720ee0f8a063c747038d016604993f302d60b02024c16b0c820e8c0a3403181fa000a009c5b32dc1003e007801300b20302009c00f0dc2004a00fceff2ca209dc13a82cb0245004eb37800f0472007c00982f51569004eb3780d50091003eb37857d001e593c078400f8afa4eb4347966f001e1594b238279274603a408684431662031a007c57d275a1aa42289529048a004c3548451048a123424a824708b215f49d6868f2cde0844aa18149022215d42bd80f7001e3d8c08b80d3006203ec59884370376069406f40f78d5215f42288245091a550c0a481110aea15eca948455048e047c35495290e2601d2063c1dd2521004e34286a901ee05b42aa80c7029206dc4d78012824744dc89c850b227903eeb23845908a21aa43428ac12a62084c07d8741279d037e12080de8223519c2d88178821706f40d940cd8ed6002c3b1406387022dca02ac5db24a1002e3ae800b018a1d7c383870501460a0a01ec5170a224ab201dc65317d9)))) (q (q (ReplayFast.packedGroup 6 0x36437680c301821dac03a91131352041c03490fa80c3036406f86ed01860184028814280c31114030408981122c7c0478bb28183037c06081290b76036437680c301ce0134028855d143e1dac000840d011a09c47f4409da232027488940c18192013407385bb01be036437680c300a2157450f876b0002030420640c981ce16a476840c182a20244b7f4089812202345a040878f7656542054069854e064c0a24061808e442a000c001222a0184034405d809a0254073804f0b7a157c2a8853302d61b5402e814d01aa164a034d2bf0a264b3a033c59302d5018600081eb222a000403092bf0a224b22030c7091fda039c04a806101aa037c0288551019a09540b54061809a553c04a80e70e123fb40288551143e033432186dd022e016c35896fe80bb013c0a693cf02fd00060008053222a146496740538e62014406640018002019c030953725660174997805305624d6a029c0c12a6e4cbc03b8fed2722154404392d900a6493c0d385d924d1014e3948fed0ba603a433785f924d20fb402988d51142245cac2813b245e58149cf405da56600040338fed2ad65154006805d25c9019e85990810e120342030c00122a6459c3848eef1fda55aca2a800d09d601762a8812480033fb43a1806722a63bbc060916100c245c4b0290f700ee1544043953725b244cc03485d301d20004337805d0bf20c9c88140619dde3fb403092d9010f01dc2a8822c80c303048b08eef0e863fb403b85512a6e44cc03485d301d20004337805d0bf201848814069834e493c2ec910280cf4acc06092b30a36019c046808701120324a9b932b01d2174c28d90a701223fb403b85510cde55f42fc92d924ce01a40e787e3245658149cc40c99dba4cac390924f153656fc933855f23fa4e5c8d8834301920422033c51b0e8603040338edd05723b74995924f2e9a2a6c93392d90abe47f402981ef2361019e28d80c1214e3fb40748001260e0b1426595372656157c8d880e90ba6429c7f680770aa219bcabe85f925b2499c1f6805311aa235c450887b2b0a0d2491591fd009e019c1ee40c19fda03020bad44b02ea13f20bbc0d501be03dca2581758da20aca060c09501ce1544060816b0bd205cea2584fd0032403a0b3c16722ba143c8b641678a22146c9c641098212062c0c68252821309340c3832911ae222c1458191021104be0979392815f02bc0b3417182ea05c40b940c18182039c2d4816a82eb05d40b8935a82eb05c43e6939c82e71f543e4935e82e31f143e987cf26b902be0b88511015d05c689c850f2279050e4b582828227044c0a185190a364aba0b7c731019905b694d929f013a4a620b5c66f009b11640264169a2264b1c28892bc82cf4d5489d8513269905968b293950a264e220a1c165022504fe09f814282cb4b1c28b92b082c3057496385d5257905760ea851b0a264aea0abc0e9018217f200ec439003904fe09f93710a124da209fc4ed0a1604fa0a5c23f2385050e0a1936c829308fc5c8414780ee029a088c0770221050e9b2851526d5018e02f8b4f00c62e4209fd3670a1e4d9209ec077042e4faa09ac0e9019a0124103412fa71614448b4412d85760b2414f4009a8360022095d62d0011049e2e88008819f033c004412586460022091c12f001101f603e8008823f17d4004411986a6002208bc49b00110446baa8008821f0f0c004410d87260022085c1d90011041ebad8008816f02dc0044101af0a002207dcf07001103deb38800881eb3bf400440f3ae5e0022078d3cd001103b6b03800881d753dc00440e98d4e0022073c6b30011038e315800881bf18dc00440d98c6a002206ac6310011030633f8008816b18ec00440b18d520022053c6b70011025635a800881271a1400440798d06002203bc6810011019e36884ea80b33adc40c8e2680a315ec004404d80121184262857b0db1011e26e819e8083151c1a2403385ee5d749f640298aea002200fc4ad276e44ba004c2cf005200cc556801f036608843e08033001202c433e8829049e0104049853b041a10940b782e9024a1d5c252839700ed0106019800900520b640234033805200ccb9882210052093c0198093054256f4053814b09c100ce014853b008210ec0194041809a120c020404d8a7600a4b9b8033803e08340d982210f8202c40b780f300660ba2023c24f003e14ec10681b3024e1ce40924041803e14ec085824f041a06cc09387390aae022c267401f844200a400f831f005301640938051012a093c29d8221021602d421f844500520104023804d11d257d43008577011a0c9486c404d80a2093c01482210a760254093810b016a111403c8040808f0884028853b024e042c05a824f088a00a402080eb0aee568a020c1270aee023487582e52e2e02f490a920b236601c4095921122fa142c2af920e805308842bb8221024e019c2ca80510a7606cc12780b5088a0104014800d054a042c04690eb05be0b94a728045240e4854905917d241e1bdcb2e8b1c808300a415280470082013c0268577011a4344886910501ba1c0cb2e89d4816b014429d810b024e0bd4110920d016a01048858577011902d6028824f024e0bd429d810b241a03ac1b38127011a2d5204ac2210f820252028c24f00a102be28d934e8153129c163405184421f04028809580121062028c215089a) (q (ReplayFast.packedGroup 6 0xa943b58055005e00940ae8057011e0094005802f00aa00ec02880410aba157c01f80530aa23bac774915f00b60494163854117b5015e00580570dda2c7a02dcee922ae0494054405780a201543768b910bca00ec3618025005e01042ae855f007e014c2a880911d92457c0928541058d00fe02086ed054a00fc0574053823e010201dc02900a25aac0178055004a01042ae855f00520144376800b0076503c02b8bed00a602ba01dc02f00aa009401480510016015c5f6803b0bca1eec0974057805e01540128029012200a40844055804a00bc02b805500520fd202ac057054a0184017800b00ee01442ae810100aa49c414184450196016a02ac2a500c20404005805d0aba03d402a9043018a030407740558aba03d4005802900ba0a940178061020201443768057004a06d404e4043a66a015499e402f80160a94010c6ed0052030a005c02900160a9401096e9005e5b52010c02500161bb40048051054a1dac0208043000e0084841400b8016015e02882a5033d002e00480250016015c2af804080af002c3768009054a008401480f8801700a401280570042001c00482a5029a04fc096800a807f00fc1c38b9080af0024020855d00521bb40028051054a02bc19780c6804b00a4012405387120df2012d53700a60a9402b88b700e2010c012405780a617c2018c0090111009637680be80471074100400b804600840048025030e001c0048023004200940e6800b266d009629b8009252e008c08896030309001e0f98006804700140118111058d008e2a185d30a96008c0108009004a105c0a6802f05c649bc9059291252a15742af83af094e0cbc3728d38804b002494b85430ba6152c0288025267e1754024934a804b150c2e9854b0a124a52011c051062a1c9a010c1ed000d002e99993390c524892004c009004202d402880cd0dba01e43b5800b01be016c3bb8023029e01fc07b402380a202d400486ed009205bc05980d50049002601180b501be03540028051012a0024018805709fa05cc36e86d101ee016c14140579d923fa428c8fdc806302d40bb4009804602d41fa80b501be15740738095000a01441418ed1014600242a886690665008e0fa8006803b38a44278e02803333c44278d28801b06841634007805201343768007022201dc006802301be07fc073801d2942208c018965f00de119400c401d8222014402481ff2c061bb400e4031815a0ef43f5813c80470034088960300420444028804910420c04035855d040a58140954021800a005e0288282801b0444b018005058e068402881110dda00142f580172c06045c16340078dda001c028800d0f760144835803100a2008435f80228063048400280510bd6160c010814a804b001401282c6800f0014028800d000e044405880f1048a03b47f0845108ba01dc075876b04363f1441083e505523392006c111017200c421881f10062014405c80b3001a10c4102800506021574b02812b023605b2018c00d000a0b1c05c8140801b02e4093800c803b06fc002814502c9003605c800d01be0014028801d0de252842f5801702c9007600282c700a2000c0a185ea801b00141638051009202cc0ab8116800b03140028095086a037c00680b701ea508437197c30e1a117c02b87e701ed0036376800500a2037c05a8031086a10e4217801d03ee041c006876b0242026404b88768133203404c8b40801b1dac80a829d05361b4400680a4806312bca10803081ef039c2a9816a80630c6c0029731095e4fccbac86ed006203dc0ff80c481ef001406f80b50222014404e80f728521b4413b81d6813b20341fa855d000203f496992c30a26027207ec80d09e61c54047809c806312bc00280b500a203343b595a70e664fa4bc9402d82c63122011c1210319007e6bc80dd18910016002802301890016014802d003e1bb418d81111042001200fc31b0222208400f802d00a2147cadf855d02e21612002c0af02a2001407e401f805a01040889429006210bcac68505003d00c60168041022200c4014875480630444410802d008250a413986ed00a21eec01881a5000a131c8ba939b270600a428b41a590421eec2959360806301443dd81cd010a1c9407e852b07124d748a0931b04f64d1a016c051006200b4217801f0e6600a4066402d8336069408884390dda00c40288029019a569c399802d0a564a7400280fd271e45d4288939a834b01440cfc0290ed500c608888210e5e0444028842f225e082c104848507fe00c4378876480634ecc018419b8a52014a04bc229012e211c0a440238872008a0ccc52b23a1065e01591ec831b00ac8e8418b80a214aa0c3d29724164a640ef9292830b4a54287929882d305740b4402f80a225ac0178435050500be4b58051005d060ebce828282af2084001825101f9027e0718156807f027c20a803e81a3162c09a80d082ff064c5954179893238c20b3cbfb1f5e31720b2d2932532142c94a415182ce05920a6c6ed041601148414117822e000a0a2c0172aa1009601280030287005c08b413b90421cd440e87ed0801019e252836c8033006400684eb0daa1544033405d9586017208bc9392469012e094804a8213057488940d18052038c08940c187b61102044c0610c8501d64238e8680d3113c61b40618dda037c06c808900c2014406f80e30252) (ReplayFast.packedGroup 6 0xe60068025090a007408180e900d601a46f888bd112e24dc01c8041a82a009c59c4039801a03a41b28c09095a10b400a4025803a03a4006806b004a01a46f888bd112e35e41c180972b41009601283831af1009610c801d01d200340358ea3003e064c0ed401d8162329a00ac4bf001b02c400a86ed00a217ac376801d00a200343dd80b1024200943db8025003a00344278d98804b00340288dc30dda0144058801d001a052464488bd11da0f9c14180250f5608bca068d70803b1bb400680b100a20122006c6ed00a217ac00e8e890dda03a40068039003a1a4c0818043008e309c0208d510706037423e8baa808f010c081800d003a198424e91e110aa0e2c45e93bd0c9e21b448e80d7008e0bdc02d8475281a01740728e2b0d564f7c576405d81d250341c5885500a20b1c0d180ab01b600a47158aed2cd215ca02dc6ed01d2003401c86c0808f1bb4021849d01d2003401c801d0716007c32740438dda03a40068039003a01447298c45093a010402d83cb1ae9010602886ba80670e0c1e5401d8dda014400e82c316e500ae0288eb0803b0074012c0511d06213c71a401d820612ac7ec88b9113222f443680290dda03a4006803900a20b1c34984a70ae615bc3cf864905063104a0697b91ae1003602880330082009407482c7016200340e2882100de067400e400d80de00ac01280410956010c45f89c704da14ac0128041095600ac02188bf138e03a4163877d160209b43ce828300660034259804706c61154a9790652c1247148e687c90e5613ba023c04700560ffc001404781d20b1c012877d032600cc8db4043804a010425580e91f820b1a015c6ed0066003407480b1102a00ac03e8407083e1c7c1d084030966010a015c6ed008203a41638815004a12ac349802b0312011c037823b00ba22f43ce93ff10da17ac141877d0122393ca06800b00be348401185f31be5024602080e9058e213c71a808b805215ca037c6ed0082009405885eb0206063c4278e8280bb0104421803323a1011e376803301621eec021c11b0a56065a015c6ed01d20b1c40a8033001a02c402180470f7614ac015805d0bb647e2023d6852f56011a02ec6ed01621eec295802b2375010e40a800d01d20b1c073815480671bb400680e9058e02c409094a310de026c02e808b06a250a41aa834b14ba014403786032d0a5eac0198047018e010a045c6ed00ba003407480b10136101c028806f8dda017407480b1013603fc0208025001a0b1c64488bf138e01bc5f681950e4a1be4930406f804a010425580e9109e1c6471a879f04d9017637680e9001a2084058809b024201bc259873700ba0d6a037c6ed001a03a441080b102420144378886f0cc60a6414682970176331c3a592710032348202ec6ed01620484074882109660d5409d404180a200945fa80e9058e064c00680b100ba01040e28e570ff238a202ec6ed0162012611487bb02420662020c6ed173201040128bf501d20b1c0c986630cc2395c24e917b083a22f47448eb300de37e444b8103071617cc459880903b620540f080d7003e17840bd8e98808300945fa80e9058e022c02480412b2a2ac404880951c6e040c02e80978052023204ac49d22f64ef448e8db31af1024637685ea81171bb45fa802501d20b1c3098b991cae3acc42a838b1d6e008c0fd8df880931bb4259800d01d202c4020828d2f5617cca9784031312026c1b183a10c024ff40e1827d05cd01063768b9901d20b1c0128bf503260104045805d03d2040c45289791c6d010600c8d24804b02c400acca701623214058884f0023014464f400d805200340748643002255acb0181750225004602880e9001a190c05882c70022134c02484fb03422624972400d8052003407480b100ee580c020400d81ce005407480b1001a02440288029004a0a0c03e84fd12d610fc089855d039619aa048c0e90caa1974048974d0e76147cad585c6812303a4028800d016200a4012400d802a03a432a865d00a2066c00696090e5e540c2e3400d81d2003200ac0e70dda005405880e9038a0fe404d80290dda03a416380b100a2569c1ae80910a8200ac8e5401581d202c4073801509ce493c020c0510049005607480b10caa19742e48015008102463768bed17ea02c409087bb08f60a1408e91ec811f002432140898dda2da40c88b2a80ff1bb4b6081c280f71bb4090405b8dda016c5c840778dda0c82038c6ed173101be69484211cad01b60288e8280d700140944063acde060a02ecaf51eb5016e6ba837f1ca5013e42786c1008a3a6200ec01d1c450116144855a802b01eca714011802a003c2ae8025058e016c022804f0a4a082c00883fd02c2054202dc00f12ee04ac1414025802a0b1c007855d0efa0094022804f1312074a012c5410dda4aec96392c9094e05743e78c8b017a064c036923c802b003c004864301920a0a007c00102ca014437686bb00c50006180803102ca03142168009009a039c04a80510dda003c08384b1002a240c2a988210002000c3e98724801f0c0401880c5085a20841808031018a10b400481c5004a000c13f800e804b0c0404a80090c860b1c14a8025034e50842d5845f01ed015e4278dd702b2308a02ac0090ef9014e2788c9e807f37e44278dd6807720840af402f8b7e0282012c2c7016e0a52005c02900a2))) (q (ReplayFast.packedGroup 6 0x1b4744979d00e90016010829500860014019806d004e509402d8497095e4eb40648050800b00cc036801d0d420014063802b00de00e401e80990956322445c88990052028c75e82d7167601c4042807d01ae032c071858b013e0f1406882b7004900e6019802b00de0014063810701e606240428ebd115e229c0148086806700cc02d8039000a019401d804b020e062407d80ff0052048c046860d013a22544538c9b03d100ee1818ca5174e2fec067809b116200a401d4065806600f4556865a80b759bc01e403380b602ec01c806100ca01a4623803309563ada034c0650132211c0668c4880cb009ca12849700a1018674388471d11016e118805b066e01ec05980392385016ebac82811b8d00e60348065007202ec020c485008231a41868d288083389c4238e28807301840348041007202ec24296372eb231b2020c005009500e603480610072356cbac8dac807306443e6806500c21f4c00280a701321a8c45c88bd1176226444b886d114e15c40208649005202340398f53010e016c071809f0072157488a4087811a056c0f381e480e7311c4238c488087005c010c021058e017402180890102034c04380ff281a0174021808924aa01cc427802901c6017c02a801f1d32023433d80ac810f021c044c029281a017c03c805d0012010c5ea8c231a9e023423e809b017a054c08c81c0810f01e402e807300121d3ca06805d008649541d5807300be021c02c8029011a022405e889702a6056c490811902f23842043c05d00860202039c029281a017c03c805d001201b403f80c700e202342398073013a022404b809b0122043c037407380fe225c49081792f8a025202ec05d00da01fc00886a301321274a06802900be01c405280cb0136031c006806e80bb01e4a06802900be014c02480730d460264065805500b901ce71a884f1d11012624e84ab1cad0086bce8cc9000a0084036806f018e004400e8099015622f4a068029112e01c4046809b010d0086664940d004200a4a06979d199202dc3f880f50eee00140248073185e2e7c6248bfb181612ac352809900d2032a039c0af176e356c62e8d791abe02ac3cf80730cf6056c0f38789117102be04d847d00d203540578ba7018a324a06acbdb1cea0316046815b017902be034847d013600cc23380ae804339ec0108ea3192a359c2558032800f001c06240d380f20172040c6c100dd00ee44b8080806700cc01d40519c3e00ea00fc01f007500b6028802c80ab014402a405380a2014a04fc6ed013d03460288134819f059c01d4027804e00ea01ec051007903369ed803a8103020401d40cb81a600ea064c03b00a20972063c05117d901ce039803a804b009401d40c380a213ba060c233007502fe02880e0811b023401d40038006287a05ec5b5007502ee028867480bf00ec028805e8083010401d40b99be200ea05ac937007502ce2cf803a8163000c08640af997e00ea056c131007502ae261803a8153000c2db40a797d200ea052c64f0075028e7d7803a813b04dc01d409b81ba00ea04cc1030075025e082803a812b0144711409180a2370a044c1390075021e099803a810b0144748407f80a2393a03ec0511be501de001866e80e301446b8406f80a23102034c383007501961c4803a80c70e2c01d406186ee00ea02ec003014d016e6f48d0d2ce636da02cc03b01ba007c4278d4e808f00ec01396292c5d00c6634803080731bb4028803880870144031403b80a21bb416a86ed008e2dcc3768b810dda2e6401d8043165500ee02886ed17222e643cf8059000a2c7c01d940d2f3a02dc5a78b21140a2d7caf98b4100c2002c5c393ff1002056c5b397290302045202cc003028d0126376805100060014071809f0b163b44068404780e21bb45b986ed000a010c58f8b2b16d2022480c88b9113223f401d940d2f3a02dc5a78b210fe20eec4988b6712d62e1a021ccc9007701443768b91108e2e5a01cc09f01a1009602880648043113c61a401580a23482003c00700ed004e3f3801280130024085400d8dda033a001c00d002a12b407480030359005607480031cf61bb401080e90006113c5c58295002a02c415f872506ca32542558033281a359a010c0e90792000e02886ed00062e4400a8847001a02c400280e9004207142569421172d008607386ed0006003403580b1004205fc91e4021801a00840354003801a01ac07380430006009491e802180521502001c6ed008600e4073800d00d6001405884ad276610b400194a310de2abc0e9942502f9000e0218039008e00ec006842d000a008400684ad01ce005403586bd1086000c1fd86e8808f010c07380e92b2a068403e808680871bb401c80e7001a001407480b1038a026c1fc842d00fe00ec1ae93fd29323cb40148168807702c43dd86cb033100e6062800c804b003400280e9016200ea00ac015003b014475940158dda2e64744800d00d6007408180250072064c00a86ed001a001407480b1246a026c8e1401581d2003400a8389004a121402182be802b0034035801d0206009401c8df1117a225c49b800d00d6025c00a403981d211b200ac039004a007408180e90d260b4409980d708da003424280e900d637c445c889900860214a06805920060b5c0a98047002a18142578d80808f00342198df88087003425687010029) (q (ReplayFast.packedGroup 4 0x21ac0c98843005206e2006c00b001200b4002806b017222f444b88b91132026400e8eb7016a2cec020801e8013005c02e800b00f2002400680150042006c00981c1003211f4a068d4e8033008400a800b0031008600580811845006e4b5800b001a005400d8e571bae015c23c8019a81a017c00c401b92d600344278df902b2503423a80630016003400cc059017a00a40464015801601fc00e806f093e11d400a808512d601f4a06802902b2017c038808d013602f200ac07f001601bc23a8005008a1fc483283f30926030c02f83188027002c00280630102213c23a8e99009e056c33d87f1025641941f98777092637e402c8d79057a1124111400d8e9e031a005c0050ba6024c108800b2cde013400b8ef92e965e7ca0380130ab201da005c00b001a5e7402d400d80a6002e058860d001a08440028021004a0064063801d002e20b477c974b0016021401785590151002e002807f22f622ec43580bf012a064c34f868b0cee205403e8801281a002c02f8071002a006c2f98090803302c401080050c1a009404c869f0422024c2e9801700aa01244168ef9017222f444b886d016a006401380a50196035c06c80a102a6004c03b85490ae21e7c0c58e571d32008c11b8b01007e1c6c7144027a81a017a012c06b032602e4af480468043) (ReplayFast.packedGroup 3 0x2800b001201ac0018833199200046468c2f1d12241c01b88b91cea22644b58de302b20304a068d5a800300a4002869b001201ac2a084a70002064c04c80b912b622ec328830e8003001425385d3001201ac2a080031992122465380110f3e019c63d8001006200142e9800900d6150404693872c06458a000c009000603d400285d312b200d42ae80008007004c00680050ba60024035803d0426041c091804d0052020c046808f094e000c0078007221d0036006801380c201b2006c005001201ac05c88bd10da02640458009000a01ac04c869f0026007400687cd0052128c06540138012001403580b91176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37735 : (runProg 6 (evenMask 217) (s37735,get4 s37735 0) p37735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h60 h64 h80 h88 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2979,Z6358,(R u1 Z3 1)⟩,⟨(R Z612 u80 80),Z4083,(R (R Z7173 u16 16) u80 80),(R Z612 u80 80)⟩,⟨Z1407,Z5078,Z1407,Z1407⟩,⟨Z2236,Z5659,Z2236,Z2236⟩⟩,⟨⟨Z141,Z3372,Z6552,Z141⟩,⟨Z941,(R (R Z4410 u60 60) u124 124),(R (R (R Z7411 u16 16) u80 80) u88 88),Z941⟩,⟨(R u29 Z1510 29),Z5263,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z5831 u103 103) u127 127),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z308,Z3568,Z6770,Z308⟩,⟨Z1091,(R (R Z4712 u60 60) u124 124),Z7534,Z1091⟩,⟨(R Z1814 u103 103),Z5380,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),Z6036,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z508,Z3797,(R (R Z6932 u16 16) u80 80),Z508⟩,⟨Z1216,(R (R (R Z4880 u60 60) u103 103) u124 124),Z7763,Z1216⟩,⟨(R u104 Z2073 104),(R Z5520 u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2758 u38 38),Z6196,(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3048 u124 124) u127 127),Z6422,(R u65 Z29 65)⟩,⟨(R Z695 u16 16),Z4175,Z7211,(R Z695 u16 16)⟩,⟨Z1430,Z5144,Z1430,Z1430⟩,⟨Z2260,(R Z5701 u127 127),Z2260,Z2260⟩⟩,⟨⟨Z173,Z3427,Z6596,Z173⟩,⟨Z986,(R (R Z4503 u60 60) u124 124),(R (R (R Z7432 u16 16) u80 80) u88 88),Z986⟩,⟨(R u29 Z1564 29),Z5308,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2396 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3617,Z6797,(R Z350 u103 103)⟩,⟨Z1121,(R (R Z4765 u60 60) u124 124),Z7581,Z1121⟩,⟨Z1846,(R (R Z5412 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u49 Z2579 49),Z6074,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z538,Z3848,(R Z6972 u88 88),Z538⟩,⟨(R u93 Z1292 93),Z4923,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R (R Z5548 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2796,Z6242,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3209,(R Z6456 u88 88),(R u65 Z63 65)⟩,⟨(R Z771 u80 80),(R Z4250 u127 127),(R (R Z7302 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R Z1463 u124 124),(R (R Z5187 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2291 u124 124),(R Z5737 u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z191,Z3467,Z6676,Z191⟩,⟨Z1003,Z4568,(R (R Z7457 u16 16) u80 80),Z1003⟩,⟨(R (R Z1654 u88 88) u128 128),Z5329,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2494 49),Z5962,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3680,(R Z6825 u88 88),(R u104 Z392 104)⟩,⟨Z1158,(R (R Z4796 u60 60) u124 124),(R Z7645 u88 88),Z1158⟩,⟨(R u104 Z1862 104),(R Z5442 u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2626,(R (R Z6112 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z559,Z3881,(R (R Z7069 u16 16) u80 80),Z559⟩,⟨Z1342,Z4974,Z1342,Z1342⟩,⟨Z2179,(R Z5580 u127 127),Z2179,Z2179⟩,⟨Z2840,Z6282,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,Z6500,(R u1 Z100 1)⟩,⟨Z906,Z4314,Z7351,Z906⟩,⟨(R u93 Z1492 93),Z5223,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z5768,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z270 u38 38),Z3528,Z6738,(R Z270 u38 38)⟩,⟨Z1030,Z4652,Z7490,Z1030⟩,⟨(R Z1735 u38 38),Z5357,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2514 113),Z5994,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z478,Z3726,Z6864,Z478⟩,⟨(R Z1199 u88 88),Z4824,(R Z7683 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5492,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2673,Z6153,Z2673,Z2673⟩⟩,⟨⟨Z585,(R Z4020 u103 103),Z7101,Z585⟩,⟨Z1362,Z5037,Z1362,Z1362⟩,⟨Z2212,(R Z5628 u103 103),Z2212,Z2212⟩,⟨Z2893,(R (R Z6314 u16 16) u80 80),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2993 u124 124),Z6374,(R u1 Z11 1)⟩,⟨(R Z616 u80 80),(R (R Z4112 u60 60) u124 124),(R (R Z7189 u16 16) u80 80),(R Z616 u80 80)⟩,⟨Z1411,(R Z5087 u127 127),Z1411,Z1411⟩,⟨Z2240,(R Z5681 u103 103),Z2240,Z2240⟩⟩,⟨⟨Z156,Z3382,Z6562,Z156⟩,⟨Z960,(R Z4419 u127 127),(R (R Z7417 u16 16) u80 80),Z960⟩,⟨(R u93 Z1530 93),(R Z5287 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z321,Z3581,(R (R (R Z6781 u16 16) u80 80) u88 88),Z321⟩,⟨Z1099,(R (R Z4724 u60 60) u124 124),Z7548,Z1099⟩,⟨Z1820,Z5398,Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z512,Z3811,(R (R Z6937 u16 16) u80 80),Z512⟩,⟨Z1220,Z4887,Z7780,Z1220⟩,⟨(R u45 Z2084 45),Z5527,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u102 Z2770 102),Z6210,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩⟩,⟨⟨⟨Z35,(R u45 (R u29 Z3115 29) 45),Z6430,Z35⟩,⟨(R Z719 u80 80),(R Z4186 u127 127),(R Z7235 u88 88),(R Z719 u80 80)⟩,⟨Z1441,(R (R Z5154 u60 60) u124 124),Z1441,Z1441⟩,⟨(R Z2268 u60 60),(R (R (R Z5706 u60 60) u124 124) u127 127),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z177,Z3436,Z6638,Z177⟩,⟨Z991,Z4516,(R (R Z7441 u16 16) u80 80),Z991⟩,⟨(R u29 Z1568 29),(R Z5312 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2412 109),(R Z5865 u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z354,Z3635,Z6803,Z354⟩,⟨Z1140,Z4774,Z7612,Z1140⟩,⟨(R u104 Z1850 104),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2590 49),Z6082,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z543,Z3854,(R Z6980 u88 88),Z543⟩,⟨Z1309,Z4941,Z1309,Z1309⟩,⟨Z2164,(R Z5561 u103 103),Z2164,Z2164⟩,⟨Z2805,Z6252,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3267 64),(R Z6468 u88 88),(R u65 Z67 65)⟩,⟨Z776,Z4258,(R Z7308 u88 88),Z776⟩,⟨(R u29 Z1474 29),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3493,Z6694,(R u1 Z195 1)⟩,⟨Z1007,(R (R Z4580 u60 60) u124 124),(R (R Z7469 u16 16) u80 80),Z1007⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5335,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2498 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,Z6830,(R u65 Z434 65)⟩,⟨Z1173,Z4803,(R Z7649 u88 88),Z1173⟩,⟨Z1871,Z5457,Z1871,Z1871⟩,⟨Z2647,(R Z6122 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z563,Z3886,(R (R Z7073 u16 16) u80 80),Z563⟩,⟨Z1347,Z4986,Z1347,Z1347⟩,⟨Z2184,(R (R (R Z5585 u60 60) u124 124) u127 127),Z2184,Z2184⟩,⟨(R u64 Z2845 64),(R (R Z6294 u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3328,Z6516,(R u1 Z104 1)⟩,⟨Z921,Z4332,Z7383,Z921⟩,⟨(R u93 Z1496 93),Z5230,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z5784,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u102 Z282 102),Z3536,Z6745,(R u102 Z282 102)⟩,⟨(R Z1037 u88 88),(R (R Z4664 u60 60) u124 124),Z7497,(R Z1037 u88 88)⟩,⟨(R u102 Z1756 102),(R Z5365 u103 103),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2518 113),Z6006,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z489,Z3735,Z6870,Z489⟩,⟨Z1204,(R (R Z4846 u60 60) u124 124),Z7691,Z1204⟩,⟨(R u102 Z1975 102),Z5499,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2678 u124 124),Z6164,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4036,(R Z7112 u88 88),(R Z590 u16 16)⟩,⟨Z1374,Z5049,Z1374,Z1374⟩,⟨Z2217,(R (R Z5635 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u113 Z2928 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2997,(R Z6402 u88 88),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4126,(R (R Z7193 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1415,Z5122,Z1415,Z1415⟩,⟨Z2244,(R (R Z5690 u60 60) u124 124),Z2244,Z2244⟩⟩,⟨⟨Z161,Z3392,Z6578,Z161⟩,⟨Z969,(R (R Z4458 u60 60) u124 124),(R (R (R Z7423 u16 16) u80 80) u88 88),Z969⟩,⟨(R u93 Z1534 93),(R (R Z5291 u103 103) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z329,Z3591,(R (R Z6786 u16 16) u80 80),Z329⟩,⟨Z1107,(R Z4731 u127 127),(R Z7567 u88 88),Z1107⟩,⟨Z1827,(R Z5402 u127 127),Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R Z6054 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z518,Z3821,(R (R Z6943 u16 16) u80 80),Z518⟩,⟨Z1226,(R (R Z4898 u60 60) u124 124),Z7818,Z1226⟩,⟨(R u109 Z2122 109),Z5532,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2775,Z6218,Z2775,Z2775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 (R u93 Z3151 93) 109),Z6438,(R u1 Z39 1)⟩,⟨Z724,Z4207,Z7280,Z724⟩,⟨Z1447,Z5173,Z1447,Z1447⟩,⟨Z2275,(R Z5727 u103 103),Z2275,Z2275⟩⟩,⟨⟨Z183,Z3455,Z6654,Z183⟩,⟨Z995,Z4536,(R (R Z7447 u16 16) u80 80),Z995⟩,⟨(R u93 Z1582 93),(R Z5319 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5869 u60 60) u124 124),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z374 u16 16),Z3642,Z6812,(R Z374 u16 16)⟩,⟨(R Z1145 u88 88),Z4784,Z7630,(R Z1145 u88 88)⟩,⟨Z1854,Z5424,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6090,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z547,Z3861,Z7017,Z547⟩,⟨Z1322,Z4948,Z1322,Z1322⟩,⟨Z2171,(R (R Z5565 u103 103) u127 127),Z2171,Z2171⟩,⟨Z2817,Z6260,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3274 64),(R Z6476 u88 88),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4270,(R Z7332 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1484 93),Z5198,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5748,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3500,(R (R Z6716 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1015,(R Z4627 u103 103),(R (R Z7475 u16 16) u80 80),Z1015⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5339 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z5978,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z455,Z3712,Z6842,Z455⟩,⟨Z1191,Z4814,(R Z7655 u88 88),Z1191⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5463 u127 127),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2652 u60 60),Z6132,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z568,Z3988,(R (R Z7078 u16 16) u80 80),Z568⟩,⟨Z1353,Z5007,Z1353,Z1353⟩,⟨Z2188,(R (R Z5595 u60 60) u124 124),Z2188,Z2188⟩,⟨Z2853,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,Z6528,(R u65 Z118 65)⟩,⟨Z927,(R (R Z4360 u60 60) u124 124),(R (R Z7400 u16 16) u80 80),Z927⟩,⟨(R u29 Z1501 29),(R Z5234 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R Z5818 u103 103),Z2329,Z2329⟩⟩,⟨⟨(R u102 Z288 102),Z3543,(R Z6752 u88 88),(R u102 Z288 102)⟩,⟨(R Z1041 u88 88),Z4687,(R Z7505 u88 88),(R Z1041 u88 88)⟩,⟨Z1788,(R (R Z5370 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2523 49),Z6014,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z498,Z3759,Z6875,Z498⟩,⟨Z1208,Z4855,Z7712,Z1208⟩,⟨(R Z2001 u40 40),(R (R Z5503 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2708 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z595,(R Z4047 u127 127),Z7130,Z595⟩,⟨Z1382,(R Z5053 u127 127),Z1382,Z1382⟩,⟨Z2223,(R Z5646 u127 127),Z2223,Z2223⟩,⟨Z2946,(R (R Z6336 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3018,Z6410,(R u65 Z25 65)⟩,⟨Z671,Z4146,(R (R Z7198 u16 16) u80 80),Z671⟩,⟨Z1421,Z5132,Z1421,Z1421⟩,⟨Z2251,(R Z5697 u127 127),Z2251,Z2251⟩⟩,⟨⟨Z165,Z3397,Z6586,Z165⟩,⟨Z980,Z4475,(R (R (R Z7428 u16 16) u80 80) u88 88),Z980⟩,⟨(R u29 Z1554 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z343,Z3596,(R (R Z6790 u16 16) u80 80),Z343⟩,⟨Z1116,Z4740,(R Z7573 u88 88),Z1116⟩,⟨Z1834,Z5408,Z1834,Z1834⟩,⟨Z2575,Z6062,Z2575,Z2575⟩⟩,⟨⟨Z525,Z3830,Z6952,Z525⟩,⟨(R u29 Z1267 29),(R (R (R Z4902 u60 60) u124 124) u127 127),Z7824,(R u29 Z1267 29)⟩,⟨Z2151,(R (R Z5539 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u102 Z2780 102),(R (R Z6234 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3205 u128 128),(R Z6450 u88 88),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z4239,(R (R Z7297 u16 16) u80 80),(R Z748 u16 16)⟩,⟨Z1456,Z5183,Z1456,Z1456⟩,⟨Z2283,Z5733,Z2283,Z2283⟩⟩,⟨⟨Z187,Z3462,Z6662,Z187⟩,⟨Z999,(R (R Z4543 u60 60) u124 124),(R (R Z7451 u16 16) u80 80),Z999⟩,⟨Z1606,(R (R Z5324 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z5954,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3649,(R Z6820 u88 88),(R (R Z379 u16 16) u40 40)⟩,⟨Z1149,Z4789,(R Z7637 u88 88),Z1149⟩,⟨Z1858,(R Z5435 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6102,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z554,Z3875,(R Z7056 u88 88),Z554⟩,⟨Z1329,Z4964,Z1329,Z1329⟩,⟨Z2175,(R (R Z5574 u60 60) u124 124),Z2175,Z2175⟩,⟨(R Z2836 u103 103),Z6272,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3284 64),(R Z6486 u88 88),(R u1 Z90 1)⟩,⟨Z883,Z4300,(R Z7340 u88 88),Z883⟩,⟨(R u93 Z1488 93),Z5206,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R Z5752 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z250,Z3506,(R (R Z6733 u16 16) u80 80),Z250⟩,⟨Z1023,(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R Z7481 u16 16) u80 80),Z1023⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5349 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z5986,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z471,Z3719,Z6851,Z471⟩,⟨(R Z1195 u88 88),Z4820,(R Z7670 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1960 102),(R Z5483 u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2661,Z6144,Z2661,Z2661⟩⟩,⟨⟨Z575,Z4008,Z7088,Z575⟩,⟨Z1357,(R (R Z5018 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2199,(R Z5607 u127 127),Z2199,Z2199⟩,⟨(R u104 Z2869 104),(R (R Z6306 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3355,Z6544,(R u65 Z128 65)⟩,⟨Z932,(R Z4392 u103 103),(R (R Z7405 u16 16) u80 80),Z932⟩,⟨(R u29 Z1506 29),Z5254,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),(R (R Z5822 u103 103) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u102 Z292 102),Z3550,Z6760,(R u102 Z292 102)⟩,⟨(R u93 Z1076 93),(R (R Z4699 u60 60) u124 124),Z7516,(R u93 Z1076 93)⟩,⟨Z1800,Z5376,Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z6022,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z503,Z3774,(R (R Z6886 u16 16) u80 80),Z503⟩,⟨Z1212,Z4861,Z7734,Z1212⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2749,(R Z6186 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z605,Z4058,Z7141,Z605⟩,⟨Z1394,Z5068,Z1394,Z1394⟩,⟨Z2230,(R (R (R Z5651 u60 60) u124 124) u127 127),Z2230,Z2230⟩,⟨(R Z2967 u60 60),(R (R Z6343 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2989,Z6362,(R u1 Z4 1)⟩,⟨(R Z613 u80 80),Z4084,(R Z7176 u88 88),(R Z613 u80 80)⟩,⟨Z1408,Z5083,Z1408,Z1408⟩,⟨Z2237,(R (R Z5660 u60 60) u124 124),Z2237,Z2237⟩⟩,⟨⟨Z147,Z3373,Z6554,Z147⟩,⟨Z957,(R (R Z4412 u60 60) u124 124),(R (R Z7413 u16 16) u80 80),Z957⟩,⟨(R u93 Z1527 93),Z5264,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z309,Z3569,Z6774,Z309⟩,⟨Z1095,(R Z4718 u127 127),Z7536,Z1095⟩,⟨Z1815,(R Z5381 u127 127),Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6038,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z509,Z3799,(R (R Z6933 u16 16) u80 80),Z509⟩,⟨Z1217,(R Z4881 u103 103),Z7764,Z1217⟩,⟨(R u104 Z2075 104),Z5522,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2760 u38 38),Z6198,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3049 u124 124),Z6424,(R u65 Z30 65)⟩,⟨Z696,(R (R Z4178 u60 60) u124 124),Z7224,Z696⟩,⟨Z1434,(R (R Z5145 u60 60) u124 124),Z1434,Z1434⟩,⟨(R Z2263 u60 60),(R (R Z5702 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z174,Z3430,Z6630,Z174⟩,⟨Z988,(R (R Z4504 u60 60) u124 124),(R (R Z7434 u16 16) u80 80),Z988⟩,⟨(R u29 Z1565 29),(R Z5309 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2397 45),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z351 u103 103),Z3620,Z6800,(R Z351 u103 103)⟩,⟨Z1128,Z4768,Z7582,Z1128⟩,⟨Z1847,Z5413,Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6076,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z539,Z3849,(R Z6973 u88 88),Z539⟩,⟨(R u93 Z1293 93),(R Z4929 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R Z5550 u127 127),Z2159,Z2159⟩,⟨Z2797,Z6244,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3216 64),(R Z6458 u88 88),(R u65 Z64 65)⟩,⟨(R Z772 u80 80),(R Z4251 u127 127),(R (R Z7303 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R Z1464 u124 124),Z5188,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2292 u124 124),(R (R Z5740 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z192,Z3488,Z6678,Z192⟩,⟨Z1004,Z4576,(R (R Z7458 u16 16) u80 80),Z1004⟩,⟨(R (R Z1655 u80 80) u128 128),Z5330,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2495 49),Z5964,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3682,(R Z6826 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1167,(R Z4798 u127 127),(R Z7646 u88 88),Z1167⟩,⟨(R u104 Z1863 104),Z5449,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2628,Z6114,Z2628,Z2628⟩⟩,⟨⟨Z560,Z3883,(R (R (R Z7070 u16 16) u80 80) u88 88),Z560⟩,⟨Z1343,Z4975,Z1343,Z1343⟩,⟨Z2180,(R (R Z5581 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2841,Z6284,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3323,Z6508,(R u1 Z101 1)⟩,⟨Z907,Z4316,Z7364,Z907⟩,⟨(R u93 Z1493 93),Z5224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z275,Z3530,Z6741,Z275⟩,⟨Z1031,Z4656,Z7494,Z1031⟩,⟨Z1736,Z5358,Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z5996,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z483,Z3729,Z6865,Z483⟩,⟨Z1200,(R Z4825 u127 127),(R Z7685 u88 88),Z1200⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5494,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2675 u124 124),Z6154,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4030,(R Z7107 u88 88),(R Z586 u16 16)⟩,⟨Z1368,(R (R Z5039 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2213,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2213,Z2213⟩,⟨(R u49 Z2895 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2994 u124 124),Z6378,(R u1 Z18 1)⟩,⟨(R Z617 u80 80),Z4115,(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z617 u80 80)⟩,⟨Z1412,(R (R Z5099 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2241,(R Z5682 u103 103),Z2241,Z2241⟩⟩,⟨⟨Z158,Z3384,Z6564,Z158⟩,⟨Z962,(R Z4420 u127 127),(R (R Z7418 u16 16) u80 80),Z962⟩,⟨(R u93 Z1531 93),(R Z5288 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z323,Z3582,(R (R Z6782 u16 16) u80 80),Z323⟩,⟨Z1101,(R (R (R Z4726 u60 60) u124 124) u127 127),Z7549,Z1101⟩,⟨Z1821,Z5399,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6046,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z513,Z3813,(R (R Z6939 u16 16) u80 80),Z513⟩,⟨Z1221,(R (R Z4891 u60 60) u124 124),Z7783,Z1221⟩,⟨(R u109 Z2110 109),Z5528,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2771,Z6212,Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u45 (R u29 Z3121 29) 45),Z6432,(R u1 Z36 1)⟩,⟨(R Z720 u80 80),(R Z4187 u127 127),Z7273,(R Z720 u80 80)⟩,⟨Z1442,(R Z5167 u103 103),Z1442,Z1442⟩,⟨Z2269,(R Z5707 u127 127),Z2269,Z2269⟩⟩,⟨⟨Z178,Z3451,Z6640,Z178⟩,⟨Z992,(R Z4522 u103 103),(R (R Z7442 u16 16) u80 80),Z992⟩,⟨(R u29 Z1569 29),Z5313,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z356,Z3637,(R Z6806 u88 88),Z356⟩,⟨(R Z1142 u88 88),(R (R Z4781 u60 60) u124 124),Z7613,(R Z1142 u88 88)⟩,⟨(R u104 Z1851 104),(R Z5417 u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2591 49),Z6084,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z544,Z3855,Z6992,Z544⟩,⟨Z1310,Z4942,Z1310,Z1310⟩,⟨Z2165,(R Z5562 u103 103),Z2165,Z2165⟩,⟨Z2807,Z6254,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3268 64),(R Z6470 u88 88),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4260,Z7314,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1476 29),Z5193,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2300 45),Z5745,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z218,Z3495,Z6696,Z218⟩,⟨Z1008,Z4583,(R (R Z7470 u16 16) u80 80),Z1008⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5336,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3707,Z6833,(R u65 Z440 65)⟩,⟨Z1186,Z4808,(R Z7650 u88 88),Z1186⟩,⟨(R u45 Z1886 45),Z5459,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2649 u60 60),(R Z6124 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z564,Z3976,(R (R Z7075 u16 16) u80 80),Z564⟩,⟨Z1348,(R (R Z4988 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2185,(R Z5586 u127 127),Z2185,Z2185⟩,⟨Z2847,(R (R Z6298 u16 16) u80 80),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3333,Z6518,(R u65 Z115 65)⟩,⟨Z922,(R Z4338 u103 103),Z7386,Z922⟩,⟨(R u93 Z1497 93),Z5231,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),(R Z5785 u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u102 Z283 102),Z3538,(R (R Z6749 u16 16) u80 80),(R u102 Z283 102)⟩,⟨(R Z1038 u88 88),Z4668,Z7498,(R Z1038 u88 88)⟩,⟨Z1762,Z5366,Z1762,Z1762⟩,⟨(R u113 Z2519 113),Z6008,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z492,Z3738,Z6871,Z492⟩,⟨Z1205,Z4849,Z7698,Z1205⟩,⟨Z1996,(R (R Z5500 u60 60) u124 124),Z1996,Z1996⟩,⟨(R Z2679 u124 124),Z6170,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4038 u60 60) u124 124),(R Z7113 u88 88),(R Z591 u16 16)⟩,⟨Z1377,(R Z5050 u127 127),Z1377,Z1377⟩,⟨Z2219,(R (R Z5640 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2933 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2998 u124 124),(R Z6404 u88 88),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4128,(R (R Z7195 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1416,Z5123,Z1416,Z1416⟩,⟨Z2246,Z5694,Z2246,Z2246⟩⟩,⟨⟨Z162,Z3393,Z6580,Z162⟩,⟨Z971,(R (R Z4459 u60 60) u124 124),(R (R (R Z7424 u16 16) u80 80) u88 88),Z971⟩,⟨(R u93 Z1535 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,Z5848,Z2382,Z2382⟩⟩,⟨⟨Z331,Z3593,(R (R Z6787 u16 16) u80 80),Z331⟩,⟨Z1108,Z4734,(R Z7568 u88 88),Z1108⟩,⟨Z1828,Z5403,Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R Z6056 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z519,Z3823,(R (R Z6944 u16 16) u80 80),Z519⟩,⟨Z1227,Z4899,Z7819,Z1227⟩,⟨Z2133,(R Z5534 u103 103),Z2133,Z2133⟩,⟨(R u102 Z2776 102),Z6220,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3158,Z6440,(R u1 Z40 1)⟩,⟨(R Z745 u16 16),Z4215,(R (R Z7294 u16 16) u80 80),(R Z745 u16 16)⟩,⟨Z1450,Z5174,Z1450,Z1450⟩,⟨Z2277,(R Z5728 u103 103),Z2277,Z2277⟩⟩,⟨⟨Z184,Z3456,Z6656,Z184⟩,⟨Z996,Z4538,(R (R Z7448 u16 16) u80 80),Z996⟩,⟨(R u93 Z1590 93),Z5321,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u104 Z2466 104),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3644,Z6813,(R (R Z375 u16 16) u40 40)⟩,⟨Z1146,Z4785,(R Z7633 u88 88),Z1146⟩,⟨(R u104 Z1855 104),Z5426,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2605 113),Z6092,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z548,Z3866,(R (R Z7038 u16 16) u80 80),Z548⟩,⟨Z1323,(R (R Z4949 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2172,Z5566,Z2172,Z2172⟩,⟨Z2820,Z6266,Z2820,Z2820⟩⟩⟩,⟨⟨⟨Z87,(R u64 Z3278 64),(R Z6478 u88 88),Z87⟩,⟨(R u113 (R u65 Z872 65) 113),Z4272,(R Z7333 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1485 93),Z5203,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),(R Z5749 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3501,(R Z6719 u88 88),(R u65 Z233 65)⟩,⟨Z1017,(R Z4630 u103 103),(R (R Z7476 u16 16) u80 80),Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5342,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z5980,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z459,Z3715,Z6843,Z459⟩,⟨Z1192,Z4815,(R Z7657 u88 88),Z1192⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5467,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2653 u60 60),Z6134,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z569,Z3990,(R (R Z7079 u16 16) u80 80),Z569⟩,⟨Z1354,Z5008,Z1354,Z1354⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨(R u64 Z2855 64),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3351,Z6534,(R u65 Z125 65)⟩,⟨Z928,(R Z4366 u127 127),(R (R Z7401 u16 16) u80 80),Z928⟩,⟨(R u29 Z1502 29),Z5242,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z5819 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u102 Z289 102),Z3545,Z6755,(R u102 Z289 102)⟩,⟨Z1042,(R Z4691 u127 127),(R Z7506 u88 88),Z1042⟩,⟨Z1789,Z5371,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6016,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z499,Z3762,Z6878,Z499⟩,⟨Z1209,(R (R Z4856 u60 60) u124 124),Z7713,Z1209⟩,⟨(R Z2002 u40 40),Z5504,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2720 113),Z6178,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z599,(R Z4048 u127 127),Z7131,Z599⟩,⟨Z1383,(R (R Z5054 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2224,(R (R Z5647 u60 60) u124 124),Z2224,Z2224⟩,⟨Z2953,(R (R Z6340 u16 16) u80 80),Z2953,Z2953⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3023 u60 60),Z6412,(R u65 Z26 65)⟩,⟨(R Z692 u16 16),Z4151,(R (R Z7199 u16 16) u80 80),(R Z692 u16 16)⟩,⟨Z1424,Z5133,Z1424,Z1424⟩,⟨Z2253,Z5698,Z2253,Z2253⟩⟩,⟨⟨Z166,Z3413,Z6588,Z166⟩,⟨Z983,Z4476,(R (R (R Z7429 u16 16) u80 80) u88 88),Z983⟩,⟨(R u29 Z1555 29),Z5305,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2393 45),(R Z5852 u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z347,Z3613,(R (R Z6791 u16 16) u80 80),Z347⟩,⟨Z1117,Z4741,(R Z7574 u88 88),Z1117⟩,⟨Z1838,(R (R Z5409 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6064,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z528,Z3842,Z6953,Z528⟩,⟨(R u93 Z1281 93),(R Z4903 u127 127),Z7828,(R u93 Z1281 93)⟩,⟨Z2152,(R Z5541 u127 127),Z2152,Z2152⟩,⟨Z2782,(R (R Z6235 u16 16) u80 80),Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3206 u128 128),(R Z6451 u88 88),(R u1 Z44 1)⟩,⟨Z750,(R (R Z4242 u60 60) u124 124),(R (R Z7298 u16 16) u80 80),Z750⟩,⟨Z1460,(R (R Z5184 u60 60) u124 124),Z1460,Z1460⟩,⟨Z2286,Z5734,Z2286,Z2286⟩⟩,⟨⟨Z188,Z3463,Z6664,Z188⟩,⟨Z1000,(R (R Z4544 u60 60) u124 124),(R (R Z7454 u16 16) u80 80),Z1000⟩,⟨(R u64 Z1624 64),(R Z5326 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2491 49),Z5956,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z380,Z3651,(R Z6822 u88 88),Z380⟩,⟨Z1151,Z4793,(R Z7638 u88 88),Z1151⟩,⟨Z1859,Z5438,Z1859,Z1859⟩,⟨(R u113 Z2615 113),Z6106,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z555,Z3877,Z7064,Z555⟩,⟨Z1330,(R Z4965 u127 127),Z1330,Z1330⟩,⟨Z2176,Z5577,Z2176,Z2176⟩,⟨(R (R Z2837 u103 103) u127 127),Z6276,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R Z6488 u88 88),(R u1 Z91 1)⟩,⟨Z894,(R (R Z4302 u60 60) u124 124),(R Z7341 u88 88),Z894⟩,⟨(R u93 Z1489 93),Z5217,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R Z5764 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z259,Z3510,Z6734,Z259⟩,⟨Z1024,(R Z4643 u103 103),(R (R Z7484 u16 16) u80 80),Z1024⟩,⟨Z1712,Z5352,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z5988,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,Z3721,Z6853,Z472⟩,⟨(R Z1196 u88 88),Z4821,(R Z7673 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2664,Z6146,Z2664,Z2664⟩⟩,⟨⟨Z579,Z4010,Z7091,Z579⟩,⟨Z1358,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1358,Z1358⟩,⟨Z2209,Z5611,Z2209,Z2209⟩,⟨(R u104 Z2872 104),(R (R Z6308 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,Z6546,(R u65 Z129 65)⟩,⟨Z933,Z4399,(R (R Z7406 u16 16) u80 80),Z933⟩,⟨(R u29 Z1507 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u102 Z293 102),Z3563,(R (R Z6764 u16 16) u80 80),(R u102 Z293 102)⟩,⟨(R u93 Z1077 93),(R (R Z4700 u60 60) u124 124),Z7524,(R u93 Z1077 93)⟩,⟨Z1811,Z5377,Z1811,Z1811⟩,⟨(R u49 Z2528 49),Z6024,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z504,Z3793,Z6894,Z504⟩,⟨Z1213,Z4862,Z7735,Z1213⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5508 u127 127),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2755 u38 38),(R Z6188 u88 88),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z606,Z4062,Z7152,Z606⟩,⟨Z1395,(R (R Z5070 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2232,(R Z5652 u127 127),Z2232,Z2232⟩,⟨(R Z2968 u60 60),(R (R Z6344 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2990,Z6366,(R u1 Z5 1)⟩,⟨(R Z614 u80 80),(R (R Z4110 u60 60) u124 124),Z7183,(R Z614 u80 80)⟩,⟨Z1409,Z5084,Z1409,Z1409⟩,⟨Z2238,(R (R Z5669 u60 60) u124 124),Z2238,Z2238⟩⟩,⟨⟨Z148,Z3375,Z6556,Z148⟩,⟨Z958,(R Z4417 u127 127),(R (R Z7414 u16 16) u80 80),Z958⟩,⟨(R u93 Z1528 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),(R Z5833 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z310,Z3572,(R (R Z6779 u16 16) u80 80),Z310⟩,⟨Z1096,(R (R Z4722 u60 60) u124 124),Z7546,Z1096⟩,⟨(R Z1817 u103 103),(R Z5392 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z6040,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z510,Z3800,(R (R (R Z6934 u16 16) u80 80) u88 88),Z510⟩,⟨Z1218,(R (R Z4882 u103 103) u127 127),Z7776,Z1218⟩,⟨(R u104 Z2076 104),(R Z5524 u103 103),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2764,Z6200,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3050 u124 124) u127 127),Z6426,(R u65 Z31 65)⟩,⟨Z715,(R (R Z4179 u60 60) u124 124),(R Z7227 u88 88),Z715⟩,⟨(R Z1437 u60 60),Z5146,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2265 u60 60),Z5703,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z175,Z3432,Z6632,Z175⟩,⟨Z989,(R Z4510 u127 127),(R (R Z7435 u16 16) u80 80),Z989⟩,⟨(R u29 Z1566 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3632,Z6801,(R Z352 u103 103)⟩,⟨Z1138,Z4770,Z7590,Z1138⟩,⟨Z1848,(R Z5414 u127 127),Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z6078,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z541,Z3850,(R Z6975 u88 88),Z541⟩,⟨Z1304,Z4932,Z1304,Z1304⟩,⟨Z2160,(R Z5559 u103 103),Z2160,Z2160⟩,⟨Z2801,(R Z6246 u88 88),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3237,(R Z6460 u88 88),(R u65 Z65 65)⟩,⟨(R Z773 u80 80),Z4254,(R (R Z7305 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R Z1465 u124 124),(R Z5189 u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2294 u124 124),(R Z5742 u127 127),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z193,Z3489,Z6680,Z193⟩,⟨Z1005,(R (R Z4578 u60 60) u124 124),(R (R Z7459 u16 16) u80 80),Z1005⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5332 u103 103),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2496 49),Z5966,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z406,Z3684,(R Z6827 u88 88),Z406⟩,⟨Z1169,Z4799,(R Z7647 u88 88),Z1169⟩,⟨Z1864,(R (R Z5451 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2635,Z6118,Z2635,Z2635⟩⟩,⟨⟨Z561,Z3884,(R (R Z7071 u16 16) u80 80),Z561⟩,⟨Z1344,(R (R Z4976 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2182,(R Z5583 u127 127),Z2182,Z2182⟩,⟨(R u64 Z2842 64),Z6286,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3325,Z6510,(R u1 Z102 1)⟩,⟨Z908,Z4318,Z7377,Z908⟩,⟨(R u93 Z1494 93),Z5225,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z276,Z3531,Z6742,Z276⟩,⟨Z1035,(R (R Z4662 u60 60) u124 124),Z7495,Z1035⟩,⟨(R Z1737 u38 38),(R (R Z5360 u60 60) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2516 113),Z6002,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z486,Z3732,Z6867,Z486⟩,⟨Z1202,Z4833,Z7688,Z1202⟩,⟨(R u102 Z1967 102),Z5495,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2676 u124 124),Z6156,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4034,(R Z7108 u88 88),(R Z587 u16 16)⟩,⟨Z1369,(R (R Z5044 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2214,(R (R Z5631 u103 103) u127 127),Z2214,Z2214⟩,⟨(R u113 Z2921 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2995 u124 124),Z6382,(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4118 u127 127),(R (R Z7191 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,Z5110,Z1413,Z1413⟩,⟨Z2242,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2242,Z2242⟩⟩,⟨⟨Z159,Z3385,Z6574,Z159⟩,⟨Z967,Z4431,(R (R Z7419 u16 16) u80 80),Z967⟩,⟨(R u93 Z1532 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z5842 u127 127),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨Z325,Z3585,(R (R Z6783 u16 16) u80 80),Z325⟩,⟨Z1102,(R (R (R Z4727 u60 60) u124 124) u127 127),Z7552,Z1102⟩,⟨Z1822,(R (R Z5400 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6050,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z515,Z3816,(R (R Z6940 u16 16) u80 80),Z515⟩,⟨Z1223,(R (R Z4895 u60 60) u124 124),Z7785,Z1223⟩,⟨(R u109 Z2115 109),(R (R Z5529 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2773,Z6214,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 (R u93 Z3141 93) 109),Z6434,(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z4194,Z7275,(R Z721 u80 80)⟩,⟨Z1444,(R Z5168 u103 103),Z1444,Z1444⟩,⟨Z2270,(R (R Z5714 u60 60) u124 124),Z2270,Z2270⟩⟩,⟨⟨Z181,Z3452,Z6644,Z181⟩,⟨Z993,Z4534,(R (R Z7444 u16 16) u80 80),Z993⟩,⟨(R u93 Z1580 93),Z5316,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R (R Z5867 u60 60) u124 124) u127 127),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z359,Z3639,Z6807,Z359⟩,⟨(R Z1143 u88 88),Z4782,Z7614,(R Z1143 u88 88)⟩,⟨Z1852,Z5420,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z6086,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z545,Z3856,Z6995,Z545⟩,⟨Z1315,Z4946,Z1315,Z1315⟩,⟨Z2166,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2166,Z2166⟩,⟨Z2809,Z6256,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3272 64),(R Z6472 u88 88),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4262,(R Z7320 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1477 29),Z5196,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),(R Z5746 u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,Z6701,(R u65 Z221 65)⟩,⟨Z1009,(R Z4587 u127 127),(R (R Z7472 u16 16) u80 80),Z1009⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5337 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2503 49),Z5974,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3708,Z6839,(R u65 Z441 65)⟩,⟨Z1187,Z4809,(R Z7653 u88 88),Z1187⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5460,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2650 u60 60),Z6126,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z565,Z3983,(R (R Z7076 u16 16) u80 80),Z565⟩,⟨Z1349,Z4997,Z1349,Z1349⟩,⟨Z2186,Z5592,Z2186,Z2186⟩,⟨(R u64 Z2849 64),(R (R Z6299 u16 16) u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3335,Z6520,(R u65 Z116 65)⟩,⟨Z924,Z4354,(R (R Z7398 u16 16) u80 80),Z924⟩,⟨(R u93 Z1498 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z284,Z3540,Z6750,Z284⟩,⟨Z1039,Z4676,(R Z7501 u88 88),Z1039⟩,⟨Z1765,Z5368,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6010,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z496,Z3756,Z6872,Z496⟩,⟨Z1206,(R Z4851 u103 103),Z7699,Z1206⟩,⟨(R Z1998 u40 40),Z5501,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2680 u124 124),Z6172,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z593,(R (R Z4039 u60 60) u124 124),(R Z7114 u88 88),Z593⟩,⟨Z1380,(R (R Z5051 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2220,Z5643,Z2220,Z2220⟩,⟨(R u113 Z2934 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2999,Z6406,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4130,(R (R Z7196 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1418,(R (R Z5124 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2247,(R (R Z5695 u60 60) u124 124),Z2247,Z2247⟩⟩,⟨⟨Z163,Z3394,Z6582,Z163⟩,⟨Z972,Z4462,(R (R (R Z7425 u16 16) u80 80) u88 88),Z972⟩,⟨(R u93 Z1536 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),(R Z5849 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z334,Z3594,(R (R Z6788 u16 16) u80 80),Z334⟩,⟨Z1111,Z4735,(R Z7571 u88 88),Z1111⟩,⟨Z1832,Z5404,Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z6058,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,Z3824,(R Z6947 u88 88),Z522⟩,⟨Z1254,(R Z4900 u127 127),Z7821,Z1254⟩,⟨Z2136,Z5537,Z2136,Z2136⟩,⟨(R u102 Z2777 102),Z6224,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3169 64),Z6442,(R u1 Z41 1)⟩,⟨(R Z746 u16 16),Z4231,(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z746 u16 16)⟩,⟨Z1451,(R (R Z5180 u60 60) u124 124),Z1451,Z1451⟩,⟨Z2279,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2279,Z2279⟩⟩,⟨⟨Z185,Z3458,Z6658,Z185⟩,⟨Z997,Z4540,(R (R Z7449 u16 16) u80 80),Z997⟩,⟨(R u93 Z1591 93),Z5322,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u104 Z2472 104),(R Z5871 u127 127),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3645,Z6815,(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1147 u88 88),Z4787,(R Z7634 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1856 104),Z5427,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2612 113),Z6094,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z550,Z3868,(R Z7041 u88 88),Z550⟩,⟨Z1327,Z4961,Z1327,Z1327⟩,⟨Z2173,Z5568,Z2173,Z2173⟩,⟨(R (R Z2834 u103 103) u127 127),Z6268,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3279 64),(R Z6480 u88 88),Z88⟩,⟨(R u113 (R u65 Z875 65) 113),Z4274,(R Z7336 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1486 93),Z5204,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z244,Z3503,Z6724,Z244⟩,⟨Z1018,(R Z4634 u103 103),(R (R Z7477 u16 16) u80 80),Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5345,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5982 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z460,Z3716,Z6849,Z460⟩,⟨Z1193,Z4816,(R Z7667 u88 88),Z1193⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5469,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2654 u60 60),Z6136,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z573,Z3996,(R (R Z7080 u16 16) u80 80),Z573⟩,⟨Z1355,(R (R Z5009 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2197,Z5604,Z2197,Z2197⟩,⟨(R u64 Z2858 64),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3352,Z6536,(R u65 Z126 65)⟩,⟨Z930,Z4378,(R (R Z7402 u16 16) u80 80),Z930⟩,⟨(R u29 Z1503 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z290,Z3546,Z6758,Z290⟩,⟨(R u29 Z1044 29),(R (R Z4697 u60 60) u124 124),(R Z7509 u88 88),(R u29 Z1044 29)⟩,⟨Z1791,(R Z5372 u127 127),Z1791,Z1791⟩,⟨(R u49 Z2525 49),Z6018,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z500,Z3763,Z6879,Z500⟩,⟨Z1210,Z4857,Z7714,Z1210⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5505 u127 127),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2731,Z6182,Z2731,Z2731⟩⟩,⟨⟨Z600,Z4051,Z7138,Z600⟩,⟨Z1388,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1388,Z1388⟩,⟨Z2225,Z5648,Z2225,Z2225⟩,⟨Z2956,(R (R Z6341 u16 16) u80 80),Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3046 u124 124) u127 127),Z6414,(R u65 Z27 65)⟩,⟨(R Z693 u16 16),Z4167,(R (R Z7200 u16 16) u80 80),(R Z693 u16 16)⟩,⟨Z1425,(R (R Z5135 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2255,(R (R Z5699 u60 60) u124 124),Z2255,Z2255⟩⟩,⟨⟨Z167,Z3417,Z6592,Z167⟩,⟨Z984,Z4492,(R (R (R Z7430 u16 16) u80 80) u88 88),Z984⟩,⟨(R u29 Z1556 29),(R Z5306 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z348 u103 103),Z3614,Z6793,(R Z348 u103 103)⟩,⟨Z1118,(R Z4743 u103 103),(R Z7575 u88 88),Z1118⟩,⟨(R Z1840 u40 40),Z5410,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2577 49),Z6066,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z531,Z3843,Z6956,Z531⟩,⟨(R u93 Z1286 93),Z4916,Z7833,(R u93 Z1286 93)⟩,⟨Z2156,(R Z5543 u103 103),Z2156,Z2156⟩,⟨Z2787,(R (R Z6236 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3207 u128 128),(R Z6452 u88 88),(R u1 Z45 1)⟩,⟨Z767,(R (R Z4243 u60 60) u124 124),(R (R Z7300 u16 16) u80 80),Z767⟩,⟨(R Z1461 u124 124),Z5185,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2289 u124 124),(R (R Z5735 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z189,Z3464,Z6666,Z189⟩,⟨Z1001,(R Z4550 u127 127),(R (R Z7455 u16 16) u80 80),Z1001⟩,⟨(R Z1627 u16 16),Z5327,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2492 49),Z5958,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3652,(R Z6823 u88 88),(R u104 Z383 104)⟩,⟨Z1154,Z4794,(R Z7641 u88 88),Z1154⟩,⟨Z1860,Z5439,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6108,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z556,Z3878,Z7066,Z556⟩,⟨Z1333,Z4968,Z1333,Z1333⟩,⟨Z2177,(R (R Z5578 u60 60) u124 124),Z2177,Z2177⟩,⟨(R (R Z2838 u103 103) u127 127),Z6278,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3318,Z6496,(R u1 Z92 1)⟩,⟨Z904,(R (R Z4304 u60 60) u124 124),Z7344,Z904⟩,⟨(R u93 Z1490 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z261,Z3512,Z6735,Z261⟩,⟨Z1025,(R (R Z4646 u103 103) u127 127),(R (R Z7486 u16 16) u80 80),Z1025⟩,⟨(R Z1733 u38 38),Z5353,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2512 113),Z5990,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3724,Z6854,Z475⟩,⟨(R Z1197 u88 88),Z4822,(R Z7674 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5486 u103 103),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2667,Z6148,Z2667,Z2667⟩⟩,⟨⟨Z580,Z4011,(R Z7095 u88 88),Z580⟩,⟨Z1359,(R (R Z5035 u103 103) u127 127),Z1359,Z1359⟩,⟨Z2210,(R (R Z5614 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u104 Z2878 104),(R (R Z6310 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,Z6548,(R u65 Z130 65)⟩,⟨Z934,Z4402,(R (R Z7408 u16 16) u80 80),Z934⟩,⟨(R u29 Z1508 29),Z5256,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z294,Z3564,Z6766,Z294⟩,⟨(R u93 Z1082 93),(R (R Z4710 u60 60) u124 124),Z7525,(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),Z5378,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z6030,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z506,Z3794,(R (R Z6902 u16 16) u80 80),Z506⟩,⟨Z1214,(R (R Z4865 u60 60) u124 124),Z7748,Z1214⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5516,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2756,Z6192,Z2756,Z2756⟩⟩,⟨⟨Z607,Z4071,Z7153,Z607⟩,⟨Z1396,Z5074,Z1396,Z1396⟩,⟨Z2233,Z5656,Z2233,Z2233⟩,⟨(R Z2970 u60 60),Z6350,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2991,Z6368,(R u1 Z8 1)⟩,⟨Z615,(R (R Z4111 u60 60) u124 124),(R (R Z7188 u16 16) u80 80),Z615⟩,⟨Z1410,(R (R Z5085 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2239,Z5670,Z2239,Z2239⟩⟩,⟨⟨Z150,Z3378,Z6560,Z150⟩,⟨Z959,(R Z4418 u127 127),(R (R Z7416 u16 16) u80 80),Z959⟩,⟨(R u93 Z1529 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z320,Z3575,(R (R Z6780 u16 16) u80 80),Z320⟩,⟨Z1098,(R (R Z4723 u60 60) u124 124),Z7547,Z1098⟩,⟨Z1818,(R Z5393 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z511,Z3810,(R (R Z6935 u16 16) u80 80),Z511⟩,⟨Z1219,(R (R Z4886 u60 60) u124 124),Z7778,Z1219⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5526,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u102 Z2768 102),Z6208,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3051 u127 127),Z6428,(R u65 Z34 65)⟩,⟨(R Z718 u80 80),Z4182,(R Z7231 u88 88),(R Z718 u80 80)⟩,⟨Z1440,(R Z5147 u127 127),Z1440,Z1440⟩,⟨(R Z2266 u60 60),(R (R Z5705 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z176,Z3434,Z6636,Z176⟩,⟨Z990,(R Z4511 u127 127),(R (R Z7438 u16 16) u80 80),Z990⟩,⟨(R u29 Z1567 29),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z5864,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z353,Z3633,Z6802,Z353⟩,⟨Z1139,Z4773,Z7599,Z1139⟩,⟨(R u104 Z1849 104),(R (R Z5415 u60 60) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2589 49),Z6080,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z542,Z3852,(R Z6979 u88 88),Z542⟩,⟨Z1307,(R (R Z4934 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2162,(R Z5560 u103 103),Z2162,Z2162⟩,⟨Z2802,(R Z6248 u88 88),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3266 64),(R Z6466 u88 88),(R u65 Z66 65)⟩,⟨(R Z774 u80 80),Z4256,Z7307,(R Z774 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z5743,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z194,Z3491,Z6692,Z194⟩,⟨Z1006,(R (R Z4579 u60 60) u124 124),(R (R Z7468 u16 16) u80 80),Z1006⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5333,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2497 49),Z5968,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3686,Z6829,(R u1 Z408 1)⟩,⟨Z1172,Z4802,(R Z7648 u88 88),Z1172⟩,⟨Z1868,Z5452,Z1868,Z1868⟩,⟨Z2644,Z6120,Z2644,Z2644⟩⟩,⟨⟨Z562,Z3885,(R (R Z7072 u16 16) u80 80),Z562⟩,⟨Z1345,(R Z4978 u127 127),Z1345,Z1345⟩,⟨Z2183,(R (R Z5584 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2844,Z6288,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,Z6512,(R u1 Z103 1)⟩,⟨Z920,Z4326,Z7378,Z920⟩,⟨(R u93 Z1495 93),(R Z5227 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z281,Z3533,Z6743,Z281⟩,⟨(R Z1036 u88 88),(R (R Z4663 u60 60) u124 124),Z7496,(R Z1036 u88 88)⟩,⟨(R u102 Z1749 102),Z5363,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2517 113),Z6004,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z488,Z3733,Z6869,Z488⟩,⟨Z1203,(R (R Z4835 u60 60) u124 124),Z7690,Z1203⟩,⟨(R u102 Z1969 102),(R (R Z5496 u60 60) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2677,Z6162,Z2677,Z2677⟩⟩,⟨⟨(R Z588 u16 16),Z4035,(R Z7111 u88 88),(R Z588 u16 16)⟩,⟨Z1370,(R (R Z5048 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2215,Z5633,Z2215,Z2215⟩,⟨(R u113 Z2927 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2996 u124 124),Z6386,(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4119 u127 127),(R (R Z7192 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1414,Z5111,Z1414,Z1414⟩,⟨Z2243,(R Z5685 u103 103),Z2243,Z2243⟩⟩,⟨⟨Z160,Z3390,Z6576,Z160⟩,⟨Z968,Z4432,(R (R Z7421 u16 16) u80 80),Z968⟩,⟨(R u93 Z1533 93),(R Z5290 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z5844 u60 60) u124 124),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z328,Z3589,(R (R Z6784 u16 16) u80 80),Z328⟩,⟨Z1106,(R (R (R Z4728 u60 60) u124 124) u127 127),Z7564,Z1106⟩,⟨Z1826,Z5401,Z1826,Z1826⟩,⟨(R u113 Z2554 113),Z6052,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z517,Z3818,(R (R Z6941 u16 16) u80 80),Z517⟩,⟨Z1224,Z4896,Z7792,Z1224⟩,⟨(R u109 Z2116 109),(R Z5531 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u102 Z2774 102),Z6216,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 (R u93 Z3150 93) 109),Z6436,(R u1 Z38 1)⟩,⟨Z722,Z4203,Z7278,Z722⟩,⟨Z1445,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1445,Z1445⟩,⟨Z2272,(R Z5725 u103 103),Z2272,Z2272⟩⟩,⟨⟨Z182,Z3454,Z6648,Z182⟩,⟨Z994,Z4535,(R (R Z7446 u16 16) u80 80),Z994⟩,⟨(R u93 Z1581 93),Z5317,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z5868 u127 127),Z2435,Z2435⟩⟩,⟨⟨Z365,Z3641,Z6809,Z365⟩,⟨(R Z1144 u88 88),(R Z4783 u127 127),Z7618,(R Z1144 u88 88)⟩,⟨Z1853,Z5421,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6088,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z546,Z3857,Z7004,Z546⟩,⟨Z1321,Z4947,Z1321,Z1321⟩,⟨Z2170,(R Z5564 u103 103),Z2170,Z2170⟩,⟨Z2810,Z6258,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3273 64),(R Z6474 u88 88),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4265,Z7323,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1483 29),Z5197,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3498,Z6704,(R u65 Z227 65)⟩,⟨Z1010,(R Z4588 u127 127),(R (R Z7474 u16 16) u80 80),Z1010⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5338,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z5976,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3710,Z6841,(R u65 Z447 65)⟩,⟨Z1190,(R (R Z4810 u60 60) u124 124),(R Z7654 u88 88),Z1190⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z5461 u60 60) u124 124),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2651,Z6130,Z2651,Z2651⟩⟩,⟨⟨Z567,Z3986,(R (R Z7077 u16 16) u80 80),Z567⟩,⟨Z1351,(R (R Z4999 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2187,Z5593,Z2187,Z2187⟩,⟨(R u64 Z2851 64),(R (R Z6300 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,Z6524,(R u65 Z117 65)⟩,⟨Z926,(R (R Z4358 u60 60) u124 124),(R (R (R Z7399 u16 16) u80 80) u88 88),Z926⟩,⟨(R u93 Z1499 93),Z5233,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z285,Z3542,Z6751,Z285⟩,⟨(R Z1040 u88 88),(R (R Z4683 u60 60) u124 124),(R Z7503 u88 88),(R Z1040 u88 88)⟩,⟨Z1770,Z5369,Z1770,Z1770⟩,⟨Z2522,Z6012,Z2522,Z2522⟩⟩,⟨⟨Z497,Z3758,Z6874,Z497⟩,⟨Z1207,Z4854,Z7703,Z1207⟩,⟨(R Z1999 u40 40),(R Z5502 u127 127),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2682 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z594,(R Z4046 u127 127),Z7128,Z594⟩,⟨Z1381,Z5052,Z1381,Z1381⟩,⟨Z2222,(R (R Z5644 u60 60) u124 124),Z2222,Z2222⟩,⟨Z2942,(R (R Z6334 u16 16) u80 80),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3011,Z6408,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4134,(R (R Z7197 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1419,(R Z5126 u127 127),Z1419,Z1419⟩,⟨Z2249,Z5696,Z2249,Z2249⟩⟩,⟨⟨Z164,Z3395,Z6584,Z164⟩,⟨Z979,(R Z4466 u127 127),(R (R (R Z7427 u16 16) u80 80) u88 88),Z979⟩,⟨Z1553,Z5303,Z1553,Z1553⟩,⟨(R u45 Z2384 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z340,Z3595,(R (R Z6789 u16 16) u80 80),Z340⟩,⟨Z1114,Z4737,(R Z7572 u88 88),Z1114⟩,⟨Z1833,(R (R Z5405 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6060,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z524,Z3825,Z6950,Z524⟩,⟨(R u29 Z1255 29),(R (R Z4901 u60 60) u124 124),Z7823,(R u29 Z1255 29)⟩,⟨Z2150,Z5538,Z2150,Z2150⟩,⟨Z2778,Z6228,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3183,Z6444,(R u1 Z42 1)⟩,⟨(R Z747 u16 16),Z4238,(R (R Z7296 u16 16) u80 80),(R Z747 u16 16)⟩,⟨Z1453,(R Z5182 u127 127),Z1453,Z1453⟩,⟨Z2281,(R (R Z5731 u103 103) u127 127),Z2281,Z2281⟩⟩,⟨⟨Z186,Z3460,Z6660,Z186⟩,⟨Z998,(R (R Z4542 u60 60) u124 124),(R (R Z7450 u16 16) u80 80),Z998⟩,⟨(R u93 Z1593 93),Z5323,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (R Z5872 u60 60) u124 124) u127 127),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3647,(R Z6819 u88 88),(R (R Z378 u16 16) u40 40)⟩,⟨Z1148,Z4788,(R Z7636 u88 88),Z1148⟩,⟨(R u104 Z1857 104),(R (R Z5428 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2613 113),Z6096,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z551,Z3874,(R (R Z7053 u16 16) u80 80),Z551⟩,⟨Z1328,(R (R Z4963 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2174,(R (R Z5569 u60 60) u124 124),Z2174,Z2174⟩,⟨(R Z2835 u127 127),Z6270,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3280 64),(R Z6484 u88 88),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4276,(R Z7338 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1487 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z247,Z3505,Z6726,Z247⟩,⟨Z1019,(R (R (R Z4638 u60 60) u103 103) u124 124),(R (R Z7480 u16 16) u80 80),Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5347,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5984 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z465,Z3718,Z6850,Z465⟩,⟨Z1194,(R Z4818 u103 103),(R Z7669 u88 88),Z1194⟩,⟨(R u102 Z1956 102),(R (R Z5470 u60 60) u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2660,Z6142,Z2660,Z2660⟩⟩,⟨⟨Z574,Z4006,(R Z7083 u88 88),Z574⟩,⟨Z1356,Z5014,Z1356,Z1356⟩,⟨Z2198,(R (R Z5605 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2867,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3353,Z6542,(R u65 Z127 65)⟩,⟨Z931,Z4384,(R (R Z7404 u16 16) u80 80),Z931⟩,⟨(R u29 Z1505 29),Z5253,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R Z5821 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u102 Z291 102),Z3547,Z6759,(R u102 Z291 102)⟩,⟨(R u93 Z1070 93),(R (R Z4698 u60 60) u124 124),Z7515,(R u93 Z1070 93)⟩,⟨Z1799,Z5375,Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6020,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z501,Z3765,Z6881,Z501⟩,⟨Z1211,(R Z4858 u127 127),Z7716,Z1211⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z5506 u60 60) u124 124),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2734,Z6184,Z2734,Z2734⟩⟩,⟨⟨Z601,Z4055,Z7139,Z601⟩,⟨Z1391,(R Z5056 u127 127),Z1391,Z1391⟩,⟨Z2229,(R (R Z5650 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2965,(R (R Z6342 u16 16) u80 80),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3047 u124 124) u127 127),Z6416,(R u65 Z28 65)⟩,⟨(R Z694 u16 16),Z4174,Z7210,(R Z694 u16 16)⟩,⟨Z1427,Z5143,Z1427,Z1427⟩,⟨Z2257,Z5700,Z2257,Z2257⟩⟩,⟨⟨Z172,Z3422,Z6594,Z172⟩,⟨Z985,(R (R Z4502 u60 60) u124 124),(R (R (R Z7431 u16 16) u80 80) u88 88),Z985⟩,⟨(R u29 Z1557 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3615,Z6795,(R Z349 u103 103)⟩,⟨Z1119,(R (R Z4748 u60 60) u124 124),(R Z7576 u88 88),Z1119⟩,⟨(R u104 Z1845 104),(R Z5411 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2578 49),Z6068,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z536,Z3847,(R Z6959 u88 88),Z536⟩,⟨(R u93 Z1287 93),(R (R Z4918 u60 60) u124 124),Z7834,(R u93 Z1287 93)⟩,⟨Z2157,Z5547,Z2157,Z2157⟩,⟨Z2795,Z6238,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3208 u128 128),(R Z6454 u88 88),(R u65 Z62 65)⟩,⟨Z768,Z4247,(R (R Z7301 u16 16) u80 80),Z768⟩,⟨(R Z1462 u124 124),(R Z5186 u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2290,Z5736,Z2290,Z2290⟩⟩,⟨⟨Z190,Z3465,Z6668,Z190⟩,⟨Z1002,(R Z4559 u103 103),(R (R Z7456 u16 16) u80 80),Z1002⟩,⟨(R (R Z1653 u80 80) u88 88),Z5328,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2493 49),Z5960,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3656,(R Z6824 u88 88),(R u104 Z386 104)⟩,⟨Z1155,Z4795,(R Z7643 u88 88),Z1155⟩,⟨(R u104 Z1861 104),(R (R Z5440 u60 60) u124 124),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2617 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z557,Z3880,(R (R Z7068 u16 16) u80 80),Z557⟩,⟨Z1335,(R Z4971 u103 103),Z1335,Z1335⟩,⟨Z2178,Z5579,Z2178,Z2178⟩,⟨(R (R Z2839 u103 103) u127 127),Z6280,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3319,Z6498,(R u1 Z99 1)⟩,⟨Z905,(R Z4310 u127 127),Z7346,Z905⟩,⟨(R u93 Z1491 93),Z5220,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R (R Z5767 u103 103) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z268,Z3527,(R Z6736 u88 88),Z268⟩,⟨Z1029,(R (R Z4647 u103 103) u127 127),(R Z7489 u88 88),Z1029⟩,⟨(R Z1734 u38 38),(R Z5355 u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2513 113),Z5992,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z476,Z3725,Z6863,Z476⟩,⟨(R Z1198 u88 88),(R (R Z4823 u60 60) u124 124),(R Z7678 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5491 u60 60) u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2670,Z6150,Z2670,Z2670⟩⟩,⟨⟨Z581,Z4012,Z7100,Z581⟩,⟨Z1360,Z5036,Z1360,Z1360⟩,⟨Z2211,(R Z5627 u103 103),Z2211,Z2211⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6312 u16 16) u80 80),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3366,Z6550,Z139⟩,⟨Z936,Z4406,(R (R Z7409 u16 16) u80 80),Z936⟩,⟨(R u29 Z1509 29),(R Z5260 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R Z5830 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z300,Z3566,(R Z6767 u88 88),Z300⟩,⟨(R u93 Z1083 93),(R (R Z4711 u60 60) u124 124),Z7533,(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),(R (R Z5379 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6034,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z507,Z3795,(R Z6920 u88 88),Z507⟩,⟨Z1215,(R Z4879 u103 103),Z7749,Z1215⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5518 u60 60) u124 124),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2757 u38 38),Z6194,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z611,Z4075,Z7168,Z611⟩,⟨Z1406,Z5077,Z1406,Z1406⟩,⟨Z2235,Z5658,Z2235,Z2235⟩,⟨Z2978,(R Z6354 u88 88),Z2978,Z2978⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37735 ok37735)
