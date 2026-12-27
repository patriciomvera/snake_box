import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s40211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 140747554865166) (lf 57349)) (node (lf 61026184060943) (lf 117655261069379) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269854576788) (lf 9150395804158429397038) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 139104664576181) (lf 90170355646478) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887797121270128132100) (lf 86866250719262) (lf 8707908120375079010326) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 7895990176750040891422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 1135006070465953844) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554745) (lf 140748495478820) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1302559) (lf 1116987276527599660) (lf 140750776483888) (lf 1302559)) (node (lf 2056347) (lf 9297933724652820332584) (lf 2056347) (lf 2056347)) (node (lf 16443613413) (lf 1116998268757835840) (lf 16443613413) (lf 16443613413)) (node (lf 1157564759124410560) (lf 1044942876092203076) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8486285992611741450374) (lf 1116992771199623222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336097181701) (lf 9150368781461153497132) (lf 42336097181701) (lf 42336097181701)) (node (lf 68727060930605) (lf 138546787516512) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 90162369511432) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3309933) (lf 1108004263508508686) (lf 1597575)) (node (lf 35737416622125) (lf 138549404860512) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415303) (lf 9150449847353957941294) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440377399) (lf 138005084798990) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1220629) (lf 1135014319085289502) (lf 1062950678135930916) (lf 1220629)) (node (lf 100617327796375) (lf 819741998700740638) (lf 100617327796375) (lf 100617327796375)) (node (lf 2089183) (lf 1144013269855109172) (lf 2089183) (lf 2089183)) (node (lf 136904835801273) (lf 1071947981182058534) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1400995) (lf 963865983540813870) (lf 891820490707484740) (lf 1400995)) (node (lf 12685058221) (lf 810740298346299432) (lf 12685058221) (lf 12685058221)) (node (lf 6912794663) (lf 9372062987713613070400) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 1130531063107223622) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402149) (lf 105564055797824) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 819749696624312364) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929839) (lf 90170355646472) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424567) (lf 91262686642184) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 972878684514615316) (lf 11074183301)) (node (lf 7717969971) (lf 1135043456478969976) (lf 7717969971) (lf 7717969971)) (node (lf 66526963769417) (lf 963865985285799982) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204444672231) (lf 1062934734143586324) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5838921751) (lf 963877533915988008) (lf 1098969576328527910) (lf 5838921751)) (node (lf 136902151184567) (lf 1116979577060130846) (lf 136902151184567) (lf 136902151184567)) (node (lf 548899) (lf 1116992771199664182) (lf 548899) (lf 548899)) (node (lf 14020088513050675347516) (lf 138004279394352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125906229469349) (lf 819754099167117364) (lf 1108015263054217324) (lf 125906229469349)) (node (lf 12953575599) (lf 9371810772940340330536) (lf 12953575599) (lf 12953575599)) (node (lf 62129453998121) (lf 136347495825480) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326223) (lf 1130534362850115672) (lf 3326223) (lf 3326223))) (node (node (lf 15772000427) (lf 117660831105096) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 94565516771372) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856946225) (lf 138004547862536) (lf 62129856946225) (lf 62129856946225)) (node (lf 3547567) (lf 891820483057057800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 1153012774138593302) (lf 13355901063)) (node (lf 11363716799950764670996) (lf 9371702681051725103134) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810643) (lf 819754093328646196) (lf 1810643) (lf 1810643)) (node (lf 9150697582724241866934) (lf 140754333909014) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7896026205551422750854) (lf 810742494416699427) (lf 9076861025044543668262) (lf 7896026205551422750854)) (node (lf 417835) (lf 1144001175227203614) (lf 417835) (lf 417835)) (node (lf 8929278100447367282850) (lf 1135007169977778230) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544365527102) (lf 138003206307928) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 56628540203047) (lf 1135014320561684532) (lf 8707836089169320017990) (lf 56628540203047)) (node (lf 12953575609) (lf 9298122875837170237480) (lf 12953575609) (lf 12953575609)) (node (lf 7449976939) (lf 138546787516492) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 140754334580840) (lf 3178789) (lf 3178789))) (node (node (lf 90673421238057828838834188) (lf 6443073571) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728659) (lf 1116987273641721900) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 16845832204) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490125) (lf 140753326931976) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286727) (lf 3162467) (lf 972868784883023886) (lf 286727)) (node (lf 61026049777679) (lf 1135024762163740739) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254295) (lf 819750794525327406) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028021) (lf 16845832206) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1215988393071165446) (lf 107212987531294) (lf 1153056754604359702) (lf 1215988393071165446)) (node (lf 65425170161703) (lf 9297942726354516951070) (lf 65425170161703) (lf 65425170161703)) (node (lf 1024093) (lf 98963563315252) (lf 1024093) (lf 1024093)) (node (lf 136905775456473) (lf 101166211096614) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960982613777367054) (lf 1144008871808360492) (lf 140751984590896) (lf 10551960982613777367054)) (node (lf 4362575917) (lf 783718698971414568) (lf 4362575917) (lf 4362575917)) (node (lf 16443547813) (lf 963875880890449984) (lf 16443547813) (lf 16443547813)) (node (lf 141304157634752) (lf 1071964473856475204) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 26940786663461) (lf 1144014371850010678) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369543813) (lf 7084360466799689891884) (lf 15369543813) (lf 15369543813)) (node (lf 68726792233005) (lf 1144052852273938528) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457327) (lf 129749619949576) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 140753326931982) (lf 7158066364012550996100)) (node (lf 62126769446959) (lf 139646433230915) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571270) (lf 963865983540854830) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440279127) (lf 738675560972320788) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 172037) (lf 774711505823563816) (lf 8560262117887677497380) (lf 172037)) (node (lf 135802505322663) (lf 9150404802561591132190) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457348696) (lf 9372062981116543303732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9187586568371679461560) (lf 140748629696550) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 24741763391493) (lf 107214061436974) (lf 1098987173078532166) (lf 24741763391493)) (node (lf 1564735) (lf 7084369471799921393704) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 7516815432) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 1130534361642156102) (lf 3211529) (lf 3211529))) (node (node (lf 1044936279962468516) (lf 105560633008192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 9371765739143089799212) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324271) (lf 16844718088) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391803) (lf 140748628738056) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1107986673335975956) (lf 1105927)) (node (lf 16308936883) (lf 1144050653250650179) (lf 16308936883) (lf 16308936883)) (node (lf 12691900407449987498056) (lf 95665028595758) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775440055) (lf 747682760361295894) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 100615985488019) (lf 107213658783784) (lf 1044936279760633894) (lf 100615985488019)) (node (lf 136901614280873) (lf 86868935409694) (lf 136901614280873) (lf 136901614280873)) (node (lf 1990885) (lf 100062001201206) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 138004682096688) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229436549) (lf 107214463926324) (lf 1108019661100728436) (lf 125906229436549)) (node (lf 12819292319) (lf 92366493515816) (lf 12819292319) (lf 12819292319)) (node (lf 108807456308923179341512744) (lf 1144050653250650184) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375389) (lf 140751985139800) (lf 3375389) (lf 3375389))) (node (node (lf 1417261) (lf 13087014984) (lf 1417261) (lf 1417261)) (node (lf 1663175) (lf 963864884029259820) (lf 1663175) (lf 1663175)) (node (lf 13577312605488510992432) (lf 138005084798984) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3260741) (lf 140750642249736) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4899020807) (lf 100066497421366) (lf 1062931982679670806) (lf 4899020807)) (node (lf 103916265447589) (lf 774706002158518302) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 9297978767246163886132) (lf 1827027) (lf 1827027)) (node (lf 66528440393833) (lf 101166076878884) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5972860937) (lf 864785697394393132) (lf 108863999754288) (lf 5972860937)) (node (lf 1548459) (lf 9298275992726942973982) (lf 1548459) (lf 1548459)) (node (lf 7047258181) (lf 1144014369366868022) (lf 7047258181) (lf 7047258181)) (node (lf 141304358887647) (lf 138004548485228) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88859811120685952352403462) (lf 864791194952532022) (lf 9076861042636729712710) (lf 88859811120685952352403462)) (node (lf 17248559293) (lf 1134999473396383784) (lf 17248559293) (lf 17248559293)) (node (lf 15906726091) (lf 1144052852273938508) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 1108015261108060268) (lf 3309861) (lf 3309861))) (node (node (lf 103365704237220) (lf 7516815395) (lf 103365704237220) (lf 103365704237220)) (node (lf 14832836805) (lf 1135001672419770412) (lf 14832836805) (lf 14832836805)) (node (lf 68727597867109) (lf 118757658394636) (lf 68727597867109) (lf 68727597867109)) (node (lf 3424599) (lf 101166075904012) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 118753161773070) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 7516979235) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 819750797209681966) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 118757658394638) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 86867861594142) (lf 1153012775078117412) (lf 1204243)) (node (lf 11437512784544503578646) (lf 810734799445983262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8523620447) (lf 963869282746941492) (lf 8523620447) (lf 8523620447)) (node (lf 141303956283609) (lf 1130511269750145062) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1573022) (lf 819750800632234030) (lf 1108015258624950320) (lf 1573022)) (node (lf 499765) (lf 783718701655769128) (lf 499765) (lf 499765)) (node (lf 7986815079) (lf 105560633245760) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 1107993270875504708) (lf 3219847) (lf 3219847))) (node (node (lf 57727649128487) (lf 107215269199936) (lf 57727649128487) (lf 57727649128487)) (node (lf 12027664485213765386246) (lf 810742497369554988) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 138554371817700) (lf 10402881544) (lf 138554371817700) (lf 138554371817700)) (node (lf 3309873) (lf 81367081844744) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3195253) (lf 828744804740546580) (lf 2483101701)) (node (lf 62126769446953) (lf 136347495825475) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061472918) (lf 1144009971320029230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 101165472841748) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147925125) (lf 810740302842593320) (lf 1153049058962374692) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 7896071241543333707806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556802136) (lf 864791190456238134) (lf 193520556802136) (lf 193520556802136)) (node (lf 2072827) (lf 16845832240) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044227608610) (lf 1116988373153112110) (lf 1098997068683182168) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 9297978760649094119464) (lf 8523358271) (lf 8523358271)) (node (lf 16577781959) (lf 117654187327560) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 1130538759688732742) (lf 3326217) (lf 3326217))) (node (node (lf 127555698237604) (lf 1135012670153392192) (lf 127555698237604) (lf 127555698237604)) (node (lf 57730333745161) (lf 864785692898099244) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773485231) (lf 138001863180296) (lf 140203773485231) (lf 140203773485231)) (node (lf 3522875) (lf 118753161773064) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 1153051256911921172) (lf 4764803079)) (node (lf 1482805) (lf 6346436652957855711262) (lf 1482805) (lf 1482805)) (node (lf 761939) (lf 1116988373153480750) (lf 761939) (lf 761939)) (node (lf 135805995245751) (lf 882790749182656534) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532423) (lf 1134999476013858856) (lf 140749837746214) (lf 118208171532423)) (node (lf 1116998273120780456) (lf 963857188119035934) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990887) (lf 1144014369366573110) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131196) (lf 138005219033136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526037914533249156) (lf 98966986031156) (lf 1153030369411907652) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 963862685006004264) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915945) (lf 1117010363385823308) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490077) (lf 1130533264412213352) (lf 3490077) (lf 3490077))) (node (node (lf 26941055082509) (lf 136352529055816) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040681671) (lf 1135001672419475500) (lf 16040681671) (lf 16040681671)) (node (lf 1990771) (lf 17181925384) (lf 1990771) (lf 1990771)) (node (lf 3211591) (lf 140750776483848) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2885804043) (lf 774708756708950046) (lf 972878684648833046) (lf 2885804043)) (node (lf 134702591025301) (lf 774706004842872862) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 864790090944610356) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 1130512369127571492) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 153937533632520) (lf 107213927055404) (lf 130854232637488) (lf 153937533632520)) (node (lf 1564843) (lf 6641602578033813061672) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 105559559307328) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099733975230) (lf 138005219573878) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100616656707719) (lf 963877534855512118) (lf 1153052360986968152) (lf 100616656707719)) (node (lf 581699) (lf 9372062974519473537064) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 1144031961552781398) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227943) (lf 1130537662861443182) (lf 3227943) (lf 3227943))) (node (node (lf 1062952877763674276) (lf 136350381572172) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14564237461) (lf 9372080991117006307372) (lf 14564237461) (lf 14564237461)) (node (lf 13724936103172250681396) (lf 130852286480396) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3359067) (lf 12348424204) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 134152767569934) (lf 1335429)) (node (lf 130854635823274) (lf 136350381572192) (lf 130854635823274) (lf 130854635823274)) (node (lf 119311441748119) (lf 864786791067549742) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618513076) (lf 138004547862542) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10134659219) (lf 107212987826206) (lf 1098968476816900132) (lf 10134659219)) (node (lf 101717107957927) (lf 9150395795362336374814) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523603999) (lf 9371909858729212428340) (lf 8523603999) (lf 8523603999)) (node (lf 136905641107641) (lf 1044926383417786406) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 352291) (lf 95668450951214) (lf 140753461166128) (lf 352291)) (node (lf 1024061) (lf 6715425583125804515368) (lf 1024061) (lf 1024061)) (node (lf 7449927751) (lf 1116998268758130752) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 140754334285892) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 107215269232704) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 9371756731943835041836) (lf 15503909063) (lf 15503909063)) (node (lf 1135037413930598572) (lf 16844439560) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391797) (lf 140747554865160) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3162487) (lf 972858889278455828) (lf 4630618117)) (node (lf 1466419) (lf 138551552344176) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1116988373153185838) (lf 66526963769431) (lf 66526963769431)) (node (lf 113039213249465437307715638) (lf 1130512368053829652) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 3691175955) (lf 92369916067880) (lf 101166210220070) (lf 3691175955)) (node (lf 106115288719541) (lf 9298023791147809767454) (lf 106115288719541) (lf 106115288719541)) (node (lf 843843) (lf 9371810780636921724982) (lf 843843) (lf 843843)) (node (lf 2072701) (lf 138001997414448) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 1144009971319816227) (lf 1099005864776204392) (lf 99517413531813)) (node (lf 4228243487) (lf 864783493874843688) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 7516979272) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 1130531064315183192) (lf 3211535) (lf 3211535))) (node (node (lf 7181033515) (lf 1144019866924638272) (lf 7181033515) (lf 7181033515)) (node (lf 7181279307) (lf 9371810775139363586092) (lf 7181279307) (lf 7181279307)) (node (lf 16040911023) (lf 138003205521416) (lf 16040911023) (lf 16040911023)) (node (lf 3440961) (lf 118759604551688) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 1153011674626949142) (lf 2617434119)) (node (lf 64324987297813) (lf 756691605259616286) (lf 64324987297813) (lf 64324987297813)) (node (lf 680011) (lf 9372062977818008420398) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 1130531059885998102) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963857191810515078) (lf 783720896249823267) (lf 1153040263003439142) (lf 963857191810515078)) (node (lf 499755) (lf 9371909846634584522782) (lf 499755) (lf 499755)) (node (lf 1925315) (lf 9298122883533751631926) (lf 1925315) (lf 1925315)) (node (lf 2089087) (lf 138001864130628) (lf 2089087) (lf 2089087))) (node (node (lf 25841275035655) (lf 107214464221236) (lf 1153049061109858372) (lf 25841275035655)) (node (lf 175926223028284) (lf 1134999473396219944) (lf 175926223028284) (lf 175926223028284)) (node (lf 128108541542568) (lf 136347495694412) (lf 128108541542568) (lf 128108541542568)) (node (lf 3440927) (lf 1130537662458789992) (lf 3440927) (lf 3440927))) (node (node (lf 90671650296583557193433100) (lf 139646433034307) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839151123) (lf 9150548925446248644652) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 90170355646476) (lf 16577896691) (lf 16577896691)) (node (lf 3424585) (lf 140751984590856) (lf 3424585) (lf 3424585)))) (node (node (node (lf 5167489035) (lf 810737553727979550) (lf 1107986673470193686) (lf 5167489035)) (node (lf 9002857885867424759972) (lf 6641611579735509680158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 9371810779537410097204) (lf 1663131) (lf 1663131)) (node (lf 1693419988264484952) (lf 1062939682415673380) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 156134677839884) (lf 94564442988588) (lf 891820483057057840) (lf 156134677839884)) (node (lf 1466523) (lf 774711499985092648) (lf 1466523) (lf 1466523)) (node (lf 15906709733) (lf 1144019866924679232) (lf 15906709733) (lf 15906709733)) (node (lf 141304359002305) (lf 891820488761327684) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 127005875364007) (lf 107214598307894) (lf 9076870070726705397868) (lf 127005875364007)) (node (lf 1630403) (lf 783720898263105580) (lf 1630403) (lf 1630403)) (node (lf 68726792478797) (lf 9298276023513268551766) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244331) (lf 140754334695542) (lf 3244331) (lf 3244331))) (node (node (lf 26941189349391) (lf 139646433067075) (lf 26941189349391) (lf 26941189349391)) (node (lf 990910679371776148) (lf 810743595539005486) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 139104933028083) (lf 17181138956) (lf 139104933028083) (lf 139104933028083)) (node (lf 3318163) (lf 1062968266563715084) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 101166075904014) (lf 90117)) (node (lf 25841409253391) (lf 117660831318102) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 9297969756748374245422) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 91269867290638) (lf 16443662517) (lf 16443662517))) (node (node (lf 25840603750411) (lf 107212987498526) (lf 1153049058022850582) (lf 25840603750411)) (node (lf 1499191) (lf 783713203023888414) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 1144013269854912564) (lf 794717) (lf 794717)) (node (lf 141303956300009) (lf 140754334023716) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1288063580368977934) (lf 1135001675037114412) (lf 1044953867785797680) (lf 1288063580368977934)) (node (lf 9224227824150015983770) (lf 9371720700947792756776) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676933) (lf 1135012667535753280) (lf 15906676933) (lf 15906676933)) (node (lf 1157564759124410560) (lf 1130531062973005892) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8486322021408760414342) (lf 1135007172595253302) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 9297942734051098345516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722466349) (lf 139646433362016) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506477) (lf 91262015356936) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3162479) (lf 140751984590862) (lf 1597579)) (node (lf 62125695688749) (lf 138546787385411) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 9298023799943902789678) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827109511271) (lf 135250333057038) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 172051) (lf 1144003926154002462) (lf 1071957877390688292) (lf 172051)) (node (lf 135801968418983) (lf 7896026205547059920926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826975) (lf 1116991671688364084) (lf 1826975) (lf 1826975)) (node (lf 9445854497302812360920) (lf 1130534359494672422) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1466531) (lf 963877534318641198) (lf 972885284000301124) (lf 1466531)) (node (lf 16980091061) (lf 810740299420041256) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 9372081002112122585152) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 1062958374113345606) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160359) (lf 105559559266368) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 819749697698054188) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574823) (lf 91269867290632) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473719) (lf 101166210138120) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 1044936278552674324) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 1135043453861691459) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288969) (lf 9150548926545760272430) (lf 6510288969) (lf 6510288969)) (node (lf 140204444672215) (lf 1071941933398343700) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650327059) (lf 92365419511843) (lf 1107976775717486630) (lf 30238650327059)) (node (lf 136901614297257) (lf 1144001175227007006) (lf 136901614297257) (lf 136901614297257)) (node (lf 106994141370981130044981282) (lf 1135007169977581622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675216444) (lf 129752774836272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413499013) (lf 864790095440904244) (lf 140753327554668) (lf 99517413499013)) (node (lf 12953575583) (lf 92364077596712) (lf 12953575583) (lf 12953575583)) (node (lf 66527500509225) (lf 138546787516488) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375385) (lf 1130537661385048152) (lf 3375385) (lf 3375385))) (node (node (lf 11745452171) (lf 6443040803) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 1116987273641525292) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 130852286480392) (lf 62129856913457) (lf 62129856913457)) (node (lf 3178821) (lf 972885277557686280) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 101165136478230) (lf 13356032135)) (node (lf 101716973740197) (lf 6420241643651337650206) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 819754094670823476) (lf 1810635) (lf 1810635)) (node (lf 9372063017957162926262) (lf 747687708499165220) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1543675913) (lf 810742501865848876) (lf 1153051258119880742) (lf 1543675913)) (node (lf 11585104751533025017898) (lf 1116979577060458526) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1876069) (lf 1144014369366736950) (lf 1876069) (lf 1876069)) (node (lf 115457101795695841518534718) (lf 127555698122856) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88858040197222780681601030) (lf 1144013269854748707) (lf 1153040265150922822) (lf 88858040197222780681601030)) (node (lf 141300197744825) (lf 9371909852132142661672) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449960491) (lf 139646433361996) (lf 7449960491) (lf 7449960491)) (node (lf 3195173) (lf 1071986464089030764) (lf 3195173) (lf 3195173))) (node (node (lf 90673421238059478307602444) (lf 10939531340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16309215443) (lf 1135001672419639340) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 107762541953036) (lf 2007157) (lf 2007157)) (node (lf 3227987) (lf 140753461166088) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 548871) (lf 3195235) (lf 1044926379994693646) (lf 548871)) (node (lf 91276186993368266130636814) (lf 1135024766928781398) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426780905495) (lf 819750794793762862) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712114405) (lf 107762541953038) (lf 16712114405) (lf 16712114405))) (node (node (lf 1215997189164187654) (lf 963857187447791646) (lf 747687701318516772) (lf 1215997189164187654)) (node (lf 65424633159703) (lf 9371729702649489375262) (lf 65424633159703) (lf 65424633159703)) (node (lf 2072797) (lf 1116991671688069172) (lf 2072797) (lf 2072797)) (node (lf 136905775456441) (lf 101166210834470) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095703) (lf 1144021519279570988) (lf 1062977062656868400) (lf 12819095703)) (node (lf 532541) (lf 783718699239850024) (lf 532541) (lf 532541)) (node (lf 15369543845) (lf 9150548936441364922432) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 1130534361507938372) (lf 3162371) (lf 3162371))) (node (node (lf 22542605918217) (lf 1144014369366499382) (lf 22542605918217) (lf 22542605918217)) (node (lf 125357547602052) (lf 810742495758942252) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016382146554406048989228) (lf 1135043453861691504) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178801) (lf 130849265795080) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3457393) (lf 140753461166094) (lf 1089541)) (node (lf 35737416605737) (lf 139651063988320) (lf 35737416605737) (lf 35737416605737)) (node (lf 8191327264458147414166) (lf 95663954657326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440148023) (lf 85222083657748) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 434197) (lf 774711499381112872) (lf 8707836070477622345764) (lf 434197)) (node (lf 135801968320663) (lf 9297978755151535980574) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348696) (lf 9372080995515052818484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1024123) (lf 140754334040102) (lf 1024123) (lf 1024123))) (node (node (lf 55528357437477) (lf 95668451278894) (lf 140750777417798) (lf 55528357437477)) (node (lf 4362592311) (lf 819747495990444072) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 136347495530568) (lf 16577847527) (lf 16577847527)) (node (lf 3227913) (lf 1098987171132375110) (lf 3227913) (lf 3227913))) (node (node (lf 127554691580068) (lf 107215269527616) (lf 127554691580068) (lf 127554691580068)) (node (lf 57730333745221) (lf 864785691287486508) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438291503) (lf 12349300744) (lf 69826438291503) (lf 69826438291503)) (node (lf 3440955) (lf 12348424200) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 140749837598740) (lf 1006706695)) (node (lf 12282388627) (lf 1144052854756982908) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 1116988373153349678) (lf 16711885015) (lf 16711885015)) (node (lf 136905775308983) (lf 85222217875478) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118208171532435) (lf 92369916395560) (lf 1062950678270148646) (lf 118208171532435)) (node (lf 136902151184553) (lf 1116979577060163614) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876163) (lf 100063074943030) (lf 1876163) (lf 1876163)) (node (lf 141304224719037) (lf 134150821412912) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6641602578041397330052) (lf 963869287243235380) (lf 140753864425588) (lf 6641602578041397330052)) (node (lf 17114325175) (lf 1116985074618269736) (lf 17114325175) (lf 17114325175)) (node (lf 108807751456828358694338600) (lf 1144052852273938504) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391773) (lf 140751984877656) (lf 3391773) (lf 3391773))) (node (node (lf 26941055131685) (lf 10939662408) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958091) (lf 94564443062316) (lf 1958091) (lf 1958091)) (node (lf 1657386792662171696) (lf 135250333057032) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3293509) (lf 972886377069330440) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4899282953) (lf 13087146019) (lf 1098960780235505686) (lf 4899282953)) (node (lf 134702859493557) (lf 774706002426953758) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827019) (lf 9371765743541136310324) (lf 1827019) (lf 1827019)) (node (lf 66528440393817) (lf 138001058660388) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 153933104447496) (lf 94562832375852) (lf 118759604551728) (lf 153933104447496)) (node (lf 1548443) (lf 9372062969021915398174) (lf 1548443) (lf 1548443)) (node (lf 7047258149) (lf 9372062982216054931510) (lf 7047258149) (lf 7047258149)) (node (lf 141304358887615) (lf 130854233006190) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 100617059377319) (lf 878307492667850806) (lf 1153051260267364422) (lf 100617059377319)) (node (lf 17248559289) (lf 1144006672785342504) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 117655261151318) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 1130538762238869612) (lf 3326245) (lf 3326245))) (node (node (lf 1062952877763674276) (lf 10939662412) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443482329) (lf 1144008871808729132) (lf 16443482329) (lf 16443482329)) (node (lf 68727597867061) (lf 127553751547916) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490135) (lf 972867685371379724) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 127550328537102) (lf 1106053)) (node (lf 104465350082726) (lf 10939662432) (lf 104465350082726) (lf 104465350082726)) (node (lf 103367511405016791359471638) (lf 9150404811357684154414) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664461493) (lf 127553751547918) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 107212987695134) (lf 101166076002340) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 7896017198347805163550) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338079) (lf 963869283820683316) (lf 6510338079) (lf 6510338079)) (node (lf 141303956283577) (lf 891803996086911014) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1335331) (lf 878301994572759086) (lf 140753326932016) (lf 1335331)) (node (lf 8389107765) (lf 9150368779262130241576) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 1116998268757999680) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 1130538759554515012) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 105558217064483) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736542807803314182) (lf 810742498443296812) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1135037413930598572) (lf 10401972232) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3195187) (lf 101165002031112) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3228021) (lf 738671705970737172) (lf 4630585349)) (node (lf 11215908654132681343016) (lf 136352529055856) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9076798001593970114710) (lf 963865983540887598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65427854778423) (lf 138001058529300) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 98966046916740) (lf 819747494782369827) (lf 9076861023945032040484) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 864777996316704798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843877) (lf 864791191529979958) (lf 843877) (lf 843877)) (node (lf 2089211) (lf 107762541953072) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 1135002774548742190) (lf 1108004267937939544) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 9371765736944066543656) (lf 4228309039) (lf 4228309039)) (node (lf 16577781927) (lf 117655261069384) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 140750777180230) (lf 3178765) (lf 3178765))) (node (node (lf 1400875) (lf 1135012667535679552) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123534404) (lf 864785693971841068) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040943791) (lf 108862053597192) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 127550328537096) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 738672805482364950) (lf 1543626759)) (node (lf 29140480991253) (lf 6420223629252828135454) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007709) (lf 1135002771931398190) (lf 1007709) (lf 1007709)) (node (lf 140204310323415) (lf 891797948437413910) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 1134999473396146216) (lf 1153029267886997542) (lf 118209782210711)) (node (lf 1116998273120764072) (lf 963857189192777758) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1892547) (lf 963870382258569270) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345000124) (lf 17181138992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526040113556504708) (lf 98962489499700) (lf 8560262135479863541828) (lf 8412526040113556504708)) (node (lf 1581121) (lf 92365419806760) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 1135024762163740748) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522845) (lf 1071984265065775208) (lf 3522845) (lf 3522845))) (node (node (lf 59926672416805) (lf 138546787188803) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783528134) (lf 1144008871808434220) (lf 130856783528134) (lf 130856783528134)) (node (lf 7986913395) (lf 10401988620) (lf 7986913395) (lf 7986913395)) (node (lf 3227975) (lf 1044953867785797640) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13624500363) (lf 878296495940796446) (lf 1044936278686892054) (lf 13624500363)) (node (lf 103915996881045) (lf 9150359766565317345310) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 864790092018352180) (lf 2056403) (lf 2056403)) (node (lf 1693419988264583272) (lf 972867689868099620) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302683) (lf 963864889196724268) (lf 134152767569968) (lf 1302683)) (node (lf 1564827) (lf 6715389554328785485864) (lf 1564827) (lf 1564827)) (node (lf 7852564549) (lf 105560633049152) (lf 7852564549) (lf 7852564549)) (node (lf 9445881521099197104318) (lf 17181376667) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875314855) (lf 100062001020963) (lf 8781713156148537688168) (lf 127005875314855)) (node (lf 614467) (lf 6641611587432091074604) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1117010363386036310) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 1130538762373087342) (lf 3309863) (lf 3309863))) (node (node (lf 129754989961380) (lf 136347495530563) (lf 129754989961380) (lf 129754989961380)) (node (lf 16443449493) (lf 6715425586424339398702) (lf 16443449493) (lf 16443449493)) (node (lf 13724918087124272316468) (lf 138004682096652) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3391835) (lf 118753161773068) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 17181376526) (lf 1597573)) (node (lf 130854635823270) (lf 136347495694403) (lf 130854635823270) (lf 130854635823270)) (node (lf 122610110881991) (lf 7896071250339426730030) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 130852286480398) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1116982328389730334) (lf 140748494602276) (lf 12013707411)) (node (lf 101717107859607) (lf 9297969747952281223198) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 98963563479092) (lf 1827031) (lf 1827031)) (node (lf 141303956185305) (lf 1130531060959739942) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 417827) (lf 95662344003630) (lf 1108019656671526960) (lf 417827)) (node (lf 12953559221) (lf 7084360464600666636328) (lf 12953559221) (lf 12953559221)) (node (lf 7449927719) (lf 1135012667536048192) (lf 7449927719) (lf 7449927719)) (node (lf 3416479) (lf 972886381565771846) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128457) (lf 963875884313002048) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430036103) (lf 7084369473998944649260) (lf 14430036103) (lf 14430036103)) (node (lf 138554371768492) (lf 85222083428360) (lf 138554371768492) (lf 138554371768492)) (node (lf 3424565) (lf 90163174998024) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 1044916484390125588) (lf 2483200005)) (node (lf 3691421747) (lf 139648916504688) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 1135002771931103278) (lf 6510288983) (lf 6510288983)) (node (lf 140204444672243) (lf 1130522263658627092) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 2080563207) (lf 92369916100648) (lf 972868784883105830) (lf 2080563207)) (node (lf 101717107974313) (lf 86866519457822) (lf 101717107974313) (lf 101717107974313)) (node (lf 843811) (lf 963870381587365942) (lf 843811) (lf 843811)) (node (lf 68727329366109) (lf 118757658394672) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 95119098552453) (lf 1144009973803499566) (lf 1108013064030961768) (lf 95119098552453)) (node (lf 8523341871) (lf 864783494948585512) (lf 8523341871) (lf 8523341871)) (node (lf 66527500754985) (lf 136347495694408) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244303) (lf 1062968269717995608) (lf 3244303) (lf 3244303))) (node (node (lf 90068884478223274941366282) (lf 1144021520621748288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925323) (lf 94563100852268) (lf 1925323) (lf 1925323)) (node (lf 17114718383) (lf 127553751547912) (lf 17114718383) (lf 17114718383)) (node (lf 3473729) (lf 127555697704968) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 747680004737122326) (lf 4764917767)) (node (lf 11363464594523139899412) (lf 756691606333358110) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1007699) (lf 9372080992216517935150) (lf 1007699) (lf 1007699)) (node (lf 9372063017957968363734) (lf 1062934734277804054) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 963870386419851410) (lf 783720904101576748) (lf 8707908129171172032550) (lf 963870386419851410)) (node (lf 1007677) (lf 86868935573534) (lf 1007677) (lf 1007677)) (node (lf 1925283) (lf 9371909859828724056118) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902529118) (lf 108864000450630) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628003282983) (lf 1116991674574110772) (lf 9076861041537218084932) (lf 56628003282983)) (node (lf 1441187619047702576) (lf 1144006672785178664) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1117020816129425576) (lf 138546787385420) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473695) (lf 1108013062084804712) (lf 3473695) (lf 3473695))) (node (node (lf 90673421238059478307651620) (lf 139651063988296) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12470512451469747699730) (lf 9298122878036193493036) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 91269867290636) (lf 16443662515) (lf 16443662515)) (node (lf 3457353) (lf 1062977062656868360) (lf 3457353) (lf 3457353)))) (node (node (node (lf 3020005381) (lf 819744752982736926) (lf 140749837615126) (lf 3020005381)) (node (lf 9002857885867424759956) (lf 6715398556030482104350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 98962489540660) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988130267224) (lf 1071946881670430756) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 156136825651220) (lf 107213927219244) (lf 1044942872669356080) (lf 156136825651220)) (node (lf 2056371) (lf 7895981175048344272936) (lf 2056371) (lf 2056371)) (node (lf 16443580645) (lf 963875879145537600) (lf 16443580645) (lf 16443580645)) (node (lf 141304358969537) (lf 1130512371275055172) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 127005338427527) (lf 100066497790006) (lf 1153052362329145452) (lf 127005338427527)) (node (lf 1663171) (lf 7895990184446622285868) (lf 1663171) (lf 1663171)) (node (lf 68726792478765) (lf 9372062999808240975958) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375405) (lf 3221323784) (lf 3375405) (lf 3375405))) (node (node (lf 61026184060971) (lf 139651063988300) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098999269854691476) (lf 7896017207143898185774) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712114419) (lf 17181925388) (lf 16712114419) (lf 16712114419)) (node (lf 3375457) (lf 140751984590860) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 140748494503950) (lf 548869)) (node (lf 61026049810471) (lf 1117010363385823299) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254343) (lf 9371756733043346669614) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028069) (lf 10402267150) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 25840603750407) (lf 86866519154718) (lf 9076861016248450646038) (lf 25840603750407)) (node (lf 65424633258023) (lf 783713204097630238) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 963869282075770932) (lf 8389369933) (lf 8389369933)) (node (lf 141303956299993) (lf 91269867372582) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1288081174635470870) (lf 1135014320024813612) (lf 1062968266563715120) (lf 1288081174635470870)) (node (lf 1548349) (lf 6715398561528040243240) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 1144019866924712000) (lf 15906676901) (lf 15906676901)) (node (lf 141304291885248) (lf 1062957274601717828) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 8486322024707295297670) (lf 1135007169977540662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 9371729710346070769708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792429645) (lf 1135043453861691488) (lf 68726792429645) (lf 68726792429645)) (node (lf 3359023) (lf 3221340168) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1062977062656868366) (lf 1335443)) (node (lf 35737416622121) (lf 138551552344160) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415255) (lf 9371810776238875213870) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511255) (lf 17181925390) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3556941843) (lf 1144001175226966046) (lf 1107986674409717796) (lf 3556941843)) (node (lf 135801968418967) (lf 819742000042917918) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114587295) (lf 1135006070466281524) (lf 17114587295) (lf 17114587295)) (node (lf 9445854497302812360888) (lf 1130537658029604902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1351717) (lf 95668451147822) (lf 140750643200068) (lf 1351717)) (node (lf 16980091053) (lf 9297969753449839362088) (lf 16980091053) (lf 16980091053)) (node (lf 16577798375) (lf 117653516157000) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 1130533262130511942) (lf 3383707) (lf 3383707))) (node (node (lf 128105521160357) (lf 107215269396544) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 9150404810258172526636) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856897071) (lf 137999849668616) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506487) (lf 882796790993436680) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 1062950677062189076) (lf 13221798021)) (node (lf 12282405043) (lf 1135043458626453624) (lf 12282405043) (lf 12282405043)) (node (lf 8120967257) (lf 9298122879135705120814) (lf 8120967257) (lf 8120967257)) (node (lf 140204444672183) (lf 140754333892628) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836371475) (lf 92369916264488) (lf 140748628820006) (lf 47830836371475)) (node (lf 106115288703145) (lf 963857187447865374) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892581) (lf 1144014369366540342) (lf 1892581) (lf 1892581)) (node (lf 14020088513050138345532) (lf 138004547862576) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229502117) (lf 98961147199523) (lf 1099009163311087726) (lf 125906229502117)) (node (lf 17114341567) (lf 963862685005971496) (lf 17114341567) (lf 17114341567)) (node (lf 108807751488355205487820872) (lf 139646433361992) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408153) (lf 1108004265991782488) (lf 3408153) (lf 3408153))) (node (node (lf 15772016811) (lf 10939531336) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153092) (lf 1135001672419442732) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722695729) (lf 138004682096648) (lf 62129722695729) (lf 62129722695729)) (node (lf 3195205) (lf 1044942872669356040) (lf 3195205) (lf 3195205)))) (node (node (node (lf 108862792450183) (lf 3506559) (lf 972859988790083606) (lf 108862792450183)) (node (lf 99517816152213) (lf 6641602572536254922782) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 819754095744565300) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 90170355744804) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5972877333) (lf 878300894926897196) (lf 1153052357631524902) (lf 5972877333)) (node (lf 1564861) (lf 1134993975838375966) (lf 1564861) (lf 1564861)) (node (lf 7315726437) (lf 1116992771199991862) (lf 7315726437) (lf 7315726437)) (node (lf 141304358953199) (lf 138004280049768) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811084653856798556166) (lf 1144013272338382900) (lf 8707908146763358076998) (lf 88859811084653856798556166)) (node (lf 17248559295) (lf 92366493712424) (lf 17248559295) (lf 17248559295)) (node (lf 109412288176133265261412394) (lf 1135043453861691468) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227941) (lf 1130534364192292972) (lf 3227941) (lf 3227941))) (node (node (lf 130303739125925) (lf 6443073603) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443449555) (lf 1144008871808598060) (lf 16443449555) (lf 16443449555)) (node (lf 68727597867123) (lf 108862053597196) (lf 68727597867123) (lf 68727597867123)) (node (lf 3342675) (lf 101165002031116) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 286731) (lf 3228003) (lf 140748628738062) (lf 286731)) (node (lf 91277957943850287122169894) (lf 1144031961552699459) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151174) (lf 7896026214343152943150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641205941) (lf 138001863180302) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1215997190170861578) (lf 86867861331998) (lf 828753601907441700) (lf 1215997190170861578)) (node (lf 11437260579116744491030) (lf 6715425577628246376478) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 1135006070465986612) (lf 1826911) (lf 1826911)) (node (lf 136905775325369) (lf 138001058676774) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 999903581552459926) (lf 810743601377476654) (lf 140753058463792) (lf 999903581552459926)) (node (lf 8389140541) (lf 7895990182247599030312) (lf 8389140541) (lf 8389140541)) (node (lf 1892455) (lf 9298122889031309770816) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 1098986071620747332) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241189) (lf 105564055601216) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 810742496027377708) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 1144052852273938544) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211569) (lf 135247849177096) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3482023) (lf 140753998102542) (lf 872488965)) (node (lf 62125695672361) (lf 136347495825443) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 95665028399150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 81372115238932) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3556941829) (lf 783718697226534947) (lf 1153040262869221412) (lf 3556941829)) (node (lf 7010591510958326464662) (lf 9371765731446508404766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818524) (lf 864791189114060854) (lf 193520556818524) (lf 193520556818524)) (node (lf 1040507) (lf 12349300784) (lf 1040507) (lf 1040507))) (node (node (lf 29139809902597) (lf 107214061568046) (lf 1044953873154637912) (lf 29139809902597)) (node (lf 4362592303) (lf 819747497601056808) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 138546787221576) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 1130537660177088582) (lf 3260681) (lf 3260681))) (node (node (lf 1044936279962468516) (lf 1116998271643877440) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 864785691555921964) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503521126143666995246) (lf 16845832200) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3473723) (lf 107756703318024) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1153029266679037972) (lf 1543577607)) (node (lf 16308953267) (lf 1144052852273938499) (lf 16308953267) (lf 16308953267)) (node (lf 16644776150) (lf 1135002771931267118) (lf 16644776150) (lf 16644776150)) (node (lf 140204310421719) (lf 101165472858134) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145171) (lf 107213658914856) (lf 1098979475289178150) (lf 118209782145171)) (node (lf 1116998273120780468) (lf 1134993975838081054) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876131) (lf 1116992771199696950) (lf 1876131) (lf 1876131)) (node (lf 141304224522429) (lf 138005084799024) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526040113757855906) (lf 963869282075697204) (lf 7969885260326791331908) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1134999473396187176) (lf 12819226783) (lf 12819226783)) (node (lf 108807751488355205487591464) (lf 117654187327564) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440925) (lf 140754334449752) (lf 3440925) (lf 3440925))) (node (node (lf 24741897609229) (lf 13087146056) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958087) (lf 94565516804140) (lf 1958087) (lf 1958087)) (node (lf 1657386792662138928) (lf 138005219033096) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3342661) (lf 1044943972181000200) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152082650513412) (lf 136350381572163) (lf 1107967979624464406) (lf 9740205152082650513412)) (node (lf 101716973625493) (lf 7895981169550786134046) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 864790089602433076) (lf 2056415) (lf 2056415)) (node (lf 66528440295513) (lf 882795697320525860) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 153937533648916) (lf 107213927022636) (lf 127555697705008) (lf 153937533648916)) (node (lf 2056381) (lf 9372080983420424912926) (lf 2056381) (lf 2056381)) (node (lf 7852630117) (lf 9372080996614564446262) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099734106334) (lf 138004682702958) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96218610196615) (lf 100060658843683) (lf 8707908156658962727000) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 1116985074618597416) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 1117010363385905238) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 140754334613612) (lf 3162407) (lf 3162407))) (node (node (lf 129753983303844) (lf 13087146060) (lf 129753983303844) (lf 129753983303844)) (node (lf 14832836757) (lf 9298276000423524368428) (lf 14832836757) (lf 14832836757)) (node (lf 66528306044981) (lf 138004279394316) (lf 66528306044981) (lf 66528306044981)) (node (lf 3539287) (lf 140748494503948) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 17180262414) (lf 1138821)) (node (lf 1071961176664260774) (lf 7516979267) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 9297978763947629002798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549813) (lf 138004279394318) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422740499) (lf 89620801781790) (lf 972867685371478052) (lf 3422740499)) (node (lf 11437512784544503480342) (lf 810734800788160542) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8523604055) (lf 9150548929844295155764) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238745) (lf 1130512369261789222) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 303139) (lf 864786796906020910) (lf 1099009158747635760) (lf 303139)) (node (lf 499757) (lf 9297942731852075089960) (lf 499757) (lf 499757)) (node (lf 7047274535) (lf 1135012667535917120) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 140750642962500) (lf 3293443) (lf 3293443))) (node (node (lf 26940786647049) (lf 105564055633984) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821732469624815622) (lf 9150395803058917769260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307833233580) (lf 16844423176) (lf 130307833233580) (lf 130307833233580)) (node (lf 3326259) (lf 82466593488904) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 747678905225494548) (lf 1409392645)) (node (lf 11216124826914795126824) (lf 138549404860528) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1777753) (lf 95663954690094) (lf 1777753) (lf 1777753)) (node (lf 113039213253971786519593046) (lf 882790749048438804) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1237015) (lf 819747502097350696) (lf 1153051257985663012) (lf 1237015)) (node (lf 9076653869361651826838) (lf 864777997390446622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 9150449851752004452406) (lf 942181) (lf 942181)) (node (lf 2056435) (lf 138001863180336) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414891845003001860) (lf 1135002771931029550) (lf 140751985377368) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 864783492532666408) (lf 4228309023) (lf 4228309023)) (node (lf 15503777959) (lf 1117010363385823304) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 140754334302278) (lf 3244301) (lf 3244301))) (node (node (lf 3154485291) (lf 1135014321366990912) (lf 3154485291) (lf 3154485291)) (node (lf 12101532535098123534344) (lf 9150449846254446313516) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 17114718439) (lf 138001997414408) (lf 17114718439) (lf 17114718439)) (node (lf 3375425) (lf 17180262408) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 828752501456273430) (lf 2617368583)) (node (lf 64324987412517) (lf 6641584558137745408030) (lf 64324987412517) (lf 64324987412517)) (node (lf 778315) (lf 1144009971320356910) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 1130522263792844822) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145159) (lf 1135014319756378152) (lf 8560262118987189125158) (lf 118209782145159)) (node (lf 516157) (lf 9150548917749667250206) (lf 516157) (lf 516157)) (node (lf 1892515) (lf 963870383332311094) (lf 1892515) (lf 1892515)) (node (lf 9445872513899808129212) (lf 17181925424) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 107214464090164) (lf 1153040265016705092) (lf 1368103)) (node (lf 1441187619047702576) (lf 92366493548584) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136355080093924) (lf 1144031961552699468) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359007) (lf 1130534363923857512) (lf 3359007) (lf 3359007))) (node (node (lf 59926672416781) (lf 138551552344136) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 963864884700430380) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 85222083428364) (lf 7852679219) (lf 7852679219)) (node (lf 3293511) (lf 1062968266563715080) (lf 3293511) (lf 3293511)))) (node (node (node (lf 111062084173963) (lf 783715955963707422) (lf 1062950677196406806) (lf 111062084173963)) (node (lf 134702322458773) (lf 9297933719155262193694) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 9150449850652492824628) (lf 1728667) (lf 1728667)) (node (lf 1693419988264583256) (lf 1044925283906158628) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269907) (lf 94564442800163) (lf 135252279214128) (lf 1269907)) (node (lf 2056383) (lf 7084324435803647606824) (lf 2056383) (lf 2056383)) (node (lf 7852564517) (lf 1116998268757803072) (lf 7852564517) (lf 7852564517)) (node (lf 9408965512754617893054) (lf 17181376635) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127004935774343) (lf 100066497658934) (lf 9076861061328427384936) (lf 127004935774343)) (node (lf 680003) (lf 6715398563727063498796) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 1135024762163953750) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326247) (lf 140754334629998) (lf 3326247) (lf 3326247))) (node (node (lf 1433647) (lf 138546787221571) (lf 1433647) (lf 1433647)) (node (lf 16443285653) (lf 7084360467899201519662) (lf 16443285653) (lf 16443285653)) (node (lf 13724936101522781798452) (lf 134150821412876) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3490139) (lf 129754720993292) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 140750642249742) (lf 1204359)) (node (lf 1071961176664260774) (lf 136352529055840) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804653084887) (lf 864786792409727022) (lf 135804653084887) (lf 135804653084887)) (node (lf 69827109511283) (lf 138004682096654) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12013723795) (lf 1134996726899245086) (lf 972878685588357156) (lf 12013723795)) (node (lf 135802102669479) (lf 9371756724247253647390) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114587351) (lf 1116991671688233012) (lf 17114587351) (lf 17114587351)) (node (lf 141303956185273) (lf 1062940781927301158) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1351843) (lf 107214061273134) (lf 140753863868464) (lf 1351843)) (node (lf 12953559213) (lf 810740296735686696) (lf 12953559213) (lf 12953559213)) (node (lf 7986798663) (lf 1144019866925006912) (lf 7986798663) (lf 7986798663)) (node (lf 3449251) (lf 1130522267014070342) (lf 3449251) (lf 3449251))) (node (node (lf 10920940888539839889416) (lf 963875879145463872) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1035945575395639430) (lf 819749695282135084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 85222217662472) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 101166075904008) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3277175) (lf 1098959680723877908) (lf 4630683653)) (node (lf 3557187603) (lf 139646433361987) (lf 3557187603) (lf 3557187603)) (node (lf 5973401673) (lf 1144009971320061998) (lf 5973401673) (lf 5973401673)) (node (lf 136905775538391) (lf 1044920335634071572) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3691241495) (lf 107213658619944) (lf 1044926379994775590) (lf 3691241495)) (node (lf 136901614297269) (lf 86867861635102) (lf 136901614297269) (lf 136901614297269)) (node (lf 876611) (lf 100062001168438) (lf 876611) (lf 876611)) (node (lf 68727329366077) (lf 138003205521456) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 125905692598437) (lf 1144009971319988270) (lf 140753059119208) (lf 125905692598437)) (node (lf 8523341855) (lf 9150449844055423057960) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642313) (lf 138546787385416) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260687) (lf 1130533263338471512) (lf 3260687) (lf 3260687))) (node (node (lf 11745468587) (lf 5100863523) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 963864884029227052) (lf 1663115) (lf 1663115)) (node (lf 1144045712696983726) (lf 138004279394312) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3506497) (lf 129754720993288) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 828753600967917590) (lf 4765048839)) (node (lf 11363716799950764785700) (lf 9150341752166807830558) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12765696389844770111562) (lf 7084369478396991160372) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968363702) (lf 1071941933532561430) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 963870385950048390) (lf 783720897659125804) (lf 1153049059096592422) (lf 963870385950048390)) (node (lf 516147) (lf 1116979577060327454) (lf 516147) (lf 516147)) (node (lf 1990851) (lf 100063075106870) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529086) (lf 138001998348358) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30239321546759) (lf 1135006073083625524) (lf 1153051260133146692) (lf 30239321546759)) (node (lf 175926223028272) (lf 963862685677174824) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355080093864) (lf 139646433230924) (lf 136355080093864) (lf 136355080093864)) (node (lf 3490079) (lf 1130538761970434152) (lf 3490079) (lf 3490079))) (node (node (lf 90673421184014633310388236) (lf 117653516156995) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1761491) (lf 9371909854331165917228) (lf 1761491) (lf 1761491)) (node (lf 16577880275) (lf 10402267148) (lf 16577880275) (lf 16577880275)) (node (lf 3391821) (lf 140753058463752) (lf 3391821) (lf 3391821)))) (node (node (node (lf 5167489029) (lf 864780749256523806) (lf 8707836062781040951318) (lf 5167489029)) (node (lf 9002839869819446395028) (lf 783713201413275678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 98963563282484) (lf 1810525) (lf 1810525)) (node (lf 141303956300021) (lf 1098968479434702884) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 156136825651212) (lf 94568939651116) (lf 140750642249776) (lf 156136825651212)) (node (lf 1400987) (lf 774711501327269928) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 105559559340096) (lf 15638241477) (lf 15638241477)) (node (lf 141304224751809) (lf 972885282054144068) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 6715398561535624495238) (lf 100063074869302) (lf 9076897092324469669996) (lf 6715398561535624495238)) (node (lf 1728707) (lf 783720899605282860) (lf 1728707) (lf 1728707)) (node (lf 62129722662957) (lf 9372081014206750490710) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391789) (lf 108856348868616) (lf 3391789) (lf 3391789))) (node (node (lf 26941189316623) (lf 117654187327555) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098997070428668052) (lf 810743596881182766) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 136905641320629) (lf 85222083428366) (lf 136905641320629) (lf 136905641320629)) (node (lf 3408225) (lf 1062977062656868364) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 91262686642190) (lf 90119)) (node (lf 61026049810447) (lf 1117010368419266646) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106488855) (lf 7084369475098456277038) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582645) (lf 12349300750) (lf 16980582645) (lf 16980582645))) (node (node (lf 9961448981879698046982) (lf 86866519416862) (lf 1153051257046138902) (lf 9961448981879698046982)) (node (lf 65424633258007) (lf 9150368773764572102686) (lf 65424633258007) (lf 65424633258007)) (node (lf 761933) (lf 98962489573428) (lf 761933) (lf 761933)) (node (lf 141303956299961) (lf 137999849750566) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1288081174635470862) (lf 1144008874291871788) (lf 1071975465952673840) (lf 1288081174635470862)) (node (lf 4362575925) (lf 7084333443002902364200) (lf 4362575925) (lf 4362575925)) (node (lf 16443547845) (lf 963875879816708160) (lf 16443547845) (lf 16443547845)) (node (lf 141304291852480) (lf 1130533261996294212) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 1384489) (lf 1135014320695902262) (lf 1384489) (lf 1384489)) (node (lf 11953940561512599404548) (lf 6715425585324827770924) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68726792429613) (lf 1144050653250650208) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408175) (lf 127550328258568) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3342703) (lf 1108015258624950286) (lf 1597587)) (node (lf 62125695688745) (lf 139648916504672) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116066455) (lf 95662612480046) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511223) (lf 698140415546802196) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3556941843) (lf 1144021518340046878) (lf 140749837729828) (lf 3556941843)) (node (lf 105015642742935) (lf 819742001116659742) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457348696) (lf 1144013269855240244) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445854497302812229816) (lf 1130538757541249062) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29140078370853) (lf 95663954616366) (lf 972886383511928902) (lf 29140078370853)) (node (lf 1135012671898681516) (lf 9371756729744811786280) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15638257863) (lf 6443073608) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 1071965573368102982) (lf 3178761) (lf 3178761))) (node (node (lf 101166412513444) (lf 105564055928896) (lf 101166412513444) (lf 101166412513444)) (node (lf 48933166964745) (lf 9297978762848117375020) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 10402267144) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359035) (lf 972868784883023880) (lf 3359035) (lf 3359035)))) (node (node (node (lf 107763146588293) (lf 3449251) (lf 1071957876316946452) (lf 107763146588293)) (node (lf 12148170899) (lf 1144050655733727352) (lf 12148170899) (lf 12148170899)) (node (lf 8120901705) (lf 9371909855430677545006) (lf 8120901705) (lf 8120901705)) (node (lf 136905775440087) (lf 738675561106538518) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47832447049751) (lf 92365419733032) (lf 972878685722574886) (lf 47832447049751)) (node (lf 136902151184565) (lf 86867861667870) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925349) (lf 963870381587398710) (lf 1925349) (lf 1925349)) (node (lf 114852565098911132447113276) (lf 130852286480432) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692565637) (lf 98966985867316) (lf 140753461772398) (lf 125905692565637)) (node (lf 12819292335) (lf 92365419773992) (lf 12819292335) (lf 12819292335)) (node (lf 108807751488355205487820840) (lf 1135043453861691464) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424537) (lf 1130538760896692312) (lf 3424537) (lf 3424537))) (node (node (lf 8633859947400709554314) (lf 6443040835) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153036) (lf 1144008871808401452) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171752) (lf 134150821412872) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227973) (lf 1107993268392067080) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2751537159) (lf 3539327) (lf 1044917583901753366) (lf 2751537159)) (node (lf 134702322573461) (lf 6715389548831227346974) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810587) (lf 9150404814656219037748) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 137999715532836) (lf 2039929) (lf 2039929))) (node (node (lf 5972877321) (lf 819749701120606252) (lf 9076897053841562697766) (lf 5972877321)) (node (lf 1548467) (lf 1144001175227334686) (lf 1548467) (lf 1548467)) (node (lf 7852597349) (lf 1135007169977909302) (lf 7852597349) (lf 7852597349)) (node (lf 141304358953183) (lf 129754721378412) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88859811120682653817520134) (lf 1144013269854871604) (lf 1153049061244076102) (lf 88859811120682653817520134)) (node (lf 12953559225) (lf 1116985074618466344) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 1144050653250650188) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 1099008061853302892) (lf 3260709) (lf 3260709))) (node (node (lf 130304812884133) (lf 13087014988) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564352149) (lf 1116987273641852972) (lf 14564352149) (lf 14564352149)) (node (lf 66528306159669) (lf 138001997414412) (lf 66528306159669) (lf 66528306159669)) (node (lf 3359063) (lf 90163174998028) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3260771) (lf 12348424206) (lf 548875)) (node (lf 91277957943850287122169870) (lf 1144031966183538774) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103366625961301253300994070) (lf 819750796135940142) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114357) (lf 108862053597198) (lf 16712114357) (lf 16712114357))) (node (node (lf 1215997190170861574) (lf 89620801650718) (lf 7969741127546529169444) (lf 1215997190170861574)) (node (lf 11437512784544503578662) (lf 7084360459103108497438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338135) (lf 1144013269854945332) (lf 6510338135) (lf 6510338135)) (node (lf 141303956283625) (lf 882796796832153638) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1581215) (lf 819750793317302307) (lf 1071986461069115440) (lf 1581215)) (node (lf 4094074925) (lf 783718700582027304) (lf 4094074925) (lf 4094074925)) (node (lf 7449944167) (lf 9371909865326282195008) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 1130537660042870852) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663433) (lf 105557948653632) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736550504451858498) (lf 7896017206044386557996) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 139104127590573) (lf 9372081032898448162936) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244337) (lf 747678904554258440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 675621311187435540) (lf 1409359877)) (node (lf 62126769446957) (lf 136350381572208) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 1116988373153153070) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 65428660084791) (lf 137998641790996) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12147925139) (lf 783718705078321192) (lf 8707908128071660404772) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 864777994974527518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818520) (lf 7896071254737473241142) (lf 193520556818520) (lf 193520556818520)) (node (lf 1007723) (lf 12349038640) (lf 1007723) (lf 1007723))) (node (node (lf 88253503491431971867082756) (lf 1116988376039227438) (lf 1071975470918910040) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 819747498674798632) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 139646433067080) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 1107994370387132486) (lf 3293449) (lf 3293449))) (node (node (lf 127555698237606) (lf 1116998268757762112) (lf 127555698237606) (lf 127555698237606)) (node (lf 57729259970569) (lf 7896071249239915102252) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718443) (lf 107762541953032) (lf 17114718443) (lf 17114718443)) (node (lf 3506491) (lf 108856349163528) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 9076861015148939018260) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 1144052856904466556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778333) (lf 1144009971320225838) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 138001058545686) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985488007) (lf 1116985077504344104) (lf 1107986674543935526) (lf 100615985488007)) (node (lf 1116994424628740264) (lf 1144001175227039774) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1925351) (lf 1135007169977614390) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 135250333057072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412490009117514285188) (lf 98962489376803) (lf 8560181070686570725444) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1144006672785145896) (lf 17114325167) (lf 17114325167)) (node (lf 108807751488355205353373736) (lf 117655261069388) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473693) (lf 1062977065811017832) (lf 3473693) (lf 3473693))) (node (node (lf 59926403964941) (lf 136350381572168) (lf 59926403964941) (lf 59926403964941)) (node (lf 1958111) (lf 1116987273641558060) (lf 1958111) (lf 1958111)) (node (lf 1657386792527921200) (lf 17181138952) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3162439) (lf 1062958370958917640) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006739467) (lf 756694358199435294) (lf 140747555078166) (lf 1006739467)) (node (lf 134702591025317) (lf 774706003769131038) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 7896071253637961613364) (lf 1826971) (lf 1826971)) (node (lf 66528306077785) (lf 891802896575283236) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 153937533648904) (lf 94568939356204) (lf 129754720993328) (lf 153937533648904)) (node (lf 1564851) (lf 6420241649148895789096) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 105558217130048) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099734106302) (lf 138005085356148) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005338443943) (lf 100060658950198) (lf 9076861052532334362712) (lf 127005338443943)) (node (lf 565315) (lf 1134999473396514856) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1135024762163822678) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 1099009161364930670) (lf 3211559) (lf 3211559))) (node (node (lf 129754989961386) (lf 136347495530531) (lf 129754989961386) (lf 129754989961386)) (node (lf 16443449541) (lf 9372062976718496792620) (lf 16443449541) (lf 16443449541)) (node (lf 68727329300533) (lf 129752774836236) (lf 68727329300533) (lf 68727329300533)) (node (lf 3277145) (lf 91262686642188) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 129754720993294) (lf 1204357)) (node (lf 130853629149350) (lf 13087146080) (lf 130853629149350) (lf 130853629149350)) (node (lf 119311441748167) (lf 9371765740242601426990) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 129752774836238) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570224147) (lf 86868935335966) (lf 1044925280483147812) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 810734801861902366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376054815) (lf 9298122882434240004148) (lf 6376054815) (lf 6376054815)) (node (lf 136905641238713) (lf 1130522264866586662) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 319523) (lf 95662343831587) (lf 1108016358136594480) (lf 319523)) (node (lf 8389107757) (lf 9371729708147047514152) (lf 8389107757) (lf 8389107757)) (node (lf 7986864231) (lf 1144019866924875840) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 140750642700356) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128485) (lf 105558217089088) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027736550504384708614) (lf 9297969755648862617644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138554371817644) (lf 10401988616) (lf 138554371817644) (lf 138554371817644)) (node (lf 3375413) (lf 101165136265224) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 101165002260500) (lf 2483134469)) (node (lf 11216124835161333661736) (lf 138546787516483) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53332287348809) (lf 95665028431918) (lf 53332287348809) (lf 53332287348809)) (node (lf 113038991888536552793096246) (lf 891797948303196180) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 2080563219) (lf 864783498371137576) (lf 9076897052742051069988) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 9150449838557864919070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827459) (lf 9298023804341949300790) (lf 827459) (lf 827459)) (node (lf 2056427) (lf 108862053597232) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044026257412) (lf 1135014320159031342) (lf 1062977067757174888) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 7896071247040891846696) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266164902) (lf 1135024762163740744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162383) (lf 1044953871208480856) (lf 3162383) (lf 3162383))) (node (node (lf 3020251147) (lf 1144019869408149568) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 9298023798844391161900) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 118757658394632) (lf 140203773452463) (lf 140203773452463)) (node (lf 3408193) (lf 108863999754248) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 9076536757075279380502) (lf 4764852231)) (node (lf 64324987412501) (lf 756691603917439006) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007711) (lf 9298276001523035996206) (lf 1007711) (lf 1007711)) (node (lf 140204310192311) (lf 1044920335768289302) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003734659206) (lf 1144006675268616232) (lf 8781623047872106397734) (lf 819742003734659206)) (node (lf 499763) (lf 9298122870339612098590) (lf 499763) (lf 499763)) (node (lf 1990891) (lf 9150548930943806783542) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 107764488822852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 30239724216359) (lf 98966986162228) (lf 8707908145663846449220) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 1116985074618302504) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1117020816129425576) (lf 7516979276) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408159) (lf 1099005862830047336) (lf 3408159) (lf 3408159))) (node (node (lf 59926403915789) (lf 139648916504648) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718232147) (lf 963864885774172204) (lf 7718232147) (lf 7718232147)) (node (lf 7986896979) (lf 85222217662476) (lf 7986896979) (lf 7986896979)) (node (lf 3342663) (lf 1098997064119549960) (lf 3342663) (lf 3342663)))) (node (node (node (lf 3020005387) (lf 878297595452440606) (lf 1071957876451164182) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 9371720695450234617886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 9298023803242437673012) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164312) (lf 1130531060825522212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269899) (lf 94568939520044) (lf 17181376560) (lf 1269899)) (node (lf 1466539) (lf 774711499716657192) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 1135012667535720512) (lf 6778560549) (lf 6778560549)) (node (lf 141304359002361) (lf 17181925560) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 100617059360903) (lf 100062001127478) (lf 1153051262549065832) (lf 100617059360903)) (node (lf 1614019) (lf 7084333445201925619756) (lf 1614019) (lf 1614019)) (node (lf 62129722712141) (lf 1144031961552912470) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375401) (lf 140754334679156) (lf 3375401) (lf 3375401))) (node (node (lf 26941189349415) (lf 138551552344140) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269854691524) (lf 810743595270570030) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13724936103172250566708) (lf 135250333057036) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3539291) (lf 17181376524) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 1071975465952673806) (lf 1335431)) (node (lf 26941189365801) (lf 138546787385379) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110881943) (lf 864786793483468846) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528440377431) (lf 134150821412878) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 7748434236364146507923) (lf 1134993975838007326) (lf 1044936279626416164) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 819741998432305182) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038111) (lf 1135006070466150452) (lf 14967038111) (lf 14967038111)) (node (lf 141303956054201) (lf 1130533259983028262) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1368227) (lf 963865988708352046) (lf 140753998102576) (lf 1368227)) (node (lf 16980123837) (lf 810740297004122152) (lf 16980123837) (lf 16980123837)) (node (lf 7986798631) (lf 9298276011418640646208) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 1044943975603830854) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335525) (lf 963877535526600768) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 7896026213243641315372) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574827) (lf 137998775795720) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408183) (lf 140748494503944) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3309943) (lf 140747420860436) (lf 4630814725)) (node (lf 3691405331) (lf 139651063988336) (lf 3691405331) (lf 3691405331)) (node (lf 8120901719) (lf 963865984212058158) (lf 8120901719) (lf 8120901719)) (node (lf 136905775538359) (lf 1130531059751780372) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838725143) (lf 963862690173468712) (lf 1062940778772693030) (lf 5838725143)) (node (lf 106115288719529) (lf 86868935376926) (lf 106115288719529) (lf 106115288719529)) (node (lf 942147) (lf 100063074910262) (lf 942147) (lf 942147)) (node (lf 14020088513050675347548) (lf 127553751547952) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517145063557) (lf 1144021519413788718) (lf 1099008063799459948) (lf 99517145063557)) (node (lf 12953575607) (lf 9298023796645367906344) (lf 12953575607) (lf 12953575607)) (node (lf 66528037642281) (lf 139646433230920) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293455) (lf 1071975468972752984) (lf 3293455) (lf 3293455))) (node (node (lf 11611234443) (lf 13086851144) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 94564443029548) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 129752774836232) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 17181376520) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 9076545764274534137878) (lf 11208417415)) (node (lf 11363716799950764785684) (lf 9297915704756752678942) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1827037) (lf 819754093060210740) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968232630) (lf 140747555692566) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 963870386419851398) (lf 878297596391964716) (lf 8781713119864653971494) (lf 963870386419851398)) (node (lf 1007679) (lf 1134993975838244894) (lf 1007679) (lf 1007679)) (node (lf 1990819) (lf 1116992771199860790) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902398014) (lf 118759605100632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30239724199943) (lf 1135006070465912884) (lf 8560262136579375169606) (lf 30239724199943)) (node (lf 175926223011888) (lf 963862686750916648) (lf 175926223011888) (lf 175926223011888)) (node (lf 136355080077480) (lf 136347495825484) (lf 136355080077480) (lf 136355080077480)) (node (lf 3522847) (lf 140753058881640) (lf 3522847) (lf 3522847))) (node (node (lf 90673421238059478307651596) (lf 117660831105100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1990867) (lf 94565516967980) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 12349300748) (lf 16577880243) (lf 16577880243)) (node (lf 3457357) (lf 1108015258624950280) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5167751181) (lf 878307491057238046) (lf 1153040261929697302) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 783713201681711134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 1116991671688036404) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554793) (lf 1107975678689460260) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1279072875734794252) (lf 107213927350316) (lf 1044943972181000240) (lf 1279072875734794252)) (node (lf 2056363) (lf 774711502401011752) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 105560633081920) (lf 15638241445) (lf 15638241445)) (node (lf 141304291885304) (lf 1130522266879852612) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8486322024707362447522) (lf 1116992774085738550) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 783720900679024684) (lf 1613893) (lf 1613893)) (node (lf 68727060930637) (lf 136347495825504) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440941) (lf 17179967496) (lf 3440941) (lf 3440941))) (node (node (lf 61026184060967) (lf 117660831187030) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269451923604) (lf 810743597954924590) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549875) (lf 85222217662478) (lf 16980549875) (lf 16980549875)) (node (lf 3440993) (lf 1108015258624950284) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p40211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100297ac31d03d14bce1c992e381161cec3e9526788e211ac21447c58f8a212c02e92e28edb499c3b652f1884a0a7c06d52ef853e0b422c5c5610b154bb6293876aa5d7134c26a8028a58b4b143ea52e9893611ea973c36f07094b9628c8392a56b4ad43ba483f80a20e4a405c63b09c10aa602892ca85470a8c15483028f97212c40584c28c7314741b892ab08161f5431c87f9107d060e08f81828e2f1c5c3e54839909220e2971c7d122914b862b38594a5bf0a740c152dd86de4b6e0198384a5b31d2c3ab52d7838a0c0a96ac03325714b4e08b852102cd48a62949228a5a300bc93252cf83fa0592966c7d5258a0592965c3710a3a10141ca52c987ba10ca963d1df0fa14ab642592aca58b1fe43b947cf8f9e1f0a20fc4d70b790e0e01983828833107c20c847aa5874af42a552c18a964afe1c992bda4a6205295dc1ff02c94ae61b784f307094ade39892b58f661f5c1c9439186e20e42218c65d0b621382217c42f08d210c2959c3dd08594ac62ec850709c14abe1b7884b00664ab63e2838480b30a2c02c52ab8a3a102c1ca42b58ff21cba159c2b305de0ad2954c4fb0d2a156a953c4fb0d2e156a02cc11700b14a963b8873b90761cea951c0170026035a950c01301b1016628a805902cd0a06321864501b509f614082e704f9477603191dca3db0d3c8f6529f89fa155206fc46508be0d2c37840db81be007406d52238c8a488a2cdc32f092648ea2cbc0990165131e2cd84c70b2d4a7642a8781905a1e0294dc5130a954a662858152a52f141c30c5295868e0ab2949c09901b14a4626284c70b7920763d9881c8f9f21243e783928267045401b81d702654a3e1628278a51b1acc35887028cc7470418185df049d197e32f84d10cc5496e171925b10994a2e08f81858a660612944c34123e14a1e43387b185c61f043d8528585224a0e43087a1908e1e82940c65d0cb60aac215527f853e10aa375c6eb068216f293ec3df0bc120c64258830a4f704840df8028a4cb01449325279803e13828a4c52107270dc41c95133a29219bc899527786e201741ca476789ea04dc2fa8767106b209441a5275848a0c0a939c66b225949c617582fd03d149be08f852f09c149b640487268ec701b43b1884b0e511e3e41d878ea4d715240b2926990122052933c8490f1549961b8839324c701b43e788490e4d49860de82128bbb138435a85dd08f5497e2918556a4bb0b8c3da925b90ba1e9a427c32d06ad1c6e427871b0ffa12aa422c8530cea1c7638e8844a4b3120435f525786de0e0a92ac76124a721243e75251822a04ca360c6ab0d811afe35586bea49f1cd43b2524d89d20eac2a5524b8c2a1b4a924c4a506a21bca91dd23b0955491e359849d0cae1bc28d4c2df05aa46a2922c335017a041290ec32d2439490e30885ff09c1490635686250db548fe18b85890d8948f6256923b86b648e640188050f7948de358848b0c0e1b5a8c9c4850afe464a91ac3450de51c4620887e90eb11b5635886d30daa176428084e08e1f0044388870ea4671acc31d86f108d21782918c4ad0dc248be42d87fa8e8f211c3a3522d869e1bd2915c4ff03421562914c11f0536068c0c152278b86143c2a6522589d604ca3b5c3790ed5488e1a586eea4430934181521f848a0aba90ec30d06b5486e04c80dc8deb1acc37a521986ee04740228028906f16b440a88239092208a38bc717106d485e70e8e1b08f5485628580450715484e3fc87caa423212c3b1476b88460e7204dc09b06051c6638c876a80eb03dc03a520fa39e0e123f7c8250fdd47de244848317c51d568fb8754a41b167410c47258eaa1c94905c7fb095948262828594a40f0f3410c5205a0de0dac83152038d66061429785330de948062998182a3ff047c0c251fd813a035a8fdc09901ad47e62dd8218a3ef21743fd51f5827607a28f9c4d70c3147c60de8218a3df476425651ed8d6612842dd86f2a3d7047c29a8184a3d31bec37b8d14a3cf0f741ff51e58f8e1cd641d8734a3c71be437d8d64a3c31ac436a51df90961f128eec53503051f9e42e87e6a3b71d2c3fe477d90a21df28ecd18f0ff91fae40287ea8fd31c743f451d78f961fe43b451d5863a46fa8e9c79b108e1d328e8c1bd23651bbe35986eea39f1f144258816a39b17ac18986c2a39714fc0939096a3931e6c42388528abf14942aa455d8aba13142af51c786be215a8e2c573237d20ae295865c8e3f1c7c41551ab862a46aa8e1c85b109946f618891bca38304840918302a37f06f40f745cd8a7e17328ccc6ab233146f635584890bd61b0a8ddc32b233546e68cf8358a36f1edc3a5c8510e9546d68cf8356a36704e419081e8a3631edc3ccc8510f3146be1bd837d08f546468c885cea35b16040ef51ab891246a62c086c4a34f09148d2c1bd06420c0a8d1c48901f5468605080eca33f463c3db519d8e4a1f9c208519b84760a428ccc4890d85465e3b0880990921db23dfc72106b91c8e39187be8e1b1c3440484c28f1320b43c4478590ba1e128cac3dd07f5464e2e586c5232320a48c7c851109d46363da918b90ba1d528c4c8650ebb20143ae485b90ba216a8c3c2e7055d46161ad872190b621743da435f8e421d421aec35f05aa0d728c1c483061603ea258c493065e0412257c4b1089e12ba8c0c32b06b945fe2b882fd08f5) (ReplayFast.packedGroup 6 0x1a842ad53919fbe038c074908525da45ba9b7cfdf271a45d49b790b3032a44429b7c1871fbe3dac7b484ff02a24e3c842936f21c2063c888536f80be4dba9c7cfdf01c64504136904ea71b3f7c0cd9110a71714d40c0538981c6413a399c70b0e6602029c3c40308994cc602a9330a70b00dc0e89250a707100c1cb538187e2413a9bfc50902a14df6262814ea6f70c848df537989fe053a3e2c4f3007a1f129bbd211102e1522974c3dd25d14dd67ff81d1032e0eac9b853738a4615529b8c4f724a2475c973536f8a5213fc9b6c183030205448d3814ea6d7142c0a8536985e207ba008c73500214d9e285814ea6cb126c21447c58f8a4b9a9b1c03f25cd4d8628a819302c94d7e290805d03fe46b29aec34905610f9e1f683e6a60f016c983535b820204429acc33f06d94d5e25587ab0ff94b8e02b92e504024b8a9aac24504ed4d4e2998180903318dc3f98818a6a3093493e454d838a1382047d1cf0a99023639b8007811e001c04652c18a2613a4960534f894604329a4c44526914d3630783f6a69702dc38751e589de01bc01c81d50102479492b5349887635ca9a3c515032247329a2c523268713e42ab534186960c0a99fc5030b214cf63a59182a61f176433e930ea677494c8a448138ace204a99cc0af013d4cde17382ac909713a4425533589460d24086533383fa05928d4c52103fa46a2963d2c701154cc603791cd83fa4732997c8150a8d4cb6292868b0ab54cae01e92b8a6530e4c95e854ca64f427c846819121254b1e39d80108a9f4b1c1ca454d8a9e12cc2a65325902a1512984c4a5021939c67378e7108f54c1638a8772a59f4a94274803d259b205c962d1df25cd4ac68c58104a55701540fe851502c94a962748548a50314b41ce5273a58a4b4a8c3d18706d949ae34d844ca497015c91251ada35a4522920c503071548fe34486950bc21382912d1490a4207f48d65203a31e1fd28e6c08b254a05928d6c7d70eea05928d5c52f030146a62008168a3271a6c94f517f8a6a0e72218c52b0861217629992808ecf04543b348518d56464a425c51524d5212628c92cc8c73016c31c4847823e480a41ec6b722fd20ee18b91ac905b0e94984482580964c122c5c5c10b15207e02792ce90270ddc958481186e24aaa407c66924e5203608a9224900b1aac91f4803890246a23fcc6b124951fde24a92408d8f1aac3634131822a04c209bc115026d04be08a812e826b045409a438786de0e1a0b4c11702d1058e08b8162872b0dc41ca4165822e059236ec6ad0db91b8e35686e28dbf1ab436f46db8d5a1b6a3fac6ab23551f0635591cc8d871aac361439786e20e5a362c6ab0d891b8635686e0870b0eac1c2475f8f821d7a3a9c7c10ea51eb640287ac8fc3201440147b3900a1f82389c7b30e251d063d987408e631ecc39847158ff21c523eac7f90fa91cfe3fc873e8fbf20b43ef47db905a1f6a3ecc8470fb11e6e423879a8f5721443d5477990a21de23eec8510fb9159642e85648f5f21743d7479d90ba1e723f9c825107906ee41d81ba8487212c121470b90921c2a2b2c81f0ac9130e40984c28fe3204426147e5901e130a3f1c80d098511763fb845c8f5f1fc422e47ad8fea11723d5c7f308b90f6e3f283da8f531f8c1ed42e38f5e0b8a3cac7ab05c51e4e3d682e28ef31ea417142438f26090a389c795048506ee3bc81ba80231c4c008470b8e16004238ac71500214b9602b92e4a5a7017496942a9874e0aa294cc11d253149f635a927c826713c4099514980ba452291ac6b324691dae030876aa45714a4915409f81ea027a2f0c6b50bc1071e09081c68ddb1acc37646f18d661bc2379c6b30de5060608f818082ff047c0bf4153823a054a0a8c11d02a1053608e814c829f04740a7417d823e05f22b8c6b70ae11b4e35886d28da31ac436846cf8d621b3a1cec3790739093e091824e829704740a5410d81e6043236bc6b10dad466618c919887170ddc1c5520180be480297ec4a125f94bee29892faa453017c91452478696491a924c6b3249147ae03191eaa42b0ddc90a52c385ee0bc415752698052134c0c0438f8a260dc4961838e83e71c1c303870482cf145408b926902cd07b60f682e903e54c8e2df8544a64301bc0454385807a0e12935c19124d54c7e2b38590a34f0d1c8d3531d813a03723a8c75105c620143d747758f661dd2987c52b261d49ae08b81ff0b8649aa95ac513256949a6934854aa403047c1559200a57f4afc2a4531b88e210ca98cc49b08594c5e08f829d0a6605fa96fc11f25bd0e161b784e907094c568db8354a60f0dc49835313822e08240b252ad902e0dbc27492aca5b70dbc27492daa623045c0b352cd822e4b9410492cca61f1b9432d418580be047c1558184a61b144c1c9530b800601b2984c4e70cde4a6a8eec11f23b94c1e2038394a577045c95d438386de13a41c151dd85364772982c515259d4c0e274850f0b861522980c513257d4b7e29992de8e5f206c3fc872f00d9483e1b78033241d2076398881d0a914bfe40e8730a5fb16ec91652ed80c24bb21f3c3e708f54bee1bc8061084e0e72918c49124614be627985f28e6f212439b458b83aa13bc1e1858aa5ef1db411a48278b5a1dd43d988268f4f21743d382e2a59f045c0c792ce88c3047c8ee4401a54a022a1fec3fd08c2)) (q (ReplayFast.packedGroup 6 0x8b4886544f8a7e19eaa26c49d2469512e87786c921e55126187812704c1511e282814ea88b12242c094290d894fc605093f0883f134420f5443890a1b12138c2710c31472e11691caa8831ab4313823b250e1b7aa1fc29b00be47ea422c845233150f6371918902111dee3d3877b03b550ee2509234a873017c0be5437a136444ca1ac505029950ce32286f0a8631de43cf828c8417055c10551c9a3920972a17c22d024e076c170825ca85b186c33c542b8b4e1b72a14c1b5109a21543c287810e3e08340ed818d0b91509e1af80fea84b053428485050dad1dfe3bf8260a79312449e45423836a088c0ef4805890a20123bfc79b0efd508617081cb04b9507e2ce86e0a83b0ef403a541b82ee4a52a0cc7150fe14fe624a93f8a82f0cc436f53e189124f823f5c7eb082150560de85bb069e0862a09c13904ed50462d386e0a81f04e40d3540d848a09ea33bc61b0a7219da8dad1b50d854f2e24c93caa8170d5ca04d19f0d891ece3d983c4a5074a0c36f54078a7e19e29efc31327be1b0aa02c29128071e843ac54018a5e05fa9ffc85b0dc14ff60c590bca7f705dc10953f98c4a1b7a8c8c1e90a0a054235fd1910d7d4fde18c84890ae61b129fac13904f14fce1ee842aa7e3178c13d53ef82ae0a3a9f6c7890f454fae0fe828ca7d316043fa929d03b51e4e11d81570f261e2410653e7a312041a9f2c12503d14f8e05580faa7c308ec18985eb0f8202ac9efd1c904bd4f7613f93db85ee07aa9ecc2f103d54f5e22a83c6a7ab09e490a83f6a7a7470c36153d1868208621f2c3e508f54f3e31886dea79b030414853cb866e4f2631386dea78f14a40bf53c58ce64f0e38e8852a7334e6407553bf878e1f7c3a747eb8fd621923d9c7b310ad4ebe284814ca75b0dfc1e253998e961d129c8c1e9038216429c4c3f726df010c920536b8a02186426b8590a5a301040a5517d816a186c158517580fe29c28adc16b0425444615f82c10ab9438627f814ca16713dc9c2504f89f63daa813c52102c93ffe3b193849fbf00c43b1938c9ed7148c347855688033f7c9b590e1209e10040c5936f008242ca200c4011fbe409c0258fff22b600cc036872710124dac8708f6b266644427b5c4011fbe409c0258fff22b600cc036872923be12cc97344019ffe456c2008fdf07463daa8b7c06f02c6450604380c30e1d3ffe7ff904f26d643848138fdf228245d40c9851507ea45f427392d122de0ec433793b925fe152a968c3f1209d450627e93af209f413c8a05169805e0eb4973508589fe497a827d04f1fbe4e647ef80e3271245d47ef936b21c2064c9df851525a245a4200908500c2108c94053899fbe00bc9b590e1204e012c2008523271242cc0c5939101d245a48b785210d4244449998773056a01b41d1929f22b54e260d284ff0802148c7ef80e9272645ba9b5cfdf26d645d48a09229210a4e249b59175228248a48888fdf275642cc0ca93ad2786456a9d5c04127554f0e8428fdf07e2039c8b753ada6d645d48a081a3275a3f7c813804b27861da415a806d075a1574350916ea78710049b5917522824e6c8be84f522224e147ff53b789ee4d8a9cdc4fb03461a5c92f53758302469c0c1536ba76e100429793751fbe4dac9cd538f80be0a6c0c1536ba76e1004297936b26eb017c0c1829b22814dae9df93b71fbe409c888804b210a4dd49c793c3005600c401990b326d6456a9e1cfdf204e012c88893bf033601b43949211278642cc9c68ffea7874efc7ef9027009644440cd806d0e52477c9db908526ea4e3c8be84e70082054428592e722b54e3e8be84e71fbe066c12893c50e5248449e18135271d4f0e9e18fdea78b3f7c03693c380624e3e9c790b2a77f3f7c1d493bea6eb44449db827521663f7c01883f507e6456c9ba916e84eb0104284827502a14f062749380a76f4edc9dfd3bf22d14ede7ef83a90a26409c02592b7030e3f7c0368031276e42ca9dfc3cd08014e362759384a7034b1439451798a260ea401884eb08353dae1e6916888033dac8ba9179271a10049c090b31ffe44449dec4eb0a1e170c9bb9384a77300b4025806ca7034ee4393880922f24e347ef938121c2013c95d9110a7034e049dc82b5103610048bc8f6b22ea143c9c692a50a92456c27184e7008a45f48a0826f033e05428eec19f23b94ee67ef93b90096409a9ddc42322fd4ee62008fdf1ffe00b49c6806ca7033dac8ba91790b86444220dc81d00d91006200841b210910067ff8f6b22ea3f7c1d49169076245bc8bc876b0a6a4384813804f041201bc20093b488373dac8ba8fdf076245bc1d7915b01c64e0220bc3c90836105c23d53b7833e45029dac20926c14ece13680b2a76300cc93252bb8a364aea7b5d11122f23f7c813804b04023dac39b808b00de3ffa7b5d141275a3f7c888804b271a45e4393806d1ffe01bc7b5904f2722038c8b490850a3248a48e690e09ed73f7c7b58f692762456c1d183ad22d245bc350844d08360f241f353b189fa4ebe021838aa75b3f7c0158031005e42cc82793ab834a13fc9d4c26d02a14e9e28d881ea74b13ec3478554a73f146c016939ea74700b493253a1848a0ac29cfc20900da4e769368164a71b4dbc9c691751fbe44440c7819521c24504859922900824e6e9c49084a73303a48b753978d4215729cac5272727) (q (ReplayFast.packedGroup 6 0x14d42948e6f1cea014427283a9083552866d081872946066c0c085291ce908de4138237030e528c0ca8197030214a46dd4237a9420bac17e81ef11be209c455949b0b8204cc3b2878f046e0d4ca57c0f30221528617582fd03de237c41388ab0b82526c0158dd91b2613c40ca92510ec22024a5094af1bb6013c95d54af8b823764278802b032a49449088817295e37ac0d18ddea95f143c2a483af07520ec46f18de51bd2010c9dd8dd501c6375aa50c2eb05fa07bc57f539b840208d2455d49b1cf6370c9cd81151be200ac0798195026622ac5778a510ed2528472180431e1252b61e18af8a94337c470d806f010a028c38a539b89e237c40c381330ed2484c9cd80431b86390c775c0f501e6038c7758e5d01ae527615f8110a73737c40158f09244b0f0c1c3482791be0bac17e81ef01ea03dc90c8041104e3c246f88dc31c860f0c0ea9225027e4b3e0558b8ca44b2be40c7819b1d423d4c476c5290301209e07b80f52432237c17582fd03de15842e088ed244a364c4138ddb030214342948deb03364b3a413c18f104d48962e081d5244a4a961e18bcca44b07546d788ef1d1e060429a85291df23c041d4819b15ed23be0ff818f15dd23b62e080f701ea4864015818711da07544778daf244a3a3c3b6c1ff0a36013c11a876d02c9489607b80f52432067c76b48ef878613bc2c5882124260e1a476c1870b8215846c988271bb606846f5850f259d209e0ff851b009e209c0b248df85d60bf40f780f505e603dc476939b023a049490c94a9244a00a446f88ef03aa52746f88ddb042a17040ff892c91df0de417e82f31bde3d8c7828f2311de085474e81ff00fe2472477c5190072061c0d08dbf1e9e0e8c028806d0b864bfc95248df85d60bf40f7939b244a23b417988ef1ec6528410c88dea943080470b48ef85d60bf40f780f701ea4e6c08e8029244a049447682f3293a085447794aca73723b417582fd03de0bcca508219293603d407b88df295a23bc7b18e7903fe3a7408f802909a606040c3939a91df23bc1e180f501ee52c401484cd11fa0e2ca5754b186ee23fca57c5c11e1152b646f80f501ee37bc6f885c103fe376c08f88ff0051526ea56949b1bdd52b60e881d51cf15296a52820103fa3a82a52c47908de119c23a8e0303fe485aa50c2eb05fa07bc76194a11bb923b617582fd03de23b47618ddd244a528673281d701ea03dc47783c31d660ddca528028a44b377476180f501ee047490c80291d660de41e18eb7137e0e8c6d348ed85d60bf40f780f505e603dc47694a1042652b4a57811d243200a41bc94b11bb6374c6f18de500aa48941d18d92a9630754a5988dea95f0bcc17582fd03de23b410994a101ea03dca5881d5295e237c0148377296723bc1e18e8f03fa382aa58cddb1ba637640fe81d311bd52be17982eb05fa07bc4768213294252bc0ea84cd11de0f0c1c588fd0b8a3c02a57c1d511be136c26a84cd11fa16f411488e911de0e2c2aa83c30df63c52a56c8ed01ea03dca5681d511be089c47f88fd005152a607a80f7295152b60c38ddb031206446ec93791bd552ae936806ca953053c08e84cb0051529e197835891df03d407b88ef11e200a2a51d4a3031206546d154a39cc6063c6d054a185d60bf40f788ed01ea03dca50802929463c14a52c4cd0715528e74e811d1cf206246f790b30ec22024a5183cd1e45528e290805d2945528617582fd03de23b474e8def06ee0de47828f230072148402e94a11cf2074427b818924a21d8440494a3a666385aa50ce9d06f23c8c29083771e0a00e4265814f030e36fc9bbc3a324c923b607a80f7023e00a41bb837909964ddc6f78f051e4600e44768e79029e061c0d08dbf1e9e0ebca4fc51324c923b6265852f03a223b47a7939b030e15629cdc3771e0a13dc01c83791e4636fc1d194a091db0de479183771e0a0e84476537786ee0de4a4e81d309e223c4a4f8de31bca00fc9cd8deb0b8a144c1d0819726ee20329cdc46703a623c4a4f82eb11fe15fc48286d72736377aa4fc1d306ee14bc17584670786527c78088ff0afe3c5448293a50dad52860288ffea93f074c2e288fea93b132c1bc8377293a075447883c31cda3be40a781a11b5e3c041d488eca93b378c6f28dd909de053c0c381a11b2637ac01983af0b8a144c966854891bf03d407b88df11b600a2a4dc1d31bb14b3e07b80f52432378c0208d931baa0ebc96747f989160c8c3fc549984de0532a4bc07f01f952561be83790855524e281850107ed524624091b90d89523e195828d06b252363d087b8a9171adc2b6c56d08f55226090811f0425521e24193e2a90b02c4a41c60f07f9520606580d1005151fe24886ad09061eaaa3ec173035551ee0e18218a8f3180430984e0a8ef12449e4922f095551d624784911a1d4f2619b93c8a8e7476c25642d9820e078e3aa84aa83bb078c16c81dca8e3216ca29859d07a54c6e24d931b07a551be1a183510e0d51b6111910f8b4e443aa35c5bb042d086e321849d0de1085e10d82f1042d51a632192fca8cf05ac159546582d6518e9618214a8c313fc0a9542f869e1bca360c5eb062e1604360885310aa1e6c3c0942ea8bf1c8436f545d824a076aa2dc53302fd1f0624087c0a8b30c7c8f05457844606d42c1807f03bd51562d39453867a126437054518a7e) (ReplayFast.packedGroup 6 0x156209bc18703163ab474292290a52392c9c980e51d7501a646f8069026e3acc0228e651b4e1c6471881870332062c75f8ead1d0a13f43508f698a52156a718c2eb05fa07bc46f80691d86377409b8eb30e3201140218e2b005638c475f8e6502661da415a8da71ed23dac75b8051075201b27b5c76b13793da675f8e650266484440b87611012075c2788da708de0bcc2868f6907523adc1e685350a623b1c74281ab1d9e1bd42df804f26222c0c31385469ed339940eb8da701ea03cc57b80e328fa035c7254e31808a39947618ddd02661d8440480431c56369c0798e311ed23adc2948e8525a6038c14192a31c953da694f8f638d363b4a718d2ed137b038c72547198086053671587191b4d04de0348ddd1d86237c17582fd03de13bc1e1813703ae39940208da71c56053438cc0e91d7505360208da706fe00ac23384750e3226f492b87c3101238c40a6850907fd38c60208e2b1b4e03d4079818701c6392c75692a301b2067c14184231d0a4b4c75b49bd875e3afc870881d834a3ab238ccda700820bac17c813f02921c641d783a31d7e3adc2939395103a09ea38cc13f008238ac6d3836f0056495c3e189bd1686019c03b8e30826f01a46ee8ec30786237c17582fd03de04dc02087191d5920761d692a91d751c6638c8e2b04de4b3a38cc37f296904de0348ddd1d86237c01582eb05fa07bc7328da7078613bc1c387cd0e3204cc0358bba80d304dc0348dbe8d2b066ca4f4069826e0bac17e81ef11be2074782802b1bde01a473c80410d2a3d3c1d7819b1c82385c9dc80e90e4e0ad479d880910364aac74e93031ec63da41e692651e453da628885131ed23c8c210917e8d2b390478280691cf23dac34a83a3075a3c8c79d85270ed6038c72d4f6b89fe061c0c7814d1d3a3b9c2948f6b03051a5678280691cf213fc72091110e521c9c8ef925325723d9c34a8f2322923a740d094991dcd1a5627f852722d21a542ad81a51dcd444607480e300da3cec72d805125da3c8a034c19521661da415a80691e4601441d1806c80d306548598769056a1d8439b80692772385a034c069079a3d8c70b88ab80de0804045481d80560114021949b1cf236fc720819501d23cec0718e5b103a3d3c4068761101203d407992a301b23b9c141842305363c8c9698e9c903b038c72d80f325463b9c8888110846f01bc0404137903a237c6c981d5005604dc27783c31b2e01bc04087350f8e0e1a09bc8df046e20746c9802b115636bc08a80431b3604dc1e68db306e24a9c6cb806f24d94a9e02b8d96a54b061c0cb8dab272e36ea09bc4f1024a07540998137030e528c0cb82591b5614bc6dd92a71b8d49b69368d9aa2d3119c23a83f89bf313ec34a8554903b08dc40e8df91c0f0f346f24df9903a08dc46f802b1ba6464c6f58523254a381c1d183a71bc637a494f869b1bf1381e01591931bd6014403687290e4e477c90888091c0e45a40d08ddb0a424cca703cdd909e2381a8b4c02b01ea03dc90c80411bc637542779169257237a49548df4a54b37ac17582fd03de061c0c781951bb637646ef818309fe05347b5c2bd0aad381ea4d92511bb1207611b88df00560bac17e81ef1c0e3dac40e8e13232701442e284e503360ea4289841a903b01441b8802b00de20748c98f01008a010c73a8e3d022a0654099926d9c621d828c9c3a323c920762e284e503360ea4289881d27713dae01583cd03aa3c7c2e2819b1ed61dbc3c6823503ea464c0218e371c1e4aac74980e30a5e47fc729829b1db5464e9528ef89ed7139423c80f508de119c23a80f723be48440998e7124323be41e183af24ad3d2693693b89c63028c3854e079c62065427893850ed20ad411b88df00560f347038fff277201447074e079c0e065427893850ec220242918f6b07460e9c8c98efd253e3d24912c69d1dbd464e02881950a46464c9cb86a103464a7c74785212666382a8c9cef323263b5a7b5c19509e24e143b4921300563dac91294ad8d363cca912d29f244a3be27b5c46708ea3c6c1d694b91df1381e0ca84f1270a1d9439a852303aa00ac27d8f6b010201bc2aa86971c0d3dae7b58523253e4e9434b8ef29ed70f0c29193a51e2938c611b81d511be0bac17e81ef01ea03dca598f6b295a4864020813f034a38c41e18ed69c632e340558e30a96b119c23a83fea95b075417582fd03de119c23a81a7296a1b5c73e94b7078652b473686a12973010c1fd54b78a462f44740869d179e4a7c2f5804701622e32a5ac4fb0d2e4dcaa56c52307864a7c7364f6ba966075411b82eb05fa07bca5694a3296a13ec7b58e80a96b0bac23386d716022bfc2bf8af8a95b237c17582fd03de03d4233847501ee486402084ff295a52641ff54ad83aa3a2476b818f295952cea5981a1296952ce91594b2a3cb0f0c8f254b39cd248a4723939701ce39caa58c2f908ea4b7ca5848219042484c92b54b1a932178211bc2fd05e6086411b54a1a4221e32455cdaf008a3682413c29b25451db614d80d6846f237c17582fd03de209ca4d88ab0b8208dc6d094a129621db473154b1904e08dca508da105d60bf40f788df11561704a4d802b15fe52c48ff94b3296b068c73442d989260b62a59c02b1b4206c473a829b1c8e0134a59806d075e038c73680431c5152ce2e0872b0f1e4e6c70054b18a1a)))) (q (q (ReplayFast.packedGroup 6 0x494c41f469580661a5273fc02b070a3bcc2e18e7f1bb237c40188695879a1a546f24f0d84e2378a73fc02b1de6170c1c2819b005a39fc015819b08f211bc2338475079a39ec7ef804b242d3bce1c2814d1de60bac17e81e9178201fc6944ef38056066c6f48dd909d600c46eb8de50a26014495f4dd78056066c1e68df10a1e152497f8dd69cff527c0cd847908de119c23a8e711fbe012c7074e7d805201041fc4dd780da01346eb4e279baa038c6ebc0e11bad388e01686949bef37646f2805122f10e161c28dc30056170c6e182fd05e6365c10c8201185926f603792e2870b364c0158385030e06446d18dab0a5e060496f938f03ea365c6e58d9d00de144402983cd25e636ca1c2c0691b9e0e146d78d93079a36cc2898df7137a372a703c40301b126f62b389bd0cd2371c28086c90b2137de2b3852b0dca16f46cb81f500de015c97949bda54e4b023b6c19727190e166c9802b00d20bf407a82eb01ee48640f48da1032e4ef46e182718ace140c2ca414d805601a417e80f505d603dc1c282711b2636bc281921903d236840cb938d277a48446e188170ace05343378dc71b9e1b242c9414d81ee03d490c8da1032e13ac94d814c84e300ac0cd82710eda378c4de92271e123c546fb872724a6381c70fc3cd1df1381e28982a9105a209c7888f0d08064c3a6fbd3b91c1526f6016819b102e206c90882b5271a01b473680e700a2013c76b8e511df24774747476d8056066c03482fd01ea0bac07b921903d21db46ec84eb006226f440b9211026a094407380e91bae37546fac0430b2d26f607b80f52432376427592272536381c6f8476d8a0626f407b80f52432140c0cd876d056a206c91392e11cf51db601680f501e601b4073804f1cd2391c3b68e62937b066c9c68fdf277a1da402882b50b2a26f42b38f2684e300ac0cd843500d203d407b86670cde19b413892191bee389c6fa8e7d1fbe012c70f4df7833637dc73f8fdf0096388a713c3f51e66389c7794f3387ea176407b80f52432140c17582f90d92186413b8e2781ea03cc07380e91c4e0a7c06b427188ce11d476b8f0d1e2a09c47884385886a00ac034837f070a199c337866d1ec6066c7994f6388ce11d46d58dc71b9e372c138c5010bb21b2413883f89e6700ac1c2866d0cde199c21a80331ec64b6c3e191df24a6205c98192cd259e26f4799843f104d3cce7998f2aa59f013c03652cd80560e147b192db23be205c981866d0cce0dfc21a846708ea144c28a83f7137a3cce23784751e4e3cbc7998e930dca176442e4f6380664f02413c05107290e161c2819b1ec61ca415a91df1036209c9264f63870a066c27492db23be205c981929b137a37949dc8e0e937b0f346f893b91c350e162748d931b5600e44de8187032e06446d08da31ec60e1495c8d9b04ea371a7b1d2df1b9614443e191df24a6205c2a285c31b8614bc9c78d9d260e05324dec9bd0a2214546e58da325be067c6d0938d0ed2484c41349bd807213a4966854a904f144c28784e925ba370c0a6c3cd1b6504de2b3926e80573ab401581371d7e01a407a80f3029a036406b828305360a7c7428ecf259e26f44138f630cda4e4a967c475086a11bc21483791d9e19b407a80f7259e00a408e8e6509d606349c9c167009e369a967c3ab1ed74904759414d829a00aa4dec3b11b4d209e0c98da6829b053472547cf8a2219b42a5414d81ce369a015c1371d7e1f3c0158da70332064c7328ead1d0a010471580f3104e26f2015c1371d7e1f3c0a68ebb00d20bf4175802b1b4e0ebc1d48eb31d6e011402181e91c563dac765c4cf0b29038607a80f308460362015c1371d7e1f3c7b1802b1d76369c0708ecb00d93d8e27484eb1d6601147324ecb8e5248448ef802b25ce3acc0228ecb1cc91f360a181e881c303d40798051009e013475b8e851c96108c070829b1d5905363e7802b026e3afc03480f309c6140c2828eb31ec6369c02383af25ce1f343988ead00da013c026814c9ec739940cc8da68f9f03dc07a8f6300520de475b81371d7e01a49208eb30742369c028851309d2377401c87cf25cd49b60c381991d5a4ea47324f6380d2490475981371d7e3d8c1d78da69ec73afc08e8e65023e3a140c681ab11713b2e09a83f107de38ac12c8eca903b0dac088413781ee03d409b92cf005213648b4806909f20bf41758f63103a07a42ca481da4da20742ab526d9d5a0ddc23384750d2e0fda6fccdf924d94b3e09b9169259e01a2975c6070da54b3e08e82eb05fa07a426d84f908ce164c2aa86070da61a74756516981ea03dc975413780d213e417e82eb026e061c6d391691d76237c267859503d201049675377875a1ca439391df24a64b541548ecb0cfe3b3a999c68f07ed45a609b8187272e3ab20a6ce4b287e3a1209bc1371d6645a475d8da7075a01a46ee82fd05d6053402081e926661ca48ef92d51d96131c3648ed2a6674ee4702414da2d20532967c0e91c5545a609b8eb3005645a428685271d6e4ddc6d3516980d23d8e7b1871989f2155209bc06909f201140218e651b4e38ac09b871922d23d8c2aa523f8ace48fc2aa52a985d6119c94f8df9098e49b634d86d2a2d338ac6d380f30a1a14a42938e851d6e013c0718e4b2222100c951828325a61dcc3ea8396a22303d407980d89c63181c1fd48df89f2) (q (ReplayFast.packedGroup 6 0x3cc10c8e130402384470f921903d239d40e88aef035606c4a4e91ea9c3f00ac07088dd1b7623bc17e814d05e608647088deb1c263d4c1bc80f501ee388c70f8e99023e00a4023819f1dc5387e037804b1c3d388e01580e111ba36ec47782fd029a0bcc10c8e111bd6384c0378f5300964e2c74c8e1f8a364732708c187031e4e2c74c48ef81c223740a682fd05e63c7c10c88ee9bff03d402093b291df038446e8dbb029a3d4c6f5802b11de047c6ff8f01074626f47094dff8a3200ac6f5802d05fa03d417580f706ee486401481e91cea010c0ca8dff07de3cdc1d392649bff38f473a81d1032a04540288371005a0bac17c8f5704fe13d412c9385171a028c3b080790e1523be0a680e111ba3d4c28c8dbb00a200ac6f5802d05fa03d417580f71d32063c0ff81650ee60ad403683a31e0248640f48e750356074447748dd829a11e423788dd0a4e0f4a46ec2fd029a0bac46e81e900d213e46ff8df89c0f376c7508e93137a380a6ffc11d01ea03dc1bc8029027615626fec02d0066378a6fcc47908de0f4a6f4c1a5272d267e8f9859291bb267c03488dd09f216542638467099e11d42aa88c107ed375e6168ddf1db63b5c734805109ee3ffa616c1951cd1267e03484c709f2165426786070aa9237627c846708ea4dbc2ca84c7099e4aa4718929e91b3493c040478f80820ffa1c2c69d0d2e1b4a0a6c14d0f1e0e12460c2eb08ce37e241fc031005a37623c7c06909f24b82395c19521650e16034814d04e203840158deb1b763c041c2872b1cea42cc3b482b50f1e4ee4709478f87461e3a395c50525c10e162b38187031e065474c8e751dc6047c2978505295252c400d84e0829b01a4070802b05fa0bac0e481e90a0a05341c2883f1bd61cac79b88c1030e063c74c8ee30a5e4e3c0738e5691830724282814d0e5603dc07a92191e020dbc01688c1079a3c7c02888d900da07d439387372642384a460cf371eb60aa43c7c3cd1e3d0aa6028926305511cae01680f701ea486478083cd1e3e0144395850d22d214bc0208e991c7a063c071806d1cae1c9c88892530806209a395c3cd1e3e0144016872b1eb614743c78187031e3a640c08e1303ea01bc979478f8a3a014407a80f300da1c9c9298811104e381c72b472b879a3c7c1b788c10f1e1cac1a98f5f0dca1c1a3c7c187031e3a6496f8ee28e570144016806d11b21cac0fa878f04652366016805100da1c9c39b92530e52384c9328391229201bc04484bb1d321c3c0c280c51cad23063468ee2907f0e14070806905d60bf40f48505029a148c46c88c1107e1a2438c48c1879a148c03485050ace11bc17988c10de2237434d871891bb148c6f48f1b1e8a00b428e9265030e48942ab48c18a46230246cc52300d2159c17582fd03d211bc1798435107e236446e86f1118348ac46048dd88ea10d407b80f505d60bf40f4921908ce4cca46cc5230a0a1552460c2fd05e6084c2de483f8a4601a417582fd03d214142aa82eb05fa07a407b80f5243220fa1c2c02b01c201a417582fd03d203dc07a9219023a119c23a8dbb070a39f41e680f701ea486400d83851b6e36cc291850508de11d43c6855702a220fc6e58429080a280c4608231133e0b1c6d5483f88ce11d433f83f68f1b06946d543858a460e1438c414d81ee03d490c83cd029a36cc6d78dbb073e148c2aa8db7070b1a6c6e7414d829a0e8c1d68f1f1e36148ca568554829b3be478083a70a46155477e869b1e29038603482fd01ea0bac07b80e1029a0e1490c81e904e10e161e68235075e0ea470f42359b660e846d7414d81c200ac03482fd05d605340f4838507620ebc1d482351bd2378c6f2936f1c4d08d60cd82eb05f21a5411a8e7b1e7e3c240e8936f1c860fbc7b7827f1dd61d9612c8af0846b066c2e1878d046a39cc3b28e108f1b170c73687651c1508d62e1819b05d60be4920804307de09fc11a8e291bfa1d960e8938d29424e6a11ac2fd05e6086411a81d11c02080403f80ab17f108d62e1802d033608d4908876d1c0201bc025820111b223745b980a70e1d08d63c680e3273608d46ff93bb29491a560cd847908de119c23a8e711df23c9c78d81d109d64e3492080430b86143c3b292111c6e0fbc3c788171e5608d407185470cd207d40ff8e531e5e06147494385829a00ac6c98dc31b42170c0e88197271a1d943c7939b1b2d0536070802b05fa03d417980f7243205346c98dc31b5e170c1d08db31b2e08641008385030e06449c58da2870b03dc07a811d06f200a4588813b16fe01fc61b414d81ee03d490c811d0056066c1d783a91e123be42e183790052010471a8f0905fa0bcc10c8e0b04022c4409f80ab17fd0386015814d070a066c73f8695005a20fc070949f1bad038641f83850056053473f869501ee03d490c811d06f200a4020819b05fa0bcc90380e10e4e0ad4404881b1c4630b470d88251d4214d43b58ef2985b170c9818c2d0402382a779ce4301c63972711cf3f26063bf2070c02d277201b4708804d01c237fa6ebc02d01ee03d490c819b1e4e3be49569302907f0e14015814d1cfe1a5401680f701ea48640cd883f1c3e13a41e68e0f27024ee241fc3850056053473f8e230d2b03dc07a9219005637a46f1883f0d2a37c241fc0f701ea48646f1803309d200ac0cd85c30a1e4c0c6eb88151bca) (ReplayFast.packedGroup 6 0x3b0c0f78def005a4ee403787290e4e494c25d81710722220454f80b90e1d12ee57b936729350e461b8804907221c3c25d9264872303141c84d979c2e3a746df8d9300d2365c72d80611e4614847618def1e92207a6cbce9d1b7e364c03480491d8637bc0fe802d277201bc06187269b2736fc6cb8d931e9d365e0cd8ec29b2701a4009818705fa0bac76181ef032a4de473c48df80d23b0c6cb805f1b7e396c6c9819b032a3d3c73c88df1dcd364e0348d971b7e00cc76180631e46364c024806d0e5248446cd84b30a263d3c9158e79293649426cdc0691b2e018c7918d93276236fa6cbcec31b2601a40248e9d1b7e00cc0c78d9b1e4614846cb4d9b9d863a746df818f0066364c034804900c2385c72d81fd00da1c9c061806f1bdd365e70b94ab103d364e6df83af074600cc1d68f4f1e463cec6c98e7909ee01a4010801318523a7473c818b00c2396c70b80491d8607f46f7806f270a030c3b04d9389fe3b9c0d293949b23465c9284c2981ea03dc08f806300512076079881c8ec713dc01f876324a12ef60738e4107e23cea460c3f11181237e9d588c181c639020b1c05f053605f2061c1170e6e20240b28163010e12e4061870a9157126408347d3808252a23c8c4e5032615223c6c48906321b123b6ced3031e3aa23b2d18d06b118e675f83a91d6d1746031938a880f101c742819b1d31101e0c781931d7d0efe24c93cb231249121cbcdf71bd5038600f80210a4603820a6c14d1b2d08d60ff92f7257505ee27c801f00420be423a8523247d05366c98da700560124037814d1b66018c6d1817b268e36ea0bdcda7005605346d9806300c20bcc17e82131b4607f40bd8dab1b3a364c00982eb072e1f4c27c823503d24e549d58db701ca366a11ad37904690e5e0bd8da7005605346d980631b4607f417982fd0426364c00982eb03de36fc9bc81d5046b528c577417b9b4e00ac0a68db300c6368c0fe82f305fa084c6c982eb02f607bc6df81d516fe17041e68dc282f708d40bd84f9029a36cc2938da70056018c6d181fd00c2367417982fd04260bac2aa8dab034a1a2c16181e91b960a2c5ba423582f6369c6c981d10f1a36820bdc187005605346d98da700c6368c6c9806f009236ec28a91cc829b0efc1cb817b1b6e0e341b88d9300de237c015805f1b3a364c6d380491b42074401b814d1b3636ac0c381a31b760fc411a93711b5d053601b811501261c2c3b0876d029a36ea1dfcda700560e5c02f8d9d02f636dc1b88d9300de364402482fd05d603cc20381e91b4204540e88037254a1d9457e8a511b5e124c24184a921661fec3b0870b15f2025c1df87ae880f0e5c6d384070402370c0fa94010f2236ec141852f0056017c6ce817b1b6e0e346c980210eca36bc11a91e51b7e159c28285bd24de1b642e8864f0c72372a3c8c02b00be004c01082fd05d64de445581ee8ecb364c6d3802b00260bf417582f924820fc41f781ef1b7e366c6e381d526ce368413f92a50ec9101e0158d9302f636dc1cb8791080d1f4e0e48e368f2305b402f8d9d06e201bc024801301ea0bac17c808b0e721e44460870f0126366c1f880b307e61f4c6dd922b272e09e2460c0370072368490a8dae8f230e3425d811525e6368490a922b046a36ea203c38d08f211bc079811106a60f4c01580491b2601bc045873f0f220e5c0bd8db700260bf4175840724821f4c6dd922b03d223023e9c38d0a2608d497944079b4e364c17e82eb03de36fc0ea8b7f046617149528dbb245636821cbc38d1b2601bc6d3802b009203cc6d1806503fa14848d4808b05061cec06d87d3270505ee0158e291b46017c6ce8407086a11bc23a838d0856364c6d382fd05d605ec0fa82011b860e5c0f78dbf03aa2ef42218bd4872f00ac02f8d931b4e0bf41758397185236ec0d081e91b4207447184c2980be36742038049074a0e443e892110eda368446fc19f1b550e5e29785670b7a017c6ce84070092008417c847528020e5c1c887d1242203946cd88ab1b761db46d0850504ea49bc32785e09157159c29782f305f213e4455934524de18fc1584397874a237a0bdc02b1c52368c02f8d9d080e10d42378475071a10ac6c9806f009230a40b6817702f6390c045873b0fa60e5c28988df91be36ea721c4071b26369c17e82eb01e607bc6df81d5173e02f45364e3783a2511c6d04e3184e236bc1cf8d9d080e10d42378475071a10ac5de4c298056017c6ce8407086a11bc23a838d085638c46dd83a5185138c621a846f08ea0e34015805f085636742038d9305fa0bac9158c3303d201fc5bd4e29886a369c015801308ce11d40aa8e29030e528c0c88dbb1b5613fc9d5815104de0fea714c02b1b4e14846c9806f00924732713c6430851388e07a802f107e4ecc6ea4e1f80aa47326f1cdeb03a239d246ec8dd1bc5384623c846f08ce11d46f281d11ce123be37b86d291bb0744736438585d6119c2aa8559070a069a460c4f90ace148c2c988c10aa922ae08f81a301c105360d18daa81c313e417c84750ace4d1427086970d161782015c0e10056053446e8deb1ea636ec4778e111c3e3a640c7804f25761dc439d88aa9c3f0de47a980f501ee047c014804300823c0473a819521661d8439b88ab9c26012c4554e1191de038446e8dbb005637ac0a68f5305fa03d417582f301ee))) (q (ReplayFast.packedGroup 6 0x21e23c846f08ce11d46f88ea1242e45bc72e402d88de00b4233847908ea01a4062827124823be46f2817b0d2a0384015804900da1ca4908872b1ce21c9c39b880906de0bf41798e0f072e01bc793821902ca080474980870342017c456934b1ca50e5e1cb802a805b0314203802d005e20fc6ea93ab1bbd1a569208dfc8c73008493c44b380de4502203c069018a00ac1cb805101c201b4393880902f609c427c9241080e14a4915838d0ab2068c6eb4407871a1db4a529026872f007c01084f905fa0bcc2b3852309c215642aa83970b7a05b4109439788de0bcc17c84750c761bc49d285e08553495c8eb925082f701a413883971d6e101c06292411d6613e4070817b1d7600cc028806d05524ddc2af8ece82f711e4237802b02f60f4a203c3a31ed50e5e1388069072e101c75d83ad1ed5101e0158e0506f209c46148e85009e0314070806902f63b1c0b282090ee21cec9908ddc872f00ac702837904e230a4742804f018a038403483971d7605ec763939f1bb90e5e015806101ce392a138c013005505d629091ac818b101c01580490042038403480c50a0a05d478f8eb71c1e3794037839727721c9c404873725563a4c04581f504023c9c2b3852f24de159c20f85910ace007c01082eb08ce12cc13886d4896711bc17982f908ea178436486f0872f0ebc90a8ef882eb00ac024801301c205d41d485132746144c1d480e11ba64adc54f8dde82eb00ac024801301c201a475f8deb1c2600b4412806d0e4e20240ba8e5700be3a64290881e82eb01a475f8e131bd600ac0098825137a3d4c2b3804901c200b4036872724a603142828407003e00841758467016a20440328f5b0a5e05d40fa82710daa4c7a138c5670dca16f20bac0690026209402480e1005a01b4393873726410316203802b0092038403482fd05e603cc938883f04e201b439487272422494c1cb837102ea07d410981770432017c0b686391d7e39d46f58e131cae04547ff81d100de1c3c2598a51018a0e5231cc37100560124070883f00da1c9c39b925324e2144c1ca86391c023764723806f010e031406388b30e1518e6015804901c201b439392530a260e541b887370e52045431c8e051bba392c037870f018a021a31cc0e10a2601a47ef93b11e190e5e78f8eb71c2220347374175872e038441f8069080e09c4a4f802b035605d402f804901c220fc034840704e201b439392530e52484400f8ebf1cea37ac7098e5721663ffc4de88111e0213d47a98f5b10263d5a138d2710056004c31c88251e3e37941d783b11df209c434a482587520e8c9208f00872f101c6fc8407107e03841cb86391d6e527c75f4397880e01a493882710b3a03841cb8aef1c2223741d18b08872f49c4412839715fe01fc5aa482581e6088c528833915fa120c0798a51092611bc23a84ad0ff6462c42d9245020a514c57980b5017e2c0c57d86570865101e0158063080e06ac17982fd0426012400980e100d20f3492088251d32398c7428ddb10963a3a412c02b009220947638f531cf637c4784884b875e3f7a412c83f24e200ac02481650ee60ad40368b0b04122bbc41288dd075e378a412cebf075e3aca0b2c51b257605941048e04880f00ac03180610092004c0708407035e0f3490a88251d8e3acc7428e051d7e37741d7939e904b038446088251c36384c701884b1c15209654f8727056a202440d8bbd104a4e9c7a94bbd9d323a849818e8e9183485446083af1ca237fc0718e349617384c1d78e0a9183395c6ff88c0953f01b49dc8e22880f101c75f8ddd005638140318e850092038454f939f079a3b1a54fc3af242a3aca38bd1ef0d89101e03485050056004c0a8806301c2101c1e694a4880f0bcc01582fd00c6084c03082f901e6294c1cd8b0916162c3c5868487092610dc25487fb231649140888b0505720ab2070c06901c20534203802b00c6053423c846f07a603840c384070a5e12ec9c787170336065472b8e750a0a00ac009815104da23060718e3c8e2f03847258ebf03323994282802b002649b40718e2a89773b8c0cd8eac81c3061c0a688c10e2e149407084f90aae1a2425d48c18e2e061c27c932c8e2f1c5c070c187029a00ac02f8a9f01c200ac0308df88edb381c7424717830e05343b68529153e4e5c3b685290e2e061c27c802b002605440a68a9f04de4eac23a846707f51db638b81870056004c27c8151029a230446f80e10aae0af43b682fd05e608640bf48c1830e13e438b802b00260544010814d023a0bf417982f908ea0ac44608a9f02fe08642b384e10bfa178254fce89031e3ab2460c18726851c5e0c387170a5223046d588df1b9d230638b81871182399461685291d02237e27c8880918314a427c8187032a3ab476988818d3a155a38bd4a31d0a39940c58da6897739340738ede8723195c15b41718e2e4be205cc179056d01a670b81711d3a02e446f8f0500d2004c17e82eb05e60be41c88e5b00c236fc79183a9074e3d3c79d83f107de39047b384bb1cf207c413f82591d86084c0fe949b16e512ee1f882fd05d612ec0f7936689770bf417582f9034a07bc13d9298872336fc46f8f0501c62ef20b8c0b911be3c14034806300be3c8c6df8e5b074e230479d40b991be3c14034804900260bf417580f31b2636fc6cb806300be385c7918e5b06e2) (q (ReplayFast.packedGroup 6 0x48667da90c50316426a131c32104c648627cdcf9b031a3e8294fc0b51b394a6637c87f8a52b14bc2de52798a7e43b2938c4a10de61bc42d78e30a4db16d4a3c52658642184c2c786d0a4c7066c0c790c8a4af1674a29524f8632468a91fcc4f181e2a0c1df8c4a9d1f0f8c31e85fd1d1d48c69248e3d1e2b1a1c3844dab867a126478a9452897712ec6d5522b9f523ed40c88fdc9e0b0c647825227848a0ab2739c3191ce548967da903f01c641ba3b6c31909121db290cc1e50605485e42d8da2a3e7117c23183d2a3cb183c13c51d788ee0f4a8e6d1c7234546b692f85572353149437a51a585ee07a27c2cf851f51465e0ab8cdc9e7f155c92f85250ddd204e2ce8f3e8e571284409872b0de5463624b833d1b46031c78a518986764fe28bfc3192732468a132c265060545f63ce8748a2f3055c7d1516f848a191415751698a56107c32e514190ca1d747ff4849828a2122899d40128b61bba898c6451181444624a8deea167337465e853d19bd409e1a691a4a027192c06982b0a01702f41484fff893249127efc70d26493e1e02f931a9f0b3e7c0c68fdc9c1f091477c91a70d6a383a7b7c32b06b139ce8d19199014239ca75bc4a506a23ada7b5c247013209da793cf2719c13d9e17b827e9ec70c343614f5f8cae1bd27adc61b1b653d5e313942a840b081436e4e0f848a469c1a386b71c1d3d4e307827c9e9f14ac3324f498b6e48b206fc6f70c8a037c369460d8c1a050413e4f458a0a09fa73cc1c51cf13cfe30d86f48ae30eec2d785709e57055c7954f3ba35e1b5279bc6d70bc619ca799c12504f13cbe30d92fc9e5742e49e390ec9e4f2da40ab8c4c9e47186c71e4f1f82d60aba78dce2910cd3c568c481049e2336cc8be81049e1b048c73a4f09a41a514a782d18f09121b142b9937a9e030bbc13b4efd8d6e07041814ef9864205143068278850b0a141064ef38c8a3a82775c1450c1a09f2773c4890d8908161708205051d38ae7158d929dc703d412391a49db7122418c8edb01f53b7e09282769db7471c8cc4ed78f021d3a767c05f03013b1e2f186749d870cbc3b28bbc9d7f159c0f54ebb86420bdc13281e89d6f211c02f810c9d6703040764ea982ae42e2750c4a10de13a7617b82e905fa153274cc2f705d209e2749ccd3017e2a92747c2490bc105c60b8932a9d1309e413d8041029d39fe47b88fb09c139f65098a1709c139ee2c08bca9cf30eec2b84e75848e00a2739c5e304fd38c632a8e308a9b47042a683029ce30cbc1958aa49cd30cb47344e6fa36e0d72736c139035539a61958c0e9cc70d3c8f84e5d84920c0a72dc4c9098a198272bc303238207042704e438642390a729c05f108d39468c683549c930b841064e47828607b2721c1eb1c83098c1814e3d894a0d4437a4e378b6e138271ac26303e138c632784e087bf0f7c1fb4e2b8c8a4bf2714c72306b1388e8cc80a10bc60ff270dc3490605385e06384970209384e2bf94429c2305040d84e0f89c2382c0bc82ae9c1718fc32484e09c0f08e413d4e05848a4d72701c139036138060ca8ffe9bff0c649f44dfd8d5a48c214ac3a105290aa634882a88f2314543c84df9861a52426fbc30f284137c602a939e9bdf0ceca0844078a1e101a138c4e704e105ee27a817a9bd70c449f14de586424fd26f1c04f27691abe01f93708acb1abc2b247a986ea1ea21edc37507b51c4e08d87128487046c12141bb823206ea6efc3151b8536ce24c8db29b470cdc6d148ad864622b2412c3191049204e25088129bbb01748134ddb875a4b526ecc1912555204602d88109baf44cc334866d226136762518d9c9bab01149b34dd380c645fa6e7c0452531372e19e918b10b612646d981050c3602d42164dc788fe12b26e1c487292d36fe2439315292d36ee2438359236e525a6dbc4830622111425591db290d36ce19e86de9b5f0c64244874b231e03ec9f891989b4f05ac94a4da3892a4f3a6d0c49506621894a2f835c9b3b0d340864d9b892212aa6cbd4691b271c248f64c2d891e120c2554c2981a64cd2388c71102090a1642d86dd050a1e9a5dec497017e0412585c229109d2bee3569231153f167494449bd8956245e91786de91bb0d1c8ad48c1894a0d4437848b3a47212b2456c6090da1212e17b82e7027207aa424c32127b609e241fc321059204e49ed93f4904b122407e48138b6a1904376480b817a040a3b6c0fd0ea62164362472b8b5e1382392c725020d1c9e320880a8d2b0d44984454f8a0204da14ac513006613a4907929b087e153c9734293852a0b7414944b3809e4d8223ad1df276d101e2729322872f0e5c203819b0326401a203d013031e402a1cbcf831f0a06447c34385888e111421f8d3085f3108432f42a98d921bfa138c5110cd2152a0bdc2590269053601f92c481ef13dc07b402d805a05320bac2b123d5059602e817481ef00fc15440c580ba2122043c03f09ee4942016c069018a0e5c6fc80c5005a0de41388c2900d2490427c85270aaa156404380f7034a49c41c284c681ef3b7c1d68ed6810f0bac179869b0d420db4a57402d82f609c403480c509f2038417e80f505e603dc34a802d06f2149c61482130aaa0f34a5289190052012403082f305fa084ca52891712360be403687290e4e202439b808702ca376c7018e491d5212cc34e82ad1811) (ReplayFast.packedGroup 6 0x326c56d8cdd1afe17c411d833d0c4e02f4a02556187761652992c33d2649557e54a9539194155762639142aab7450c4cf914aaab31df43bc825503b54ff673d8d5b17c6160c6c04e7ba7fa15fc73d53fda7fa2f7aaabce6f1bd552367b7948d052517e619285f90da555568e083251441554e1928302aaa30b0c157554f8a0a1642aa6c34b094254fc2d786f4aa9716342c78e30a5530d4435980f323824aa48f054e79afe35ac05594e6a997190ca6555498c8a1bd2aa3c23b062206f456f80ab017a536c3cb93e504b54aa62c692a8aa8b1e7c3a58deaaa8715cc0f64eb3887e3aca3cac0ab0622550412d84530f29176e2ed8618a3a7474c6f55541862202aca54d4a91bd554fe25084e11c6216d437a5503868a1beca81553d9ede53743da54c786820c74a63553ba546165a9edc24d055d4e8e19893daa50b0cdc9d1863101824a12a47c23b291d52261a69488aa7332741df8c62aa6f216c784551d862254746c055358622547467055338b3a1b6aa8bd51719bd54c60de88dcaa3708eca8d552f860e544a9d1c495274554b611d8204a9df468c8cc80a129dd097611d825caa570c4c7095529a55a37aaa93c11d023e06a2a92c6fd2a470b041b652eb89164baaa72c2e104725392a90c6fd2a0554563139514aa3f13142de54d78182535aa65c44b256552666c494992995547605591a284af21343a483112346095c8cc551b815652be1888489295e468aa6ac0ab29a90816356862704095466a5f8c4caa2f530467054d586223624a6a91d3234554568b4911eaa270cc41ac4ddd86e23772a88c32b0662338aa87c0bf01d9543624b8d70aa1715cc2e44ff186d63fc2a84c5d90cb9541e2b99458aa0b1e743d3828d29db06cca76550385960db27afc34b1ebd17b619f82bf06d9179e2f385ed0985540629384e0a9ff0b9c15854fd8c0e1b3aa7dc6f7226153e62458f3a9daf508c76b8dc2a9ef122c36a47958f361e52a7ad2db181e0cdc62754f38b06321a129c48b0da5076618a874b0efa1de407c825303b14e7e0b588dd042e4c1617b939e9bbb01749828ddca8c70d1c0b582bf29e61d744328db328a6186c2ce9462a9e70afc19e8499020a02d4a75d4eb11b953c61a586450df61bc2a77c5e32329461e19f86fb0c8a461a779c34b1de5536e19a879d29b553b60aa8212a9d70bdc6d34ea18696191437d8ea0a9d34dc43a654e7887e03b2a72c2af02aa0832a71c43501d953865f094c1a98252eaa6fc16b25862372a6ec79d0f4e06cc6ce80b529b7084c0aa828ca9b31bec8f654d7866e18c49428da2933f14044cf54d599c6361c11d85eb29a702ac12f54d18542084aa67c4ff02a1533654a91bd15b9532e65091bd1b0d532642d8f1105ee3c22a63c1bd238a217c78454c5891252f46bf517f815645faa61c4ff03d953063a98859237952fe2448c4b297b525c8de54bb891237aaa5bd48d06a952d63db8f6ea38b0c64244918f238952ce2c09093286a43baa58c7491bd552be3a687530f36216412d86c5024a15cc0f54e17866a385a8e2d1c50d8952b66d18c90a7330d349cc54ab8e9603eaa54c74d28071e6c12d51b1818e125c1489403020909761aa91b104b952963cd8758a94713ec30c54a183661e9aa4fc2070f4d52761a0836ca937474c12f54998912525e42b835f1bd54f7e24493de8c17182c2705491832e06547dd45f7a5b2377a2f8cfff1b0512d62fb84b50be151f618481daa3f30d348fc4e378b6238daa2fc56907a53a261918e890dad511e191801b28f2510e13d804104f150fe37c91eca867126419e8104a8570c8c30a942189161b5a455c33d115550463a987eca7fb16246ab53f5887a341a9f8c4ff09f609f29f4c0c1017a2b4226bc59d042d133e26b84cf0cc14f9e3a38758a7c714042c94149829209f29edcf1b0dc14e7e372939ea7b3070ca0e53cf82ee085a9e6c71f0b914f061dd92e8a77b127437a53bba1de424c0eb8ff0a773500c14653b7a8a60cf424c93e6a76b06647d553b384ee4d2c0a753b1877e25e29d3cba117ca0efc5f053a38c621b8a96bc6b725ad4e7e10882aea72716cc2dc84e0a4af216c92b86ad066a462c42d93930f4e06cc10c539b819e032401453999b3a4e349cac05f04254e4e19b84991b660a1c0824e5d8d6a39729c6c219042614bc0c148ef86461824477447588ea205a9c5c15720694e1621f8d06a70718ac9e6538186120d6a9bbc75926e31d1c07650138692404a9b3c9e313ce00a29b0ca83189e3ffc6074f1189320cf48c5885b1e214d761a59432a69709dc284827aa68f186c219533580c2037270dc2451c353a2613c85051d114cce3ac874701d54cb619a8c0ea64b4fe4432875d17794c8e76b81de850b0cec3c28284a6130cc41ad416182c2057ca0c42058666216c3ce82050f4d4bfe057827aa5f31bec89851958896465297bc49f02194bce32282b0a5c71ab43558d88a5c3467c8cc420f8b4e083a96fc53d0b9d4b6e199833b19c54b56299865ca59f3b5c0ec52cd86720cec57052c588e611941fc52c18e9e1e040ee52bf816a03b295bc4a5235d46a629191a8a55b46dc1ac526d892e1c4284bc5af24d905c62e981709f373e6c84b93fd1f653e6e7cd81930332422a955d40121894aa635888c1249212942958f3aa54f18546f252a5a7b20db27abc3331ead))))) (q (q (q (ReplayFast.packedGroup 6 0x80e11d80ab015a029c0c59332815b08ec18880ab1ffe529412d40a7867a02f49dc40118b4e0c44a29885f10ca1d2c8c7875d104a468c70988ab00de02b40538081010a0042098c10f040612841a286f1246a16d42d791ed0ef6326c4aa8951152a2ff419c90b318c602f49018c9d241a2a5463180bd23da2ff419c895112aa326c30d85b50b5e061c64f936103924fa432684e109c604f477387570f3e040c14981fd026243da773c319231e550c7734131a0de426c0c292f1084e04c4862910922021d84223933aa7d30c6454a8c63017a324406d843f1c2e41bc3ab8759231e1c7477385c50cf14d8664f8c9b1722088c996c581098e444a901c2cb0502540c831831d04462e42859d2470bda324418f831d177a327c5c887a5a4061d5a3bdc10f040612841a286f10c3648d42da85af23da1dec9b093e90f4a0c7c859940506724cb2a02c61b280a52fe11d900b0f3a17c2a02c97912ea53da859c88f112653da3d2c61b216652fc6708c4d0666402ca0287a5089e1d7492254bfa97e42cc19c861b0912545ca02d54520154f961b6831d27ca501436394bea80b3384adc80ab017a54ea363d5170d8e53829f4c61b068a0b2c10d82812a063a4c18e90632b56088c5d093e914dd4d868f684a1068a1bc430d877b26ba17b418f831d2b6e5464250935d248e0ce49b08d8527d735bc9f0c0ab27bf10fc05f93cba6ee2ef29b0c33909424d74923923f891237ac3a48753231621645de91bd1ad91dee56d8c4906721dec66e823b20161e7c3a587992a3a0c7ca9a477ba48e17b46b5831f177a4b64a8e46c7844606d4188833304761aac24485810f4e1dec3a4884d0d8e09648d1520d863e53da12bc5eb1089080e12b82bf0596043c101955ea28337bc8e18e12a1672a9456e93e115bd08162f593de8407095c15f82cb021e08145708ce30476559c05e831129aa0c7c2f8918b0f3a4914081828d08ae1e9c0d98203189e0d04a6d420584ae0afc165810f280a043c16582bf2166450418f820504765572102c31f04760cdc08786ad05960afc56e83110be2189c8c5885b040a1e9c9b086dd03660d049065141a7ca12648a08def279648fc18984890682495ca5853e595ba530456f50b3821e0b2c15f8aa50622559c8ad95c70682337c35687490e9a216ca9b871d28a606cc2ce87a7042e067c0d18cbd2166111c85882550cf5456e24c8c0f1bde217c3a595c68be31d243cb953484af456c08785f104ae0c7c1b6834127ca328454a8c6317fa3ffc3ae88651eae4bac64e53e5863e0db41a08329021e4f945708c4f19c602ac11d80bd2a7635742438deb0e92462c3ce93eb020554ee81b953b20c54f9618f836d06820bc408785f127ca1264ae18def10be1d2cae095c7999257162438deaab874d8461a875729570c4405584872955570611d831f2abb3ffc3ab874b0f3254d618880ab1bd6097c23e85e30da54f965528a83047643dc1118a6f25c72b1c2438751a7ca550212bc10f0be2095c6508a95193e318c18c8fff0eae463c7098c8684af043c12b82e5060a0ba418e8751043216749718d8915c2338c055823b017a468ca6d8748a7734ee47ff52e3ab6e514c24c953710ca1d24a9a4751a5c653d4aae8d89189e338c5f280ab047606d43a891a284af4b8c1b683290682095c6c48ae1189e338c18980ab047602f48d18749295f462c3ce87a70206080c1464257aaba095c6708adf189a1264ae0425785e2546c24c95c31bde4d848c580ab04ae52baae1c85f10ca1d2ca9ac75d248a54d2a8dd51b15495576adb95c32aba33843718c4cab8712645be8ba12b8345046f7555d8b0255722f8cd8315b6326c66e95670be255b43ab8d7f0e9655f4a8e46e38b4e126411d83370d5a088cab281b510be1d5c37155bfa346471c3fa515b8bda0cfc173830505d20c7c18e810f22b65656ada959519422a5464f8b9117fa126424485811bde56f68e186c4ab2b56d487b95b92b6e56545f28f112b7747dca5855958446313c7889594ab7331341118be2ab6f29bcaba8adeab6b360c56d8c9b2a3a3c443a455758912525c3fa46e38f0e1b8caba820cab6708ecab255b1802a005c331c1c70cc556be64e812717c156b60de829986060a64109555b9642556c57e55ab97fa2a0c60795a1187d4fa611d91b117a93a4e9f48e92aad70cd4ab555a98a121862ad3c2c329bd465e624919716c91836164860cab4b0d44898821b01b94dfe9bf81510a0a1b4206cc123004a007c06c82b6ab47163c30286d0ab4308ec8d8c3352361567e0ab8e4927dd567642d87f6ab37122c1fb52aba232055c9555599a30a368aacbca590d822b72acac84d0fe9564e05e94daab23064c8625345a68a497c27d86d0a3fb017c8fe558f94b202f4596558d864a4baaac5c49f256556261a394c8ab0f2d940938bdeaab72d945b38b690bd61604aad5585a9822f8aac1d3af286a1b42999c337093202f49998104ab03192c06c5523867e548aa92c31f067e5492abfc1b50f2555f618f92eaaaf708248625579859a43da9e5cce11b0a4f2c56f54dd869a5372abbc49b1b9555d61458104aae7034c6ce5571860e0d6aab7c30d0d8907de0fb828c8bbb14c42ee556d9ffe189cab5c7592ad31e848055567866a0cf46715565836a0c3c3bc500b8476402a363c3130d8d558e28281b0a80b) (q (ReplayFast.packedGroup 6 0x472caaa94f88ce723ec29f8673189a35bc0558dc3817e10fc19c93ca8ce717ac3398843231e46f2509c339177923ee62583391425095e447889315a22b7421f825711f51e562f88131002247b4250810f26ba1e54732831f248e370c537959715bd3996098801123da128491a85af0b6a043c2f8935d068a1bc43ca92470d6625cc6e18e49a3964704a7c4dc39b860ce4360cb7d189a1b046254dc3942648fc9f54a13a47e36124b9c88f112629bcacb88fba41a2b7a3cad2470f0729645878b5d06722d9c9f08a588be300448f68c490262128491a810f15b60ce45b283450de2186c2ce878319ba465c11d93ef0f3e1e8c3ce874b0f1207645ef831d0be254720ecc21f03b11e0e00891ed189212840878adb0672491c9ae8d6b017e2ef49f394e68ef74f34431419d82aa4982008c0110ef62e440878c9b194204c4590819d18c62a54ab384991ffe1d74432878317fa507c94447839ffe1d6c3c485a7044e055c72480a68ef7004418a810f194206746318a951ffe1d5c3a58dc3190d07660da820c8023067408781310ef600445b58ae119c6559c0ec831d0f2a08ec05e878305191e560aa8157189e1e4e1a092608f0702ac188879f0f3a1d2c2f891a31b1107665b58be5024e338c11d810f15c2559c18881d9068202ac05e825b2a821e5c22995048eff017c21540118f060c743bf877b033a043c09880110f2a1e4c1a081bd271a004c9bf81e88f2b1e0c098810f033a1dec3bf8011063a33242438795068206f4a5281e88f2b06740878aa522b61dea008c31d00221e4c1a081bd2a8e531ca8d47938f2a089c3c9479584062a0a3c9c5a7255500460e4897312ee2a946708011298e303a3c1c77f0ef60674087813103b20d043c1831f06da4bac16747838f064d841018a6e8f0733845d08581024e08b4a1b41d983b2089c1168b7c8eff067408781310efe0c74596823b14b20c440558fff0eae462c3a585f123462da23bfc131033a1dec596823b021e2964ab383110d5a1dfcac78a130682541418f85f08ef7067408781310ef50766a7a81d916d62f946278ce303b7049c0da823b0f2907663bf81d903b623ec54141db86221ab42d38e6503b6080c5d041db8622049c0da8793240615cc0ed878306be571a732ca6f2afe2a920ecd0b303b223ee1018c0e83b307645f188f511f200420ecc5a706221ab40ec81b50f2633823bfca5915fa2c3c3718b2c8ef7360c5b28adb040633720cec10f02620cfc0ce8c9b19422c8454a877b0d620c7ca9291cb06da327429f8e8117fa16e4ad68b91045a53cca28934322251dee64d8c9f093204c4590877b063a531ca918bfd193a169c1138def0a7e446442f910d210a3b9a3bdcc9f19362e44116932c83b3169c18a9444833b06740ec833f063e0db4358877b021e04c43bf91cb238256b447d8a2b15c2357462780ab090e4b346f594a50e921d348c58747177a35c40f481c1093648341ee93b90cb20e6405a94e3085123ee19f819d0d620c7c1b681d90262043c3bd95250efe472cad688fb0a7e3a0473251cb88ce541c0704e65867e0c7c0878a83186a0cf424c9325090e30fc6f594a50e92462c42d81050dc21b7c05a859d0c3607a498d82f70ba20ada47dc131021e0cfc0ce9525063e076456e8a1d1432356419e8499090e37aca52874923162ef40828d6d016a4fa23bfcb6b14b22d4c19e8499090e37ac3a4885b1bde1b84587859d23e10766098819d063e560c19f836d2a4a1dec087831103b2399447d8be5024e472c05592030efe13e462785b90aad23ee29f8e811da623ec47b8b7d0b72473447b88fb043216cc9064ed3824e08b484d4e818b4e089c88c934522193996188833f063e0db4a9286b1143a28645f095af015608b43bf8e6525e2312a0ecd5830d622dac52c88c9118a2bf419e849903b22c3c2dc8ed329323a048fb5499918a232435881d3005a47da769c6b11da647de14c91cd838a48320ecc6ad1bde088c0da885f03b201fc5a9419d8ef604c40ce831d239a47da9b0c127045a52f28e6c1310ef6067418e830505ce0cfc08782c12b2a47345b58be51b12049c11694b2a39b284c87b95b7045a5324add4777a5a240da0cec77b067e04c4a919361021e53148e69499299a0494a6d9519298e06f49308d852a6e055429f8777033a01ac69e54db89320c446f7885f0e9602ac6f591a3090e356aa66c499299a5464a6ac1bd03d153362d382271bde217c4318ee70e3e361429f950b03d947361888adf299a02ac8e654c583922dac52c88c711862da400894c7161d4d86a91877b026247de5099361297a08b48fb54bda7fa50da8fbcbe323ee52f45f05361824e5614ad74a1386222bf45b480ab2b7d1dee19f810f0262360c56d833d09321dec9b08d57090e37ac3a4918b177a04146b580b51426529618f86b1024a4dfc90195410026079411c940580560c0a509c31f142e284c9f4c1e903824ee624d920d07ba19641cc8432a6c30cfc18f836d0d6202ac188813116ca285c509958717be1dfc62492030ae60384978c299038a16e4906c48b24861b4a2dcc1790b72085a901c31f01560c4436894590bc611f48e982608eff0c7c10f81b509161dfa3bdc77b1b020b9ca9194c48eff516436985730bc61dfc0ed50b394b229bc5418adf024e06d46ff477b867e56d46c082c12989) (ReplayFast.packedGroup 6 0x1a2c27e953baa1644d2a9ac3ad1f7d4a96ac38c9a9cf70b9417392fb1ba60ab26a1c5530d161a246a1953516dd2d0e27e84f909fe1a2c33f86890d062d0c73d92a4a66702841fe522f892612b49178db2a54b541495293331a862f14116951b190254660939092a6675464a82810f00d6110c21e8d6f15be192c32183fd19c236240509332aa6b3604221951980d63ee273dd5191cf613f427c84ff0d1619fc3448683254a54149fe83fd014244d4a9a8481095a1ff43a5924eaa6b124424784432a3b35143218d32aa370c6c9bf836caa2f3ef487781952141245e24889169cf7545c27c84ff0d161a0ca8c85810afe39ec9528bbb88862eea73dd2a51cf5546627c868b0d06450aa8bc68b0d121a0c89a4b438aa613e434586890d062d0ca8b52a5863a4a92a85cfbf075a44925a1cb431692542c5b24b43968615fc8a14b439686542c5a955178cfe13e434185530d161a24a828b4d16d2542e2219134aa0f476c2545505863e1b42a7ec445095d53e605e833503c54f76190813927b938d619082f71c694b6692792d9020953de6f592d9177953d611d94d6a9e708bc9c054e7866238a425654e3861a366c714ce29100d5026186822f0b0250249c054e18c124f2aa6fc6c10f79536e37e957ca99b0d3c37754c9860e0d62a62c6f9248d4a1e35681b5250e37ba21cc48f087212aaa5fc31101f543ee19d89bca1f343ec1d783a921f152f615f94dea2df0af48b754b3869a47c214ac05105294ce61859338a95f0c94ad1417b807605eaa43c311290d39e62d98e7885fb0bf4016857305d607ba57dc33d15f550a611394288187014c0615441866e510238bc4810e2d529685d819322054ffe18593fea9330cac6fc484989f621229dcc491277212aa80fc331065a0cac60b5009888a10ec5ec488990e6402480f81ff202121ce44488732175511618b86c2a86f0c5407e541f85ca0ac299cc315267149a608f92689737377c5cd53ffa55a03f29f7c4910926123c56c53eba38e20129f4c32f17794f9e19093e59b5e0bdc0f753db87ce0f9413d53cd89360f4a2add0b30ab547de24d842a8e2311a438847558eaa12b2896c53509c143fe22284431a9143ee87d83a321fd3f2e89690ea9f6707fc8044fafa29a3f0c7e58fd29f4f47dc7e981911f4d3eb67d98fad07423eba8d1d1a307fd118e238846307f54f2e19186d69c9339244324917922e12b29dcd3ff0ff54dfe17782e504f14d86248833124794d762579345a4720d7297fc11d25fd4d0e1988dfca6134c247585341890211fc5ac533986322eda123c3e1048d4cb603580ee87d709241f54e1b81e6386a6ddc3151b754c266d6819b1dc93eee1be84dd09a619742144ed79f763b5a8afc4910959454e18580fca29b45348a983a322bd4bfe09081eaa5e345347e18fcb87423f2a8a6c3a9075e4532960c80515114aae1869308a5071fcc31b523f8ae600b2896cfb9033644b2906c4451a55480e27d84ff04f147de0c7819b21a90a5e94182969b7f0c541158dbe937b12444de4fbba4c63eec0c88fa29f77498c7dd51cd830a10a28dac33903c542ce08e90b2a347485413e5197871600642704247848e4ce22ccc4cd09b616628c2c61704f10fae301927c87cb0fac1f2515b8c064bfa72bc3211cad441e6808ddf1769435e01280d6a167047c0d350858e96377a829c32127b940e61a5864f27b5390618683588eab1d5408241e38926078c082426984d239027f9c6b3048a4d027d8c44508862d2a784c2f705d209fa76bd0b91f56064c8764e818656095a73ac4811ec53996240847f1a05392e8e08e75060539263f084ac92e7467c1ae48fb892612b2444c20103fa435a439c209220d1e5618691b48f0f3fcc0eb90948f070ce416c475b911221cc40288a08e2311c41e946c7a0ca3ec407190388d831f842574673888a19e2305d0eb1f5603a481b440d891e10322fdc43b088a342a2f8c85b037a0d1c784445ba5b2385a1ecc339295d0e4e2fd860a84af377c8db93808487122ca7e41db80fe160c9608dde82b746146f74159869a54f2098c07f0b063b5a008c131002247b425083450de2043c0ed8c9b02b605645c8415b9642326c5fe8227152a0d1418e836d262e056c1679247053e324405f906e82b70d14160821b0502318c749815720b505660878a9523da2ff419c8b21094248d42ce831502b2318c0ab81d90f0e1df4a79942300fe321a0acc3450de2186c91a859d0506491c9ae8c91092e32740da831506722c8405f843f177a1c443ad87590eba116c1ec83d70f121d1c3f482e30486076407784150fa205640ad806b0725076e00891ed02620d1412b85f10942043c378861b03b60c741b682cf0502086c74986732b56089c83741db8f0604c400891ed094248d42d785b5021e095c2f88345059e076c18f93e483b70d14378861b0f2a25cc36381db0d811b1e1a286f10d6639220edc3390d8e33840ed8be28f2b0b3c52c8b2d161e556c199831f297d1e0e098801123da128491a85af021e0d1412b91330be21bc4359821b0c36036c74986732b56089c3c1836720c51e0e30d95ab01b63a4c30d8673044e0db4725905b0d1656c4833814b031a414a339ca59165a56845ae4257802212849ae92470be204c48f692350b5e16d408783450de2186c3598795063a1e0c12b86730d72))) (q (ReplayFast.packedGroup 6 0x3bb61e68eeca4df1194239876b07ed492e753808f033e3b62753c295011e067c08e8ea6a25b0a54047819f1db93a9e2858edd1d4b1adc35a837922593a7e047819f1b590a56047819f1b5a023c0d0829505f3067c7724295811e0a54a8e85330d6e1ad4285837724de0ea42898051033e061c7588eed1de2170ca859328852b0ea4028808f033e061c76c81a522aa09be3339586834b00cc39741658d6a1acc299865a811f061c0b281a504de3a1c6d292151d22023c74a82951d2e0be4753868d0d621acc37f8eaa85f30a5474b928d1d4a0ebc17c408f875e023c74b928d1d4a376c75382f985f209c26edc6b50d661a3478e408f86f20ebc35b8477060211b4232811d24963a9c2ee85050a123a7c75285c51bb619bc047524b875e13a43e782f9902e477cacb426f834a0be46d4826f102a20246ec8d98a41f0e849954ebd8d6a1ac4925426f85f209bc380d2151b6109be0b282f91b52069428a818709d209bc6e4870122aa151c6da85c32b051c060c38ebd1b721ad435986670cd237346e88701074236d478ec5310842196a380c1870d6a1ac435993031b8a1c0415f882a9d7b19bc926426f85f2069428a8165030e1ad4358826f2b524a34abf42f9834a483c17c83a9009e4ad217cd20f101220543b791df034a05940c382f9242a4abc78e8eb51d7a376c7664f1da5723c74aca8f0f0cde3bfa78ec5152296151c1d883af0b863c72957c6b50d6209bcad486932b2e3c6217cd21502ca4a349078809102a1dbc8ef81a50a2a4ae4aca92b9030e1ac43598eb51df63c3c1e68f0b0b86151c33386691e323c4c17c82bf0e05483e02781a5030e483c1d783a9242a3ad477d92bb079a3c2a946c6b50d6209bc34c95a8a41f06940b281870d6a1ac490a920f04de56a43498f1900664b9a907d20f030e05940d292151da23764706520f830e05940d292151da2483c40b91df25724b72907d2b9030e013c95d8dd90a2a4c44141854b0cce3884138920f006620849578728a41f1ad43598f1310563c2a768c515009e4c4414186b31d6a00cc27492e71d9a483c2a582710cce19bc7688ebd05f24a3475c520f89d2483a973c4e90d6a1ac413795a90cce4b9c8e7914aa51b1ac435984e72536199c37f8ed4a49709bcad44e1f86d64a320d2d5ab02ca06946de8e9b1d82061c15ac04f24963c841e68f551c2a146c95d87731c3e0ad4985524ba4963852ad5c165034a36f474d804f1d82061c90a9377079a3d540ff92bb0ee21ceca9d8e14808b011417f82ed248207ba11ac5c104691a9638286a49687477c5a155a38d6a1acc32d865d08060a0c93955a18c4a3de2939d2730d75540635b86b506f25402980c3a900a24c02acbc4e92b2b0ebc96e558f8a4e06baa85c6692a1654d20b2c1651db254747a08ee50aa2561eaaa8ef6ab0b1ac4359935f8cce1bfa0b2c1af1b5a561476e83a31d1a061c75881650a464d7a0b2ceb11d1a061c0b2935fa6be3bb20b2c1870d6e1acc2de81f502c9561635b86b5023a0de47a08ee509fe54027a0c539035d3c7678e8eff1e8214b4a8e5583879a3712abfc667249a36e2abec4210cc9557e1d483af1df5557627285bf0a8d556e78c83a31ba1555635886b30dfd551eaa38db91e3a0e8c77f5547aa8e36c41d38efaaa8f0e7c1d68db4aa8b19b4778553d97ce31441108d18aa774c846f655358cda3b82a8ec6b70d6a04741bb850b09c1542e1f78eeea9c71adc17f82f50d663b649818eed0a5a481c2de54d19eca4c0c78353779e423c0c1d18dbca57313a42738f0ea4ef074c9284feb83a63faa900c57f0e2d455627483a12535452e28a854aa293148c2ac512185ee53427dbd2391edd3c6e198848129c539ee2d38dfc9c030c5c2c087169a870c748e24cf7817a4ddc9224cf388c21744968834725120b4c1584b43806613bc973481f903e2d0c7e84cef8e9203ea5a1d151075a458a40fc81f1fb20e8c8aa481f873e0e9c7e447ef903e1a2c3418689226a3efc1d3912b25f61fba40fc68b0d063efc34486830d1644d43f7868b0d06207c97d912a903f1a0c34580511686207c8684b438d1619fc341914b2402068487b90a709ea00c47008ff6903f1a2c341881f0fae452240fc5210eea406c40f90f69043013c0c7806c8fdf039c83d47c980820ff235dc52124ed162e1e180391042162a07bc6830d121a2c89a80f709fa1a2c341950a83b7449c89083ad1f6d04b609381da81ef2d0c27c868301ee04b41218cf6825b03dc2a984f90d0604b41218b4c825b04b4118868b0d0643da07bc6830d1613fc27c84fd025a1aec8929143214e15fc2c080f68d7704b4341868b09f22d0c35d823121ed1aee8a1857f19dd112698a9182825b54f45a18cf30d061a243458553226a04b45a4844316c904b634484fd025a19fc34584ff0d0613e41218d43226a1494892830d04fa0284a9a84491ede46dc9274449889232fc3258d328893112435d8645087a32fa35dc43d1a89112620184c90c361b6419884950cca505c12288671df209e43918e7b06ae44ac115839f178104b634484fd025a31f4341868b2a7504b634186890cfe1a2c27f84f909fa154c5a182431a8654f45a48cf3229644d489291430d76429c09692b90f921fbcaa284489c933c6ca0b44498c36199ca8e844909223924a0b5545887634e2a9ec6830d12) (q (ReplayFast.packedGroup 6 0x3a94748821504390c061bc800d0d6e11dc180846d08ca04741ce840729a24c0c2828df31d4a177401c8ea329c63dcc97382711ee1101e274800d1d92143c2a595851da90e761ce81711d890e7640a8809023a0e747b285051d4a3a8c6ec8e1c873b003404785c316910e0e04782a985fe0bd4048d2070ba1015e94692c48013002402b84350551015e004843505f1002602b8ee10122015c004800d0d621acc1c1839d1de21a1469d8d491a8e144c2408491094e1fec3fe885b231e1b7c36d82d506761b142df8561106e101a1cec6b30d624d7c1c1c0571ded024604880571dc909b674681931b59015e02b800904da09bc7bc426d84da015a14ac6b50d6614cc14e865c84db1a3470f928d08ca11cc1ff868d01220034047842304da1314167829d052a36f474d95a3031e3b0214acdd11d56064cad1405780120e34006808f0d6a11b435984731dfe3d1c02b8f43052a0e0c71d8423098a196c93f865c87070e3435a84730d6611b442e87c51d2d0a563438f4c80af1a0475e400980ae002477f826f1db1002602b8151001109be34f955482a31ac4359836b0e0900260a8800901220034047826f0d661ac49848b4922aa2d3c5a68b47102e120424891df1bfa0b5438b92010b8a0e0a0a8c0570122054479c40578a3a02440068f611e9a3c6427481711eda0a5476a85c50a8a2054929930d00ae389214ac39d0a2905c635b86b12a9d00260b882950012170c76a4009801213140b882951e9a0e7428e8091001a023c2a392b90a8a205c77b91df08463ddc78c920f1c89108e02093a8873b4a3477b429582e2186c2ce8091071a002429b84c50a3a00342368473073a3bfc21484e908460a5479e85bf0c6e151440b881523be494c4088e5500be0a6c90d8e3b26563d0c3498ebc8c6f19a41548f4288473b841cec1710122002426295550d3e0a541ce800d011e4c245a4439d8b7e18da1c1cda907063ad20b8c0911e723d840a8c4232aa9002604886b70d6a04741ce800909c205440b88f610d2255520b8d28d0e790546047811d0d6a1adc270801b02a20244380873b001a094413689cd0122151c00685c31c5e3ad40b88ecc8e7b023c048873ba61223342e18eb08e031adc35887010b223d42380c00d0e022732004c0910a0a002431b85bf0e031704760463781223d442e18ec48013024428485470a0a138c28e800d00123d442a2881524a64b9470c40098122142400485478cce555428acf610cd23dda004c50909c60e74048800d0d621acc0048f610dfe108e34f8ee48013158428e83710a8a205492992e500121c342e98e20801314742a2881524a60024986439d8a3a186c048838d06e20034047846d08e63ce477f842909d20e7428285091e7a3d0c2df85610ba619a42a28817102a1f2c9298117145a204474b86a9271e39521cec4e9001a1adc35a86b10d660474270839d0b223cf21cec5bf0ac221ac51f8a030c4a18b47ef42f988e611941fb42a9811e09d4962421d83fe2c22048c46d071a023c27f914923ad00360068091242a551c10e81a52ab50a5635b86b10b21087690a800d0122551c79a81a58d621acc34d86fe81230244006804526ed05a6aaf8db5074236c2048c09107520e843804091801a36d41d780451df50036048800d033e05a490a8f0282eb17cc040c82f10661c3439a800f010105a600683b102d206940ba819b242a3ad20d2c1a5008b023c0228dd4834b199c35a86b31dfe069478e8f12834b199c3348ed91d7a3c3a0bad215011e3bfc0ba8f0f043a3a442308dd305060f3420184211e163c4c28781a50ba6206210ec515079a3c2c0d288151012378c70641a58a8e170c75a4175a51a3b620b4c00d0d66139490a8eff25723c1c1548f1881231c04006c11d0d6a1adc1bc809109c214b4286846d08ca11dc18085dd1d4a00341d784e9011e0bfc17a86b31b4a37346e28399043a36641048da90b8606446ec8b0d162e2024312932e812300341d583af0a121414274836f05ea0bec048804900c2018c6cf8da51b7237046e48d990a2a0f346e28561041205a46e68ddb055a05d20b4c1170ba60a2c261877502d10246284837f08ca11cc3c784c5073a0f34284850509d204746dc8dc11b9237143b584210b7e143c6cf8dcd0ba63664029856106f236641b782ff08ee365403a8039078601bc01489e901225062006c19f001a36f20cfc11d09fe5402006c3ad06de023c79c8ee5251a3d64279819f001a39646ed8f5d08c23a6c14582ff05ea0f347aa821d1c2a08240358b04801b376c17a82fb05060adc6e983cd08063d5408e8ea50a0a3d442b08ddb1eba145c70a808f0ba207d472c804d251a3d642e9800d034a1f8a006cf5d1eaa145c70a808f0ba207d472c804d05f60034045873d0fe618dc07186671c7e09b4679419fa51a0dfc030876b08464774940850d1d363d5470a804f0412067c14181690ee2069639d953a833f1194239921b07fd05d635a86b30a6255f2047c2ff05ea0bec04781a1033e069489685351ba6547414a82f91b7a0eb40ba8f3885f3374c29a82ff05ea0bec1d783ab02ea36e214acdd30a6a0bfc17a82fb1b623c0c1d88eff02eb481c3b5842102e9069614a808f033e3b74047819f1d6204740478ea50a1214d49258ea71d3e067c0c3926f034a023c0d082f8834b393c02681a52606) (ReplayFast.packedGroup 6 0x20dc1e1904d015625849bd90fd203a4f7449b818103fa434a41bc8190f8e008c23e846708ca134c2658021003603f4a4382d5061625844da810f1142414ca7c81e302724db44c380b51067091415c881f867e0ab240cc02313ee24143e38dde90230b243f9c13904f91f1e8ed84ae8f1f1e3c39d91ae8f8b0cc44de478f8d621e3c39a4791833237423c7c3791e6a0ddcaad4771869645ba3aac0b509611cf64fd880512151cee010802a8e6b008c4ea4701832e062486a46c1804626d235ec023144913c62789276810f074c043458b86964e7a2acc1d11ff1076e3608856812315640ed809106f20ddc89383a32245076e1bb837901220e9c0ed855986ee0de404885430996134c2aa869d103d150e8a683a707620eb48a74437893a11ea1cfc39f074a3f12048c4d306f20ddc048843725e21c047e9443786f20ddc04884d30a860e7c1d587011f9902462a184d909a6132c1bc84dd0b1602441cf84371cfa1cd44f38591144a15fc7e740918996134c1bb837925e23f4c2ac85550b16150c39a84d9099616447ea8fd709a613741bb837d07fa0fdc050847d0e7639f44f68a39091e0f0c35e80908e770df41bb83f708fa0ff40508fd5004627dc51285830786123c482883f12c20c44048473586ee0df4acd458b8996134c39d837706f24bc47e9855509b20df41fb845f091616447ea87350b151cee2a184d909960de41bb837d073e1cec1fb848b0b22162c7e7473b8996134c1bc8543073e0eac7e6855506ee0df41fb845f0e6b1fbc2144701a74a207a36dc37906fa4d922c5c9df140615fc50545438996134c1bb8fc306f23f041d28fc50aaa1fbc7e3840508860de41be936513fd147625085428a1f0eac7e644ef89260cd43aa4397861a0c067db84ae807b14849984023860200f41cb88c900d6006c013802300424d9c46486b909b2134c26584dd1cfa15642c8857f0a823f6a1cbc03d0d720e5c50e94c112aa13bc2f1919910ae0d7c4f384d909a6132c26e8ddf1cfe16442a244ef89b2134c26580270042006c26e802326ce13bc42b835f249e377c0508e7f064213ce09c8f67236513be26c84d3099613743c688050ae6151473f439d873a493a203c2450642504a1cbc03d072e493c3a988590632136426984cb004e008400d84dd00464d9c7098e7c872f00f41cb860f015625521cbc0a109b2134c26580270042006c26e802326ce02ac4aa82c904fa04e473f8237a7d6377a08bc31d2a0500f61808379004e008400d8377004600f411b87fd0e96463c92791990f1a02842f184f30ae6101c27788ff1dce521c4ac93e726f64f746f4892d119a49a408b806b072e07f47d244ef86ee101c3a584ef11e2143ca4389488a1f3b9c8c7878d0ae646642f1874b249e0284180837906ee4f9c9bd93dd1bd224742c588bc89e7377c27942378602110c257403d8602122435c84d9099600f40e485930a1e1ff411b450fa31e1474279c0ff13d908de26984cb06f212bc25683ab075a0e7c2468fcd1efa3f3c2aa83c30a1d00f61808489088612bc3fe874b231e147492788251bd6466401e84f3070e1f1c39a8237231e1e342b991990bc61d2c92780a1004e008400d837700462524478840727ce4dec9ee9397117a49a41cb46938232046c3bc466f8452487231bc4890f661e322eec71f0b8d162e11381168a931d5c2a3c31b048a0ae46d74545827207b22a1c37906fa389a29bc65701ad14763a5918f104a0f0c3c6450f86f20df425784ad086a123c24889df1c4e27ea277c31909124804709857f08aa1eca274c33909cb043c44944b3a92a0de47dd80d3114d129e222843b140d0c064e4830109120de41be84a7095e12b4246848f092227044ed84290c8611144e844a786020ddc3fe84078e96463c711924e873b471c3c643838bc6028476d4301886a26fc4e48319095e1ff48c78e1313990ad621d89c084df1a5c30c41858bb2061415586610cca19f48f642358ace15ac10c419f898a3b2a0b8c4eb0a91045e87c8fac81ff0c5c2c084810d890246a8380fe811f159ca8f8590808b01145b38d7f0a8234ea022c04516ca14f45a340458a7e150c69c4009808a002202bd5352a8a3d1a01cc31923721e32006c04f031e08d2004c00902e200346de819f1b6900360b880390012003404780911df63c841b784ef09fe0c049d580571c723cb499587c3022e220479a41178a1a148c29285291e523cc474a85610ba6045c3864091833e05c4006808f05fe0bd413780911d820ad474d426f833e3b040c783831d3505c600481710602015c17c826f1e690c060048edc82e305c418083cd02a23dd2180c1711dd908563378eee82e305c47588215007216fc180881510120e7202bc08f04ea015a1cec00d1b520e0c74381931da10c0601c800d1b520e0c3c88e86842b002475c417182e2143c01c85bf09ca003404782ff05ea08546d8819b0a922054404830101223a42180c1ff0965085601c84e5001a162c6ca800d03364c0c5a1881682e300e42728009001a3bec2c58de68073002401c81711e4900e600686b70d6a04741bc819f042a3c0c7a885051bda3a942708ec100723a6c286852d1eaa07fc6de818f009e4e744104215879a023c17f82f5042a024410e8e87032636a210ec1910336369210ac301001a023c17f82f5023a3c1c7858eb50a0a)))) (q (q (ReplayFast.packedGroup 6 0x10724edc10f11320cf420e849300360de425687fb2316216c0828db3016a186c98d8bbd1405275625283ce939b1fec257429784760a5a4ddc4a107a5266619f8998936b0ae490f49ab892237ba4b0c44506f9241619d8e7a8d830d1436046dba02a55ec88c44dda186082488b44b3817a13ba1e7c6f92469008e20e802329b6120c25987fd0e96521c1e744b3883a12b4257848d0922124c21a84a70966043c26e86da8047120c011890513561d2c3fe94fd095a258424882b5149d26ae6ef89f693330ae49d04991867a2ef24b5c481288925567c2818b03324372485c36b21d923961b581b08e7b4c9c39e81970312432243fc33b250d214e18f95208ddf0d14377471b8e361b12269c2ff09a5206600481e88f1f4234849818f1f391cf685c818d21d91cee19893fe8e6b4d14255451d86362732254d09b2162064484843a1866e37f21bec7c7290d02467e480911fa10ddeade945281230e847ee4021a6761d84043401b8042043c0488351094a107415a801b269e147422684250e122302010c0210e76024420e82b50d66006c21a859d06f20dec1be844d093a46bc1bb83e508fa214c24985bb0952200438f873512c214f42e388190672078c05a84330dca1e3a2e6c2270b99008604884a10041147635980f306ed00860118a3901221acc00d802100560dda26cd4db0221134e00481ea89970cf49dc43cf89b2132c2ca942b11c90dde1bd837706fa0f9c1f2890a82d305a49bb409189b2134c1e785bd0036167420e843509b2132c010802b0122043c257851d0b22475439e4091883a120c21a841d095e1ff48c78091147e26ec4fd851d13fe293a28ec6b113a9024621a841d095e1fec1bc837b06ee0df42488dfd066e51c416a833110fe26ac4cc896b240230a422689b50c0e1ac41f3890a80371674048841d003614744ed899109064d0a28ec955079e1acc010802b13a90fe6a398dde804f0c540ea80fc8037006c2ce810f0a39006e4aa86f9004e006c1fc87f9016504c618a813093ab122c8d74955804602444ea451d883a120c28e475b8922124c453473d8ff61ff442d918f0eb6514c39e8a4e9107002417f82ed03d51b0618f86f906d914de22284aa8a3b107404889db11060cf46fe44dd883a0ad41bc802700420df4253853708550ad615a810f056a147426e848b0d81147615a851d0122009c0108735126f1a5437b95a4923b183c9994819923a15fc49b451d856a137424582b50a3a13741a884a50d6610d425787fd01e60dec1f28819021a1a4434f8021004e037423e837b0e960f9c011830b12aa03f44fb824500fe09ec190890493ff0c347094971804628e2489c4831259228616194668a3b112c28e42b5856a0442449c31b11250ad615a802329b6228215ac6fb23da3a8415a833512250ad624986fb068a086c4b8918b0ff6120c2548443056925c69228bbd12e127a637b8ef28d131a6c34488c093cf0d4c08849df8fbe20024d2c43b017e078a4bcd0850ff9137607984dc92c3008c52249558046460c055896092930d4410d48e59292377c47249138672244a496c4a91253476ca4348f186960b0432294ff2a45232619c94f691270b1c1b648538046228235ec23b2a8113a605580ec89cb3c041b644dd8d664ada20eca17083a2694185892d09ba1edc3a580fb090e279a26ec4d909a6132c26e8b0b1ede0d641ae892912f20ca4118822f119239fc0b59260883b24b426c84d30996009c010801b09ba107427289290d7a39f427482cb058202cc464818112f2089c9c544e989ba132c26984d91cfa1af42728929083a2554188892d143a13a444988f1057e25e411d825f0f2e1e6c42d88531eae46f45158a2513a31be400848f1943a137426584d309b239f449688c90aae089c29f903a91270ddc1be85e30bd6242c51246bd883a004426e84cb09a6136473e86bd144a1394494841d125a009c00d86f9145616f42d380b3208d1af635c86bc89cb139451589d109ca47b451544e589ca107400844e9804e006c05944e5883a24b426c84d30996009c00d84dd09ca23241b588f1143a39f42ab853f0166410a272c6d9083a134c26e836b11e21394a318893297a30a432d44e5943a1b6449684d3004e006c26e89790cba189c0599048883b0c6c20e88c9058a277c51584e909ca2874087889328c64ec2274c9df14561074464831b125a24a427489e90bda25e40878893093202f496c87f9144927b60da82231bfd27a64ef8a2b09b2134c1bc837b021e23c44498a1d264a27fc2de93cc93bf107446482c506360d141b689d18df21af2272c34111e20db220ec37706fa008c51286b129b6122c3fc942b0c2a1be450e83f70ae6038451584e506f60df423d83bf264a25e44ff824505720cfc20c841d056124b605080ab125a25524e6c2b926b124b649686bc939318ac83c48cd8636183c46649c1863623324dfc609130f0c8c13d4959848a0d2c979492d86ee0df430a890b89160ffa47fc62702ae433a478c6fd0d790fe61bb837d09160fe2425c84b1bc923568db80fa8f1f20643c748cd848a0ae413d48bd861a3dba40cc43509161194233837b07ce13642658023144a164440c486b861620de196835890332064011883720a202ac4b0846708ca134c01093dd26ea23548719113031e3f8241bc819004627dc269802106ee) (q (ReplayFast.packedGroup 6 0x1c8c7b7416582ca059c5c6857f1725059e2c48581191105966468b970b0632920a6c0091cd500ee0a68021034a008401f86b50d62059c0b2803b0d621ad40b3816505f1059e00d80090d6e1ad417682fb04f2480c347816709c214a40d3855c82cf13542ad41658d1e528a0a8c0091cd63bbc12c8e32829b00fc77240f7832e062474d40c590de21d410f887080b7002417f82ed03d101660a68816807f0544010403b88ca11cc27e94b9071500864ed802100763cd401f80591e9900fe77b803b1e6a00fc7b0805b03463aac76a85211bf64cc4712405b807e3d849cb8ef680b30e9c6e84021807e3d8401d8f351dee1acc02c840301ee008475581a302ca2d3cad08b4a8043006c77b803b1e6a00fc7b0805901ee1adc35a86b300b63dd42918ed50042138406289d681ef1a2c3508f79080a3d32062c4030d6a1acc32d95a1139d00860048e8309fa13e478c80211ed9016e01d80c51e69016601f8f6100763cd477b816700b23dd428c805b0fae1dd407b8eab00ba4aec76a40f788da11cc914843308561a3414a405b8d760e54755805b2452398202cc01b02ce00fc7b0803b1e6a3bdc0048e830d6e1ad423684730a46016445c84e109c613f478c814d0fa21aec7559229086603dc14a4059801201647414167807e3d8401d8f351dee00247418b4500b3068c7558dd11daa1aec01887d70e62208201fc03b1e6a002474184eb00b23d341d281671ef21014336803f071d059e0048e830f22059c7ba803b1e6a01647a68ef702e20a54755803b1e6a059c7ba80591e9a0e94062c0c51c4905c61d2851300123a0c27586670a96205492992e51c49059e01d8f3500b23d341d285131dee002474186b508da1acc23981671d5614bc0b8885d053a1a043328dd11eee100c0cc8827257a20b20b8c01b0d6e00ec79a80591e9a059c755852f023e0e9429c846d08e63de421484050cda34d41c986a282cf0e940048e8309d6063402e81671ef21f3c95e92ca82cf01740048e83031a0e9428984eb0a56568c333914b02ce20541419253105501666e88ef700b21a3414a8eab007e00ec79a851300123a0c01883a92b4613142958f7502e24e1c413417180123a0c35b86b10fa21f54908881b101a05c40e485bf0b263db202cc03b1e6a37441d480091d0600c47bc803f0a2613ac29c8371022a1ac435980591d564c0494d851504e20a0c0bd92d324e63db43b787750c4a187c90884c31a9615ec406427180763cd41d480091d0600c428984eb0d6609c41e1862b0756209c92a9250878749cc3128cc48757072429c85150cce0ea40048e830062144c2758371022a1ac43158621104e1f4490887cb026a15ec128899f1ed909c635886b31a96189c661417b80123a0c35b86b127c607241f786af1e31016601d8f351daa006c1d4851300123a0c27585390d6a016494d81710a2a170c2e28f750a9e3db202cc3a900123a0c02880310e5d00fe00487911d0500ee4ed80591e9a00fc01d8f6125da0fc47308e4501c6374201dcef700b23d3401f80091d0613ac1388e450076484440b89f71ef20f347ba85110a721adc35883ef0a2a557499f8f6c80770024741803b0d6a1ac409a817b04a23ddc34c929684e300fc02c83f11e9900fe02c8f4d13ee3de477b8f19007e37441d58f6104e239843b583cd0a6a3dd47558e251be237ea138c0e31c8a002474184f707e63ddc9b191cf04e10eae0048e830a4e4bb43508e610e323b540268f6d03a61d8a01fcf19007e3d841d78dd0807f00247418f1909ee00fc02c8f4d1dee149c35087191eda3b54043876924260e1c1e18dfa80b327dc7bc846d05ea0bec239843500b23c641d58e61085a10246e98eab056e0a2c1fa8cba8757016478c83ab07eb0eb46e843ab803601844fb8f7900b20eac7b085270d6e1ad41fa891909c10fd621a846508e613ec1fb43ab80123a0c78c85110cda0eac23a924c80b301642938f61138a27dc02c85350a4e27ec7bc8f610cda3aac21a846d05ea0bec2398e61085a0adc204828b19ae03941fa86a280b310d44fb8f7900123a0c2368473131a3d8427589cb0f9e20544048a031cc210b402c8dd31d55280e4fb898d139627ee6e880091d063de47b084eb0f9e205c9088031026a09440748df51c89272e4c68f61138b0ec46e8498d80361adc35a84fd232d24660128ef71172271476a8445139e0b0c16580d713962634a448229123127de6e892fb1cc23bdc6ed80e71e990fd61fa8e44905714ac35a86b3105619942018395074a1fbc7b049db9daa002474181951ba126ee17e91a692e30d149de493f85ee0ba413b41dd824e0772491c22b04622f32453c01b0a0a04da44cc017254121de05091828eb70c2c7b744a78e0e1fe2251c4831b360dee91c82b480474cf43fe401b80460444251801a86f30d3410c401b80360de41bd83d2883b192c45042b58616544a011c9f7083a043c253875b095a1fec42d82b50046006c44c88a71bde4a2443b489993ee107408784a70eb612b43fd885b23160ad400d837906f6248c44c83391bde041405f93cd141d248e011801b251122668c5837906f624fc19e9471177a126c49144a780360de41bd89ba856b27dc20e810f1132124c011831d003612b44ed87ff147e1c7415a8a3312e20f3c37c845f093a1b4c37785e30c36129c33a49f78906) (ReplayFast.packedGroup 6 0x83c4bd89411222088c6f7830f036a556442f420f8922047431393c910c61e24371811f121a255c0da822309ba083a371c627061e510487a81cb21491666513888f12ea249440689508803062c35d859909be0d1419f84d50cba0d041a187910dc60c5c40f88210b02100440d895b148e24bc11d849910fd1b8e525895d113a260c3718932904325fc2f58940903f226c2f58878903717ac4b286271281203618784990fa306d4a2046a1823a3a0c76a81d11bf5087616290b281ef047c08e80f71d82399c0c68e8681ef047c08e821d01ee39da0c5c0210316007c0908123063e5012310c11f023a18821b3c9830b0225ea0c5c7d110360d9c859831b031622a440688e2831742cc350818b023e04740eb878e8317047c08e818b03a61e3a0c5c11f023a3fbc7bd818b1fcd206e090801f024650123e8c02d0fa247020c8d08f032242a2401d0a121de07447fa47d186361f441b48803101b0d9c18d811f023a203440bc78f102b3eac0c590b8901b047c08e878f004a0064059811f024e06240ca86af1f1d200e08e811f11c6486411689568faf1224a4b878c8fab02ac82247d1823e04743e886a191a2122418d88b106ce043c43788c51bd6124c3a487532316216492291bd116a1a8446747d186ce069a3e7c12102460c7497f923f06051e464ab8a2f0bd628d23b5c8fd100a27aa350c11f003e0094091833f0d421daa3bacee729691dbe195832d12211dae08f8123103d1d9608f81230692034c32582b68ec70ad44b2472f8c0e4652395c3112a511c9e24e94ca8e43048c08e91e48e3725742c089568dab1ed422792b08d77240447185eb12051abe05588e28d531a0c2ab46a38cae4bf2350d581055d1a6632984d28d2304ec0d3468b82d6487a340c2fd0d0104de10c813704251a0618d81bd03d20d04010937b0a0a39748e082f5251119b61cf8fc08ccb199448593b521251996a48909f03363e72310c1a90e7a22a230fc64b2b4d177ea74924e8b7f031c3158335233516263b281048ab70cb411082568a330cc41968ce90a3230422a7c221109d15362dd92888a9710ec255452d80ae1bc2293c6530c9a00fa28cccdd021e32cc241830b0a3214b407e4519869e3374079852d290e319428c8527174514b666e810f0e961ff429a8cd50a5a53f46724535887630b2296d1ed0dee365a293c07f199514660de83211cba144228ac33127f21c8415a4513861a502a283c1bd0a0d14460de91f10a0f084c8df88a703d113de2b9942a89d70c2c46a82b489cb1d2c8c794ee89c30fec6fa83f6878b277c1e244d3893a1bb2261c33108ef0c1c23ac4892a5111ce2da85af007d11b6018818b009e364498841e783ca079c18144658a4a177c01f44318da6117c23386f123820662204c18f2575101619285f9295e47842c6803e80af14ac8f0856700ad0fd62b3852d007d0fce2ec867d0cc1006e00d8e5687e3006c78643c38036392a1c9c01b07250eae00d954a872b006c9cd438f803654fa17cc01b2a990bd600d93928553006c71b42978036425a14ac01b0e550a2600d927084e3006c2a6426d80363a7210ac01b1c1d06b600d8e308333006c3934137803604da0cbc01b1c1505a600d948082a3006ca3c414d803610c202dc01b24f5016600d924280af006c36a403f80361382014c01b005100ee18d84e48043016c01f803b00b2015c21a80210d0a1a4417f82f50426002429c81a905f60abc136814d1d1a1ac43598ef11c123ac414481fd162e2c545878b110902170c9dc414d80120bec17682790d621acc58c8b3116662cbc5968eb106261714099c48109221c6a02cc0590042015c09986b708ee11b4359929507a5016eaaa802080b30084aaa814d00ae008409980590b3a015c010800905f60bb401f869104f210d401d85390d621acc9848151164a2c9c5908491090212ac02d8dfd0ffa2c8c578918f1005054629c93090d221ac435981511d62065c1f88168832f2d345a78b4716920c4c24885c50e2d053601f803b0a7200240d841339ba6112caaa405985fe0bd410c4057807e015c02c803a81334d4c158817c80b314e498440578036016401f81ad023e015c7528507042a00ec0cc800905f60bb413c853902661aa463f81510086018c2398dd308da10b404c802905fe5072099c03f00ae065c97d8e4f01ce36b202bc03f029a006c01d84eb007e06b402b82150d6a1adc08f80590266141c2708533032e3bc476e8405071d04ce00d803b09d600fc0d68057032e016410a811f02aa14e400486b70d6a0bb423686b305f611cc13c81330a06138428685330a9610a435488151a6a2d2c6a48c7f24a612540b98edd260e33042028337052d04ce01f8ee9007e00ec27581ad00ae085476e929b102e48440998de0832f00fc7704059842a06b401d803f04e2053476c80571dba01640cb8eb080af1ad423686b308e6199c42e805680b313ac02c929a84e306b401d803f0a7200240d882a8842b00ec01f8214835b00ec01f81ad042b3b841d88dac835b00ec29c803f001206b413682ed08ca0bec239821504f22c740a88eb107ee016c57b80091cd6074c9b78ee8842b00ec29c803f001206b413685e316921acc5a786b1169a0bb45a38481042a03fc92c8af70ae6134a10ac49123dd06968e18db283330854770417b90ae0d7ca43417190ce))) (q (ReplayFast.packedGroup 6 0xc24084948912a225d45139511124a532411d86ad036a4972129c01f004a24da084c309018a522480f810906b21ed43db874b290e25044b28957041e243210ec0252166006416480b301e6031426d84cd023a0c9c10485930e0a5224084911d207e426c88982590e35083e35681b50b4e0a12104c6b306a247020fdc4250899062e4c484a312e9042608488db122a08bc4954109821223a411488fc8213088411189a6818b031408482c703160b9439040c583f604240c58341067e0d141a184d5003e009426f865d018a241c451893b0412035c08f8253058a100446b4209843e087446b40c589be062c1a2833f09aa19740fd810906820d0c194811f003e009410482c501ae083c062849906ce22bc4678627017a417c0fe81ff28790d9e08f811d06ce189c05e90570312417a1b3c901043e24ba107c11f041e0d9c313889b125e10060ab80bd20b50d9e08f90c320da055c05e8874841f21bc4678627017a41b2104c4df03160d1419f84d50cba07ec1a1811f0412083c129d0f520c60a2c85c420f803e435a104c11d03160b94084812304ee09e426f8345067e135432e81fb0682047c859820f0412240447f88a8841f047c08e892f115e189c86781892149082610f86150142178c76d88d083f704240c5833f05ca048c08e88e703f622d4162827904ee185405085e31db6260a0fdc33f0682244410f811f023a0d9490c410983160d0419f84cd09be0474084820f0d72094c0fd86190412239c4a08911116a087c09390988413094c0c58341068a08244b28599120d082626684df041e1ae40fd861903160d1419f84d50cba094c08483410686047410488db121a24bc45781270c4e42da104c4cd09be1ae430c820910de22a446788b109320c5c3e84209823e055c86090e7043e189c48041fb84a6083c355810903160d041a2834306520d9c104890711c621c446d88f711520c4c11d84990902055c3618401109a216c3d381fb0dc108261b3825303160d041a2820912ca166649d85a911ad0826107831706ce094c084818b0682082448688af124a08ec09391c912d508261b3820902ae087c200c1090316047c862836308024302104c36704a6062c1a1886f041222c2200c36704a6083c084818b06820d141a1832909b6135408f811d0d1e16f439e862110dd0d9e129810903160d0419f811f023a239c4a08911116a087c093909b21320d8c347873c84a7083c35c818b06820cfc1a284db09aa133412988e7131224442de897b06ce164ca36425384a61004107810903160d0419f83450652166424c85ef0cfe238c47b88fd062637bc24093d28cff19fc11189568bdf062c1a088db124a380449542538802083c35c810903160d0419f834506860ca426d84d50bde0b2c2de95270a72166431088db124a24ac24082528b33289c4b28599120d188626d84cd0d72164c24c86210cfe255c38d910e8cff08ec33f46218c4223f42d391190d1e445233fc3130d56136c26a84cd09be06d4ab287b110be21644b58def1cf917be26a84cd09be197430c911b023e430400f80250516035c835420983160ca410444018802083a129c5810d7d083e0c58343041e0d0443a8871021221e419f887b0b5221bc012801f01ae094c111889484a70d0c19f887b068a047c1b090b909aa549c83190f3051643d433f9508841f083c12945a9823e047410f8157024e422a129c18b068a0d0449d890704a6088c51d4253868a0cfc4c480bd004a007c1a180d704a5083e084818b0682083c46d833f0682244448686ad0686007c01280d7017a16a43ab94328b530cfc1a0891104760c3c19487990ef237dc129c36120c5083e24c818b067e083c12985a9128225fc6db89748b53009419f801f0686035c26f834509aa197419485a912b6189c05e836120f116a6356823b2aca55b44804253841e1ab40c5833f0652094ca6d89032b662572129d4db1305083e24c818b023e217c19486e106ca2032084c18b06820cfc1a283430652083c08489031496257444e8983041224ca084c25303160d0419f834506521aac200849302122594483898912760c4c0da823b0ef21d5c922410988021b8c0c58109067e0d044888343003e009406b80bd06c241ea084c2530802124c37184810212199c0c5833f06860ca4089801f004a1e4436f94531bde174c28b85a912ae17bc06b881b10d21f944d292829037047c40d90c5051641ba40dc11f03fe02f4830480d8b3a1b6c10081ff20191e46200825303160cfc432875d0ed63ffc4a0476b90be1bae3a594868803094c0c58341067e0d141a18879114621ec24888751146100443846e386ca062a2ccc3170d56262451d893b047603fc26ec1b524b5100611d83170d560ca40da887f0f4e21343b5425383160d0419f834506860ca447b8a27111e25d4492820912a1083ea6d8108841308ec35695650eae3ffa084c18b067e0d141a183290212241c471890110e2239c47b8627279255a443041098bc610040c582e502120d9436841098802137c0c58345067e135432e8341065215cc084895b148e25fc497830f0d5a08ec0da87a70e92377c4f841098bc60b941298343068a0cfc1a085990652136c26a811f06c61bac1078965131228ec451893b061e08ec1118493036a43d485c90f11d5e0b8c104828b0eba0422107c6ad0922) (q (ReplayFast.packedGroup 6 0x236e24e86430dee0d3c37848d986161ed43db918b0e9612c407280fa91ab41040718fb891730d1c17b824d026d0976183825c8d7f0d2c982446b88d61afa0f3c00903cd229e079902691471bec47841858a6606121cfc3a7073d10261779120809f013c204446582461192397c48b0e5d227618e949c91370cfc4da4895857a2562136c2f104d905661958158911f0c3caac48818d623cea14cc347053121f6199959e90f70b74a7242858d5a0a1212ec32b04b921e6183948e90eb0cd4ab6438f86960e3a438c4f92ac521b600c944684c700241314215857a0852434c24922b5212627c884884d30024134485d864a4aa217fc2c1230d0a261a5828884db0bfc136482d893a149c378482b893a14b618f83450df214b41e748218dee4baa40fd5890f691f961a286fb04351ec671484aa81b3047c06c44758f62048408e92f508e91f46406902b03fa439223ac7b1023a07b43e887b1024204743f2847505ca07a223ac573005a0484091847510371ac4aa944758ef60c14190832710360cb411484751469206e499892502f61e323f2c5730f62048408e81e9064a0c844d887d712851f463d8811f0f26522408847cf869e0c0a3bac30b0ee91ec606288e9003e22a411888fc8317062ca53479191560804a29477b824204740f44037806e2364928476f890e4ffa3b2c4d5099a22023b1c11f023a1d563c78189032a3e8a390c7cf0189188619786208d4308a4350471b892251ca381c3410f9d1b8e18584488d97047c862906f223e1b6c14589108d7f11c41e884288d771ff46e346af8616121c07d46a189321efc6f7459b8b4e36aa21cc53f0ef6514a193c32712850e463a587fd0a690c9e1a9811d12a225741c884390b361fec3fe880723161d2c8c78723230639d405085e30d42252c9f48879056a25941048ee7064d1a863b283dd08964654325887908be1d54216459b8872120c29a894b0eca23ec43c44399282251c1858f6f0f6e463c7098956872325444ad83911282044e089875a8723256c4a8895d08720d4c08e84451e3625941c8894b041230b41938ee70ff910e64a8895d12b610e440f832f09060c2c35084450b3510e6241830b1cea215c42c87e10e4610e47b7894b12821abc20088788d5f0e443b146a189120c2c08e835904de00e49ff87b703aa3b9c35d468b879a10a233fc8af11960cb4a044677845e25cc3fa46219ca2385a2f7c2bb0d15175613c838304ed09ae1a9935a83171ed442d81b6814b124c922401f803e0314052818b04d6240430a89ad12b604441849489143224bca43832d04424c52135c18b0c0e007a0c5c01f2166062c26684df05760b0c30c418b818a42cc00f85e3014a062c185826b059229042ea897e84df4b841ac426ba166007c266811f09be047413781aa831726b447489b105920b0c18a8489128625a46f580ab0476526a052c01f0bc642cc06284cd09be199c0528619057609ac9ad818a8bab4b847b7418b831621f44d88969041212244d089b70b531114a3b418b861616a4104818a8b53227443d92e11179062e0c58f6f0f6e463c8cc8a2114960d0e22284a2843b10fc3158674841303cc10441b789ae514a052c0a5068504263a48dde814b199c00f85e32166031408f8123023a029447489a1088a042415d83491286521c055874d0e8e1c7407680b5056e19dc0d540a581e6199c00f90b3018a02941048351094a09ac36586f1059a0a7c08640a5818a42cc00f80a5291203cc358801902420094091818b05760d2405983030d9606dc47b892512a20884055903e836f08742ea418b92ea11140c540a58cce0a0c30a82cc803f06dc1a1801f014a087400c8025023a522447b895101662494055832d044206d48198e2d207a0d5412a925c814b0d0c00f81b721660aeca4488f7124a39a4110825713c5007e2d486b1068603cc05283232382007ca3787f8814b007c85980c5059a06dc10e80a5068652242eac5ef090630a421c85d48bdf1ff4403874b0e460d64196948712190e461a4811f0246034c1c845d5929623cc48f82212aad16a61a180f3003e42cc0628019004a16a416680b3064e0d2410491c10e06391435086ae8b530d0ca4480a5036e42cc15d876f0b0f0c2c2bdc35902271ef43f094fc814b0d0c0db801f2166047c0898123023a24044368309291228644978483044206d419683550f6a1edc3a5918f230603f4a4380a10152028c03b895b057609fc4bf832314821aac6fc8f630f4e161c2bd81d70baa02922ccd03f223a096484d440189261114129c481095506de00f90b3018a23a408889ad023e048c08e89a1088a042415d83491286521c055874d0e8e1c7407680b503560adc29c81618c3619ca084c483135a11140798969059a51dc4db8209064626c4084835f1bbe2652084c857100a2652052c1612115007e85980c505920b0c08488e9128625a44d0830f0476007c43e948706be522448a81b506660b8c35686ab136e094c4d8401f92d208ec4d0801f004a040419a8493017a035c92287570eb21d743a387a10fd2402c146861b09260c3c0c3811306ce266c4d2843b08a6114407780ed05c65594207802f014a06dc6ee436787ba112c98c410982120d0e0628110843b0c1c18488e2821342cc16482c30212239c47188f70656120c3954109843a42cc12982c90586) (ReplayFast.packedGroup 6 0x28544d1830b07c648b437a8f5f124e0b94178897704522c2c3dd871f13ca156c47c85e10bc61b2430a81f112a6049412e45e189161b5c2b992df138d0f8e4998a2307c618441f182f9126617fc51143e38b3a24cc51182f30df2268c185891f0d9a239c17c83e30bc209344bb878f1edd239e36682f31266288c37c89a3142a247c497830b161650843db85730b1e1df447c89e500fe508a462c22f045208c447c892723a2231a3c7c7bb0e3e24cc51182f30df2268c50a86f71436247c24586d70ae61e3c114892e8f1f239c2e446cd9266288c17986f91346285419288f9045e1b34448832f04ae2792366c93314460c8c4a982f30d9a1be44d183dd0d2a02d4069897709c20caca6480ab0f1d0bce48f849d0de20bcc17284d31266288c359836f06e20f7424586d323c211ec30885ff064e231493349158d661bcc48a82e5024611ec4a0c56923c1247e32b89771266288c24e801913460cac2458941123e0c944a1c8f91b7627924a0c65712ee24cc511849d0032268c195848b07ba194c4f28dbb11f20c9441e805905ea24ee2c786d6907b0eec2c6883c926f043c4484933942a1eac4f2492fa5fa249a46bc4a111ad22061ba83730d5a2202495cef312ed043624f80f702192496245860711de138248fc6e500ad246e1cd91f6878b0dbc1b9847f078a371a48cc4451485241e21d8a0491d31604474488b8876222a475c5e31381239e29e89c691af1c2437848d194121f944d948cf86ea0dcc249935691971bf437b89b88fb312bc3ec87fe918b0fbc8a848bf86ea0dcc25588bf0ff60b6c3d748bf86ea0dcc3d882df26ad0066245801891770af42de489f821e227a45bc157052522d61ba83730d5a12543d748b181ca493a457d1a90aa922a6243872a910312643d7476386de0dcc3b1486f941a25344778a04905b0cc4395482b845e39bc6ef47ab8afe1eaa3d9c30b262a37aa3d5c36f06e618da3c8c91b13b250544754763861a12143b1477b877a03da3b2c2d727051d8e2bf87b31c251c8605a93f28e2f0dd41b9845d0ebe041233fc49727d210fc3ac87e90cfd1c0e19785888e0315cc8ea46ef93521b2e2bf878c8d2f18ac19a80c724d919fe1ba8371017e103a236c31b24e9037e191860901bd0a2e145846c83231c040c8465d888a4d7230cc23106b90ebe1d791590746459a1d7c3af075245422eed18b10b61e422dec245130d16666f5917d233514b61b983750f55149e18380ab255a03e226fc3190e2d136e245839289ab0d1c15f9464899b1ef43f08491090212b223ac5dd10a911ce37d86ee880b15fc48343f58ace517a1d5c5250d0615521cac5010ad200fa00cc0190a590e4e00c882a871f006441643638032239a193c01907e90be600c847285eb006429340578032015a154c01908090a5e00c8392852b00641d5428980320e5210ac019071d082600c82f8835b006417a419980320aa20cbc019052d05a600c829482a30064144414f803208520a6c0190359048e00c8880823f00640cc411d8032065a07bc01902d1036600c8150818b00640a640598032016201fc019007d00a600c8028803f079c0a7401981ee007c00c81870eca031400c811f023a3e6a062c47501ee031400c80d9024503de3b18018818b007c00c818709aa031418e820925fe237c07b4209803e0d8c39041b7832a3ea2090c18f1f3d007e48f801f0032048423a8123845a269a090c01f01b300641158474804b03940748f94803f006408f811d2431006648f8599036e036400f84db09aa048426f8123022203cca44869700320c9440d82090692042c2de865d0d95006634b8599036e036400f8019004a1dec19080b3207e047484d84cd09be186433f83268d2f04442cc870901e6036400f8121024651bc40d459981b2047c08e81a701b2048400f91b3123e04740f48325064e006401280b3023e06ac0db811d0d3a1a5c2cc467f84b244720dbc0d9003e072423a418b8c8638f206cc91f116e03640c588d1118a4d04a4488af065a249433f88a88317247c45b80d929120c2c45788c5065a120c39588b10646082446b84910f6213ac222843b0142233c39788be81b324ac35880d9116e0314390870306520d1445788bb1196235c462847f1cf50366437811f0616036446b81b708ea08840c588ae836f21bc06c88d709320c2c197811f06b61ed442d81b70dc222bc2d388ca81b324ac185886f065e047c497835b0f6a462c48c86f701b2231486288b509620a2c70b911f0c8622fa48cc919125f24bc465491990de23142418493119e0c2c1978918925f08bc23a40d986960362495c8d110de247c45b832f118a4d0449288a92812232a492c30d023a072423a835b1dce1eda48fc121023a4bd40624919888a48ea06cd2470c8a44c406c4621860e188248ac2f308de1bca488c06f006d24362bf8038920f121428944a992aa12a2481c5eb0f2924061908ff291ff02d49a348158902144a3c7c7b9086a4dc23b1c11f023a1e3c3b1881491fb37543e446eda802516c37643f182860fc2153c2a705420c0a47dc11d0052070c02d937d030123de029806f258d23ce30786a691e3005c00980dc91d30c5c11789730d891b5619794f30daa5022288cb2716d62d8c1c8c391290d0bb61a386b505da1442473c3951b39238e19286b1068e06f417e92210a21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc416d81f1001638f4321864501020ecc121848f1339002e02b800f000a0bc4005872701a60dbc1d9c2db135222f44be436f85e21c9c0698057001e001416d82430f56265a121c8bd0ec625ba005c057001e001416d81f10b760204247899d00162802040c057001e0c6435581f109060dd41b993570f5e10ec4268a011c26277202bc2f1094a1acc079836f06e21bdc121848b29f649244a4885d0ace1654281915107a211ec34a83e12669003e00282f105b626cc3ad89850c8a38f451b82db13660c2c2dd8b0b1269002e3378920800b1edc3a581f107de460c05087bd0fc21eec3ed866705e2120c1b783710a6a37ac002800b0c861cbc51b8e3d12be3a3c17c860d13a6234c22185410765002e2f08a09091621ba002c7b70e9607c42418deb0f7a1f8429a83ef22a6463c33384c1097e001425c84b7097a46642f9800b14021d8c3fa8080801712e433384bf03e21ef43f085350bc212dc3db874b090637ac8c791990be620bc41c86350e6e0fbc8c18057001e002c321844b011240840748f8c87df1ef43f087b7231e0b6c0f88535133a1c9c1ee844b124a26cc3778996864f0d2c32b88d685e30b6c08842eb83e20dbc1b8853d0fb20eca16dc2eb05b6015c08788970f56221a175c1f109060dd41b982eb064e0bc400c848d26ad0c9e2f08057021e2292175c5e103e2536c220848b00ae07c400c8393094a222a16dc89f00af07c4241849300ae0bac16d88cf09561aac16f87fb0ffa078c8c5874b016a09ac4d980bf1bd64914504895f130a0c1632b899885b7015c0f882db0d560c1448c805714120bac0f884930e4e234405a84b123161fec6e389f4860b10ec0f842db83e2120c24982da85d7015c0f884930bc2120c52686ab05b714b42df405783e2124c2f0848300ae233c25582db0ff61ff48c5874b01f602841758deb248a259c4c588bf0c2a27044dc42eb82020c1424583930221015e18283dd091610d41f7845d093a11a4a4982eb0da617fc02b84d30d32245202bc057064e10a2175c49d05ca0bac379948b071d11a624e83dd09161ac436791e10c220b94175838f0ada1bca22ec3ef03e2178422e8441949211044ec43c583e215cc1e2445d8bc21fe44b38311060a07c4a6d872f147a4bac4dc80a1064a0cbc224822f12110fbe13585e111960fbc4d786f914910c1631e862103e2241c31e843503e2124c2f0848306ea0dcca6d864708ba1d7c3a9830513724fa450643058c0e122c0f884830dee208412182e5060a03ec05083fd07f6140c23486f10de6159c08f464783e2120c16f89a50c8d193e2f081f1078a160c2b98909064a48da323c6070bc20dbc50686f71042090c78b82e705ca140c91981688c7b18840f884930bc2120c25587fd0e96122c31e948710dd18f60f88483119e0b7c4d24621820217840f8848307de233c16f81e302220bc405f8a0c87df11140f842f189160dbc37c82f11e2e0fbc7a545e183e21244241837506e651fc2dfc7fd095916260f8848f09222832209c5af071d0976323863d007d07c64f2825d13460c2c0f88a2906620d6412e81f11452268c1988487142a1cac4a9841314461fe4383830b0f6a1edc45a874b13fa03ec298c0a10e5d104e0f88a2904ba268c19884870e56254c2bf88c50a25103e03f873a85e70f74abb425d85e6043c44881f114520cf424c86ad06ea0dcc12e87ad0e2e1d2443280b5017a37ac4bb89531eb6266212ec1f11452220449b41f19266288c12e8a1b142a536c4d18821064a23e411786f7091623bc4a981f113fa103c44886211255103e4998a2304ba286c50a94db1346208419288f9045e53ec4f28e8112ed097612e89331446122c2f182f1134616244bb830b081e1fb4391835d06b20cb449388e3142a08bc47c440f8a6222444998a23091609742f182f1134607c44fe843f0d2a02d4185837506e2104c207861b0cd2113c71e859d25fa28544938b0b04520cb43dd87b30e3e254c27b85c88b1324cc511848b04ba178c17889a306560c2c0f889fd06b21ed43f3862b06ea0dc421f80c1082514c60f889fd1266288c245825d0bc60bc433f89a287c74d4417c42f1863e1be4369425d9266288c25080191346097450a82f112a60f8c4998a2306461acc197832d0656224449389771c364bf46ce81c3048a0a7ca21828887c724cc511825d142a0bc44a984a10032268c18581f113fa0f8c4bb867f087e0d6444887b90e8e1c7433d86950a7e02d446380ed057602842de43e383e227f43ad87b90e3a0872063c30b018e125c2c442f19266288c250801913460bc42dd89270452555c179c48713c90bc64998a23094200644d1830b03e227f41788ec311210bc625089331446006412e82f305e20d2c37a861b13ca07c44fe837506e2121c34a843f016a37aca08841285e724cc51184a10032268c1798977065622a44f242f38696193c37a42f184a2199c0f889fd06e225dc315823b2362224471e86610a620b34894425d9266288c25080191346184430a89530bfe0be450a81f113fa097449392fd285e186c3648e79042a25dc195823b23622244a59894284bb24cc51184a10032268c30a89530c2217fc17c830b03e227f458587b50f721e7438e825d0dea186c21f867484bb07c44fe8351069622442df897683e324cc511849d123e0bcc37b86f91436) (ReplayFast.packedGroup 6 0x2f3a4aacbeb0afe2fc24a9cd6301fe35a24a8d3f10aad253607984250832252e1e58e3c929300bc8c9494781a61a52499c49b23d624cc8fb4943a75a0ffa49ad18f12690ebe18e824508da3bf402d80d5075e4e824a0c319240124f687b90d1031e3efa49dc49d248e1bb2219c88b0936174498b829b086524de445849b0ba23d7c2978ecf122924d69fb93e4926747ac8e649318d6e4f02348c49d035e1f9434843f589360c7437c865725860fd228fc49b1ebe40e417c428b8a3e0a2a3e8c19b031e437236dc7d10db524be1be8ca89257110c2228c2e924f140413f492591060c74721836c871f0d141c7492183823afa209c3450825247e14e92c892334b2421480b5086a078a48ac49d0dca10ca127d2451989005e00b813b049d242613481e891fb1ac447e49078cae226a47ec48b25d110de359843691f32dc45b689051625032e52980a5160901d69a780cb021a0ef403a48f789f2530a04fc2f7013e016a477c2490e19239e24e8f5e91a72b3ca7c8cd091a30dac76b48cf88420f344b848cba51647fc297931a918f20043ed83b48fb3127472981af0d2346a43ec4015802a1a4495148c585ee07041588651007d1a46348810c908f47ac42346919d6e1a4245fd1ff0fb1211eac787d9835e1f640d3477f835e069c27f93728323127442391eb0efd06360c890952176063488148b58a02225a353c2970d4d1906320907a914b06f418e919123a9227e53e84ef181103d61a081bd063a475443782350b21026e07a809a912f4e440f6489182723a648d9488ba3d650040be945b1f0d20364068dfc910f44247ec818f21b10fd643781ef07ea1642440ca6114a6241452d486f83de14140f44851890211fc61d483b819a016c15348398476534a3f8c4451a411fb692488c10c9a0be212ec33106562ab2091c941024507ce3e7832507ba4bac0f9825c8fc7112c1ee848b064a181c3979389246d1f6627f85548f9f1bdc4a447cb85e6482a3d7ccf918f2110c1be45098a1207aa3d6c3250916126c7af85af0b6a01643d5c6d726a21c323c8c32509160f7424d864d0ca61b94386883d0f2110b624583dd093610b421484e1073218442ff805905f220f23c8c0590dad07ce38281f309161382302c3250c0a24ea3c7c6b3037a1f3a3bdc1ef03da010402d472589261c923b1c0a1257e1a523afc0d5019a00a2127c24f09a2060a31cd29f01d90ebe32c86510c710996004826480eb034407b805b00e90976ac5825d246d02461d7809084bb163c2c6825c8e77189c43e428d82ae0a32399d40128b625c20dbc1b721211c5e30d9533042d1c56a438c948e1f04e48d981ed0d923a62320c0e3209517e624387b2813b0274109411fa95e047a154c6f7295e0aa42fc81990c825332386c58f0b1a00fa0cbc5e3032e3c8c33a470b8b4e06d4142884c8b130cb42c4464f8fea4a7441d463b8c76193a377c481095a4764402466183761982367c57f0b022f22366c3310656336a34cc67f0ec1001600288f68bcf00142f3467f800a1c2a330c0050fc5193e00287f08c8f00143e5463d800a1c3231dc0050e2918d6002870e8c4306fc14445e1865e0cb454045d5888e14f433c4589865630322b6c3332335159e7018e6d05763ada296c59d2745037677191a701b9134e5ec82371aa113368ec94fc89830b1470144bfa90e324a25ec2451b5d0c0615c8300897346fc0f48507049a079a25bc0b50c3626645fd44698a7e173a22ec7f5233e53ca0fbc7570eb21de43d081f6889315cc13c812503c11106ab59244881b113c22a861528560ff42b993ac82d31bdca57816884870c8c2b986c9048505a6378863b02d10fbe1908139048a17521f0c38304f1056e198822902b50f1609c8ee6813b02741e243d184520cb491e43c580be03721d9c31909be4d842e0934286eb08a41ae437380a6020c1b8c74b231e0dbe00283190912493c07e8e13012600d43994301863609146d7805685e3182437e951a8297052c9d788fc85b712243a4884d004e1e32121c27f024a51f20f8c4cd255502064bc8dc680af1d5c42f8db32866003e30d80b51331002e186822910a1001600781f1088a015c002800f086a0bc400583510d6603cc1ee80810ca6090c521848b25d20eec1de805905ea04341c483f6848700144f982db135e1d8c518408180ae003c21a82f100160d44359800501e60b6c46b8e3d091611ac9744057800a07c4483800f8016001416d81f106ea0dc404089af001e28142478c2d00ae1fec3f3840d0c3628c497e82291261003e00282db010226bc0f884af100e003c391875b1301020612181f101020dbc2478a010616003c180897c86df07c424188be85d70cac395424383e2020417585e10cba08a4117879081030b6c4d482eb131d003e61482f0801717844fc800b0b120b6c2f089b90616001452482f103e230a422283011315002e00580050bc229240f883c5285636dc4b3400b8bc229344fc85e105b626e43b18a3c800b17840028a3d05b6178400289b9061607c4241800f127a08a419684490142002c2c4923c80170b6c2f0800513721cbc0058a4c801f178400282f101e636740078a4d0d62122c30389f90c9e16241ee844b0e5e4ba427080b10ef5015e18581f109060dd41b9935705be48ea007c2db0bc226e4005c76313f1001602b800f000a)) (q (ReplayFast.packedGroup 6 0x43ec571862712c22a9c28e8a96930711fc24884ad0ffa1d2c4c089050102298a4c0cddf14e125fe5458b85092602024bec227110125ee60b94f9151525e654294f9182125de26d800a807b43641e6902322c644247fd8887007924ee37c870d1d8e541249bc4432419236649b893a802f004c00b40c7866a031a00fc505003d20e624188d88ccb0dac3324413882650ea139c311107109961398264823f1bdc08f42f1858e0bc20b4c4a102d111b619f846c92eb13e42af42a1854247f212ec32f04b917be1a385ee89cb0c6427244318dee10c2137c30b04dd220e4418e4292e70cb41958c0a92bf2b2c1a18ace92b70cb41978a8480e701cc0e34519865614624acc481061a255e22287b0923b120c4b248b381564b62428cddf177120de2bf956e902b46642e98585904a1e3403e80790af2161431d47ed857a0c8425e47ad812600122c3c44314f913361868e2887f7110c55f43898afe205214bc4431581095e1908ee7071224d20f9c6570f59002e005811083170f3496441238dca499417a40159bd62a3a005c1231852002c00a8851031607cc12b8296871304e4168425784ae30f424883b2852f31546088491116622f212bd01f121907ce4a58c5a831730a40f9818b04ae0cac605823716e9095e12b8b7908ba30da12bc237121a2dfa0c5c1f3061a0d444288c2900ea095c0c582970656302c6088e1310ae0e241af8deb17e50a5e12b8851052e1cac1c48bf8852f1cac486838917fd095e18682570656302c6098c11099a384a12bc30d0af631441fd8c3883e70d444288c29182a30ec185832b1b7615ec3958b8318ae300c0c5838900e9002e09181f30016095c614829687f32fbc11b8d66852f12042c38491120a12b491c83f884af0a5c005c1f31852048c00a848306161fb412b818b0b3a002c1fc87bd0fc212bc2218bc1046e34a21fcc54f117a2e8a005c32d0cde502400587bd0fc22eec2574257865a15ec41b87b7231e0fe412b8d5e8fdb0c2c19683590f6e1ef43a587e1095e110c6968ddf17891f266b2855b17d90fe611480ff1c26255a0f9c12303e60fe42418c290b0e124425688070e4621aa2c3c58719d222f43de87e1095e110c6a24587865a08a433788150f7a15fc3f084af0a63110c69743fb8afe37e21fcc1f3052f0054241812318520a5c4a58d8c852f08a44828ced23021ef43f084af0886352a0f9c0150906048c1968c2906a23adc03a83fb061a15ec0f9818b0b5e16d42258389052e0fe429882292a862052298c72b18fa3194221839683e71a541a888d7084a1c2492481f30b3a110c6a0800b1a550fee1a8807507f6062c1c4832d06161cac6528c810452110ca6f835a87f71a541a888d7084a1c240f98443088a351a1c4c44b1d1e52141c482f887f348543e44123802a39940918c1918460fe46128491095a1ff48c786cb183d0fe61a8823716ee01d460f83190afe1b2c900885708aa0d7c3f086371bd612bca7e837f17ea10d4a428c20832f39946818d23176e12441fc412387f630a40cb80151cca25d4298812306661c141ee844b1266161c4068d1c8b0f0c64482857f0d96480442b845506be18dc6f5924f06fe247463c45319a46241468d43fb832e062c24f864307ba112c3454197802a3994614819707f6256c2d4812287f7348c68287f1095e1ff48c786cb1a39065e614801506a21a5475b88d7084a1c240cb81f392b2408a00ac01503e60fec614901f0a610fee1fd81f3002a30a480f858706f71244241837a8b0f161c62c43fb802a1fb41fd494b89220dee1bd84ac8fdb0cb4298c30b06b21edc3a5853087f707cc00a832d061615ec241872b0e0e1fe46518905195107ce1fd8c290f9e00540f9830b0fda304c5c08c39065636ea3f6c65d0af60cac5ba822f0a310fee00a87cf18520f74245832d09060c2c39587ed0af6028441b87bd0fc212bc21a844307f6185463f47ed865a0c2c8c186e30af61d2c11494b519c907ce079848b11fa21743c8894a802b00540f98c19184a11fc24884ad0ffa1d2c3f68c1908fe309424884ad0ff6216c6148c0727921f8c61041f383e60054241895f12ea377c098874b1a3a1ff48af495d890612bc3fd87fd10b61d2c883895d1a0a51dc656495d9bbe2e6c9e48bb883e70054614897312ee120c4ae837d086a07ca4aec95d18f125de241812312b611144b0947718f125ce3f1897292eb34144828cfe92e7005425341239966241465c40158f9e005460c8c2129fa1ff43a581230fdb377c5bb41238f9e30844b087ed17e900563e78015024625cc680896118d925ce23f894d095e111468c8131176925363fe874b085b377c6f58b8882471f3c0cb8123095d065e221844519e9048e00a87cf0ffa1ffc3a587470e3a441c2228695016a065c07680a10d620f74245894d07f500561a887cf093e03cc34a8c2900ea394c3f682cd002a048c25787fd0e96521c4b94123864a10d4216848b11fa194c3c8812292e731cc62e8b1b12df089c75447ed86a201d4058835100ea050c19281e903da0bdc2c7827f0d921fb24b5c321126925a6112835c8a6314c48c14967888a259618587b084af54f412b8be692bf2ecc4828bb892bb2414639495b9a32241469046138646184c368495991821a5421290d903fa44222e5c5830b95153e184854e8b97088c2e549578cba) (q (ReplayFast.packedGroup 6 0x2bc023810f0cc611fc1fa868b236a02d424983dd095e1fec24d8847097611c48b491f30db6232c29992d5003a004ca8484c9071615541ff81b1012202cc09c86708d1712bc3fe918f0e9611fc49994f9063625dc49a8c148cc712bc3fe918f08fe2614277caed0d962b9a06bc05f01ad0fd625787fd0e961fec00580af067e491c2f682bf05ce0c74263810f03223c448a1908512a906464c18986808f02bc00586ff008e10d40c8855d1f620fd439988d087eb0f7424e86570d16239a0c8c047015e064217ac44508862b042778cc0832310d400581910dfe1b9424e843507ba1a2a0c8c3dd0dfe0d1447381910dfe0d141b58690808f002c087804681971fec8c580ca829314bc7674047815e1bfc0a486e50b3a011c1ee84af0ffa463c24e847f00160f340c588d905ea207449984bb117e0dac1fa42f5816a1bfc24e855d095e1ff48c7847f05ea12ec46883bb94be1b2c52d42f5895e1ffc3a387fb231611fc44f932d0195052605786ff0016011c47387330aba11fc0a482f5059e3b5a17ac37d14aa53e458c41498cc602bc37f80470016239c399836b068a127437a8889119e10941e9824700ca0eec1de82f50052185c05881488cc702bc37f800b008e239c399855d095e1fec8c588d10195172e2a0853f185d011e005810f008d11e645f841988fe0ce416c84af10021c7c3fe874b29f21d042e589950cc61dfc5d243e58272151445a8890808f002c1ee80af0dfe1274010847f1232233c4c6884b08f2167437284bb008e22fa150c37d1535011e46783dd122a0f2c3728345093a0da41b586910fb20a8402f802b08320f9c1f283e924fa0be441d813d008d22fe25788010e3e1ff43a589810b960df45324479801602bc42586ff07ba2464467802106d611e2331cbc312c22e2a23cc345093a1bd432988e707a60eec17a887108f204f40f64479868a1bd41b483d3117e11e41dd83bd003a198a425c98d0dfe0f7448c88cf068a1274010831b058a24ac4c7849d11ce1bd41e9864d0ca60eec01f86171c2221c44258539095e200438f87fd0e96265c4c0899b0b8e173c1009016933715fc2c18a74932f12bc400871f0ffa1d2c23f833929f20b643a089950b8e08042e749958afe160c5d3498d8dfe0f7448c88cf095e1ff48c7874b068a1274010893306360b14495898d131f0f2c48a82a100be00ac9ed498d893a11fc47386f507a60eec17a861710e2212c4bb94f92582298a4bbcddf16e9246625787fd231e1bfc24e8919125624cc44486e50d1524ce1be8c030d962ffa495c345058a1a4248cc49d126626341e688e691cb172c534481d868a195c473890705724e842da8ece8baf0df453c40af8016536c057439b895e1ff43a5847f130653e43a040af92ee11fc00580af02a7043c87f8435092212b43fd82f3125624141fd40af88fe02bc005810f0bae054c1cd47419bbe2e8a1cdc47f092212ac3fe874b063e2b8c4c0947706fa2a9c1cd8a9682a7124425587fb08e20bcc24586b102a5175e23f810f063e241404b83c9863e11fc543898328ee0df453d8a7907370cfca158615057209141cac2790ae600b40f3409788fe241424884ab0ff6462c3568403245e23fca1988ab07320e6c02983c9076e0e5404b9356879300ac47e4395891611fc25587fd0fba0edc1dd935700b2175c36b83db0ae61d0499083c682a70e6c0158416828f1c340f781ed0382016c0a3803e815f25dc25787fd0e96002c08786b108fe0e540a98ae706fa377ca7c8ca717d633a4a15861513820ae419f80ae872b1ac423f897b12fe0cfc1be8c05285618544e082b9015f15cc2c780af016200b41d74153879225dc1ee848b0016043c24d831f0d6211fc0a987f923c21b4c2b985ff005a23f420b83cb072a1b6c29984bb0ca30df454e44bb867224620a9c977095e200438f800b0ca2167494883cb26e6172c47e802d005620742b9801328560bf425d815311ca2c0a4bacddf175124be21982bf058a20f61be8c6a8ca3002c18f8977021e0f2425787ff0e3a200438f847f06d60d944c7849306720b643288671107a15cc3bf88f981022fba41ec48b0dae50ac2f1892f0a7a19ea338c081178d194623f833905b253e41b584af0ffe1c74400871f07ba122c24d86b1107a0bf420b89190ce215cc2c7897511f214cc01f8651198a1dfc67548f988fe06bc76b8b4f0efe23e2338c61b09160c7c36b942b0bc624bc338853d1329263e25787fd0e960f742458987131e0bf41be8013153a50ac30a91a30e1e3aec00f8278932b0dac6a4853f06fa2d3c3878c82931f12bc3fe874b07ba122c4c382fd06fa23f454e83bd0c2a468c0578873816200a23bfc53d25be08042e343c992ee0f74245800b021e0c7c23f887307922b9c1be94f9194e1dfc674487389160c7c4bd837d180a1dfe30a824505724f521e4c97707ba122c358800b0efe0f2401e86da8eff1ac424583dd095e200438f836b079221cc2ce929107961dfc2e5937311fa3f2c17e8b0290e721cc89743c9893626341e4839b005611ea439c8731f6640424c6d1cd23ed262e25787fb10b6462c542897906fa50cc6d9800f17fd262605a84e8930f377c53b447190b6462c24d9471286611c46d948ff892212b43fd918b093651c4917943308e311c447f4985930a2a1ca3b896114f6147453c4985920a) (ReplayFast.packedGroup 6 0x463ca1994531b6602ec05b8517102906eea608319046e1114355847f09261004a7c87fb0ffa1d2c8c7882501f646643c680790782028405185e30bca15e49ab87a907b627040dd871317520cf43d34371844e11a20ecc33302ae0762091c49d068a1bc4329864d0726119c91a81230e1a0704492416199d605845f7436f9bbe01fc991418b815602d496c41618bee4912039c48b11fa24c4039403d9bd62e32005c483007a002c087816114fe124c61b818b187a1f9461c844529f212ac60587fd298a463c61d80ff0f822de45fc831d103a0ae41f2418b807a002c087816114fe0cf46138443122e12bc0f194f90c361ff405a8c0b0e962664a438bf882c3120c1d7800b021e126c01e8161159e062c00c8acc8317058401e800b021e0ebc567803d0016043c3f28acb088a2b2455d853d29fa1ff43ff918f0e8e1c743e080ff152229ac0c580ed01de19ec050806b0bc6295c16287f28317043c3f28acb093602d433c861b031625c20b0c3af001600f40b087e50a62002c0b087e509260ebc087803d236a234c05a833f0582192c9d08913191d058601e8937001600f41d7839b092653e48da836f075e002c24d803d02c2334400c8cce82c3002c01e83af071602d40b08657298a0dc20b0cd2f0a7a12ac3ff871d016a36dc647816113310e2e6b391e3248e33321b7c49309561ff48da8783010a020c8c780ff0e9600f41de838b12da0dba1c5d18f0f8203fc3a580b5075e00f4005838b0cae26644a2836e877b03fc01e89ef06dd0e6e2498d630fca357c22284ab29f246d43fe8ccb016a463ca628657073635821d7c4830016043c01e83af120a2b221d7c03d00160ebc48283bd29b635821dec905067612446af844528ee26f48da8ccb0c3602d44cc8db719110ebe005803d075e241419d84910d5a37f448b84ad0e4a081c30d87fb0fc2462c7ff9433199602d419f82c113323c44644823906260b8a1d7c9050676357c2229477080226f48da8ccb0ffa186c05a918f073726643e08c888717463c3e08547191d0dc666789991b6e32321b3cdeb17f10bd63ef93d685e7315c4028b80850f0ef41f3424f85420c64709815395c6258454b40afa90e2ffa029c47f05ea04043658978807b002c029803d02a600f400580af00a612bc08787fd231e2a243658a84807b002c01e80530fca093c143844318610a1e21a847f09261f2a127c47f092612b43fe918f001602bc01e80530fca093c62a86cb18b5093e23f800b015e014c12782f508fe124c25687fd231e0404365898a849f11fc24984ad0ff6216c6d9861b231650cc05a800b015e014c4cc847f092612b43fe918f0202262c365806482a7043c2c34095867e0b04a9182e71e21014e005803d0fca11fc0298153012a241408783fa82a710d423f8493067212b43fd918b020a02d40a9849b2566192c2498443049d054e24984ad05e61fea04ac10f08862b0a029c00b007a02bc25787fd00a602548c787e5021e13ba04ac03d001602541638053095e02bc23f89050ffa0c6c0878ae5126a260a04ac053001600f405787e5021e0e2a029c367001600f43f280af00a60b1c18d84af0ffa11fc04a8153052d025618d847f120a040425787fd08fe53e41cd893519cd014e23f805329f220f2029c47f06721c948da8053095e1ff48c7874b120a43ec9dc83710b56046c1438095102a339a1b3c00b015e00f408784af0ffa1d2c3f2802106ce0e2c32582c1067e4e8406682450636043c3f281911df20bf444b8143075d0e2e25787fd231e11fc1c583e995da2a74a958ae6871724141be8a9686cf00f4325847f236a02d41b34371895e1fec35689052772081c3d3831906fa3292179c43505e50bd6a7c8c14852f53e4676415388fe1d2c49a94f912e9032e222829681331744238406586fa300a023d18f18b6316440287c1170a24d4602403d88fe002c023810f013200f421a815305ea0f7424e9235016a0f34215403d86e2002c1a28047093a1bc430d92350b3a0e2c04c86ed095e200438f87fd231e1d2c2ae810f015e11fc23c836d059e032c1e6803d0776127491a859d021e104c2549215028a02444728980807b0f342ae8021236a02d41e5803d00ca00ac97483e707d20244a7c92251656089c65f40cb895e1ffc38e88010e3e11fc06589790b9619e42e3857f18ad0dc604c838b0016011c08780af08fe198c1b891b5016a126c44586db22d2062a1b8c4af0ffa463c3a587fb10b6462c23f866312f653e44558db328a650cc609890f182a014c28b861d016e161204cc00b08fe011c9238153095e1ff48c7874b0716043c057851d0cc624cc19c91b50e4a02d404280830936026420c880d1bbe0df46558ca712c60dc220cc5d1123d026605a833f06da4cdc05a851d067e0db41738099003a004c05983f58c823efa1c5c00b008e043c23f838b086a054c24e9235248e0bd41e687208717002c1c5849d008e48d42ce834507ea12bc3fe918f015e043c23c836d058a24cc087849d246a167425787fd079a104c20c82a1117e04f4773441988fe106409e88f703da140c04894f906fa317a23cc4af0ffa463c18d831d08f224ca1c5c04707ea002c057810f07ba198c1c582c508fe02bc25787fd231e24cc8da80b5008e002c25d861b22d243ec36d94f9125d12ee24d84bb031647ac36d438b8016)))) (q (q (ReplayFast.packedGroup 6 0x2a422c3cdeb1915151e5e785a9173910ae3fe87fb057256242a38acc8467124434085f102272a446db8aca812f0d3461481bd00ea0c948fa9398811b023400594690226023404b800b0d2a02d40878c2901e6505497e8d970c3647e4a3581b302aa08cc184948d08560c246728583045e0dba119c587088a12bc3fd87ff0f3a1d1c14980ed014208ca2c3cba506165232215c65d0af610761178518846725841ee848b170e10dca1586150ad216540d8c50323cd044e046809700161a5405a849f021e30a423f81b10226072497e85bb0c36109c1e9946b076e05541198445095e1fec3fe879d0e960a4c5cd423383923464883858300fe4efa0d8c00b28d2023209fcc730d9631da089c0970016043c046941525fa2ecc5da861b175653f429e87ff0e3a19ca069c0d30839024609f81b0811b002c04b8113012202341a692f7185216fc11983f78d62127c07983dd0896122c303847b09c20fdca7082f58a065582119c2331bbe08dc3a58d8d19da1edc215423392aa2ea4a4c8bf081230d3497b80d1185211fc0de91f104264e342ce91b3002e4d0c0484017985203cc00b4091985206f41a692f701a24e348f8810f0e0a16cc03a813b03da164427c92070a0602446a587751989044e00580970226043c23f82331a3a2ee44288583010201fc17a874e8467002c04b808d0226043c24882330b0e065a2dbc6092885161e23f810f1852124425687fd0e962e6c1d0859d021e10b41a6947b021a02c4397423388fe12b43fe918f0dde1b2c5d94113869a4bdc068810f185206f48f8938d0b3a46cc614847f0b0e1eba046c09700160d3497b80d1021e30a4080808d0226002c04b834d1852043c97b80d1037a47c4109938d0a5e46cc1668232802f0c9440d81e9002e01d2119c075027607b438c81b0811b11fc2db870703ea07240de938d030e46cc16690f7203608cc046878a8b7f0c2c2df458789220e84256892918b9044e23f81130612172c2c38ceb00fe17de19593fe8b970c242dfc47f0922539a089c94b17de044c5d445b792ba11143f8871b220d16ae248833112ad161e222857b095e0cac3fe874b12e914c6195857a819703fc42b87e1019612ba26dc0a1284d12ee162949c89530dacac44479868e49d209bc86f026d025e04b811088d30c2c41c94a688cf0d3c24e942f0de219342db81bd064a1c340f7442b865653ca209ca5d12c22952125c24b028d0f3e1169518817737ac6ef8b96812f025c3f280bb00160f3c20994db15d9104e1e783db8922536c0b08dc70d021ff43758a9a879f1f941e7849329b611fc0408dc717e21ff4340874b1bd632aa1e7d4db09260d041e7918b2a6e491417b81bd07f60f6a1e7c49307f104b6116812c854f1fec3fe918b0e9649144ba40978176002c04b834108fe0a9c1e784130856111423394fd0ffa1ffc3a5871d130e377c1de849d0df21b0437882c50c36501c5284467a87e2b9a215d43f15d5104e5748a750832377a1e7c2a7082610ac22294fd0ffe1c741e786810ca110ae26d8aea88270a9c20944198e961ff4a7e4413a82a2bb2153c47f09220a9c1f48297088a51dc0408a6687d3124423f83e9088a51dc6db868115190fa623f8aa9153e0e82153c49108fe048c0b08297088a12ac3fd87fd0ffe216c3a5871d1bbe26041de82b9054e05ac38b85ee854f09142228a510a7e19ec2f1848b1d110a5e0408a7282c3020453a41238d02238c54d8db715d1025e24980bb00160d0423f809702460a9c14b8161088a36dca7c84ab0ffa1ffc3a5871d1bbe25d43a08b87093a1be436082c50de22bcc30d940682c3124c26d8160852f124c23f8297088a53e41edc081174d0a9e249847f054e1ac4a6288f9088a12ac3fe87ff0e961c746ef83af17d6091415c83db08da00ac06a941a87b70ae412294c5063e070c0e283db1b4e17bc06a80cd0cb221b401443db857209142228341160614fc339867b0c36178c90f89991d32510c0bb80cd11f50a9e249847f08260a5c22284ab0ffa1d2c6ef8bf1172e1acc4738305120e0c6c02f821100560a9a14bc08117d9048e249800b08fe0f6c14b8123088a12ac3ff871d079e1a041c943cf8682127437c83cf0de216dc30d864d1275048e23f83e91bd612cc6758c670df2048a1f4c49307d10a5e00583db08fe505414b84451b1d104e249948707d31d2c35d43db8d02238c24986a31b1e36dc655409789260d0423f83db0ff61ff48c5885b2a6e1d2c92294331b660ba40de8deb1bbe02d430d83e913322e8c5d3809717490fa65c98b95172e025e222809687b7124c6e343bd9bd6377c53240bb8176002c3f286b9046e0f6c1de8a7714e212444cd84de877b0f6c3f286b90d020ef424883e902f62a721edc319046e1f941a0849324020f6c5f583f92a6e495c17b8ba307f70b0478843f988fe482a1edc493077b11fc18e91c50b7d0ebe6f58ddf17310e6e05e833511650e4e3fd87fd23161d2c92280f59bd631aa05dc00b017603d4a0a81db888a08dc1c58a7103b61b2a1c5d4c1063208dc222847f09261004a7c92010ffa2e4c2a38ba281eb505411b81bb092629ca05dc00b03ea100c07a8445095e1ff43a5918f1a86209436580bb22e903d607a83f9092206ee11b831924022f9a07ac6b901e902eea608237080206ec3fd87fd173223848c5885b0e96) (q (ReplayFast.packedGroup 6 0x11fc248843b09561ff43a58deb1bbe0d248c780f300b624143658bf518462ddc190824510364d3c0df82890247129c15e85b680b711fc24884ab0ffa1d2c6ef83490ff6216c0798c1f18e62ecc8c48321048a34649a782bd0192033c6d78d1b10361824a21805a812b124423f8d091b8e241404087fd18362ebc8c7834d0d9647c4686859d11c60e846574059892211fc08780950876151c25587fb0ffa216c3a5918f1b4601645538ddf120a1b2c5338a7b07b60fa202cc33f08fe124421d84ab0ffa463c3a587fb10b6151c6f583f90d960f241ed8123052e05841de93f90fee0c7c15c82d50b3a16e407d82190142071402c940c879311fc248843b09561ff48c785470ff6216c3a58deb07f21b2c4828a892a4a0f221fcc74b13022a5c18e868105722a1449a918915ca54945714095821e124423f80950c9a11141fc8dc7120a02043fd87fd2316463c1fd86cb0dda2bec9228b9e87f72a0435d84b287f32b4c34884b2812b043c248847f07f2371c04087fd012a29b43a586810b5102563fd87fd095256242f8874b012a15321fcc49108fe0fe46e389050ff61ff4540918b0e9648bca198deb096d0fe619f84910d5a11fc5698c41067a1bac9a486911aea0fe418c918b10b60fec45586efa8a608e4a4f46eb892212ac8da90fb0ffa02d430d874b133212fa06ed39501b91afe6558c5b0d022fc2259c47f09661afa326c47f0c9a1ae43758ad315462414a3b8a810ddb0f6c56a46eb88fe12ac3fd885b29f2514c66a859d120a02046069289173d193623f84ab0ffa463c35f94f90c991afe66c894119a91aeea6d8c428d23536c9a446719aea08dc5eb464d95a619063658ad68c3f1b2c55545a99bd62a4a2a6c47f1bd6377c8048bd9171e51dc15c8b9e8a8f0cf44d245378ffa1d2c3fd918b248a50cc4588cd889cb1394575452d9afa08dc5ee44d389a635e2272cc591af611a619c89a484672ac456b823315250dee55b8ae904662a6216dc74b0e2a342c6bc8233857225aa05bc7b505b64e0204bc33106563342046c32b065e2a8201bce6529f232b2005c00b04660d3497b8097006e023405b837b08d21f8c1fb4469985211a4272852d065651a4668452d890651a46b4940917a51396a348d6288d30d3497b80d1016a30a40de8213271a05548d994690a6d0dee1bd8096818b0c2c2418493065e11a43d84097806e002c04680b7012e236c68284e5155e0d3461492f701a203141fb44e591b6120c24d84e511c612cc65644e59a0a120c5d6831507ba112c3978dcb014233ba04bc0b7011a002c04b834d18524bdc06884e51a0633fc24880c51c022eb204bc0b7011a340c01b800b155e025c272cd971a0910766f58c6c812f124c2418097095903166568337092206f48f8938d0b3a46cc370876b18d9025e22583dd0ff61ff46e5845f09c900de04680b7046630a401b8097018a0c2c17a87bd0fc224dc25742f59ede10745ce40c58d62127c0798d01088a120c1ee848b08f61f1c2458bad062a37ac07d8c6d01421854a1582f507fd025e0058233012e00de119800b011a02dc384852d006e365c062441d86b210741ae40c59a0a358c6b4867717a500de1a692f701a202d461481c9037a47c4109938d02aa061c8d982cd1fee406c03785371182193406284e3027a00dc85345379a0a334443c8c8e8a5b120c119800b069a30a404680b7092214dc185852d056a0d0c3db8d5f179e35948c780fe8a5b14b48f845379a0216a46564429890653e2182c95f155d08ce08880b7821e02da065c5ef15f102de04680b70fca032c56787e50906124c25684930ff61ff48c5874b248a521c6688c8f2a4a0b0418d82451b5e35a2065c08d001602dc24180cb159208cc550848309220d0425683a10ff61ff42ce918b0e96463c8f886410b961fd444986fd159908ce564849b0922192c30f8a5707ba112c2148abb071a12b4221806b0a82231a065c00b011a02dc0658233067a120c2488341095a23fc57d8dfd0ff61ff42ce918b231e085c922864108c21fd44298cce8467120c24882c12b12482a065c0b709061244005808d01961d243fd94870956322434082c729b62f346b0924f05b603a47d540cb8682462ca9b924505ee0fec66540b7801602dc046823315922b3c8f686f90a9a2b340658a6a8467023405b800b060a11140468483092612ac3fe918f29f2002c29b823311a647b437c854d199e1fd45ce42338466151a29bc4450906124c25587fd29f214dc66543059ace2b2c8f6854d09260c12331c40123b203fa182cd671abe478c7008bce84671a0428e874b09060c1437c823317a50c1628e82b906361bfc47383050d7e03540158ff28a8f463c4b08c8f298a32343fa8d43171914de6b18671298a0c6c15c8245085736bc6b040b78016023424880b71596044ca7e84830ffa198c29b874b08560b665358233862a1a4205bc1f5067a08cc35d8445077e12bc4b687fd09061d2c57d81e305b2151ca1b80b70dd51aee6668483096508ce0fa86bb088a12bc3fd87fd23165624119874b286622ac15c80b712c225145c68483286e1bae03d80048d770cf42418937245e078c1be861b016a2664645469181f61a2e0508615138119c64b08c888cc72b2c2d48aa08a6f124411986810e921fec29b85868c8329ac9228b9c8c3b521c63045cb9bd6) (ReplayFast.packedGroup 6 0x2c52119c0fd0572011c005825d0a3a1b0408782331b8e124c1d7423384a211fc00587fd231e0f6c16d8445081a46d4119440d80161ff416d8445008e0d2c05a93a10c361ff48c783db0ffe1c74190893505b635d433a81230bc622445b043db98821b2c62240fd81fa0ef6a0a804681fb011c00580fd077a11fc247843b09561ff48c7874b01fa043c1ed94fb027d0f6e07e843b08fe123c25587fd231e1ffc087871d0e9604fc20683db18e9103623f848f087624b21edc3db0bc618442ff86750c3608221edc32509161b5c1e0c58f0b1a0a549a88214827f11fc6f5813e877b11fc0878c6f013e1d4c42c813729f60df6686952b1a1104de2fd837c81fb11fc07e815304ba04da0a9c48f087612ac3ff87470ffa1d2c00a8469043202ac5fa4137826e054a127cdeb152d054e23f848f087612ac3fe874b077a0c748c785d7049e054c37c86c10bda104c113853f22124e5c88643bd9bd62a6209bc47f091e10ec25587ff0e8e11a410c83bd08fe123c21d84ab0ffe11a438e87fd231e0d2c09b8932877b02ac60040fd81fa371c2468493156253c41d7d4fd15a9097618e825c81fb11fc3fe87ff0e961c7404f80fd290e2a4a07ec31d01fa097637d952281fb124c1a58715088a03f409bc6f90942054437884c9098a186c49d40fd88fe12fc4a080f59bd6325a04fcdeb18dd01663ff871d10021c7c29f85cd102619ca023c3bd00b2002c023809f061603d429a87fd100e1d2c3918f6f12e903d63668dbb17b9027e1de80590016011c07a847f091e10ec25587fd0e960d4c1d791830142027c02c847f091e10ec25587fd0e960ef46ef918f17e220dc5f540f588fe2f74296807f1bbe1d3c3ef80f50102115427b83c681eb11fc64c9557045e35da023c47f008e03d407e848f08760c841e089650652407c12e81bd01e650ac72e813687830c2c25587fd06421ec4195901f238a33b207ec47f01ea336c1858f6f0f6e1ef43a587dd231e1f848c180a1078203f46be43c19b8e0b7e2578435081903f641b8d7681eb03f4247843b09561ff43a58965065603d207ec6cd0b51011e23f85110b6e123c21d84ab0ffa1d2c1ed8046813f0bc4253404788fe123c21d84ab0ff6462c9f485f10ffa091419080470b7e01241228c5b0b7a2c5a023c47f091e10ec25587fd0ff6462c9f485f1048a0c84300804918b6011c15e8dae80930c840de8819114d011e190847f091e10ec25587fd0ff6462c9f485f1100e1c8c300830b0e9603f417e835905be0ca48c180a301421ffc38e918f18b624e40238c591cea1b1477385e50782050c1349357037e0f54144809f00921614314853b0ce5180657691c5151517c619689648b7f09145768a610b7b0aec6d745b7848a031456c85b7188e0bb445345b7818a2b64185832d0b6e35f404a857b1af50256122834901e6206c0df83211dfa02522dbc32d06160914190857b1af60af43078daf1bca1edc4b48b628a2316dc2de85b708fe123c21d84ab0ffa1d2c2df88070e4654c42888619290e329a2dfd487180916f623f8c99188e37ac3a988e310b235f4a958d768b6f11fc19685a9091e10ec4b245a98e5632622a6cb7f106e2e0a277c2f705d209ea272c75b173d12de15e8e88885b08840da824287f72dec11b8c4487f30b24304889087d31d6c60643db86a6129c43b82f0879325a430c8c40877b16fc02c43a18c4238121c9c3070456049ca3e82e104b50bc630488ba854f18c43f542978c2a16f210cc43b2a1d077690b87fa832f05ac38b95a6832308b40ee405b8c6a1ce202cc00b00b2016ca3a8d0f1a3a044429a843b010203cc3fe87ff12262ee48c7874718f21b2c1908d23032232e406084a7032e0d340de8e5d23e2084c297870d246d065e3048c251972065c4488b4102ae089c10c9439217108661139062832f0b240778b4100d633e20c8c6b1064203cc1a482451c363bf40df84a7012b0af43048ef92886047414493a080b7002c23f810f27de016c21d84ab0ffa1d2c0c88095032e1a041538986832f1ff43a58deb07262a7204ac10f01b611fc9f7805b087612ac3fe918f0e9625ec04a84690ca2261c2778aad0182065c17886fd027225f48374197887625ec2348aad0182197c272862b21120dac83c419188fe4fbc02d843b09561ff43a58deb1bbe463c0c881f5032e1b2c35f831f11c60ebc10c8986832f329c3408bea832311fc9f7805b087612ac3fe874b032e25fc2348190832f11fc9f7805b087612ac3fe918f012a1b2c3a58deb1bbe0c740cb8a8b180a1afc10cc9a505720b5407d80a10c2a50320cbc47f012a4fbc21d84ab0ffa463c234865109de0ae4122851d2a4a2bac09192a71101048e113853f21d649ac876409595ce11a462a405ba7de11fc56c8d771b8e02043fd87fd17ba462c3a5918f248a37ac3658cdb193235f419f868105720914a928c4709ca0ce422281e3016a20cc15885330cb613243008de516c6155c113927880b311fc005849100b204440798095087612ac3fd87fd10b61d2c8c78da300b62e6c6598deb120a1b2c62e8c07196e0d340de934f0d62037202dc34908fe124421d84ab0ffa463c3a587fb10b603cc6ef8deb00b608643658297032e10b43588323048a386c0e1812306c50a5e8f888e30b3a31dc3fb814f1a3d08666398bb30642238c8e28d1a80b7))) (q (ReplayFast.packedGroup 6 0x1ef48c787e1106e4d2425740a5a82a03d419084a10bc202941a5824502f622543b882bd0c8a017c77c86f525260be42fe940c82f7091419083530e1205440a28e4108261eda07ac0f50f6e0a341ed817b17f50a36196866f2992324a032c30b07a2019212bc0f312020af42068e9884670c8470d4219900e1c8c3fe874b061637ac7b78c6882a7183c408413f89560cb426640f588fe1d2c8c784bf106e03d2091c0c51501027e060856c80b30ae49aa4015802a011c005809f027e0864091847f091e10ec25587fd0e96377c0a9832308fe123c21d84ab0ffe1d1c3fe87dd0e961fec3f388210c2a122ca1591070ae601645cd80c11d6618ac050841108b20f544a14059976650ac30a8323094a0d4435982451c3615ac2ca850504f20ebc15d81c315ea01645bb415388fe123c21d84ab0ffa1d2c6ef848f2672054a091c47f175e048c6ef4219827e04420a9cbb724022eca09fc10f008e027c00a813f2532054a0edc58b2939054e023800b098e0d140a981618df6224a0a9c47f0876123c25587fd0e961fec8c58161017e385c0a980db0e822654226907c82a7054c23f843b091e12ac3fe874b01ba377c10c415388fe11a421d848f09561ff48c7874b05e60e2c0a9416182c2076c0dd421988fe269416a843b091e12ac3ff871d0ffa1d2c10c920117da2c0407d853f014223ac33d421997d20e2c5f341539bbe2e0a09fc09f002a011c94c80470016029425094f1027e2b5c0ed8ad4827f124c0408bdb07162f6206fcddf14d903760b5946a813f005423f800b01ba043c06f847f013e2ebc091c74f0e9601fc3ef87fd1a12371c07ec58327ad037606e811081bf123c21d894d0955037600a8047096611fc005804701ba10ec24784ab0ffa463c3a580bb817637ac0b2878c81bb12cc23f81230ce2124c6e387fd0e96463c36580ba80a70ccc146401581be005402980470016044407e869506a203cc359813f037a037209fc35102a63adc09f81390592069a0a9c3210d661bdc30488ad295e1634218413f9d6e11fc09f848f087612ac3fe87ff231e1d1c119821901de054c76b868921d6063c8634219967e1b2c59d415382a62304346888682a71a7c34e8fa7294903f6023811106a203cc359800b01fa04de0de80dd0d2903f600585fb008e04442528351064211fc75b81370432123c25587ff0e8e03f409c823301da02842b391a904ae248406c815320a5095e1a884a5235238f492483f3099e396c232827e846702d434a40fd88fe123c25587ff0e3a1d1c3fd879d05a208cc06080fd160e2cf41998eb3043a4e0c05085e31c0d03f607680a101f908ce6598c07196a016459442198bf612941a883211836342468594fd00b21ffc59b874702721a5405a80ed0142159c30a942b2352054e477827e826f04440238eb7001617ec23f8709118249242678e5b0a5600fc2c885d90d2a02d409f848f09561ff43ff8747026e04e48d09052826f0b4449e8136827f34241198d0c826f095c59f40fd9dae46a44a84053821e011ca0a80472532002c06d847f01fa10ec24784ab0ffe1d1c3fe918f008e0d141908053026e030409f906f06da0b1407791330776063c830413f81fa11fc21d848f09561ff48c78053026e030400580db0ffe1d1c1b5815301b604fc1dd4153a0e249ac701413f81de418c838819b24d641ca09bc61f154d03f6087804700164a64052c0fd15a62b5c2bf86cb09be215c22a835f0fc218dc92794fd095e0dfc0508ad5086a520a00ac0df008e002c10c847f014a054c247843b037a0d3c25587fd0e96463c09b94f9002a03cc34a8213027e017c98e881a82a711fc052848f087612ac3fe874b231e04fc0a982a18dee56320a9c47f091e10ec25587fd0e9604dc3ff871d02a6129475b8351059a521c6398c7517ea18ac02c86731e822c6a09bd48718b9029623f8c6f195e027c09b87490ea6462c42c80a515620d440b4837c84330ef406f847f0016011c16d843b091e12ac3ff87470ffa1d2c15086f9021e036c10c84c9018241fca6d844c899337ac54642a18016011c16d8053021e0a82262d48719490a8623f843b091e12ac3fe918f0e96093c36582a080a711fc21d848f09561ff48c7846900a5086621d846929f208640558bf285b70b6c259c4a100310b6e07e810f02472b4c549817b0c8103f624984b281bf011c35980fd048a037c34088a70221037e09180fd008e002c16d80de8783386c20681bf075d0dee122834b05760dea1d7c2450c2a0ebc13f42db808e0b6c30a83c128550b6e23f843b091e12ac3fe918f06421acc16d8e1b081a06fc253c245075e09dc13f92310c06185c17c4413a31e1d2c73942db88fe0b6c3658c1f08d22ad21d7c0b1075d103635983211c3606fc0a183af85121a5216dcc2308d22ae206fc24506420d2c60d8d090466343406f85fb1a1612bc08880f3094a3bf416d8059166e0dee6f280d90caa05cc90f42db86960aec02c8b3684671b2c18c857f10ae48041af87e108aa493ca7e84af0c6e0284685843506fe520a091c0fd04660ae4023825d0a3a1b0408782db08fe10ec24784ab0ffa463c122832104a2002c49a837b15122b9409183bb0272379430b889685b711fc21d848f09561ffc38e87fd134a11a416a874b05720914190893501f6314c62b80a1138209dc2f18139289e) (q (ReplayFast.packedGroup 6 0x1072011c1e705e202842418547008e008c55741e78906151c557882d152106160078065002a002c38387f90906011c0c291db0839078e00780650d6200540058cfb09060cc406283430e562b146a88c8501e60d240eec323048a386c15e813c82a70ae41228e1b027b50ac30a856b04f2079c904413389161854744400f821e019400a800b001e04cc00a843b092204f4228815303762a820a9d4db03c504f62a3804703ba2a82099cac5198e0efc099400f80ca0054007813d0906151c02387fb0ffa216c3a589ab0b9629fc34082d8827b095c564400f802a12440058483158a003c099d4db1aa10196241800b002a04cc13280470ff6216c6d188070e461ff48c7874b08760a5c09e8065195a07c4665413d9ac2340c6f5918306860cc4a798619191a02846b28bd102a62d62032d18f0e9603cc03289ab01fe07c420e8c19175a09148d383210012104a032ccff06160d0c261813d1cea357c6448bcd0bc6019214bc10f026509966a78d530922043c1d98cfa84af264421d918b139907c619881f12ade17049dc4133890600540998547008e2b2456687fb0ffa216c3a5918f1b4626ac2e587f5154229fc5358681064203f418241338906124400a800b1aa62b146a780c519f6003c6a881330e3637ac9278c850142233429b84ac82670c6426581330b4e1b3ca638c3283c746349928ccc8377368c06082a6830b061421d80470f8a201c31287232a5e322a0c2cc851aa20c1c2d5416997a2153c61d4147852e333209fc1d506b904f619884912476366c09987fd0e96009a091c10f19f503f615e84bc801f0cf422294771b6e26f40f18cc7001e321206fc74709d103268d083fe8177488c3b88149112902be05594e88103124c1cd4065864203cc1a482bd048a5034a2182791dfa3be4132811d0741011e247854a802b02bc0328015008e11fc005830b01021bdc8f68ef30176123c29a87fd100e1d2c3918ddf1ede2e8c1e88b74817716243958dbb0ff22e3a040c015061602bc032804708fe002c040848f087614d43fd87fd100e1f9c3a587231bbe37ac3578f6f014221ac25089e70176367497e85bb016a186c20a838d07a651ac226818508c502ee4bb8b7316fe0c8c30c861515de029615d940c81030c2c23f80bb0d2a02940648ddf00fe1d3c3a6874b0fbe1d1c38e87b70ffa3dbc06f812301fa0202091d2fd0c3602d46b9934919aa19e406e82ab053e03bc1ae853924c62d7a06fd4fd188503265ec8b7b25fa15ec195946b05562e7a052c0a50ab62f5a05dc0c501be106456a40af815e019400a830b06a6011c23f800b0192123c21d85350ffa201c3a5918f0e46377c3578f6f014202ec09e81231c562e8c9008ba6827b3dbc23f832d12d248ec114874115fe191430793510c1a0822064c30b06a611fc33880c907f638ac09e87b71ede139411b8cd8827b1d2c8c78ddf106e2f6a064c32d0ab608a41c48bda815f019400a804700160d4c057848f0a6a1ff43a5918f1bbe03246c9812388fe1532064c30b08fe0cb44ab81bb0f9102be1a9830b09a60b6c6c983fa80cb0054023800b00ca0a8423f8123091e02bc4f3813f282a11fc21d848f0956201c39186190ffe1c743fe874b064a0c2c3578f6f014203241278b050c2a13ca064cdeb282a0c946008bf30d2a033c0648bf70a7a19cc33d861b0bc638f49a885b5028d02be091847f0876123c25587fb23164fa440387230ffa1d2c09e80f306a250540b48257015d05a621d848f0956201c391830b065a53244b489571ede2db465180f519c904f623f8ae30616255ca0a895a82470d4c091816906a20442091d41506ea048c0798351014a310c4b094fd0cba04f45fd40a588fe0cb411480a506161b8c1e8835b01421edc3de87dd0fc20b7a091c123045219740628ad486eb50546b98c4106160b6e196857a81eb0c9407a424f864a093a04ec351013a1a52146c32b0eca3dba12bc30b0d5e3dbc0508137064a3044127c615048a103413f413d900e08c4391813c826f0d4407986b3026d04f619283e9161a03d61228efd06f5029618583590af61edc3a5871480cb0054023847f0016029407a848f087612ac3fe88070e961c8c032813d049e095c30c9415162a460c164813901423d4a12bd41518a5093e23f848f087612ac403872312d20dd419084ab0ffa1d2c5b79183059204e40508eeb112d04f623f848f087612ac403872306a61c248f6813d18a618643ad8b15182a0aec0a8817b8c2e224209ec47f065a04f409fc30b07a104f64b38d8a80cb11fc25587fd0e960d4c26282191c56019207acd75282a0c2c622832d04520d6c3de87e1095e110c69b40a5808e005423f830d014a123c21d920109561fec3fe88072316463c39193e91cea22f42f180f5064204f409f817b282a095c608417ba38a2a1209ec321117a0c3490083530e1247b41468a8518221034122841281eb11fc247843b09561ff48c78e750bc6201c39188bd0ff6462c9f4874b061a48041279415015e0cb44b494c912b22c8c6328ca31dce191409e83e31c7902960058047002a505407a80a502f60b6c1ed88590e460fa4179c60f04ad0b6e23f828d0f6e1ef48c787e1106e12bc2218d3282f7011c0058015014a1a541a8941501ea0c841a988d702f60f2414683e9161a0a7c1f2428d865a39020bdc47f0f6e) (ReplayFast.packedGroup 6 0xcac1858096806f0444017c027018a0202013c065090602340178023002a011c3fd880723161c8c01b802701ea1d6c68140f58182011c40387230ffa463c3a587fb0f3a199c0408251001e005400588bd13262094927878d233202a42b984ed19fe03fc2c08575026e151460c8b3502a622da013c015004602340328483008e1fec8c588070e4600dc3fe918f0e9610ec2478ccf195a55bc0408023001e0054005891d004e0d7201bc43b006e03d40f384b1117a2a82032c08d004600540058d5319f601941cb8cc6811b00bc040800f00bb0d140b0402f804600540058123027e02340608483008e201c39187ff0e3a1d1c3fe918f0ff61f9c3ce843b091e03b4077802f02260874146862b1a06264c20a867305261e342f285e900b9044e0898d00811b005401184830246002c0078081027e023402387fd231e1d2c21d848f199e32b4666956f123a06ec013c973004e04dc5ce408d808e1fec8c5843b091e079c0f18037061a02344ab413f9aa6331c6a88cfb063214c2091c10f0906002c00a80230246011c3ff871d0e8e1ff48c7874b0ff61f9c3ce843b091e03d409f94f9110a2b345658319249e1b0c3c6862b015217942f48293082a19cc077805d8a4201741d4819300da106c39485750c8d04fe24180470ffa463c6678aa1199a1e342348573181647545ce86631995048e6638d51088a53e40ba4081804600540058081021e04fc21d848f0722048a09fccc7090632141758cfa82473184636811386562472040c0810046002c00a84d90246123c21d8113027e02ac67b8db7199904fe2148c6082472b146428d51092636da040c4830102008c00a8123008e1ff4403874b0e46043c20e8219117a1872091c00b002a008c0408d53198e3214a43874b0f6e22f409140f5818202fc5504037806e2aba040c023002a002c24180810876011c3fe874b0b9653e430e40819aa6331c56280811909032e2f186110bfe19d40cc8f22812f20842bd8d50807b17fc30882148047003c00a800b012e008c01e86b30646386c12294fb01e60d2c241813f091e10ec29a87fd100e1d2c39180cb0616460c05080f50376255c19681470c3208bc1278af9057604f20a3c3231c3609140798c37114e04f449182bb16a903d614181471abe0aec30c8b5681971ff43a5848301961acc1918e1b048a03d45d6831501f60284a1586150ad63d142ca40f5819633fca7d8d010ffe1c743a38245064603cc1a5840d01ea2cd429f867b0bc61d8c13f413f81961acc1918e1b036609140798cfb1a9e04fc1ae87b70e961df4a1586150ff2460c050824304fe10345e4413f869608c41178b5101ea2f22065c6b30646386c37c89d5057223042b78655029a036430985051d3100f604b800f0046129400a800b019653ec241813f091e011c3fe88070e961c8c20e85871bd60c2c0dd8957065a2fe46448619045e2c7ca98803c827f120c67d8c851aa21caca4380ab088a0cb43a68c330e8e18e2065c019001d008e04b80230222031694c800e8047005400584830046031402387fb0ffa462c3a58deb03b5031667d80c51589008e2418097001e005400586f90046011c3fe874b0b9611a48f6836680472b1424980231909025e241800b002a003c04b8185008e201c391848f0d6607c412980cb1ac2340c30c830b16b204fc6b281bb161608bc61d89bb17a104fe32282f30bde05a2065c7ff0e3a1ff48c7874b0f1a095c07f80cb0cce06ec384802711822f3430d85c50ce5032e3fe918f0f1a1d2c41288070e4604fc5e68bcf0cde186432280cb16f103fe67f80ff1759095e122840d0642104a129c483001600540078097030a011c3fe874b1bd6201c391918f18da3234ab78c8902ca19bc30c83672a622c7a0f8c0970221079e56693e91a05078e68093e91595076e63693e90b9506162418cfb018a2b140c28c851a9e03cc67d8d5311d22f242068901037e0c8425341bb888a1cd20c2ccfb0e560cb47158c32812f043c241800b002a003c04b8185057209140dd824505720c6c02387fd0e96003c00a800b1b5e2b3405f89a508d20b5461d80fb0d02076c0508bd116b24ecc1168899240906ee18d8483008e10ac3fe41858906002c00a800f012e011c3fe918f0e96172c4d2846905aa0d9c0c28deb191a03fc3628701007906162418deb1911025e2418d53012e05d60878ac4812f124c0118c8506360ae41228daf0ffa10042558d51086a1bec32288f2804736dc7508d50801f0054005800f1aaa123c21d80231a0a05d404b891c82eb0054007800b1aaa008c0ba8d631a0a120c29a830b0ffa201c3a5872301f637ac30c80a1191e2d6c052c3230c2a02920bacd631a0a10ec2478d69061a094c3fe8807231e1c8c4a98f6f0cde18645e98cd1187a54c45ad4023801600540078d55004610ec241810f11a5054e317863302e9008e00780150016008c0c28acf01e60c7c358833f1aaa120c29a87fd0e9637ac0a98c8e830b35542418535134a1ff416a874b1bd603ec3458c8e8047002c00a800f1aaa35a424080470ffa1d2c8c79199249e37ac2f180a11382323a007c00f004600540058185087606ec2518cac837710ec24883370c6206ec22889bc830b33ec251806588863492011c1e3030a003c03286b1002a008c079834903ba005424180470ffa201c3a58723056a))))) (q (q (q (ReplayFast.packedGroup 6 0x1be42f6813281c3019c67e858300ce078c18a8ddf02621d3c60e878101ba038459c413d8f3209ca064c067019227445d840eb817e034621f800e8193019c06880c913a22acc67e8cb1090e04c419a80bd0b323cbc60e40c980ce0324068c9d118e103264e8809399fa160c0f18ddf02621d3c60e878101ba064459c40678126355c0498bcb0126279c03380d101925444117830b06a633246ae818d055235346ce80cb8ff20fdc38340c993ce019c079822f0126129434a80b506161ac4664832b031a0d5419187b50f6e1ee43ce877d0e8e122ca1587f90c2a20846ac80cb1a9a0f7423d85690b2a524c28184350191032e195938305c2032a068c0670616024c068822f199230d46ae820f0f6a04f2068c9e706a2019c73480f3045e0c2c0498cc9186a06d40c6854f06461ed43db87b90f3a1df43a3869528561fe44108d590196353406886152856122c19186b100e624c4a0e83c30b2a02c40d840cb9d664e0c05082390485019e4f3809300cd027621e843f1a75019e117830b13c2067c61a8c291a9a032c6ae8331092a14549c08d590f6a367442d80b50dc2505c0cb85a30b3e18b45a9848b0c0e019c6438245096d019e11793810f721d1c3db87990efa02ac04e852701d60e4c11e807700f6019c2be863a819730a46a680f3045e53ec34a8d59016a10fc1ae87b70f72122c3be87470e3a13a407680cb190e02849e58323048a3fcc3fc81b30485067e0cf8d5d02b612546148d4c833f53ec6ac8b0b0f6e1ee44a3877d0e8e353421f8695016a13a40768c8701420914a15842d0ff106366438cc9015655c411d809d0f6d05d654a8ec3192104f61ab884f0662313a069c4992a190296671815b181d02763cc874b01f603e412d825f08a6075c0e6888e8127024c5ef83091bbe1d2c3db809d1ede337204ec093013a2f7c09e80a51b060cc407986b10692034c0ee8c9a81a7377c3a587b70e9a1d1c6df854f16ca312416180d31a7235aca75843d131102966ef874b0f6e1d3c3c087490f3a01fc18486f729f602944608cdd0a3235ac30d80c10522466c6df8c9b16ca182416481de827b2f7c6ef874b0f6e1d248c5835315b60cbc5de8d6b014a360c0ba8fff2866337405a864b114236fc5b240a591b6153c6244093813a20ac24380a517ca0cc43958b91012604f45d0875b09d61ed4050885b0e5e368c5ea413d81e60c8c35882451c360af41a4813c812720ac04e8487014a2f9453782a70125029637b89e729f61f3c4608ba117aa186c19580c10b32063204ec0a5013a337419582da813b0d4c052882b17420cac04e8707033d0276052882b17420cac1358a6f06a20c2c243875b0e561edc5c8874b2856122c191861501f602840e3822116fa08d42ca85050a0609fc8f382f70139071e415848717c202945d0875b06561cac5c8942b0ae61eec38f92df177d029605281c71056360c243840e838f02941a9870717ca0cc40cfc4870e5606363fc8b90814b09ac0c68bdf1afe2b6c2438ddf0e9a1d2c61486950e8e1edc6b580b506ba10fc115800f01da2d9464d80a1014906361358353105629bc24384a501e62f841a586b1269e30a405a8bd5087e003c5c88323048a3fcc3fc942b0c2a04f40cf856b05760a6c97788df0b2a2bf497e8505038e09fc143818c85bf32f47ff8d3e85b736ec5ef4221845208845ef42d9a5be30aa16ac1731189077e11c82e1064611243684185903e0d62070c0e1045a1ac40c8818503bd0aa6198959880fb0c2c19886ad056a1edc349807c812720ac47a807d89320c2c2438331056a4ffc38184eb0f6a01f4049918b000a041a14bc5a7045244620bac297054e05d45ef42a78616056c24c813114dd0a5e0ba8b7c823f1bdc08f4295838215c2146c59528550a0e9f688b683b70d2caa4403d8696128424581db0dea16d42d7803c82930d2c90f93a102921bd201ec325091600f43d5411f869e0aa422f942f0de216c408f4265828a0f849a5425788ae0412129c4871762078c6ef85830e9e1f7c1e383b7005a23f2127c23104522c3a10ec1bf283908665d08131181d079e5708ce303ce2f920f8c131189506e61dc85a10aee06e42b241e788b6377a0f1c07f176102068d480810aad046e8d480810aa9046608c811b0f4d076e192861b052a3cda0ddcddf0e9e1e0418a86b10b0620ac59c822d01c206441b7818598e206cc191847882eb05d460e882b189105d6098855b1a2105a628485da8227169c0894161a78619e20a9c319092a45020a3c53d0b8d04fe2d38376826f036c82d412381b641ba089c8630f1221843d0873a81ff04e48d98891070624fa07ac07f259e377a062c5dd0f6902bea6e8748812f053437a408d890e454a040c3250b1e13ec36b4065890e13aa028c6c907be1c32023cfaf0a8619b2017c30b0045009e44b82f7124d008e24a815a802b0894a5b88b6801f02bc6f5400b8102009c191800f1042002c023802f004e1ae40408251002a008a01bc4512339008e060843b091e14d43fd87ff100e1e743f387470e3a1c8c3ad8d010c56087475984150ce6104414980ef015201440c984e707520f5c03685f5106a1cb2005c047091e00dc0178081004e0c8c011800f002a002c656830b090614d44038723104233344ab82f5026e25ca023c02f0102009c1918023001e00540058cc719f6) (q (ReplayFast.packedGroup 6 0x4f7c0f98d0681db0a249a7403d807a35fc6ac8c9d1896037e1968085845217e201ec08500ae00f461481f315c100f6185805701be326c6508bfd16161ee438e803d0a7a31ea06fc30b01da121c6ab8d5d186a35345638b0b069610fc9a787b9016a037a076c72b06520cb45418c3f269e10fc05a800e810b0cbc02b808503e635744548ca0810b0cbc080830b1d8605d44548d4c810708a410640739eae089c0894067810a020c31d4037815603b401b800e80af01cc0848d8300ce344402b8cdd021e2b6ca6d80b9877e35fa02bc0b900e604246c180671a222f7c0878adb00ae1d2c0d840b980e6019c68880b901c235fa05cc0b900e6337464d81091b06019c0c68d108173019c0398d11067e04cc9528b6519362f7c18781091b060c7c358810f15b602ac19e849927be35ac24580f5189206441b691cb0da651642f185010bfe51243cb918b020a02d414c88b9017209b20c8c4a9037503d610f81b501ea355a099c06700e634445ef8c9b0212360c0998191021e2b6ca318c490bba06ee3a481b19bbe355a099c06700e6344464d81091b0604cc0c8ccdd031b21d40878ada8267019c0398d11063e2f7c2f68d5700fe3fc2084c07300ce344437c87f900e6019c4e88d1081b32dac6c38ce30a7e3caa065c2b9048a480c2ab8f690a4a226a049c31528ad01ce03380730126043c5d8409380e6043c04940c9989e338c0ab8b6a8127019c0648d17021232c403980d9012633f46ef874910b636746d180cb1a0d042603980d900ce024c67e86b10646386c0e181c50366091418a858306de08b42dc836316720aec43640c981b2019c0498cfd0212078c12992fd0192396c267828c819303740dd409380e6043c03980670126036467e8c71061e0324658823b0212345c3568337015e377a084c6b923d247b2064c58318e253ec6148d1703c6341c6ef84950e921d3c42d87810322065c59c409380ce31c4689809305a62ce411681270a7e0322049c06718e201cc08482cd01b205ac61482171a0e16746898cfd0126377c68b959d0e910426033810918e100de01b8742821301cc0338d1319fa042438381e31fed042634a80b5090e003c129938481b3019c60e8067026233f2064d0ed21c2424a039c067019201cc5d88a6f29b603645f2806717624e9c12282b902660cfc5f0824505723c444208b7d0b4e36ac05a89990c3617545df40d997ca019c5d88b9101b20d04084952510a62e841018afc821303645f293a702122f2a05cc659017104265f080671762518c57e853f264a2f545c884871bd61d243a7918b10b61f6ca1994531b6602d42ce861b26362efc1c6844700d60ed206cc067176203845f28b7d0b4e019c5d8831f17c2515443088630e3a1c7c5df853d088e19ec2f1848b0dae15cc0a34073822204241a0818d01b2063408480c900e62b840888add062a2b1c2c18ddf090e01fc3a4874f10b61e043ef81b1154a189c19b93d70dbd06c6016831f0d6211e412282b90b7206cc0e281ca831b0444a6d8073152a0c3c08881090682032457086ad15ba0634552823b0c4e0cdc5638ddf0e921e743d394ed051d06360398a9502220634084419f86d63b4a0c6c30f158e160c6ef807f0e9e1e040c881b114b104260398a8302622b1a039c111021206341a0807301b31bf44494073822206340848073033e03647ff87570e960efc6ef8d5881b30d0418f8cc919be160c18a8ddf00fe4c943a4874f039a334ca9b84710f0208b40d982f7038a0e640f08b2d01b20494947419f819201cc6ae8583005a377c0f3848700fe1d3c6b887df11fa0edc1e3418d8222536c039818d033d071e7ff875d10ca0efca2a8c4a821301cc08880c9038e03840ee83412a720c3c0ef887524ae04246ac41df861e1ab4ab38cc919be160c6ef807f039a1d243a7874d2316216ca9b87810e3a514c0d981e10b861e9c16f8255088e19ea09ed245088233dc3ab866b027907760708d5d1942338c05e95671b0e377c243874d0b32003c3cd866b04e5071e0cf8073038e04420ebcc0f17fa21d462541c780221bf40c6c18d077e08646644073822201cc12282b9038e075c099d4630265075e0888073038e03246ae833f05720c54122831f0d62160c6ef807f005a1d3c23692d70f0206cc2dc81cb83c2036479941c7822201cc0cf82b9048a0c7c02b874b0efa0c546ef8c350c2a50ac11181b5038d067e064819e838f09e42b9945c80e704440648073038e072c19f9463164208b464381cd862a160c6ef836f0e9206cca9b41cb8022071ca31831f091650941b595890e920f3c6ef8b52838f32846ae83150b06377c03f874f0f0206445b581b1857e23740b581b303c204940d34073822201cc070c6fd002101ce08880c9033e03840d8830f0022126419f831f06d6122c0398c350446169c43f8ead1b5643c411c8931016a4a541564073861e126419e86ad0d62160c0168073060608e443f8c4b090e377caa087490e9e1e9c38f81cb05b106c6643813117f9038619e86ad067e038411181b50b4e51546d5885f10c602d405f878919220834ab2801102aa08e41b582ac833f313c0988d5c81c330fc9928c4a8193019c06480e125322ec2070c0c9253203820c6c1f11ab103860708067156633f40338cb1066a377c3a4918b04a62ef468340e181920c8c12280e10572) (ReplayFast.packedGroup 6 0xc402687e32856122c30286f70086025400c86090cce040412881c90d720284028805b00ca01cc34f8687084600048f5940126de01c2000d08b200e430486184b50ba620bc3b387370002000c0444073a1e642e425a91eb02fe516c294817d00be20bc874850d21ea43b47d5906324a6102c1d4882680e31c449a6406da7ea33c2032c0c902ae307461f806386160aa202dccb119920194671405196722d4c0328b6a809b005c3fc804300320134168870700621294a3780570916020402290ec809b1c1c0188057002e0c9435883c08087015c00b83f9002e1fe402b801700621c1ca37848b094a046c2b34031802e015c0888681002e1fe402b81110062005c02186fd0df2014427b804c80a32a0c5708add00a22a92026c05b009a360c6278b6b044e0dac06c405b981e337466f8ce3165a169c113843880a329640398ada809b071c05c4043858a1c3a018c057002e091408882b9067e0c9430a83952855006600c824f189208945b24019983a34441138b38802f005c08780e1002e015c0188325008601346318c9d152a0efc65086f908ce324431591b104720064237878e809b015c00b804300620d040de8325009a014411d92e3033a029a028ccc9154a121ca9b94b0809b015c0218085006206f46ae8ce3090e08ec0684043811a00c600b80e1006100f619a94f6806300c400b8085007a318c64d8ca1021e071c54a403d8062005c01e810f009a010c66f8d7f038e2b72026c1d71505010e026804319b90136188952d10ea1d24ae28ac68087332407a8aa4807b00c40428017189e357467192db090e043c11d831115c237ac05e87492316095c1ec4031802e043c0428017067e015c0188bfd193632746508a95264a169c6488dab28a602d443088630e3a1c7c63d84470a7a173459082bf285a126c19292c905620acc1cc8063049a092a018c057002e02140e486b1015600c46ab8d5d1ab230d4563803d28aa169c03888611b5611f438e80b50936349c17e84470a7a19e430d92b3082e4b22018c057002e021419f8325090e37ac3a4885b01322b6c541888d15c22b7496685a70d5a1fdc36e8ad10c36188c008803106d608e42458ae115b62a0c2d38deb0e921e140558057064a1ac417e893110f60ac41578227016a03540669295107629640079047008605cc21a80510ef500c62438deb0e9206e43a6879b0e8e1d3c38f80ab0622550412f805b0cd619a42f38573001e03c439885c9028e0134018822700d9026602b8017010a121c0e480c500e2005c06f801080e337ac3a4885b23160cfc356943328a60cf44558db3016a186c03882391e220adc15f809880e3145c6f5874d0f360d7c05583112a82097c171811509ea174c0388563040e198206fc017010a031462792cd189e360c2438deb01560cfc02b836b05fa037c07d80570382313c2438deb0e9a1e6c055831109160424130812503da15cc364944b203207f410090cd252a4512084c1c1064a178c12a86d703ca400c849820103fa428c94a908c81f706cc3a6879b0e92462c1af8311064a097c17185e308ae3abc24586d7020e041411381fd0b1e02d45b582d51d15037e02b80d10472206a069c0130165034602b83250ea103162438deb0e92216c8c580d3018a264461f8def1ad5031662788c91ae102164e88016807b356461a8ac71b86353200bc03d018a31c402b81bd011a32c40428d17022253d41a68d07002e084a062c03d00ae031408f808d01a2037c6438ca1090e1d6c27587b50142216c39794ac81bf015c01e80c5023e023406881bd02220d341098155253e21e2068d51101a1031602b803d037a023416680c52a221c1c0688111069a037c1098c9d1942005c28a8c9081bf08ec1838ef502b1034663188a919910316042803c811b238c02b4085a82a015a02dc0ab0622550407d81250e9252840f5403d80b600f46588085183a023468b8c71047634442d392851a0e1f8c02b408d8542015a042c03d00b6307467e8cb11a22121c6898c7101560c4411d833301f61d243a6885b0f3a1e6c2458f57270609cc68b8d070bc60f740888695016a138421a800e80b700f40428c8718c62ff47348057064a326c114830b06aa1edc3a586af0142016c410872f19420aa4648405b97fa318c64d830b1cd208a41aa87b70e96023403c86af0152028c3da885b059a32747ab8ca102223adc080894f201e42e402a805b01110216062803d00ae0a8406f83071cd20214068815b089e1caa062c03d1cd24d6c06282cd021200f4734808501a208a438395788213122c73480d1060e0214114884f0f721d1c07980570d2a217405a810907ba10dc3c88e3d08d610d4274410991e2165c0559036818b22a4563407d865e0314a64403d807a4d6c03e8d11183a31c467e8ab30156121ca5f874910b630a48888d0680fb01f401e8331010a0424068c0d118690426114835d0f6a216c6f79111089e555c54a8c29192101f601e807d1a2230746388cfd01eb5154a55885e80fb0cf404286a100fa30d2042cd571152326a01ec03d010a03d468b94fb156503d602b83251042037e6ae8ca1189e037c6c14085807a02144f48d16810b0cbc4f48d5d1942313c0428d8281a322a45fe403d807a345c6898c1d18e233f41a580f5156630a49a78d07016a121c06840f598e2344c02b83390156))) (q (ReplayFast.packedGroup 6 0xd21b9c5a728aa36ac9db837310bd00d624c86ad0069106e38487710e09009601281b0812f0d2c04b44198932450220bc6f51e2a1bca1dac3b503e60ce4178405b863207ac24286ab0776096c3c681b500fe215c26d805a882702841ce441180020e42207c3311c9100de01b844f001d102e359840d1e1208ca200c44726590ffe16c83910dfa0782134c26904be08a41cc43fb82e608a41ca43f783720ab4261825e84d3088c11781f2818b089c1118242804b03cc00081dd004200940bf834d018a05f40de821302aa043c16d848904d206b434a80b507ee0df48d39531031a081c118955687ef1d6c43c87b71e0a0632134c1bd004200040ee83f706fa1d6c26187b71dce0634134896a87ef00040ee91a709860632062c3f7000219dc0ee4025821e0004012837d05b608a400081dd06321224199940b0afe0672012c1dd018a00941fb83f989120cb433794090f6e1fb40be4025831a043c16d8229065a0092062c1dd03220fe40c691bd10b21c8c06283f687f30fe419683f687f309140ee83f907ee0c64585845d0f6e36bc190817c87f307d415d82b9003201142ae870922190fde08782da87e7050c44b4197a35223dc2aa40fd81fa0d9c28a8256806b15fc01a40fd81fa05c6000826a81fb03f41868367050e046e0b88da281fb122435c825b066203f408d8367092a065c121823107c30eec289411b8db2046a07ec2bd061a0cc442f886701fa1c8c174866f06b608c41cc88dd07c10fc619e94f687d3095c093828e87cb140413c407b8416090c2c18218800b1fd43b6839d109a01ec051800481d33e5c83880e920610bee17d800904ed0f8e17a81df29820baa1f0c96b04850f7e16f823704bd0f6e000870887af121c11b807f02e617dc1ba43d587160dfc45e82de82a3011c0d78ed7040d0466135825f117a0a1a082c32126aa0514082400ba49e002a082c70902a100d618c86cb073a1db442680352316046408287ad020d031e171832503ce031c16c43d383be0b8c365830487a3078411381f0879f07dc2bf81f8879305fc0d88227040d0f1e17391a480171abc1c540038016000a036c00b00d9006600580188193002c0644001801600020f1c00b03c5011600580448787002c95243c180163a4a008c00b00210ef600595668777002c9fe43b9801654421dbc00b25990ed60058e708767002c79343af801639a21d0c00b11e90e7e0058a1e8733002c5be439780162a0a1cac00b18990e4e0058a108723002c6c0438d801636121c5c00b1ab50e260058d58870b002c60743838016318a1bfc00b19910df60058cbc86f7002c65843798016337a1bac00b19c10dbe0058ce286cf002c5ea4363801634c21aac00b1a990d3e0058d068687002c6b64325801635aa191c00b1add0c3e0058d708613002c55e430580162b1a181c00b15490bd60058a9485e3002c55942eb80162b72171c00b15b50b7e0058cfc85b7002c67842d98016344216ac00b1a250b4e005894e855b002c5c842a98016321a153c00b19210a860058c708533002c64d428f80163272146c00b193d0a260058ca0850f002c5d0426b80162f8a130c00b14dd097e0058bb084b7002c5ef425780162f82129c00b1185093e0058b5c849b002c590424b80162c3a121c00b15f908f60058a588457002c596422580162ce2110c00b16d1087e0058b6a8433002c5a9420b80162d92103c00b168d080e0058b6683f3002c61a41f7801631220f9c00b183907c60058c4a83d7002c6ab41e7801633720f0c00b1afd077e0058ade83bb002c69e41d78016345a0e6c00b15c1072e0058d82838f002c6ae41c5801636220e1c00b1b0d06ee0058c4e8373002c5f241b1801634e20d6c00b1a7d06ae00589c2833b002c6934191801634ea0c6c00b18f505fe0058c2a82fb002c5df417583da4c7c27c81aa82e7002c68a416f8ca63d220acc4f9263d053635a86b7007d050682e9063031e3e5a09fc157217d04ce1729368823f200c0e981d51fd1046e0058bd516fa44445f2411380162b445709111150504260848dd7227104262f1880f1bae44ea07dc59d246103d624a941681e30d2c46b40e1837a0c8402483f103d100168c5800481bf14a415940d985ce507a068c4a52492076c38440cd8e6642f2041c59d065a020a065c31b01950266161809880af0ccc02b40c5860e2c2a05cc00b17f90296052878703aa3faa052d0ab0ab2441204ed589109902661a786451e3d0016356833d02320012026d1a9009902560a693a0811b154c7084005a86600144554089848a11e40048278808f3ebc0238543073e143a042c16f0aa206ba040d22b0fa256448864073842e084c291826c80e3185c30181ac80cb0c6c25d4063837a0c843e6405b909a21543d3878104723b7c0f04057836a087c10540518b020c5c09f404da7e21552021c141230900c605e81f7020607f40fc9430804b12243d94017a49238f43418708800702741c28d6c8003015c1928017006203cc00081bd06f20d3472e8506800300c408780170ff2010c02b80170062013404a80190dee1f8c000800300a21a7c02d806500c605f402f86c7004a40bc0738f9080c740d485d80e91f41016e59c8b6b00c62d72028c6090cce094435c89bf00e608e4064806529ae2d72001ccb119ba338c669830b092a0292000c057002e) (q (ReplayFast.packedGroup 6 0x27e18d82b905f6226c4cc817702f200ac236821101270ae49e7831b00f24f3c087834728f64a4c058875e811f3b6c110408385724f3c18d834728f620cc0bc8079048e21ca03cc245068e0bec13d934b0056180c13840758a364c4a038c2c504ed018e84e905501ce3e72005c007082201c403a810f0016018c23b82a880eb043c0058c29000e1462038c10f0016018c61480070532146445440638002043c03a80711852002c6cb83af000e018a03ac07118520d44003810f269e0874005841101ee146401c85731c8d01c6003810f001630a41dc8071043a104401c85730266391c08640719852043c00583b9000e0004031c419082100be2c0870b0d89008e0db90c4802f010c01f400b85b2001e011810f000e005c12f800b03e61fd442a878101260b7a011c0070cee001c00b848900160e64196810f04d200041f04017802e001c087800b00a60b7c150857f0fad005e011849f021e000400b800b000e00bc0f982df03ae0cec2bf86cb0b4e0c64426914110b61b7430d821d00c60e7422580a12566012407b402f8016001c0178007001601e41968023000e122428985731c8e04cc03a4023802e002c003810f00e20c3403c802f065a10140e3802306a901e6114802f879e00ba038c1f305be075c0a9834e804f0c8401381ec80930c847238143004f009c0f44017800e005c0058049000e002c00b805309120c8400580711d6e005c1d78007061a043c000854503de00640d9940b06ae0f3c2bf87b506fe08643c28ea902ae03ec1064071802e0d44359800b000e01c40298e47046606fc0764053891200bc1e7857f0452014a038c0170016001c024c573005d005e0058007021e000416f857f0092005c068931f0a020e7405080ab08160a8200bc4a506a200041bd8eb700e20794282931f249238f420b80170e12186c321834f0f1a21343ce807923663b5c112407983e6027c15040719d6e12941a8800100e201e420b8017035101e60388eb7000205d2038ceb70002089400c807102b23e6a038c4a506a2105c00b873c809307b4003810f05be15fc00581f3073a02ac1508545081a089400c837b1d6e04fa017c489061a1b141ce802f10b20284391866f0eb618641c2824b0576101a017c489061a1b141ce885901561c8c33780b88017002c01780070092071c1e2857f0fae0a22024c049000e00bc0a3800b809201c40878001005e001c00581b92ae603f41fb4049805e043c0eb804906f60cdc038825f069a06f41098007063212243558d9d043a017c03c80e1054101e611d80af1bd50126087807104be52cc1a681bd042614bc0038489000200bc3828d9d0b6602d420482ab05360124150800f298210d435382d480e3001c33b8007021e08dc16f402f800e043c0174053aaae0aa2017c0011c5650541dd800b05be078c3b6400b87761224ab788590e460f544158118800f043c00081730016001c34a830b25fa04bca35400780160d34087800102e6367405a8007045e08c41358221037a54c4109837502aa21e40af4007821e00040b9800b038a0cc438281f500f2199c0809015000e1ce4418838b105622a4135828d096a52cc038911c8017043c0008173005e07141858695016a0e5419683fb00f20d6c3da87b70f0a1e743a5800b07160284055882b051a09ac30782f310220dd475b822107663aa4029923105c2020a017c10f000205cc1fd86d90e0a0e542d39119083e00bc0e1830b06ea01e407990f7052e186c3ad815b0f6a1edc227820f050a1d2c225958b011e37ac13581b30216220c1464297865a1efc36e41c386ea1b641918f4f0c62447a017c10f000205cc614802f064501e6087800102e60e343848079038a070c1ca83fb052e0ad46148da106450ad60e2838d2a2a0dd20e1c34d000201e40e2810f071a05cc1858515056a0c8c3da8c2925ee1e741ba80b50c4e103c8dd842902bf0f141464079821e000438492490b7601e2097c0b50c360554155948d06e901e6000810f07f6070c000870921ee23041a88079053e4d3a03cc00102e60e54196835d0f6e1d2c3da879d0f0a072438490f724921674460861b073e0dd475b82d1059a21f4862813904a2057c84d800b071602a4051876f025e01e434c41c3821e00042118172820b11d43c640638002043c031810508520f7a031c001021e070c0eb8063092a097c1a78c2907ae0b7a0e1c1c30002043c2148329045206ec19883cf0071070e000810f089e107421581c3028f130c1e2814688570f14a608146878b36741a681bd0426017c10e80e0828f0a24198890d0551018e082810f043a0b540eb8495069e051c0f9834d021a530403182a0828f043c614837b1eae217c8c786cb05bd0416000810f0e1249242ce810505aa0c6416f857f1c26215438f814705b50416000810f0e12230434a91ed065208a40f894c101720f3c01c839d075e028414f810486531c2487b83c506520ebc198832d269e0a7c46081ba878b1c2487b830d089e502c1ab857f0f6a1edc42d838912060aa41e283cf0856071a1e2c69511820f14977442b892a3d5c1aa8c2906fd10a6214842b04d2113c474830d089e0e6419683bb281510ae214839504d60cb46dd838a841f083c24a837518520c8a214c44f083a108e135882b0715107638488e923da06e41988419877600e201ac3190832) (ReplayFast.packedGroup 6 0xa64000841105b200dc192801703ce0cac333801504de00e42f18573107e0eea01bc00b0221006600c832526b6002c17140198532000420882d9002e079c060832b0032199c21f82d1007209bc2ef85730bc602849ee83ba80330a640f082c9002b082c00b81e70182104416c830d09120064359840306560e4c45e803904de4ffc06387b50f6e13b43ce874b249e02a405180150c5e18cc2f9882f0c7a15e40f5401585321044186801703ce0cac1c98293002a0a440ae81f70472090445385f304b620bc03b867e8033005c0f382d90236072a00bc41100320b8c01b82d9065e005c075403780320b8c03081cb093200240fb8339002e104414c818b006d01862088017091200240fb801905c60a6405781e10fca232419240198032018497c80e080c301840fb801705320b641968477082101860308019002e0a6400482d90002104401b8089081202d40f08477091202648bf82dd2aae55040ca820a8033072c00b810f05b203dc2084017802e02dc17140178822091403080f3013a07848098325002e07dc0a780ba802f005c16c824500c20cb403e80190c36191407a81ca8033005c16c832d03ea0d24208848900020184702921f019e03c400c8ecf11da1e5429785e301a21a92078c061082203fc05dc25b046e07aa03ec41110be216c03e40b7802e4d6a04ec00100c2022203ecdaf016e0c8412d4017800201f404e86fb002e078204ec07d0636002400080610bda022405d81e080fb01f40e5408f821e0b8a03ec411021e0c04171403788221aac000806105320c4c04782e300fa0cfc004801703ee0784a5d833911461d240e580372316216c24c864b020e1bbc158407d811e0b8c20882990626000416c809d05b20cbc03081cb0e0a061487b807d03ed023e14c810f05b2104426186950395018607882d9011e072c208806101fa0782030c0f1011e040416c806103950406078935b05c503f615e80f789860a62047c08f05b203c616080e183c202be0008016811f0004208808f05c60cbc057829f01c20af4075c477053103861a980f0815f023c17184110002027618683531d860c9492387270e11023e34a8411061a00041a980b5053e0a6c460841b0e120a64161820b091252ec23b9557015645fc3a682dd032a500a044c01705b2199c384935b05c601840e59247064a020e21f844d2269018628a8c290649005e030810f05c6147400481f70572091418d83910cce1bfc6d7875714260c94483865711ce0f7446c852f07d616bc00b4061853253041c8402b829a09c2004c009037a0bf418e80830682084c17682a28013022401580090106186c03082430416087c18c8489021e160436281a5047900de0e582e3053200dc1924061811e0b0404187ef00c243dc89e819b1f7d018603080830056023c3f7868502961992047c08900c2000404740898056002400080830c36018408786450cae038404e889d011203ac147825707d20784055822d015e424a075c48901d603dc87b40eb85c60a640758324813b0384041829d0f2600ac030829d0002027404440f7845a0ab412b91bd0bd614fc9e240e181061b9c372864500560024030834106d20dac07b8e6306d6000404480fd286a038207ec0010cca022207bc001235a13fc27c91bf0112545c06e94c102c9037612b858103c100ae01580dd01ed00ae15f834100560db207bc2bf02d600040418061021e1e4c46e82f71b4e1bfc325867d0d061a1444c81a90b2e373c1fe403789120fc2015c2e911b900260008009044205ac030828d0106186c08781df28c6071417f8657071a0c8c21f80bf006d00260008061051a020c05580f700121e4c1358391025a0e2a004c00902ee0a7401580af04d60c740de82a2815f061c0e4943521c24b440578fe503aa40da07bc06100020a340558187010603f414e810101ee0e42080c31d29a903f600080fd0f2609aa07ec06100020a34055818703920e440cf80f68107018404180fb86d6004204ec08121c2008e011921903120482047c6ff0021020e0418061021e000407d82f5011e4a24156408f851a023c04e92fd051103ee000810f0106018494480fa813b02743c640fb89aa0d1c07d839107860b8c24494bb2a821d2411c82dd23160ac45de80b5064a50cc4b881ca81f702ac26a80f729761d243a98859237a1fd413082572b1211cc0dc40f7844209ac11687772a3103b608f93ba8107020c0308010813f09846d581b8811f059c146408386d200040308083098e023c0b58093013e03861dd80ae8163530412b40afa1de44dc0cd8fbc813f024c2638079209e43841dd90a1227e049c12c839d04d5023e1a3808f0425024e1108243046e0862047c211258502261108243049a55d41054083868e06f417e84b880f30a34156823705510186340831b0572147400080790142018444d85ef0106084404485e304ea413c332808e8107018444d817901262662030c0610556020c03080790002147415c831b0d021b9410880890cfa1bfa044c16b02ee091413c87d30111018603c8001021e147415c824506360d1c913809f0dca02bc987929304f20184109856f0dfe1a14341811d0a160542057c6e50002192c37f409f821e01e4049852b0cb24f3c9494079813e01e42958533042d01e618d8245013e0ae413d85d926960d1c13693fb00f1)))) (q (q (ReplayFast.packedGroup 6 0x45ea078c55301de000447b81a3079a085c08d8011009903be00080eb09fa13e42a980010236038a075c8f70775011e023924101de04b407580f11fa904b67e780e722c103be7ed916d01de4592071cfe122d603a48ae40bd8a3a0442026c04d0029028e14480a3043d02de1908264809b0eec26382692225012637d800b01b641ea017c223005d001e003804d0606000409783c1016a0f7418283d30afe08dc42c839d04c21c8c05080ab043a22f417a804905e2091c01480cd1236112c00382eb039a189c072800700020f4c07a8160809b001c000812f017a01341de836f006a0dfa026c0bd000e0004097804d070a5054143823706fd013605e8007078204cc055838301c6028405b804d044e088c1158287058a04b2026c3450636002c1bc849d026e0db4072804d121504de1b58fb4826702f40038001025e0e742bf837e825f077c05e8374825b380ca07852901ff03fc70188490d02001c00081df06ea0e5405e8555022e166c0e240d79ed6035a093c1870a7e089c7954121a1fa44040748fb480fb1bec1a2889300f9047e0da82230c9d046608c81c6823b0bd470b838280d707c403580b88107085c88986db0105046e1b587088233377c0dc410d8406087c1df822a80cf24f411e405386060e5c11e805322f1015e02b823f0482019a085c23d28aa087a083c0e50b9d031e0638f3e820327b41d081b906e6098207ec30f039a284c0dd4025875a009207bc541004903d6223802481e70e0401240f187520092077c3a7004903ae1d2802481d30e8c01240e787620092072c53d0049034e18894a8811b002c1934071863601c203ac2c90119015602a807480630ccc018401b829a006a00ec01d01a5002e00587e50221038605b801480730c6435584dd0fe9003e0558335017a003c227813c801f00e4007866b0b31034696182af05ce07ba066c00103be033411e80cf858a03fa066c0cf0a7e199c0c39415072e089c068830302ae157406680b081a30ae406590ec819f0bac37d8036818f149435440c181d202ee46a80e501ce3e4a05bc007022102c606d83c120cd02be06d83c120d100de0088187068a001c18d88930a3a0db41758379066a02f401b941507a207c489981571d0a416c06d944d093a1674378861b116e1e8c3c4820d0366242201bc007068a224c28e8257045a47b41758379017a061c1a281f12266055c01b813681531474008409d832a090a035d4c10729014e0358024808f011c01240438932169ca2a887f0446218c3c4887a804b014c16d8015000200940ee830900860df404e80a903221bfca608345031a02c43ab9245091a067411b857f02fa0e74a0a80a1004e065c09c8045015d02c604e800103ba02a40c894c1031a00548c787f50f1a05f42b9854523aa01142ae80af8792242a054c09d004a0c24021837d066a00040ee80150df606b401a819c813b0094184804306fa0cd405e800103ba00540d5809d035a01dc1df849902fe0644459834101510276012830900860df419a800103ba12241a2809d04360d8ca7b80a99126063204ec345000207740c894c1031a0c6c1b68043004a0c241be80bd000207740c894c1031a02bc05482c5013a081c2ae8080815f41ec16280450aba420a054c0db089a000c83f4043800207742448025061200540d5800902fe0ce403b81ad0086491c1b194f7177a15240c64043802a06ac012830900020774004817f00ee06b419c86fb032253040c6831b057209146d78757177a0d8c24e865711ce05241f5804305f1028e15d83ee80a700040ee830d004a0c2405780a9035a028c9238025061200040ee8353002a1c2439380b50daa05f4351817f07f2014a051c37d0002077418680a31edd02be7618362815300040ee8331061a0d64051c7b7231e06744ff8014813b127414d8345058a394c0b7938e8133001c00a408f856e0afc219408981620ab2041c3cf0729016618d805880fb1bec0084077891201441b94061861a0c5c12f405b80aa202403a4039a3a609ca00cc1c506ea0efc1c64017866a1e9c0d99592802b018400b81e700b60b8c05e833500320d4c00a8039039612641df88b307fd00e6030801900720052030c019002a0944008405b821e006201cc0ab002e079c11d86fb0df20784102839080330b64208801703ce0cac23b80158532006400a4037868a1274a2686f10b3a186c14181d8803300dc18d8411002e079c00c82c7021e0b8c19a831900721d5c7ff8bbd03961f941924037802e079c05e808e8033023c00c832503c20c6c2088001002e079c19a83bf039612741a28061006e186c4b886f107d60dac01c807704164bf417c81f702f6016a03bc745080206c2030c319082100de01b8447036100de2088489002e079c1df81cb066a0c6c00088450bbe178c05080370e96463c41286c50072018413f83bb068a0c6c17e8efd028a0dac1c740618ae6005c0f3833508221aac11c8e350ef2073c12d4039882212248c786c50e96209400b81e7066a1aac6d782390ef2073c4b5825a806f0c6c00b81e70e8a1e7c42180ef05220a4c33c8239032609ec162820a80330784208801703ce100c315843f021e0b8c06d8335177a125c8d893df0d2e48143ab875905ae11448c787470fd21c7436280ef082a252433c40158002006401b8325002a07843848082802b) (q (ReplayFast.packedGroup 6 0x14a402ac55d001a1552029c0010e0a013201bc09901b60f0404d869d20c50086843869d20e9006607080150132000400c802100a600240038055006e071400586fb0136036c44990611f3201ec0c78220806f00640108053001200540038055006e53641b7807306d61a3c00b82890d0206e42c0839d014213bc109401786321aac11d8017297500de33380150132073400586fb006e036c449807b0479015604c805500d21e4c1304069813200040ef82370609015626b8daa80a7006402982ff058202a434182b3016a008c02a889b010e008415780ab073a15cc03480d121c101a60d38125047201a2043c01501320bd4144859b0171008e00a80990002008c0ef40698156122406940538032008404c800100a6002c37d809b0782036c72f889320c23e640c7807b049a092c11e822b00d2088203dc6fb0596045c04683f480a7006401080150132016c039836b0d36014c02a8125020201ea02ac1a70186019a029c05b002a001c0298055024a069c061808680a7016c04c896b0eae014c1cb94330375014e02d896b0eae503c03380150132089c30580a1073a15fc0298083a866071a02ac489002a02640038055010612642cd80b30171020e1b786bd0511019e00a8099047a094c033824a80e7224c0084021802a026417782e506c20d041a2833f06ca24f402d802100e601ee1cb81bb070a0e643d28ffe80e7005404c8101024a04540d3823d00cf01dc10f405b802a026400081df025e008e0e2859b0729008649e80150132008c09281a71dce00841254023891224f404c8023047a503c02a4023927a008c12581bb070a503c05680b8804724f400a8099002236bca07802190be042a00cc02100460d041a2833f06ca006403381a7024a016ca07801080330264000801903bd016e00a809902020312011c0230042026402d800d00e601ec44d83ab017901ee03980210046016c03d9039001a020c18e808b0412085414a82a50ae600b477e408b804201cc011805b001a022a04ec09d0551020e03980210046016c0d3807b001a518404580990a3e226203dc0010dfe02a2039c021000201cc37f836d06360042039c015000e0264010807301b6000a007c001001e0e32039c49d0105016e00a80990002088411e820329820934065810d000e016c42493f100f6104a02dc2030456026492f80c7277a093c06d89c88047008404c8001030e24f406183650dfe13fc8d680c7093a008c1e080db0281008e04c80cb05662264a67402186d60d840108187004613fc92f8f3f00e602a402d4073830e13fc2ab84d100e5016e04c805b030e005411390c52232169c06440c58132016a010c36106d6026407180fb058a0ae411e810d1e7e13e427f80c50eda3f8485a911311ee0082071c001071a088404c800103be0afc162800f86ea003c14640898002090c13582c50111037e000824b05960b1403540dd802a00040b88223072903160008221002a15fc10c40c38eaa205a059c8b307360ce41c24087813208f4115821f010e0932001c003089a41c2052c099060a3b0c1aa409b81320f040914091861a00548dc89fe805306bc048802880cf026449e810d00cd010604d80b300820f1a04ec38b29820e22046c1a7035e0104a30402982da00a2045c08b01be1552045c55d001a157a01ac33d0069021e24c839a810722bc006855c80df0cd44054069862600c200bc0170e9100c611d803080b70e140f881bb077e0e5a02ac3030d7a0bd2027cef90035012e183831302e500ce8858fdb1ffa00848578dd522ae00040749165204a012c03783cd002a45cc8bb80c501161cfc3b9804f21b617442308dd300120234382402183a20272006c021001a13f427c9125228643dc7df80e922560f348a385c1002900862a9802109fe13f427c84fb11ee0ff40508001077600041ce838d04d603d405240218066003427f84f909f6015437c88f7077600841f6827d0faa01e2010c03300aa003437c84ff09f213ec1dd802104fa02841ce80ed02e1008627c803300aa1be41dd8069001a043c00a802109fa13ec2a9844d23ce4ba400e83cb11ce47ec003907480ab154c1ed403389f213ec2a986ff0e0e0c7ca10402581ba0e32006c00d01e603bc04181a309f20f34012820103fa437a012c0ef03460f3410b80eb00b607e2006c0f301d6020c27f855309c6061c006811b1f3e016c0e989111efd003600680eb0066009407792ed01e603ac04181a309fe154c0c3811b212241640fe80f10f863fb403780c2804b020c075803301c500362a9811b001a03cc07580ef0106068c27f81871f523e7c0438761101201541e68fe2801b03ac27f8025215a020c07580250346436407781d3001a0f348b840f381d6154c07980250242046c81141218aa603bc09080f30106068c97684ff09c6046c2269005201a400421081d3051640b2090c4f9023640a2079c0eb01de020c0d184ff09f2061c7c18f811f12021c3b08823079a03cc7c540eb8aa6046c27e84f922ba0004075411b86d60f6a079c5c10ac207fc28d85ac81c7138c0c384f10ed2484c07140f189c6038e02d83868107038c0d184fd09f20dac04140e3834613f427c855307b6020e09083cd0002020a02dc55301e20b1427c800104a203cc0d184ff09fa138c0c3870901d642d407190e3026a0f343b0902900b6) (ReplayFast.packedGroup 6 0x219436583d303f2009ea2a81c6803f004c00d805b002a001c00c80050002008c016839d0142007c013836106d6098c843401f8036004c02d8005002a001c06780670032222c01794330376032400f4023802a02642bf80830609006600d8013000a02d40158023006625ac42f8757007200d400c800506420004122875f016e0fca01cc0150132044ca1980fc806b02d4009802300ce0034a1c8ed68067006c009802b016a008c033800d02c60dac040402f802a02641cb823d12de0c0a00dc099003600bc06d849d0056004ca1c92a3016a01741a28015000a0334006800100660dac04086f10442086421284270afe011a019c013000a003400a80011dae092c110821904060ce44b5857f0eae20a40818045020e0804082402f80560d1400280130642147415c824500660bf40178efd028a128404b40338dd21b940a4401f844e416a00dc02b00ba0d14009800d002a006c15c836b2266001c837908320c200d40fe90008037001417e802b068a0054000802f028a050c019801f263e09140039205003641da019c005005e05141a2832103de070404a800d002a001c90290730b8a41d2017c005064200040f683c707ca225a015c005001a1302014c00d1216443200ec00d21060dac839401b801a00542e19072803308740024013800a1a0407040118df6002c04d4005800a00041dd4005800a0034000801900361bfc263801322ee004403280448037006c00e8019002600141a0836b00e5007600084c700f202ac1ce8171071601fc7fa401b8032004c0028001098e39e4006801506360b1c9ec801b012603dc019401b801a01d4042802910d200fa009c001098e00ac0068015013205cc17882df0e0a075c03084852226004c8bb4019800a00ac04c800123da4bf4263801929b2002c32282810d0a01b41e0907c80330f6c00280090002131c00c838d04ae08dc1c44019801a005407280f522da07ec0039080800b000400c8005072a08dc0fc4005805e001400c800d002a0004111801b003a00ec1c6401d802a006404c811f00fe0c1400c80150fea21343c2801b13da04a409581150b02088c18a802f001a0ce401c9429073a16842d280a100ae007401dc53f1216514200ec125005e00141f4805906f1006e04c802f000a0064000803b071a0bac00e8203014202ac00d828e8077005400c8223001a00041dd84c701ca442a01ac01503e214fc06f402f800a000401a4005803200ac00a800504d207cc029802b01320bc400a800b094206d419c800102e6160403086ab098e0b7c0578e13069619140ed884d0b3a1e143d39429041a08e411281552aa1001600c8015013200040178397072a160401d81bb062e00542c08004807700041ca83450df6224c3eb80b8805f01f400c8315002a0264000803b03be07342c0848913da00bc1ce812506060284055805905e900ee00c8315002a00ec3fa848910ae01441af811880770054000805b038a008c19f82c1017e010c325832280330e6404c826106720e84015825f000209ac00a831909120dcc0dc83bb0d8a213442a918b0e3e2ef41b3800b04ae0dc404480e5003100d61ed804c80570d4c070401b802a0ce401c89ed047204940384019801a00041dd84c7226d004e2e18376801b00ac00c8001001a0a3403480e1002600541548079006a045c14440198056005400d800700d20384009800101560064a5d839d0e9215fc8c594330776045c0e340198056005400d800700d2038400c80130346055404c800106ea08ec0538049038900ae0068099000200960ef82f529761d4c42c83d2801b0264088801b0032004c0d18529002a03fc00c80130342026400d81a30636035c00a800720c600940508001001a0eec1ce400d8032004c0d0831b034600ac13c82492a364dfc74c80250142026400d80d7001a00040b880dd00761bfc0cc93d080770c5400d800106ea02640ef8019002606840d195030d360714031925703a21d2407c402b804a028400a801b000e006400981a10132068c18d80d70bc63b6c015806501ba41ba015c0250142178c76d801b0132099c00a80070032004c0d081a30636035c006852906ca418c72680dd0c0600aa012c019002606840d1852900764e9413e401d80020e34012839c8037000400e80e1002600640d08059014209140d1831b04f2178c76d816b072a005400d817102620e2a00dc0130032007407081a1048a068c18d82790a520cfc00682fd0c06006a00ec0e1003214a402a8013067e00640b58529001a05340d1801501320004008869b0d061bec00e81df051a071401183950622010c05a80bb04d6036415882f70081007604c801d006f0bd40558015073a15fc182401d8026004437d868f003205ac00a801d0376008601a81f8803b004c00c81a1030e005400e8ee710be515405180ab073a15fc0e3401d81320edc00c801303460054080811500ee06e41448223007209548794013803214a40708069002600240c08ecf0042007400885291d9e021a010c51d0d062662009c06901c20064294801501324f1c23081830682004c02f807b26f2023404582c711261a6c34186fb085e0f0401b8063004217040e9809e811b000427c82350b25022e00c85290306017c03480e1003a0044043c69b0d3a030203dc0190a52060c00993c701c21a0445240698032))) (q (ReplayFast.packedGroup 4 0x284002801305fa000c070800911ce195c24e800100d61acc006801500160e340728029044e038c08483cb07cd001e00188e70b3a004c00a8001000e02ac146828f0036039408240078006038400488e70b3a0004009806b000e0a34005c01b0739001e0068015000200642438deb0e9e1d4c38f88590d960e3407285cd01c6410a001c0e10026002c00280150132000418e834500061274008800707c6003c3558319003600b43c6839d109a02ac8c5828f070601bca0a806b024e0f6412682391dfa00744388590803b43bc83a81fd1ca6432a00dc0150afe006600980010139004600980fa8007026406d83c1003a48140088187002a171400180e30f1a213442b918b06be004c04c94bb023a0a9a001c09901b60f0400140118132036c1e08013059e000a005c013000a003404c800100160f0406d8019022e004437d90831f32066c11e82210456093c12684890079006600294150016005404c8001076a00641fd801b061a0244052401b802a00041fd86ab0026026417881f306f60a8402580308033026406d83c1001a026c05890630d3e41940738f948027038400c801b000a0004009851d0572091419f93a10dfe18fc32482fd009d004e00d8013002a001c02d802b0046007c3c691c3007100ae0098015013200043ab875d231e) (q (ReplayFast.packedGroup 3 0x1e0018015013200040038397037600841ca40078002001c1c5809903be005400181c528aa217c3a580132b8a0a32003c0070006004c00281c9002a002c16983730511002e0038003002a02aca5d839d0e9215fc42d8026800f0264009803680070014001800704ba0382003c0030026005404c800101c20024035800707c60ce4005800d054e284c3ab918f0d960062006c00b09125304a7b83428017004c000828d071a4f841914007800a038418e801300020f74003936b00160bdc0b4400b8006195c004834b0016023c158400b800a087400188e70cae491c004834b01aa1d7c0f6813b23560dac1574007800e) (ReplayFast.packedGroup 1 0x4c04c8001004a038400380090682000c00980050002002c14681c506ea498411d8155014d002e070800700120d040018013000a531c144801706dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40211 : (runProg 6 (evenMask 217) (s40211,get4 s40211 0) p40211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h80 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R (R Z7067 u64 64) u71 71),(R u1 Z3 1)⟩,⟨Z1158,(R Z4679 u120 120),Z1158,Z1158⟩,⟨(R u106 Z2188 106),Z5518,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2979,(R Z6114 u71 71),Z2979,Z2979⟩⟩,⟨⟨(R Z270 u8 8),(R Z4213 u100 100),Z7383,(R Z270 u8 8)⟩,⟨Z1359,Z5229,Z1359,Z1359⟩,⟨(R u45 Z2332 45),(R Z5615 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3082,(R Z6398 u64 64),Z3082,Z3082⟩⟩,⟨⟨Z724,Z4358,(R (R Z7659 u64 64) u88 88),Z724⟩,⟨(R u93 Z1498 93),Z5325,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2553 113),(R Z5722 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3312 u120 120),Z6546,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z985,Z4503,Z985,Z985⟩,⟨Z1725,Z5428,Z1725,Z1725⟩,⟨Z2749,(R (R Z5864 u112 112) u120 120),Z2749,Z2749⟩,⟨Z3531,(R (R Z6734 u68 68) u71 71),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3816,(R Z7156 u71 71),(R u65 Z27 65)⟩,⟨Z1203,(R Z4702 u112 112),Z1203,Z1203⟩,⟨Z2223,Z5539,Z2223,Z2223⟩,⟨Z3003,(R Z6160 u71 71),Z3003,Z3003⟩⟩,⟨⟨Z459,Z4248,(R Z7517 u28 28),Z459⟩,⟨Z1400,(R Z5249 u102 102),Z1400,Z1400⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5646 u112 112),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3098,Z6434,Z3098,Z3098⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4399,(R Z7688 u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5347 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2591 49),Z5751,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3337,Z6580,Z3337,Z3337⟩⟩,⟨⟨Z1019,(R Z4534 u112 112),Z1019,Z1019⟩,⟨Z1821,(R Z5449 u112 112),Z1821,Z1821⟩,⟨Z2791,(R Z5974 u68 68),Z2791,Z2791⟩,⟨Z3575,(R (R Z6806 u68 68) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R Z7241 u28 28),(R u65 Z69 65)⟩,⟨(R u29 Z1267 29),Z4722,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2259,(R Z5573 u120 120),Z2259,Z2259⟩,⟨Z3030,Z6214,Z3030,Z3030⟩⟩,⟨⟨(R u12 Z522 12),Z4292,(R Z7575 u88 88),(R u12 Z522 12)⟩,⟨Z1446,(R Z5274 u100 100),Z1446,Z1446⟩,⟨(R u49 Z2504 49),(R Z5669 u100 100),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R Z3180 u64 64),(R Z6472 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z924,Z4422,(R Z7725 u28 28),Z924⟩,⟨(R u93 Z1581 93),Z5372,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2647,(R (R Z5783 u100 100) u120 120),Z2647,Z2647⟩,⟨Z3390,Z6640,Z3390,Z3390⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4568 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,(R (R Z5469 u100 100) u120 120),Z1934,Z1934⟩,⟨Z2844,(R Z6012 u68 68),Z2844,Z2844⟩,⟨Z3620,(R Z6839 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R Z7331 u64 64),(R u65 Z129 65)⟩,⟨(R Z1333 u28 28),Z5207,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2314 109),(R Z5589 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3049,(R Z6292 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z564,Z4317,Z7625,Z564⟩,⟨(R u29 Z1477 29),(R Z5306 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2521 113),(R Z5700 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3235 u64 64),(R Z6508 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z954,Z4464,Z7777,Z954⟩,⟨(R u80 Z1638 80),Z5406,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2682 49),(R (R Z5812 u102 102) u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3488,(R Z6672 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1120,(R (R Z4601 u102 102) u112 112),Z1120,Z1120⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5500 u112 112),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2942,(R (R Z6060 u28 28) u70 70),Z2942,Z2942⟩,⟨Z3677,(R (R Z6877 u64 64) u68 68),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3765,(R Z7100 u71 71),(R u1 Z10 1)⟩,⟨Z1167,Z4687,Z1167,Z1167⟩,⟨Z2199,(R Z5522 u100 100),Z2199,Z2199⟩,⟨Z2985,(R (R Z6128 u28 28) u71 71),Z2985,Z2985⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4220 u102 102),(R Z7397 u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨Z1378,Z5233,Z1378,Z1378⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5621 u102 102) u120 120),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3086,(R Z6406 u28 28),Z3086,Z3086⟩⟩,⟨⟨(R Z750 u13 13),Z4367,(R (R Z7672 u64 64) u88 88),(R Z750 u13 13)⟩,⟨(R u29 Z1502 29),(R Z5330 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2557 113),(R Z5739 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6554,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z990,Z4510,Z990,Z990⟩,⟨(R u106 Z1758 106),Z5432,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2754,(R Z5868 u112 112),Z2754,Z2754⟩,⟨Z3540,(R (R Z6743 u68 68) u71 71),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R (R Z7166 u64 64) u71 71),(R u65 Z34 65)⟩,⟨Z1210,(R Z4707 u112 112),Z1210,Z1210⟩,⟨Z2236,(R Z5545 u100 100),Z2236,Z2236⟩,⟨Z3007,Z6178,Z3007,Z3007⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4254,Z7546,(R u14 (R u12 Z470 12) 14)⟩,⟨Z1404,Z5255,Z1404,Z1404⟩,⟨(R (R Z2457 u16 16) u40 40),Z5651,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3102,(R Z6446 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z895,(R Z4404 u112 112),(R Z7702 u28 28),Z895⟩,⟨Z1553,Z5352,Z1553,Z1553⟩,⟨(R u113 Z2605 113),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3352,Z6588,Z3352,Z3352⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4539 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨Z2802,(R (R Z5984 u68 68) u88 88),Z2802,Z2802⟩,⟨Z3591,(R (R Z6817 u64 64) u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7246 u28 28),Z88⟩,⟨(R u93 Z1287 93),Z4727,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2263 u42 42),(R (R Z5577 u112 112) u120 120),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3034,Z6242,Z3034,Z3034⟩⟩,⟨⟨Z550,(R Z4296 u112 112),(R Z7582 u28 28),Z550⟩,⟨Z1454,(R (R Z5281 u102 102) u120 120),Z1454,Z1454⟩,⟨(R u113 Z2508 113),(R (R Z5675 u102 102) u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3195,(R Z6480 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z929,(R Z4436 u102 102),(R Z7730 u28 28),Z929⟩,⟨(R u93 Z1591 93),(R (R Z5378 u100 100) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2651,(R Z5787 u100 100),Z2651,Z2651⟩,⟨Z3451,(R Z6650 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z1095,(R (R Z4572 u100 100) u112 112),Z1095,Z1095⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5475 u102 102),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2862 u64 64),(R Z6020 u68 68),(R Z2862 u64 64),(R Z2862 u64 64)⟩,⟨Z3637,(R (R Z6847 u64 64) u68 68),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3927,(R Z7338 u88 88),(R u12 Z150 12)⟩,⟨Z1344,(R Z5212 u100 100),Z1344,Z1344⟩,⟨(R u109 Z2318 109),Z5596,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3054,(R Z6358 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R u12 Z580 12),Z4326,(R (R Z7634 u28 28) u88 88),(R u12 Z580 12)⟩,⟨(R u93 Z1486 93),Z5310,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2525 49),(R Z5704 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3245,(R Z6516 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z962,Z4470,Z7789,Z962⟩,⟨(R u80 Z1648 80),(R Z5410 u112 112),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2713 113),(R Z5816 u102 102),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3495,Z6682,Z3495,Z3495⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R (R Z4605 u102 102) u120 120),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u106 Z2173 106),(R Z5504 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2957,(R Z6074 u70 70),Z2957,Z2957⟩,⟨Z3719,(R (R Z6948 u28 28) u70 70),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R (R Z7111 u71 71) u88 88),(R u1 Z18 1)⟩,⟨Z1187,(R (R Z4693 u112 112) u120 120),Z1187,Z1187⟩,⟨Z2212,(R Z5528 u120 120),Z2212,Z2212⟩,⟨(R u106 Z2989 106),(R Z6142 u71 71),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z406,(R Z4235 u112 112),(R Z7500 u64 64),Z406⟩,⟨(R Z1383 u28 28),(R Z5238 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2385 45),(R Z5638 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3090,Z6412,Z3090,Z3090⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),Z4374,(R Z7680 u88 88),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5336 u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2577 49),(R (R Z5743 u112 112) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3320,Z6562,Z3320,Z3320⟩⟩,⟨⟨Z996,(R Z4516 u100 100),Z996,Z996⟩,⟨(R Z1787 u39 39),(R Z5438 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z5875 u68 68),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3550,(R (R Z6752 u68 68) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,(R Z7177 u28 28),(R u1 Z38 1)⟩,⟨Z1219,(R Z4711 u120 120),Z1219,Z1219⟩,⟨Z2240,(R Z5550 u100 100),Z2240,Z2240⟩,⟨Z3018,(R Z6190 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z505 106),Z4262,(R Z7556 u64 64),(R u106 Z505 106)⟩,⟨Z1409,Z5262,Z1409,Z1409⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5658 u112 112),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6452 u28 28) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z905,Z4411,(R Z7715 u28 28),Z905⟩,⟨(R u29 Z1557 29),Z5361,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2615 113),(R (R Z5774 u100 100) u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3359,Z6596,Z3359,Z3359⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4546,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1838,(R Z5459 u112 112),Z1838,Z1838⟩,⟨Z2828,(R Z5992 u68 68),Z2828,Z2828⟩,⟨Z3596,(R (R Z6822 u68 68) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R Z7286 u64 64),(R u1 Z92 1)⟩,⟨Z1307,Z5193,Z1307,Z1307⟩,⟨(R u45 Z2298 45),(R Z5581 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3041,Z6254,Z3041,Z3041⟩⟩,⟨⟨Z556,Z4306,(R (R Z7587 u28 28) u64 64),Z556⟩,⟨(R Z1464 u76 76),(R Z5298 u112 112),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2512 113),(R Z5679 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3206,(R Z6488 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z933,(R Z4450 u112 112),(R Z7740 u64 64),Z933⟩,⟨(R u93 Z1595 93),(R Z5384 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2663,(R Z5804 u102 102),Z2663,Z2663⟩,⟨Z3456,Z6656,Z3456,Z3456⟩⟩,⟨⟨Z1107,(R Z4580 u100 100),Z1107,Z1107⟩,⟨(R u103 Z2015 103),(R Z5479 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2893,(R (R Z6028 u64 64) u68 68),Z2893,Z2893⟩,⟨Z3644,(R (R Z6855 u64 64) u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4194,(R Z7346 u28 28),(R u1 Z206 1)⟩,⟨Z1349,(R Z5218 u120 120),Z1349,Z1349⟩,⟨(R u109 Z2322 109),(R Z5603 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),Z6368,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4336 u102 102),(R (R Z7639 u28 28) u88 88),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),Z5314,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),(R (R Z5712 u100 100) u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3260,(R Z6528 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z970,Z4492,(R Z7829 u64 64),Z970⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5416,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2731,(R Z5856 u112 112),Z2731,Z2731⟩,⟨Z3501,Z6692,Z3501,Z3501⟩⟩,⟨⟨(R Z1146 u70 70),(R Z4610 u102 102),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u106 Z2177 106),Z5508,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2969 u42 42),(R Z6086 u70 70),(R Z2969 u42 42),(R Z2969 u42 42)⟩,⟨Z3733,(R (R (R Z6971 u28 28) u70 70) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,(R (R Z7125 u28 28) u71 71),(R u65 Z22 65)⟩,⟨(R (R Z1198 u71 71) u88 88),(R Z4698 u112 112),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2219,(R Z5533 u102 102),Z2219,Z2219⟩,⟨Z2994,(R Z6152 u71 71),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z434 65),(R Z4240 u120 120),(R Z7509 u88 88),(R u65 Z434 65)⟩,⟨Z1388,Z5244,Z1388,Z1388⟩,⟨(R u45 Z2398 45),Z5642,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3094,Z6426,Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4382 u100 100),(R (R Z7684 u64 64) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5340,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2587 49),(R Z5747 u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3328,(R Z6568 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z1005,(R Z4520 u102 102),Z1005,Z1005⟩,⟨(R u103 Z1808 103),Z5442,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2785 u102 102),(R (R Z5960 u68 68) u71 71),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3564,(R (R Z6778 u64 64) u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3850,(R Z7231 u88 88),(R u1 Z42 1)⟩,⟨Z1254,(R Z4716 u120 120),Z1254,Z1254⟩,⟨Z2248,(R Z5556 u102 102),Z2248,Z2248⟩,⟨Z3025,Z6200,Z3025,Z3025⟩⟩,⟨⟨(R u12 Z515 12),(R Z4274 u100 100),(R (R Z7567 u28 28) u88 88),(R u12 Z515 12)⟩,⟨Z1440,Z5266,Z1440,Z1440⟩,⟨(R u49 Z2497 49),Z5662,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3158,(R Z6460 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z920,Z4417,(R Z7720 u28 28),Z920⟩,⟨(R u29 Z1567 29),(R Z5368 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2628,(R (R (R Z5779 u100 100) u112 112) u120 120),Z2628,Z2628⟩,⟨Z3384,Z6632,Z3384,Z3384⟩⟩,⟨⟨(R u29 Z1057 29),Z4551,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1879 45),Z5463,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u103 Z2832 103),(R Z6004 u68 68),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3616,(R (R Z6832 u28 28) u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R Z7319 u64 64),(R u1 Z102 1)⟩,⟨Z1327,(R Z5203 u112 112),Z1327,Z1327⟩,⟨(R u45 Z2306 45),Z5585,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,Z6272,Z3045,Z3045⟩⟩,⟨⟨(R Z560 u76 76),Z4313,(R Z7617 u64 64),(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),Z5302,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2516 113),Z5696,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3211,(R Z6496 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z942,(R Z4456 u120 120),(R Z7758 u64 64),Z942⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5388 u102 102),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z5808 u102 102) u112 112),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3463,Z6664,Z3463,Z3463⟩⟩,⟨⟨Z1116,(R Z4587 u100 100),Z1116,Z1116⟩,⟨(R u45 Z2096 45),Z5496,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2921 113),(R Z6046 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3654,(R (R Z6868 u64 64) u68 68),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z4202,(R Z7351 u28 28),(R u14 Z256 14)⟩,⟨Z1355,Z5222,Z1355,Z1355⟩,⟨(R u109 Z2326 109),Z5607,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6382,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4351 u112 112),(R Z7643 u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1494 93),(R Z5318 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2549 113),(R Z5716 u100 100),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3294,Z6534,Z3294,Z3294⟩⟩,⟨⟨Z980,(R Z4496 u112 112),Z7844,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5422 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2742,Z5860,Z2742,Z2742⟩,⟨Z3521,(R Z6712 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z1151,(R Z4619 u102 102),Z1151,Z1151⟩,⟨(R u106 Z2184 106),(R Z5512 u102 102),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2973,(R (R Z6098 u64 64) u70 70),Z2973,Z2973⟩,⟨Z3756,(R Z7017 u70 70),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R (R Z7084 u28 28) u71 71),(R u1 Z4 1)⟩,⟨Z1160,(R Z4680 u120 120),Z1160,Z1160⟩,⟨Z2189,Z5519,Z2189,Z2189⟩,⟨(R u106 Z2982 106),(R Z6118 u71 71),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z314,(R Z4216 u100 100),(R Z7387 u64 64),Z314⟩,⟨Z1360,(R Z5230 u112 112),Z1360,Z1360⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5616 u100 100),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3083,(R Z6400 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4362,(R Z7667 u88 88),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1499 93),Z5326,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2554 113),(R Z5723 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3313 u112 112),Z6548,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z986,Z4506,Z986,Z986⟩,⟨Z1735,Z5429,Z1735,Z1735⟩,⟨Z2750,(R (R Z5865 u112 112) u120 120),Z2750,Z2750⟩,⟨Z3533,(R (R Z6735 u68 68) u71 71),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R (R Z7157 u64 64) u71 71),(R u65 Z30 65)⟩,⟨Z1205,(R Z4703 u112 112),Z1205,Z1205⟩,⟨Z2224,Z5540,Z2224,Z2224⟩,⟨Z3004,(R Z6162 u71 71),Z3004,Z3004⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4250,(R Z7518 u28 28),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1401,Z5252,Z1401,Z1401⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5647 u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3099,Z6436,Z3099,Z3099⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4400,(R Z7690 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5348 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2602 113),Z5752,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,Z6582,Z3339,Z3339⟩⟩,⟨⟨Z1024,(R Z4535 u112 112),Z1024,Z1024⟩,⟨Z1822,(R Z5450 u120 120),Z1822,Z1822⟩,⟨Z2792,(R Z5978 u68 68),Z2792,Z2792⟩,⟨Z3577,(R (R Z6807 u28 28) u68 68),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R Z7242 u28 28),(R u65 Z70 65)⟩,⟨Z1278,Z4723,Z1278,Z1278⟩,⟨(R u12 Z2260 12),Z5574,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3031,Z6218,Z3031,Z3031⟩⟩,⟨⟨Z524,(R Z4293 u112 112),(R Z7576 u88 88),Z524⟩,⟨Z1448,(R Z5276 u100 100),Z1448,Z1448⟩,⟨(R u49 Z2505 49),(R Z5670 u100 100),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3181 u64 64),(R Z6474 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z926,Z4426,(R (R Z7726 u28 28) u64 64),Z926⟩,⟨(R u93 Z1582 93),(R (R Z5373 u100 100) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2648,(R (R Z5784 u100 100) u120 120),Z2648,Z2648⟩,⟨Z3432,Z6644,Z3432,Z3432⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4569 u100 100) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z5470 u100 100),Z1943,Z1943⟩,⟨Z2847,(R Z6014 u68 68),Z2847,Z2847⟩,⟨Z3632,(R Z6841 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R (R Z7332 u28 28) u88 88),(R u65 Z130 65)⟩,⟨Z1335,Z5208,Z1335,Z1335⟩,⟨(R u109 Z2315 109),(R Z5593 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3050,Z6350,Z3050,Z3050⟩⟩,⟨⟨(R u12 Z567 12),Z4318,(R Z7626 u64 64),(R u12 Z567 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5307 u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2522,(R Z5701 u112 112),Z2522,Z2522⟩,⟨Z3237,(R Z6510 u28 28),Z3237,Z3237⟩⟩,⟨⟨Z957,Z4465,(R Z7781 u64 64),Z957⟩,⟨Z1639,Z5407,Z1639,Z1639⟩,⟨(R u49 Z2694 49),(R (R Z5813 u102 102) u120 120),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3489,Z6674,Z3489,Z3489⟩⟩,⟨⟨Z1121,(R (R Z4602 u102 102) u112 112),Z1121,Z1121⟩,⟨(R u109 Z2121 109),(R Z5501 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R Z6062 u70 70),Z2946,Z2946⟩,⟨Z3701,(R (R Z6880 u64 64) u68 68),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3767,(R Z7101 u71 71),(R u1 Z11 1)⟩,⟨Z1169,Z4688,Z1169,Z1169⟩,⟨Z2209,(R Z5523 u102 102),Z2209,Z2209⟩,⟨(R u106 Z2986 106),(R Z6130 u71 71),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4231,(R Z7489 u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1380,Z5234,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5622 u102 102),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3087,(R Z6407 u28 28),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z756 80),Z4368,(R Z7673 u88 88),(R u80 Z756 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5331 u102 102),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2558 113),Z5740,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3317,Z6556,Z3317,Z3317⟩⟩,⟨⟨Z992,Z4511,Z992,Z992⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5433 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2757,(R Z5869 u120 120),Z2757,Z2757⟩,⟨Z3545,(R (R Z6744 u68 68) u71 71),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R (R Z7169 u64 64) u71 71),Z35⟩,⟨Z1212,(R Z4708 u112 112),Z1212,Z1212⟩,⟨Z2237,(R (R Z5546 u100 100) u112 112),Z2237,Z2237⟩,⟨Z3009,(R Z6186 u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4255,Z7547,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1406,Z5256,Z1406,Z1406⟩,⟨(R (R Z2458 u16 16) u64 64),Z5652,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6448 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z896,(R Z4406 u120 120),(R (R Z7704 u28 28) u64 64),Z896⟩,⟨(R u29 Z1554 29),(R Z5353 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),(R (R Z5758 u100 100) u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3353,Z6590,Z3353,Z3353⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4540 u120 120),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1832,(R Z5454 u100 100),Z1832,Z1832⟩,⟨Z2805,(R (R Z5986 u28 28) u68 68),Z2805,Z2805⟩,⟨Z3593,(R (R (R Z6818 u28 28) u68 68) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R (R Z7247 u28 28) u64 64),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),Z4730,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2271 106),(R Z5578 u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3035,(R Z6246 u88 88),Z3035,Z3035⟩⟩,⟨⟨Z551,(R Z4298 u120 120),(R Z7583 u28 28),Z551⟩,⟨Z1457,(R Z5282 u102 102),Z1457,Z1457⟩,⟨(R u113 Z2509 113),(R (R Z5676 u102 102) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3197,(R Z6482 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z930,Z4446,(R (R Z7731 u28 28) u64 64),Z930⟩,⟨(R u93 Z1592 93),(R Z5379 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2652,(R Z5788 u100 100),Z2652,Z2652⟩,⟨Z3452,(R Z6651 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z1096,(R (R Z4574 u100 100) u120 120),Z1096,Z1096⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5476 u102 102) u112 112),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6022 u68 68),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,⟨Z3639,(R Z6849 u68 68),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3958 u120 120),(R Z7340 u88 88),(R u12 Z161 12)⟩,⟨Z1346,(R Z5213 u102 102),Z1346,Z1346⟩,⟨(R u109 Z2319 109),Z5597,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3055,(R Z6360 u28 28),Z3055,Z3055⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4331 u100 100),(R (R Z7636 u28 28) u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1487 93),Z5311,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2526 49),Z5706,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3246,(R Z6518 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z967,Z4472,(R Z7790 u64 64),Z967⟩,⟨(R u80 Z1651 80),(R Z5411 u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2714 113),(R (R Z5853 u112 112) u120 120),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3496,Z6684,Z3496,Z3496⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4606 u102 102) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2174 106),(R Z5505 u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2959,(R Z6078 u70 70),Z2959,Z2959⟩,⟨Z3722,(R Z6952 u70 70),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R (R Z7112 u71 71) u88 88),(R u65 Z19 65)⟩,⟨(R (R Z1195 u71 71) u88 88),(R (R Z4694 u112 112) u120 120),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2213,Z5529,Z2213,Z2213⟩,⟨Z2990,(R Z6146 u71 71),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),(R Z4236 u112 112),(R (R Z7501 u28 28) u88 88),(R u1 Z408 1)⟩,⟨(R Z1384 u28 28),Z5241,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2386 45),(R Z5639 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3091,Z6414,Z3091,Z3091⟩⟩,⟨⟨Z830,Z4376,(R (R Z7681 u64 64) u88 88),Z830⟩,⟨(R u29 Z1507 29),Z5337,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2578 49),(R Z5744 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3321,Z6564,Z3321,Z3321⟩⟩,⟨⟨Z999,(R Z4517 u102 102),Z999,Z999⟩,⟨(R Z1788 u39 39),(R Z5439 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2782 u120 120),(R (R Z5954 u68 68) u70 70),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3555,(R (R Z6753 u28 28) u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3845,(R Z7203 u88 88),(R u1 Z39 1)⟩,⟨(R Z1222 u8 8),(R Z4712 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2241,(R Z5553 u102 102),Z2241,Z2241⟩,⟨Z3019,(R Z6192 u28 28),Z3019,Z3019⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4265,Z7559,(R (R Z506 u76 76) u78 78)⟩,⟨Z1410,(R Z5263 u112 112),Z1410,Z1410⟩,⟨(R u49 Z2490 49),(R Z5659 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6454 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z906,Z4414,(R Z7716 u28 28),Z906⟩,⟨(R u29 Z1564 29),Z5362,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2616 113),(R (R Z5775 u100 100) u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3372,(R Z6598 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z1042,Z4547,Z1042,Z1042⟩,⟨(R Z1839 u40 40),(R Z5460 u120 120),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u103 Z2829 103),(R Z5994 u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3613,(R (R Z6823 u68 68) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R Z7308 u88 88),(R u1 Z99 1)⟩,⟨Z1315,Z5194,Z1315,Z1315⟩,⟨(R u45 Z2300 45),(R Z5582 u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3042,Z6258,Z3042,Z3042⟩⟩,⟨⟨Z557,Z4307,(R Z7596 u64 64),Z557⟩,⟨(R Z1465 u76 76),(R Z5299 u120 120),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2513 113),(R Z5693 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3207,(R (R Z6490 u64 64) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z934,(R Z4451 u112 112),Z7748,Z934⟩,⟨Z1606,(R (R Z5385 u102 102) u112 112),Z1606,Z1606⟩,⟨Z2669,(R Z5805 u102 102),Z2669,Z2669⟩,⟨Z3458,Z6658,Z3458,Z3458⟩⟩,⟨⟨Z1108,(R Z4583 u100 100),Z1108,Z1108⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z5480 u102 102),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨(R u49 Z2895 49),(R (R Z6030 u70 70) u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3645,(R Z6863 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4196,(R Z7347 u28 28),(R u65 Z239 65)⟩,⟨Z1350,Z5219,Z1350,Z1350⟩,⟨(R u109 Z2323 109),(R Z5604 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6374,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4346,(R (R Z7640 u28 28) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5315,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2530 49),(R (R Z5713 u100 100) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3261,(R (R Z6530 u28 28) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z971,(R Z4493 u112 112),Z7833,Z971⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5418,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,(R Z5857 u120 120),Z2734,Z2734⟩,⟨Z3505,Z6696,Z3505,Z3505⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z4611 u102 102),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u106 Z2178 106),Z5509,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2970 u42 42),(R Z6088 u70 70),(R Z2970 u42 42),(R Z2970 u42 42)⟩,⟨Z3735,(R (R Z6975 u70 70) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R (R (R Z7127 u28 28) u64 64) u71 71),(R u65 Z23 65)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4699 u112 112),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2220,Z5536,Z2220,Z2220⟩,⟨Z2999,(R Z6154 u71 71),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),Z4242,(R (R Z7511 u64 64) u88 88),(R u65 Z440 65)⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5643 u112 112) u120 120),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3095,Z6428,Z3095,Z3095⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4383 u100 100),(R Z7685 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),Z5341,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2588 49),(R Z5748 u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3331,Z6574,Z3331,Z3331⟩⟩,⟨⟨Z1008,Z4530,Z1008,Z1008⟩,⟨(R u103 Z1809 103),Z5443,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z5962 u68 68),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3566,(R (R Z6794 u68 68) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7232 u88 88),(R u1 Z43 1)⟩,⟨(R u29 Z1255 29),(R Z4718 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2249 12),(R Z5557 u102 102),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3026,Z6208,Z3026,Z3026⟩⟩,⟨⟨(R u12 Z517 12),(R Z4278 u102 102),(R Z7571 u88 88),(R u12 Z517 12)⟩,⟨Z1441,(R (R Z5268 u100 100) u102 102),Z1441,Z1441⟩,⟨(R u49 Z2498 49),(R Z5666 u100 100),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3175,(R Z6466 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z921,Z4418,(R Z7721 u28 28),Z921⟩,⟨(R u29 Z1568 29),(R Z5369 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2637,(R (R Z5780 u100 100) u112 112),Z2637,Z2637⟩,⟨Z3385,Z6634,Z3385,Z3385⟩⟩,⟨⟨Z1065,Z4552,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5464 u100 100) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2833 103),(R Z6006 u68 68),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3617,(R (R Z6833 u28 28) u68 68),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R Z7320 u88 88),(R u1 Z103 1)⟩,⟨(R Z1328 u28 28),(R Z5204 u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2307 45),Z5586,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3046,Z6274,Z3046,Z3046⟩⟩,⟨⟨(R Z561 u76 76),Z4314,Z7618,(R Z561 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z5303 u112 112) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2517 113),Z5697,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3232 u64 64),(R Z6498 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z943,Z4458,Z7761,Z943⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5389 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2678 u100 100),(R (R Z5809 u102 102) u112 112),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3464,Z6666,Z3464,Z3464⟩⟩,⟨⟨Z1117,(R Z4588 u100 100),Z1117,Z1117⟩,⟨(R Z2107 u42 42),Z5497,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2928 113),(R Z6050 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3656,(R Z6869 u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4206,(R (R Z7352 u28 28) u64 64),(R u14 Z264 14)⟩,⟨Z1356,Z5223,Z1356,Z1356⟩,⟨(R u109 Z2328 109),(R (R Z5612 u100 100) u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6386,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4352 u112 112),(R Z7646 u88 88),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1495 93),Z5321,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2550 113),(R Z5719 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3297,Z6536,Z3297,Z3297⟩⟩,⟨⟨Z981,(R Z4498 u120 120),(R Z7845 u64 64),Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5425,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2743,Z5861,Z2743,Z2743⟩,⟨Z3527,(R (R (R Z6719 u68 68) u70 70) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z1152,(R Z4620 u102 102),Z1152,Z1152⟩,⟨(R u106 Z2185 106),Z5515,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2975 106),(R (R Z6100 u64 64) u70 70),(R u106 Z2975 106),(R u106 Z2975 106)⟩,⟨Z3758,(R (R Z7021 u64 64) u70 70),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R (R Z7094 u64 64) u71 71),(R u1 Z7 1)⟩,⟨Z1161,Z4683,Z1161,Z1161⟩,⟨Z2197,Z5520,Z2197,Z2197⟩,⟨Z2983,(R (R Z6122 u71 71) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z317,(R Z4217 u102 102),Z7390,Z317⟩,⟨Z1375,(R Z5231 u120 120),Z1375,Z1375⟩,⟨(R u45 Z2337 45),(R Z5619 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3084,(R Z6402 u88 88),Z3084,Z3084⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4364,(R Z7668 u88 88),(R (R Z747 u13 13) u16 16)⟩,⟨Z1500,Z5328,Z1500,Z1500⟩,⟨(R u113 Z2555 113),(R Z5724 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3314 u112 112) u120 120),Z6550,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z988,Z4507,Z988,Z988⟩,⟨(R Z1736 u42 42),Z5430,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2751,(R Z5866 u112 112),Z2751,Z2751⟩,⟨Z3536,(R (R (R Z6736 u68 68) u71 71) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7158 u71 71),(R u65 Z31 65)⟩,⟨Z1206,(R Z4704 u112 112),Z1206,Z1206⟩,⟨Z2225,Z5541,Z2225,Z2225⟩,⟨Z3005,(R (R Z6168 u64 64) u71 71),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z462 12),Z4251,(R Z7520 u28 28),(R u12 Z462 12)⟩,⟨Z1402,(R Z5253 u112 112),Z1402,Z1402⟩,⟨(R u109 Z2424 109),(R Z5648 u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3100,Z6440,Z3100,Z3100⟩⟩,⟨⟨Z883,(R Z4402 u112 112),(R (R Z7696 u28 28) u64 64),Z883⟩,⟨(R u93 Z1535 93),Z5350,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2603 113),(R (R Z5755 u100 100) u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3341,Z6584,Z3341,Z3341⟩⟩,⟨⟨Z1030,(R Z4536 u112 112),Z1030,Z1030⟩,⟨Z1826,Z5451,Z1826,Z1826⟩,⟨Z2794,(R Z5980 u68 68),Z2794,Z2794⟩,⟨Z3578,(R Z6808 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R Z7243 u28 28),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),Z4724,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2261 12),Z5575,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3032,(R Z6232 u64 64),Z3032,Z3032⟩⟩,⟨⟨Z525,(R Z4294 u112 112),(R (R Z7577 u64 64) u88 88),Z525⟩,⟨Z1450,(R Z5279 u102 102),Z1450,Z1450⟩,⟨(R u113 Z2506 113),(R Z5671 u100 100),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3182 u64 64),(R Z6476 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z927,(R Z4433 u102 102),(R Z7727 u28 28),Z927⟩,⟨(R u93 Z1583 93),(R Z5376 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2649,(R (R Z5785 u100 100) u120 120),Z2649,Z2649⟩,⟨Z3433,Z6646,Z3433,Z3433⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4570 u100 100) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1945 u40 40),(R Z5471 u100 100),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2853,(R Z6016 u68 68),Z2853,Z2853⟩,⟨Z3633,(R Z6842 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3885,(R Z7336 u88 88),(R (R Z139 u68 68) u71 71)⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R u109 Z2316 109),(R Z5594 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,(R Z6354 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z569 12),Z4320,(R Z7629 u64 64),(R u12 Z569 12)⟩,⟨(R u93 Z1484 93),(R Z5308 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2523 49),(R Z5702 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3242,(R Z6512 u28 28),Z3242,Z3242⟩⟩,⟨⟨Z959,Z4466,Z7782,Z959⟩,⟨(R u80 Z1642 80),(R (R Z5408 u112 112) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2705,(R Z5814 u102 102),Z2705,Z2705⟩,⟨Z3491,Z6676,Z3491,Z3491⟩⟩,⟨⟨Z1128,(R (R Z4603 u102 102) u112 112),Z1128,Z1128⟩,⟨(R u106 Z2165 106),(R Z5502 u112 112),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2947,(R Z6066 u70 70),Z2947,Z2947⟩,⟨Z3706,(R (R Z6906 u28 28) u70 70),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3769,(R (R Z7106 u64 64) u71 71),(R u1 Z13 1)⟩,⟨Z1170,Z4691,Z1170,Z1170⟩,⟨Z2210,Z5526,Z2210,Z2210⟩,⟨Z2987,(R Z6132 u71 71),Z2987,Z2987⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4233 u112 112),(R Z7490 u28 28),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z1381 u28 28),Z5235,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2382,(R Z5623 u102 102),Z2382,Z2382⟩,⟨Z3088,(R Z6408 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R Z776 u71 71),Z4370,(R (R Z7677 u64 64) u88 88),(R Z776 u71 71)⟩,⟨(R u29 Z1504 29),Z5334,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2575,Z5741,Z2575,Z2575⟩,⟨Z3318,Z6558,Z3318,Z3318⟩⟩,⟨⟨Z993,(R Z4514 u100 100),Z993,Z993⟩,⟨Z1765,(R Z5434 u102 102),Z1765,Z1765⟩,⟨Z2769,(R Z5871 u120 120),Z2769,Z2769⟩,⟨Z3546,(R (R Z6746 u68 68) u71 71),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R (R Z7172 u64 64) u71 71),(R u1 Z36 1)⟩,⟨Z1214,(R Z4709 u120 120),Z1214,Z1214⟩,⟨Z2238,(R (R Z5547 u100 100) u120 120),Z2238,Z2238⟩,⟨Z3011,(R Z6187 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u14 Z476 14),Z4257,(R Z7551 u64 64),(R u14 Z476 14)⟩,⟨Z1407,Z5257,Z1407,Z1407⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5654 u102 102),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6450 u28 28) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z897,(R Z4408 u120 120),(R Z7712 u28 28),Z897⟩,⟨(R u29 Z1555 29),(R Z5358 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2613 113),(R (R Z5759 u100 100) u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3355,Z6592,Z3355,Z3355⟩⟩,⟨⟨(R Z1039 u68 68),Z4542,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1833,(R Z5455 u102 102),Z1833,Z1833⟩,⟨(R Z2810 u39 39),(R (R Z5988 u28 28) u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3594,(R (R Z6819 u68 68) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R Z7256 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),Z4731,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5579 u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3037,(R Z6250 u28 28),Z3037,Z3037⟩⟩,⟨⟨Z554,(R Z4300 u120 120),(R Z7585 u28 28),Z554⟩,⟨(R Z1462 u76 76),(R Z5283 u102 102),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2510 113),(R Z5677 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3200,(R Z6484 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z931,Z4447,Z7734,Z931⟩,⟨(R u93 Z1593 93),(R Z5380 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2653,(R (R Z5802 u102 102) u112 112),Z2653,Z2653⟩,⟨Z3454,(R Z6652 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z1101,(R (R Z4576 u100 100) u120 120),Z1101,Z1101⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5477 u102 102) u120 120),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6024 u68 68),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,⟨Z3641,(R Z6850 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3963,(R Z7341 u88 88),(R Z164 u8 8)⟩,⟨Z1347,Z5216,Z1347,Z1347⟩,⟨(R u109 Z2320 109),(R Z5599 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3060,Z6362,Z3060,Z3060⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4332 u100 100),(R (R Z7637 u28 28) u88 88),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1488 93),Z5312,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2527 49),Z5707,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3258,(R Z6520 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z968,(R Z4477 u102 102),Z7818,Z968⟩,⟨(R Z1654 u88 88),(R Z5412 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2719 113),(R Z5854 u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3498,(R Z6688 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R (R Z4608 u102 102) u120 120),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u106 Z2175 106),Z5506,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2961,(R Z6080 u70 70),Z2961,Z2961⟩,⟨Z3724,(R (R Z6958 u64 64) u70 70),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R (R Z7117 u64 64) u71 71) u88 88),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),(R (R Z4695 u112 112) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2214,Z5530,Z2214,Z2214⟩,⟨(R u106 Z2991 106),(R Z6148 u71 71),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4238 u120 120),(R Z7505 u88 88),(R u1 Z420 1)⟩,⟨(R Z1385 u28 28),(R Z5242 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2394 45),Z5640,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3092,Z6416,Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4378,(R Z7682 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5338,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2579 49),(R Z5745 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,(R Z6566 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z1001,(R Z4518 u102 102),Z1001,Z1001⟩,⟨Z1789,Z5440,Z1789,Z1789⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z5956 u68 68) u70 70),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3561,(R (R Z6767 u68 68) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R Z7215 u88 88),(R u1 Z40 1)⟩,⟨(R Z1224 u8 8),(R Z4714 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2242,(R (R Z5554 u102 102) u112 112),Z2242,Z2242⟩,⟨Z3020,Z6194,Z3020,Z3020⟩⟩,⟨⟨Z512,Z4266,(R Z7560 u64 64),Z512⟩,⟨Z1411,(R Z5264 u120 120),Z1411,Z1411⟩,⟨(R u49 Z2492 49),Z5660,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6456 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z907,Z4415,(R (R Z7717 u28 28) u64 64),Z907⟩,⟨(R u29 Z1565 29),(R Z5364 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2617 113),(R Z5776 u100 100),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3375,(R Z6600 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u29 Z1044 29),Z4548,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1843 u40 40),Z5461,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u103 Z2830 103),(R Z5996 u68 68),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3614,(R (R (R Z6828 u64 64) u68 68) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R Z7309 u28 28),(R u1 Z100 1)⟩,⟨Z1316,Z5195,Z1316,Z1316⟩,⟨(R u45 Z2303 45),(R Z5583 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,Z6268,Z3043,Z3043⟩⟩,⟨⟨Z558,Z4308,Z7612,Z558⟩,⟨(R u29 Z1468 29),Z5300,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2514 113),(R Z5694 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3208,(R (R Z6492 u64 64) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z936,(R Z4452 u112 112),(R Z7753 u64 64),Z936⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5386 u102 102) u120 120),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R (R Z2675 u100 100) u120 120),(R Z5806 u102 102),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,⟨Z3460,Z6660,Z3460,Z3460⟩⟩,⟨⟨Z1111,(R Z4584 u100 100),Z1111,Z1111⟩,⟨Z2083,(R Z5494 u112 112),Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R Z6034 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3649,(R Z6864 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4198,(R Z7348 u28 28),(R (R Z244 u70 70) u71 71)⟩,⟨Z1353,Z5220,Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z5605,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6378,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4349 u112 112),(R (R Z7641 u28 28) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5316,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2531 49),(R Z5714 u100 100),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3263,(R (R Z6531 u28 28) u64 64),Z3263,Z3263⟩⟩,⟨⟨Z972,(R Z4494 u112 112),Z7835,Z972⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5419,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2736,(R Z5858 u120 120),Z2736,Z2736⟩,⟨Z3506,(R Z6700 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1148,(R Z4615 u102 102),Z1148,Z1148⟩,⟨(R u106 Z2182 106),Z5510,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2971 u42 42),(R Z6090 u70 70),(R Z2971 u42 42),(R Z2971 u42 42)⟩,⟨Z3739,(R (R Z6987 u28 28) u70 70),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R (R Z7136 u64 64) u71 71),(R u65 Z25 65)⟩,⟨(R Z1200 u71 71),(R Z4700 u112 112),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2221,(R Z5537 u112 112),Z2221,Z2221⟩,⟨Z3000,(R Z6156 u71 71),Z3000,Z3000⟩⟩,⟨⟨(R u65 Z446 65),Z4246,(R Z7515 u28 28),(R u65 Z446 65)⟩,⟨Z1395,Z5246,Z1395,Z1395⟩,⟨(R u109 Z2420 109),(R Z5644 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3096,Z6430,Z3096,Z3096⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4388 u102 102),(R (R Z7686 u64 64) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5342 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2589 49),(R Z5749 u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3333,Z6576,Z3333,Z3333⟩⟩,⟨⟨(R Z1013 u28 28),Z4531,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1815 u100 100),(R Z5445 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2787,(R Z5966 u68 68),Z2787,Z2787⟩,⟨Z3572,(R (R Z6795 u28 28) u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,(R Z7235 u88 88),(R u1 Z44 1)⟩,⟨(R u29 Z1260 29),(R Z4719 u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u12 Z2251 12),(R Z5558 u102 102),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3028,Z6210,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z518 12),(R Z4280 u102 102),(R Z7572 u88 88),(R u12 Z518 12)⟩,⟨Z1443,(R (R Z5272 u100 100) u112 112),Z1443,Z1443⟩,⟨(R u49 Z2500 49),(R (R Z5667 u100 100) u112 112),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3176,(R Z6468 u88 88),Z3176,Z3176⟩⟩,⟨⟨Z922,Z4419,(R (R Z7722 u28 28) u64 64),Z922⟩,⟨(R u29 Z1569 29),Z5370,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2645,(R (R Z5781 u100 100) u112 112),Z2645,Z2645⟩,⟨Z3386,Z6636,Z3386,Z3386⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4553 u100 100) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5467 u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2835 u120 120),(R Z6008 u68 68),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3618,(R (R Z6834 u28 28) u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R Z7321 u28 28),(R u1 Z104 1)⟩,⟨(R Z1329 u28 28),Z5205,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5587,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3047,Z6278,Z3047,Z3047⟩⟩,⟨⟨(R Z562 u76 76),Z4315,(R Z7622 u64 64),(R Z562 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5304 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2518 113),(R (R Z5698 u112 112) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3233 u64 64),(R Z6500 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z944,Z4462,(R Z7762 u64 64),Z944⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5403 u112 112),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2679 u100 100) u120 120),(R (R Z5810 u102 102) u112 112),(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,⟨Z3465,Z6668,Z3465,Z3465⟩⟩,⟨⟨Z1118,(R Z4599 u102 102),Z1118,Z1118⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5498,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2933 113),(R (R Z6054 u70 70) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3672,(R (R Z6873 u64 64) u68 68),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z4210,Z7378,(R u14 Z265 14)⟩,⟨Z1357,(R Z5225 u100 100),Z1357,Z1357⟩,⟨Z2329,(R (R Z5613 u100 100) u120 120),Z2329,Z2329⟩,⟨Z3079,Z6390,Z3079,Z3079⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4354 u120 120),(R (R Z7651 u64 64) u88 88),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1496 93),(R Z5322 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),(R (R Z5720 u102 102) u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3303,Z6542,Z3303,Z3303⟩⟩,⟨⟨Z983,(R Z4499 u120 120),Z7846,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5426 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2747,Z5862,Z2747,Z2747⟩,⟨Z3528,(R (R Z6722 u68 68) u70 70),Z3528,Z3528⟩⟩,⟨⟨Z1154,(R Z4675 u112 112),Z1154,Z1154⟩,⟨(R u106 Z2186 106),(R Z5516 u112 112),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2976,(R Z6102 u71 71),Z2976,Z2976⟩,⟨Z3759,(R Z7022 u70 70),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R (R Z7095 u71 71) u88 88),(R u1 Z8 1)⟩,⟨Z1164,Z4684,Z1164,Z1164⟩,⟨Z2198,Z5521,Z2198,Z2198⟩,⟨(R u106 Z2984 106),(R (R Z6126 u28 28) u71 71),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4219 u102 102),(R Z7391 u64 64),(R Z321 u8 8)⟩,⟨Z1376,Z5232,Z1376,Z1376⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5620 u102 102) u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3085,(R Z6404 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4366,(R Z7669 u88 88),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5329,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2556 113),(R Z5738 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3315 u112 112) u120 120),Z6552,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨Z989,Z4508,Z989,Z989⟩,⟨(R Z1737 u42 42),Z5431,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2752,(R Z5867 u112 112),Z2752,Z2752⟩,⟨Z3538,(R (R Z6742 u68 68) u71 71),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R Z7165 u71 71),(R u65 Z32 65)⟩,⟨Z1208,(R Z4706 u112 112),Z1208,Z1208⟩,⟨Z2235,(R (R Z5542 u100 100) u102 102),Z2235,Z2235⟩,⟨Z3006,Z6170,Z3006,Z3006⟩⟩,⟨⟨(R u14 Z465 14),Z4252,(R (R Z7521 u28 28) u64 64),(R u14 Z465 14)⟩,⟨Z1403,(R Z5254 u120 120),Z1403,Z1403⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5649 u120 120),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3101,Z6444,Z3101,Z3101⟩⟩,⟨⟨Z894,(R Z4403 u112 112),(R Z7698 u28 28),Z894⟩,⟨(R Z1552 u78 78),Z5351,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2604 113),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3351,Z6586,Z3351,Z3351⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z4538 u120 120),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1827,Z5452,Z1827,Z1827⟩,⟨Z2796,(R (R Z5982 u68 68) u88 88),Z2796,Z2796⟩,⟨Z3589,(R Z6811 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3861,(R Z7244 u28 28),(R (R Z87 u68 68) u70 70)⟩,⟨(R u93 Z1286 93),Z4726,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2262 12),Z5576,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3033,Z6238,Z3033,Z3033⟩⟩,⟨⟨Z531,(R Z4295 u112 112),(R Z7581 u28 28),Z531⟩,⟨Z1452,(R (R Z5280 u102 102) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2507 113),(R Z5674 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3183,(R Z6478 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z928,(R Z4434 u102 102),(R (R Z7729 u28 28) u64 64),Z928⟩,⟨(R u93 Z1590 93),(R (R Z5377 u100 100) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2650,(R Z5786 u100 100),Z2650,Z2650⟩,⟨Z3434,Z6648,Z3434,Z3434⟩⟩,⟨⟨Z1091,(R (R Z4571 u100 100) u112 112),Z1091,Z1091⟩,⟨(R Z1948 u40 40),(R Z5472 u100 100),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6018 u68 68),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,⟨Z3635,(R Z6846 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3886,(R Z7337 u88 88),(R u12 Z149 12)⟩,⟨Z1343,Z5210,Z1343,Z1343⟩,⟨(R u109 Z2317 109),Z5595,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R Z6356 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u12 Z574 12),Z4322,Z7630,(R u12 Z574 12)⟩,⟨(R u93 Z1485 93),(R Z5309 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2524 49),(R Z5703 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3243,(R Z6514 u28 28),Z3243,Z3243⟩⟩,⟨⟨Z960,Z4467,(R Z7786 u64 64),Z960⟩,⟨(R u80 Z1644 80),(R Z5409 u112 112),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2708 113),(R Z5815 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3493,Z6678,Z3493,Z3493⟩⟩,⟨⟨Z1139,(R (R Z4604 u102 102) u112 112),Z1139,Z1139⟩,⟨(R u106 Z2166 106),(R Z5503 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2950,(R Z6068 u70 70),Z2950,Z2950⟩,⟨Z3716,(R (R Z6947 u70 70) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3771,(R (R (R Z7107 u28 28) u71 71) u88 88),(R u1 Z14 1)⟩,⟨Z1172,Z4692,Z1172,Z1172⟩,⟨Z2211,(R Z5527 u112 112),Z2211,Z2211⟩,⟨(R u106 Z2988 106),(R Z6134 u71 71),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4234 u112 112),Z7494,(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1382 u28 28),Z5236,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2383 45),(R Z5624 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3089,Z6410,Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4373,(R Z7678 u88 88),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1505 29),(R Z5335 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2576 49),Z5742,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3319,Z6560,Z3319,Z3319⟩⟩,⟨⟨Z995,(R Z4515 u100 100),Z995,Z995⟩,⟨(R Z1786 u39 39),Z5437,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2778,Z5872,Z2778,Z2778⟩,⟨Z3547,(R Z6751 u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R Z7176 u88 88),(R u1 Z37 1)⟩,⟨Z1216,(R Z4710 u120 120),Z1216,Z1216⟩,⟨Z2239,(R Z5548 u100 100),Z2239,Z2239⟩,⟨Z3015,(R Z6188 u88 88),Z3015,Z3015⟩⟩,⟨⟨(R u106 Z495 106),Z4258,Z7552,(R u106 Z495 106)⟩,⟨Z1408,(R Z5259 u102 102),Z1408,Z1408⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5657,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6451 u28 28) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z904,Z4410,(R Z7714 u28 28),Z904⟩,⟨(R u29 Z1556 29),(R Z5359 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2614 113),(R (R Z5760 u100 100) u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3357,Z6594,Z3357,Z3357⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4543,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1834,Z5458,Z1834,Z1834⟩,⟨(R u103 Z2827 103),(R Z5990 u68 68),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3595,(R (R Z6820 u68 68) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,Z7285,(R u1 Z91 1)⟩,⟨Z1304,Z4732,Z1304,Z1304⟩,⟨(R u45 Z2297 45),(R Z5580 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,(R Z6252 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z555,Z4302,(R Z7586 u28 28),Z555⟩,⟨(R Z1463 u76 76),(R Z5284 u102 102),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2511 113),(R Z5678 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3205,(R Z6486 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z932,(R Z4449 u112 112),Z7735,Z932⟩,⟨(R u93 Z1594 93),(R Z5381 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2654,(R (R Z5803 u102 102) u120 120),Z2654,Z2654⟩,⟨Z3455,Z6654,Z3455,Z3455⟩⟩,⟨⟨Z1105,(R Z4578 u100 100),Z1105,Z1105⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5478 u102 102),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6026 u64 64) u68 68),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,⟨Z3642,(R Z6851 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4190,(R (R Z7342 u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1348,(R Z5217 u112 112),Z1348,Z1348⟩,⟨(R u109 Z2321 109),Z5602,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3066,Z6366,Z3066,Z3066⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4334 u102 102),(R (R Z7638 u28 28) u88 88),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1489 93),Z5313,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),(R (R Z5708 u100 100) u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3259,(R Z6524 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z969,(R Z4479 u102 102),Z7825,Z969⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5413 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),(R Z5855 u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3500,Z6690,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z4609 u102 102),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u106 Z2176 106),Z5507,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2964,(R Z6082 u70 70),Z2964,Z2964⟩,⟨Z3729,(R (R Z6959 u70 70) u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R (R Z7123 u28 28) u71 71),(R u65 Z21 65)⟩,⟨(R (R Z1197 u71 71) u88 88),(R (R Z4696 u112 112) u120 120),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2217,Z5531,Z2217,Z2217⟩,⟨(R u106 Z2992 106),(R Z6150 u71 71),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4239 u120 120),(R Z7506 u88 88),(R u1 Z421 1)⟩,⟨Z1386,(R Z5243 u120 120),Z1386,Z1386⟩,⟨(R u45 Z2395 45),Z5641,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3093,Z6424,Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4381 u100 100),(R Z7683 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z5339,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2586 49),(R Z5746 u112 112),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3326,(R Z6567 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z1002,(R Z4519 u102 102),Z1002,Z1002⟩,⟨(R Z1791 u39 39),Z5441,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z5958 u68 68) u71 71),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3563,(R (R Z6768 u28 28) u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R (R Z7227 u28 28) u88 88),(R u1 Z41 1)⟩,⟨(R Z1227 u8 8),(R Z4715 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2247,(R (R Z5555 u102 102) u120 120),Z2247,Z2247⟩,⟨Z3023,Z6198,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z513 12),Z4270,Z7564,(R u12 Z513 12)⟩,⟨Z1412,Z5265,Z1412,Z1412⟩,⟨(R u49 Z2493 49),Z5661,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6458 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z908,Z4416,(R Z7718 u28 28),Z908⟩,⟨(R u29 Z1566 29),Z5367,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2626,(R Z5777 u100 100),Z2626,Z2626⟩,⟨Z3382,Z6630,Z3382,Z3382⟩⟩,⟨⟨(R u29 Z1050 29),Z4550,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨Z2831,(R Z6002 u68 68),Z2831,Z2831⟩,⟨Z3615,(R (R Z6830 u28 28) u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,Z7318,(R u1 Z101 1)⟩,⟨Z1317,(R Z5199 u102 102),Z1317,Z1317⟩,⟨(R u45 Z2304 45),Z5584,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3044,Z6270,Z3044,Z3044⟩⟩,⟨⟨(R Z559 u76 76),Z4310,Z7614,(R Z559 u76 76)⟩,⟨(R u29 Z1469 29),Z5301,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2515 113),Z5695,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3209,(R Z6494 u28 28),Z3209,Z3209⟩⟩,⟨⟨Z941,(R Z4454 u120 120),Z7754,Z941⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5387 u102 102),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2676 u120 120),(R (R (R Z5807 u102 102) u112 112) u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3462,Z6662,Z3462,Z3462⟩⟩,⟨⟨Z1114,(R Z4586 u100 100),Z1114,Z1114⟩,⟨(R u45 Z2095 45),(R Z5495 u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2907 49),(R Z6038 u70 70),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3651,(R Z6866 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4200,(R Z7349 u28 28),(R u14 Z255 14)⟩,⟨Z1354,Z5221,Z1354,Z1354⟩,⟨(R u109 Z2325 109),Z5606,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3076 u28 28),Z6380,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4350 u112 112),(R (R (R Z7642 u28 28) u64 64) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5317 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),(R Z5715 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3291,(R (R Z6532 u28 28) u64 64),Z3291,Z3291⟩⟩,⟨⟨Z979,(R Z4495 u112 112),(R Z7836 u64 64),Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2737,(R Z5859 u120 120),Z2737,Z2737⟩,⟨Z3508,(R Z6708 u64 64),Z3508,Z3508⟩⟩,⟨⟨Z1149,(R Z4616 u102 102),Z1149,Z1149⟩,⟨(R u106 Z2183 106),(R Z5511 u100 100),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2972 u42 42),(R Z6094 u70 70),(R Z2972 u42 42),(R Z2972 u42 42)⟩,⟨Z3741,(R (R (R Z6991 u28 28) u64 64) u70 70),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,(R Z7154 u71 71),(R u65 Z26 65)⟩,⟨Z1202,(R Z4701 u112 112),Z1202,Z1202⟩,⟨Z2222,(R Z5538 u120 120),Z2222,Z2222⟩,⟨Z3002,(R Z6158 u71 71),Z3002,Z3002⟩⟩,⟨⟨Z455,Z4247,(R Z7516 u28 28),Z455⟩,⟨Z1396,(R Z5248 u100 100),Z1396,Z1396⟩,⟨(R u109 Z2421 109),(R Z5645 u112 112),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3097,Z6432,Z3097,Z3097⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4398,(R (R Z7687 u64 64) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5343 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2590 49),Z5750,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3335,Z6578,Z3335,Z3335⟩⟩,⟨⟨Z1017,Z4532,Z1017,Z1017⟩,⟨Z1820,Z5448,Z1820,Z1820⟩,⟨Z2789,(R Z5968 u68 68),Z2789,Z2789⟩,⟨Z3574,(R (R Z6805 u64 64) u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3856,(R (R Z7237 u64 64) u88 88),(R u1 Z45 1)⟩,⟨(R u29 Z1266 29),(R Z4720 u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u12 Z2252 12),(R Z5572 u112 112),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3029,Z6212,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z519 12),Z4290,(R Z7573 u88 88),(R u12 Z519 12)⟩,⟨Z1444,(R (R Z5273 u100 100) u120 120),Z1444,Z1444⟩,⟨(R u49 Z2502 49),(R (R Z5668 u100 100) u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3179 u64 64),(R Z6470 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z923,Z4420,(R Z7724 u28 28),Z923⟩,⟨(R u93 Z1580 93),Z5371,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2646,(R (R Z5782 u100 100) u112 112),Z2646,Z2646⟩,⟨Z3388,Z6638,Z3388,Z3388⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4556 u100 100) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,(R (R Z5468 u100 100) u112 112),Z1931,Z1931⟩,⟨Z2841,(R Z6010 u68 68),Z2841,Z2841⟩,⟨Z3619,(R (R (R Z6838 u28 28) u64 64) u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,Z7330,(R u65 Z128 65)⟩,⟨(R Z1330 u28 28),Z5206,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2313 109),(R Z5588 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3048,(R Z6291 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R Z563 u76 76),Z4316,Z7623,(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5305 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2519 113),(R Z5699 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3234 u64 64),(R Z6506 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z953,Z4463,Z7776,Z953⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5404 u120 120),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2680 u100 100) u120 120),(R (R Z5811 u102 102) u120 120),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,⟨Z3467,(R Z6670 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1119,(R Z4600 u102 102),Z1119,Z1119⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5499 u112 112) u120 120),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2934 113),(R (R Z6058 u28 28) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3675,(R Z6876 u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4212,(R Z7382 u64 64),(R u14 Z267 14)⟩,⟨Z1358,(R Z5226 u102 102),Z1358,Z1358⟩,⟨(R u45 Z2331 45),(R Z5614 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3080,Z6394,Z3080,Z3080⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4356 u120 120),(R Z7654 u88 88),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1497 93),(R Z5323 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),(R (R Z5721 u102 102) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6544,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z984,Z4502,Z984,Z984⟩,⟨Z1712,(R Z5427 u120 120),Z1712,Z1712⟩,⟨Z2748,(R (R Z5863 u112 112) u120 120),Z2748,Z2748⟩,⟨Z3530,(R (R (R Z6730 u64 64) u68 68) u70 70),Z3530,Z3530⟩⟩,⟨⟨Z1155,(R Z4676 u112 112),Z1155,Z1155⟩,⟨(R u106 Z2187 106),(R Z5517 u120 120),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2978 106),(R Z6106 u71 71),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨Z3760,(R Z7029 u70 70),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40211 ok40211)
