import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s35548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743041) (lf 134153707094086) (lf 57349)) (node (lf 10478164980977407000588) (lf 139648178307096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 7896026217641687826484) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1153059507275825232) (lf 14967038111) (lf 14967038111))) (node (node (lf 83572548509828) (lf 3309863) (lf 8781478938181588418608) (lf 83572548509828)) (node (lf 59926672416805) (lf 98966515908636) (lf 59926672416805) (lf 59926672416805)) (node (lf 860231) (lf 131955623329876) (lf 860231) (lf 860231)) (node (lf 15638257863) (lf 9002839845076273135624) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 3162479) (lf 9445795924111591833670) (lf 1187857)) (node (lf 106114751783057) (lf 9371900839435329765406) (lf 106114751783057) (lf 106114751783057)) (node (lf 999913480043151502) (lf 1044920335231418382) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9372026984762366017710) (lf 8781713105571002810380) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6641530511650192507012) (lf 98965710602256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 7527055302971760164908) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1130504672680280102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134706483601589) (lf 7674638250666331865110) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 135256305746036) (lf 2483134469)) (node (lf 999886538786652302) (lf 9371864807339775852568) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 123157382692916) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 7674476113383164837896) (lf 843877) (lf 843877))) (node (node (lf 81000834017446539126980612) (lf 3211577) (lf 9445624775231123537968) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 9371900838335818137628) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 738675560167014408) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 9445669789237164769288) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015049) (lf 3228023) (lf 97316511015049) (lf 97316511015049)) (node (lf 7717953587) (lf 98967723868206) (lf 7717953587) (lf 7717953587)) (node (lf 15101206733) (lf 1130493676490096662) (lf 15101206733) (lf 15101206733)) (node (lf 62129454063665) (lf 7674728318260832927758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615985504407) (lf 6715398548333900709904) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 7527136367765052981292) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 1130511270421233712) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 9445777883324803252246) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1105927) (lf 3326223) (lf 9445624768634053771300) (lf 1105927)) (node (lf 98967590576260) (lf 86871887822876) (lf 98967590576260) (lf 98967590576260)) (node (lf 141300197695665) (lf 8855401025763917086774) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852597349) (lf 96766150443016) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552966797) (lf 3260743) (lf 9445615772429915291704) (lf 112711552966797)) (node (lf 131403519221931) (lf 6420241643651337650206) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 6789077436038792790028) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 5756068777307456864272) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 139650057355316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 16845832248) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 107762072190996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026205551489900678) (lf 8855301925681393827856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (node (lf 17249001705) (lf 114360350015526) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 8707755006783841157158) (lf 11208351879)) (node (lf 126455515504774) (lf 7822194192156302082076) (lf 126455515504774) (lf 126455515504774)) (node (lf 125358017388676) (lf 9371909865326282195008) (lf 125358017388676) (lf 125358017388676)) (node (lf 16443547813) (lf 9445480638052814864392) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 3490145) (lf 8707800059272789360708) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 8855247890182446678046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735787) (lf 7231916387398939181068) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86321931657363) (lf 7526974222785304559632) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 131955086458956) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 17181925504) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913395) (lf 8707908119275567382548) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094446217) (lf 7822122132363240767512) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 9371810776238875213870) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 1044943975603830854) (lf 14832804045) (lf 14832804045)) (node (lf 2089211) (lf 108863999754296) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1106053) (lf 17249067249) (lf 129756331606096) (lf 1106053)) (node (lf 103914386137229) (lf 7822203197156533583896) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 7822284277342989189172) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 1130537662458789992) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3457325) (lf 8560172052492199690288) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 100066027552796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094341) (lf 139652339056726) (lf 7047094341) (lf 7047094341)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854089) (lf 3342703) (lf 8707908152260916215888) (lf 26939175854089)) (node (lf 132504104607917) (lf 9372026940224896368670) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071978770662473870) (lf 16845537300) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946257) (lf 140747018862606) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957683957892) (lf 116557896908816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 95669054717996) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510272597) (lf 1130512369261789222) (lf 6510272597) (lf 6510272597)) (node (lf 134705544077493) (lf 7674674279463350894614) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 7231916400593078714404) (lf 4630814725)) (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 7822284278442500816950) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 7674485120582419595272) (lf 942183) (lf 942183))) (node (node (lf 95118293049483) (lf 3473723) (lf 8707908134668730171440) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 9372026939125384740892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 1130500272620437512) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943787) (lf 9003074032256896827400) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 3449251) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388627) (lf 117659421818926) (lf 12282388627) (lf 12282388627)) (node (lf 15101206673) (lf 936833944711200790) (lf 15101206673) (lf 15101206673)) (node (lf 111225898279994892218925104) (lf 8560226076996030562318) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782161559) (lf 95667175669776) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007699) (lf 1044931880975925296) (lf 1007699) (lf 1007699)) (node (lf 17114783959) (lf 9445804904922567524374) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4764803079) (lf 3358995) (lf 9445795905419894161444) (lf 4764803079)) (node (lf 1026919682631049348) (lf 98966515908636) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1153027620231151792) (lf 139650191573046) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 114358336749576) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980976582794) (lf 3391821) (lf 9002902921859335503928) (lf 7527046286980976582794)) (node (lf 105015240155279) (lf 7527046288075924013086) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960662733) (lf 1153006725885853704) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218402152620) (lf 101164465455116) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 6715299469142098378768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 123157516910646) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 16845946950) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 129752305074196) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31337759301653) (lf 8855355968876922372112) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 98967723868206) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130512371275055172) (lf 1663131) (lf 1663131)) (node (lf 17248985273) (lf 140748629475366) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 9002947947960004640806) (lf 13356032135)) (node (lf 3154485291) (lf 9371720694350722990108) (lf 3154485291) (lf 3154485291)) (node (lf 1468229559387742214) (lf 139650862661696) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449944167) (lf 7674638242969750470664) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 3195235) (lf 9003074065242245660740) (lf 9731956871)) (node (lf 62125695688749) (lf 9371765731446508404766) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966988999) (lf 1130534357749841932) (lf 14966988999) (lf 14966988999)) (node (lf 16175194343) (lf 7231952416195958210572) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670547) (lf 86871082516496) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 123159530176596) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 882795697320525860) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 101165136543766) (lf 16577880243) (lf 16577880243))) (node (node (lf 828746454143238280) (lf 6346391613663047041048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 112161863598126) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130534361642156102) (lf 6510338135) (lf 6510338135)) (node (lf 70927023792239) (lf 140749837434936) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1204359) (lf 17248952545) (lf 129757942218856) (lf 1204359)) (node (lf 990895282651873428) (lf 9371756720948718764056) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 7822338320538517733428) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695248) (lf 1130537662727225452) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1155085) (lf 3457327) (lf 9076680886557006659632) (lf 1155085)) (node (lf 95119232770189) (lf 9371810766343270563868) (lf 95119232770189) (lf 95119232770189)) (node (lf 7046995977) (lf 698134917183275016) (lf 7046995977) (lf 7046995977)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 3482023) (lf 9445795929609149972560) (lf 44531361882121)) (node (lf 1080969475564880044) (lf 100067101294636) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5436448785) (lf 1130511268542185492) (lf 5436448785) (lf 5436448785)) (node (lf 62129856913457) (lf 6789194530728616263694) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47830836387863) (lf 6420241635954756255760) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 7822230229749414133804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712729) (lf 1130531060959739942) (lf 712729) (lf 712729)) (node (lf 69826975260727) (lf 8707745990788493377558) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 7231952429390097743908) (lf 13221568645)) (node (lf 1315106070263595045) (lf 6420178592157042720796) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11806208975238779568176) (lf 7822338321638029361206) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 8707529810309797806088) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743109) (lf 3408193) (lf 9003074054247129382960) (lf 95117487743109)) (node (lf 61026184060967) (lf 98966650126366) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 891797947497889800) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 9445831918823750402056) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7674638247921714299016) (lf 3359103) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482805) (lf 139649654702126) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 11007123492) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107185) (lf 8707908115977032499214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615985488007) (lf 9371756716550672252944) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526455) (lf 112161729380396) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 1130537658700693552) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 108862657576996) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617434119) (lf 3162391) (lf 8560081975002093977638) (lf 2617434119)) (node (lf 1324114368627269638) (lf 117658213859356) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5704884293) (lf 112163071557696) (lf 5704884293) (lf 5704884293)) (node (lf 15906709733) (lf 135249057988616) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204107) (lf 3277145) (lf 9445669815625443835960) (lf 17043571204107)) (node (lf 131403384971407) (lf 9371720695450234617886) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 1130494775330652172) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 127552744914956) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 29139004497941) (lf 7895891089861657165840) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 16846225512) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419117745) (lf 8560081965106489327636) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825410071) (lf 116557896908816) (lf 3825410071) (lf 3825410071)) (node (lf 1564843) (lf 7896026214343152943150) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130531062973005892) (lf 6510321741) (lf 6510321741)) (node (lf 1153056760913526968) (lf 114361021104176) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 9739988966106397196292) (lf 3227941) (lf 9003074048749571244070) (lf 9739988966106397196292)) (node (lf 11611234443) (lf 7822203199355556839452) (lf 11611234443) (lf 11611234443)) (node (lf 126458200121478) (lf 8855401037858544992332) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986864231) (lf 9002803816279254106120) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911371) (lf 3178857) (lf 9445831951809099235396) (lf 96217938911371)) (node (lf 35737416605713) (lf 105563719991326) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730767) (lf 747682759824424974) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 9445561705045130936332) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525703317) (lf 6715326490739862650896) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258023) (lf 1753174) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 1044925283906158628) (lf 65426781003799) (lf 65426781003799)) (node (lf 64328208916533) (lf 127553416003606) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 253979) (lf 94568200896536) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 116559910174766) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1130531063778312272) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 129755526299716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 872488965) (lf 3187075) (lf 135255768875116) (lf 872488965)) (node (lf 10551960965571011592206) (lf 7896071238244798824472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 116560312827956) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 5239505895649074839560) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42334217707533) (lf 3244337) (lf 8707755012281399296048) (lf 42334217707533)) (node (lf 130304007577765) (lf 9371864809538799108124) (lf 130304007577765) (lf 130304007577765)) (node (lf 860169) (lf 1130484879457419272) (lf 860169) (lf 860169)) (node (lf 131957033582820) (lf 8560226073697495678984) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10035389090457605750792) (lf 3277173) (lf 9003074085033454960744) (lf 10035389090457605750792)) (node (lf 1080969475564863632) (lf 117659287601196) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7584096337) (lf 1130531059751780372) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695729) (lf 8707655914397899292686) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87421443301523) (lf 7822194185559232315408) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 7084369473998944649260) (lf 1515577) (lf 1515577)) (node (lf 794649) (lf 1130537658029604902) (lf 794649) (lf 794649)) (node (lf 13798732086116386390070) (lf 8707800033984021921814) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 8707745998485074772004) (lf 11074183301)) (node (lf 99517413499013) (lf 7526983236581629083676) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705568816) (lf 7896161326730020814902) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990891) (lf 6789077433839769534472) (lf 1990891) (lf 1990891))) (node (node (lf 112711552868493) (lf 3522881) (lf 7674728341350577111096) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 123155906297886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 1044920334828765192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 7674485122781442850828) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 117659824472116) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 11811553307) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 6789077440436839301140) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6715326495144419672198) (lf 7896026197850478526480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 116559775957036) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 936849887965347896) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 135250937036836) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 7674728331454972461094) (lf 10134560903)) (node (lf 127005875364007) (lf 139648446742556) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311429) (lf 116561118134336) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 8707601867903835865096) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 3318163) (lf 9445804923614265196600) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 8855220868584682405918) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 1130511268005314572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 140746884644876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 85771570872336) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 1572928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 16510050422) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107209818288) (lf 8707691946493453205524) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3825410057) (lf 123154966773776) (lf 3825410057) (lf 3825410057)) (node (lf 1466523) (lf 7527136368864564609070) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 1130537660042870852) (lf 6241755165) (lf 6241755165)) (node (lf 140753864818872) (lf 134152230699056) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 684626317392527492) (lf 3162407) (lf 7305739412282139934768) (lf 684626317392527492)) (node (lf 1053937981860438154) (lf 9371729701549977747484) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 4765294601) (lf 9372026965513663807564) (lf 4765294601) (lf 4765294601)) (node (lf 7986798631) (lf 7305739390291907379208) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480967) (lf 3244397) (lf 9445669823322025230406) (lf 10671480967)) (node (lf 11216124826914795126800) (lf 112160789856286) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966907023) (lf 891797947900542990) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 8560226075896518934540) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626117) (lf 86871082516496) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 1966192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 1130537657895387172) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724904574675183108148) (lf 6493992586751244533782) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269907) (lf 112160387203096) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 123156980039726) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1098992668690514000) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099197104318) (lf 140750642741316) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 155653) (lf 70927023611969) (lf 135253218738246) (lf 155653)) (node (lf 10478164998020038606868) (lf 6641602569237720039448) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 100067638165556) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 1130533264412213352) (lf 2089183) (lf 2089183))) (node (node (lf 1138699) (lf 3326247) (lf 9445561724836340236336) (lf 1138699)) (node (lf 59926672416781) (lf 7527091322972686172188) (lf 59926672416781) (lf 59926672416781)) (node (lf 581641) (lf 139652204838996) (lf 581641) (lf 581641)) (node (lf 15638257831) (lf 9445561702846107680776) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 3244399) (lf 9445804931310846591046) (lf 9346855575561)) (node (lf 132504104607919) (lf 117658348077086) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071971074081079438) (lf 1130531059349127182) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 96766553096206) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 100065222246416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 7822203208151649861676) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 882796796832153638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547861) (lf 8707655918795945803798) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 140753863966836) (lf 4630618117)) (node (lf 999903581552459926) (lf 116558433779736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325175) (lf 131953475846196) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 9445363544462503018504) (lf 876645) (lf 876645))) (node (node (lf 86321394720907) (lf 3277113) (lf 8560226095687728234544) (lf 86321394720907)) (node (lf 8707709976289488486564) (lf 117658213859356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1925323) (lf 1130493675550572552) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 8707908112678497615880) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282405043) (lf 105564793733166) (lf 12282405043) (lf 12282405043)) (node (lf 16174948557) (lf 1130500273559961622) (lf 16174948557) (lf 16174948557)) (node (lf 70926083956785) (lf 9445615749340171108366) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 118208171548823) (lf 7084333429808762830864) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405154423445291032) (lf 7822284272944942678060) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778315) (lf 1130512369932877872) (lf 778315) (lf 778315)) (node (lf 16577880279) (lf 8781713111068560949270) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1006706695) (lf 3375377) (lf 8707908128071660404772) (lf 1006706695)) (node (lf 125356406571173) (lf 9371657643955939688476) (lf 125356406571173) (lf 125356406571173)) (node (lf 869299194305118384) (lf 117659958689846) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 101164197019656) (lf 7047258149) (lf 7047258149))) (node (node (lf 6346382602072256233604) (lf 3342663) (lf 7674737348549831868472) (lf 6346382602072256233604)) (node (lf 105015240155303) (lf 6641602572536254922782) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 1130537656016338952) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057627309) (lf 8707538819708075819020) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 5829855753602429288464) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 13154607172) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 108861583835156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7896026205551422750854) (lf 105562780467216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 9372026947921477763116) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (node (lf 17249001657) (lf 129753513033766) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 9445624769733565399078) (lf 13355835527)) (node (lf 126456052375686) (lf 7895981168451274506268) (lf 126456052375686) (lf 126456052375686)) (node (lf 125358554259588) (lf 123158187999296) (lf 125358554259588) (lf 125358554259588)) (node (lf 15369543845) (lf 6789194527430081380360) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 3514795) (lf 9002947964452679057476) (lf 9731956875)) (node (lf 1450033) (lf 98966650126366) (lf 1450033) (lf 1450033)) (node (lf 14027415751) (lf 1044920335097200652) (lf 14027415751) (lf 14027415751)) (node (lf 16175194347) (lf 7674638245168773726220) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516071190675) (lf 7822122127965194256400) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 1671244) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 1130494776941264932) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 9445777882225291624468) (lf 16577896691) (lf 16577896691))) (node (node (lf 828746454143238280) (lf 85772107743256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 7822338317239982850094) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1130531063107223622) (lf 14832803997) (lf 14832803997)) (node (lf 2056435) (lf 114361557975096) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138821) (lf 17249067233) (lf 130855843250256) (lf 1138821)) (node (lf 121506572181645) (lf 8855220865286147522584) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 7896071253637961613364) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 1130538761970434152) (lf 6510338129) (lf 6510338129))) (node (node (lf 13624254603) (lf 3506477) (lf 8707746005082144538672) (lf 13624254603)) (node (lf 97318390292645) (lf 7527136358968959959068) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436383241) (lf 131956428636256) (lf 5436383241) (lf 5436383241)) (node (lf 16577781927) (lf 9002893888271801679880) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 3375473) (lf 8781695128555888640080) (lf 44531361898505)) (node (lf 132503030833297) (lf 139648580960286) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 1130493676355878932) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 6494001589552452780046) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957885309060) (lf 131951059927056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 9371729710346070769708) (lf 105015642742935) (lf 105015642742935)) (node (lf 712789) (lf 936839992360697894) (lf 712789) (lf 712789)) (node (lf 1103514964915290292) (lf 8707691947592964833302) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 7305703376888051138596) (lf 9463472261)) (node (lf 29140078338053) (lf 139648178307096) (lf 29140078338053) (lf 29140078338053)) (node (lf 9371810785588483047582) (lf 7896071254737473241142) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942187) (lf 9445372551661757775880) (lf 942187) (lf 942187))) (node (node (lf 112710479093899) (lf 3506491) (lf 8781695110963702595632) (lf 112710479093899)) (node (lf 8707709976289488437388) (lf 139648446742556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 1130504670667014152) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 9445795890026731372552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 3187075) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308953267) (lf 123156980039726) (lf 16308953267) (lf 16308953267)) (node (lf 16174948497) (lf 1130533258909286422) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107241) (lf 9002947934765865107470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488019) (lf 7527082309176361648144) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 9371810775139363586092) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007691) (lf 1130531061630828592) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 9445831926520331796502) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1543626759) (lf 3178773) (lf 9445804912619148918820) (lf 1543626759)) (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119024) (lf 7822338327135587500096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 127552476479496) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980775231620) (lf 3490125) (lf 9445624779629170049080) (lf 7527046286980775231620)) (node (lf 131404458762415) (lf 7822194193255813709854) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301325) (lf 1153059502443986952) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855504637150434525356) (lf 107761535320076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 7084234350616960499728) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 131953610063926) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852433477) (lf 13959913552) (lf 7852433477) (lf 7852433477)) (node (lf 141303419314385) (lf 134150351650836) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910037) (lf 112159850332176) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 7084369475098456277038) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 936856485035114564) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443580601) (lf 101166881374256) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 9445669805729839185958) (lf 7305658333200028598407)) (node (lf 3020251147) (lf 6715398554930970476572) (lf 3020251147) (lf 3020251147)) (node (lf 15503909063) (lf 7896161338824648720460) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 8560081958509419560968) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938927759) (lf 3228003) (lf 9445795923012080205892) (lf 96217938927759)) (node (lf 35737416622097) (lf 7527136360068471586846) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040730823) (lf 1130538755796418572) (lf 16040730823) (lf 16040730823)) (node (lf 132507192058031) (lf 7674674273965792755724) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 6346391609265000529936) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 131955623329876) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667591) (lf 1130511269615927332) (lf 7986667591) (lf 7986667591)) (node (lf 16309182643) (lf 107762206408726) (lf 16309182643) (lf 16309182643))) (node (node (lf 101165338640520) (lf 7084261376612771282968) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575901) (lf 9371864819434403758126) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1130537660177088582) (lf 8523620447) (lf 8523620447)) (node (lf 115457138711704186634747966) (lf 108864805060676) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1204363) (lf 17248952513) (lf 135255500439656) (lf 1204363)) (node (lf 990895282651873420) (lf 100065759117336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 8855355988668131672116) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 1130537662861443182) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 24740957888523) (lf 3506479) (lf 9445615768031868780592) (lf 24740957888523)) (node (lf 130303739125901) (lf 7822338307344378200092) (lf 130303739125901) (lf 130303739125901)) (node (lf 860241) (lf 1130480481410842632) (lf 860241) (lf 860241)) (node (lf 1621357445551800420) (lf 8707754990291166740488) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 44533509398541) (lf 3178869) (lf 9445804936808404729936) (lf 44533509398541)) (node (lf 1080961229026328720) (lf 105564659515436) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 1130512368053829652) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202545) (lf 7231916388498450808846) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 30238650327059) (lf 6641602564839673528336) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 7896017206044386557996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 1130533259983028262) (lf 794709) (lf 794709)) (node (lf 69826975162423) (lf 9445615753738217619478) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 9002839860469435924516) (lf 10000375941)) (node (lf 1315106069726666756) (lf 6641539521041959993372) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 96718788228421268288241712) (lf 8855355989767643299894) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 9445399573259522048008) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787525) (lf 3440961) (lf 9445804919216218685488) (lf 112709673787525)) (node (lf 61026184060943) (lf 100066161770526) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1130512367248523272) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749316948012) (lf 9445840926023005159432) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 936845489248256140) (lf 3383707) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353681) (lf 16845668388) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363561) (lf 8781713106670514438158) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532423) (lf 7084369458605781860368) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639129) (lf 9371864818334892130348) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 1130538758212337712) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 114360215797796) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4764917767) (lf 3277079) (lf 8707655927592038826022) (lf 4764917767)) (node (lf 1324114369164140550) (lf 123155772080156) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 11953940565911115702276) (lf 9371864829330008408128) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443580645) (lf 140746616209416) (lf 16443580645) (lf 16443580645))) (node (node (lf 25839664226315) (lf 3359067) (lf 8781713129760258621496) (lf 25839664226315)) (node (lf 131404458746023) (lf 6715398556030482104350) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 1130500272888872972) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 83572547584016) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 117660629778496) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 15838961772) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107210014928) (lf 9445525680646158417940) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31337759285257) (lf 9371900831738748370960) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 8855256906177794457646) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 1130533261996294212) (lf 6510321693) (lf 6510321693)) (node (lf 140753999134904) (lf 127555160834096) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 84122371432583) (lf 3260709) (lf 9445795906519405789222) (lf 84122371432583)) (node (lf 15772000427) (lf 7895990175650529263644) (lf 15772000427) (lf 15772000427)) (node (lf 5436399685) (lf 117661435084876) (lf 5436399685) (lf 5436399685)) (node (lf 7449927751) (lf 9076590792574226530312) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480971) (lf 3211625) (lf 9445840959008353992772) (lf 10671480971)) (node (lf 62126769446957) (lf 9371810767442782191646) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040681671) (lf 1130504671069667342) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 7305793435686459179020) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190661) (lf 7084261372214724771856) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258007) (lf 139652339056726) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 1130531060825522212) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675403390463279156) (lf 134150485868566) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 221203) (lf 95667712540696) (lf 221203) (lf 221203)) (node (lf 12953559221) (lf 9371900848231422787630) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 1130533262801600592) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 130855037943876) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1409359877) (lf 3227907) (lf 140753327095916) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 105563317338136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 8855401024664405458996) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 76974940848136) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 24740957888517) (lf 3391797) (lf 8781541988576371720240) (lf 24740957888517)) (node (lf 103915728511117) (lf 7896161312436369653788) (lf 103915728511117) (lf 103915728511117)) (node (lf 1486246156249423882) (lf 1130485978969063432) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 1925227) (lf 8707800026287440527368) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605734408) (lf 3342709) (lf 9445831971600308535400) (lf 10035389090457605734408)) (node (lf 1466419) (lf 131952938975276) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1130537656821645332) (lf 6510223377) (lf 6510223377)) (node (lf 70926084186193) (lf 9445525677347623534606) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 100615582834835) (lf 8855211853688846254096) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 7822239236948668891180) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634328) (lf 1130538757541249062) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 13798732086116386258998) (lf 9002947939163911618582) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 8781532974780047196196) (lf 13221666949)) (node (lf 125906229502117) (lf 7822131141761518780444) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664571351088) (lf 8855392018564662329398) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 133056612319460) (lf 7674521149379438624776) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 95118293049477) (lf 3547567) (lf 8707746009480191049784) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 131951999451166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 1130531058946473992) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873069) (lf 5534689831825006821388) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 123157382692916) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 11812429872) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363505) (lf 8707538824106122330132) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7895918115861830975622) (lf 100065222246416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 9371900847131911159852) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 1130517868027969592) (lf 1827019) (lf 1827019)) (node (lf 17249001717) (lf 140748495257636) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 8707745999584586399782) (lf 11208302727)) (node (lf 127005338427527) (lf 6420241642551826022428) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377182341) (lf 9371900858127027437632) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 8781388844198808289288) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750407) (lf 3375457) (lf 8707755023276515573828) (lf 25840603750407)) (node (lf 8781442908838841073806) (lf 95668115193886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 891797947766325260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584177088541573222) (lf 6494001588452941152268) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801122309) (lf 6346382602065745772560) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 139650862661696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 16846340214) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464106941382832) (lf 9445615752638705991700) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84122774184073) (lf 131951059927056) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 7822284274044454305838) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1130538759554515012) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 135251742343216) (lf 1040507) (lf 1040507)))) (node (node (node (lf 79174032212100) (lf 3211559) (lf 7674674293757002055728) (lf 79174032212100)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 663623) (lf 139651667968076) (lf 663623) (lf 663623)) (node (lf 6912794663) (lf 7674674271766769500168) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3260781) (lf 8707908146763358076998) (lf 11745222791)) (node (lf 106114751783085) (lf 9371864810638310735902) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040648847) (lf 1130512367651176462) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 9445669791436188024844) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 9371657637358869921808) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 139654083887216) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1130538757407031332) (lf 135804116066455) (lf 135804116066455)) (node (lf 1675403389523623988) (lf 8707601875600417259542) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1269899) (lf 116558433779736) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 131953073193006) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 1130537660848177232) (lf 15101321375) (lf 15101321375)) (node (lf 9408965512754617893054) (lf 114362497499206) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155659) (lf 70926084087873) (lf 140750776959046) (lf 155659)) (node (lf 10478164998020038606860) (lf 7822194189957278826520) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 9371765743541136310324) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 1071984265065775208) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3375405) (lf 7305793455477668479024) (lf 1006739467)) (node (lf 59926403915789) (lf 7822239228152575868956) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047012361) (lf 131955757547606) (lf 7047012361) (lf 7047012361)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 3285391) (lf 9445831952908610863174) (lf 26939175854093)) (node (lf 132503030849681) (lf 9371909846634584522782) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071978771065159822) (lf 1071941932995690510) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856946281) (lf 114358739402766) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957885309074) (lf 105562780467216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 7895990184446622285868) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 1130511269750145062) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547829) (lf 9002803823975835500566) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 140753998184566) (lf 2483200005)) (node (lf 999903581552459918) (lf 9371900836136794882072) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 9372026952319524274228) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 78074452492296) (lf 942181) (lf 942181))) (node (node (lf 95117487743115) (lf 3359035) (lf 9076734929752535203888) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 9371909845535072895004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 1130494775062216712) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 8781695088973470040072) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316510998665) (lf 3277175) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170899) (lf 112161863598126) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 1130504671606538262) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 7674737325460087685134) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100615582834823) (lf 7822203192758487072784) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937331224) (lf 7896071249239915102252) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1007711) (lf 936845489918836784) (lf 1007711) (lf 1007711)) (node (lf 16577880247) (lf 9003074039953478221846) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1543577607) (lf 3408145) (lf 9445777891021384646692) (lf 1543577607)) (node (lf 125355869642884) (lf 94568469331996) (lf 125355869642884) (lf 125355869642884)) (node (lf 9445602264933595545776) (lf 9371909859828724056118) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852630117) (lf 107761266884616) (lf 7852630117) (lf 7852630117))) (node (node (lf 7526974222789667537028) (lf 3244363) (lf 8560181064089500958776) (lf 7526974222789667537028)) (node (lf 97318524477583) (lf 6715389548831227346974) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 1107970729612066824) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 90169349013516) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 83572547584016) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 112162400469046) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 16845930564) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347153) (lf 114359142055956) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253401) (lf 9371810759746200797200) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 139649520484396) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1130538758749208632) (lf 1728667) (lf 1728667)) (node (lf 16577798329) (lf 130853024677926) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 8560226090190170095654) (lf 11208417415)) (node (lf 1035927981531652230) (lf 8855211860285916020764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276964839556) (lf 131954281152576) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074085041038983332) (lf 7231916385199915925512) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 3539297) (lf 9445669822222513602628) (lf 87420906365063)) (node (lf 35737416622125) (lf 7527091324072197799966) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730827) (lf 1130531059214909452) (lf 16040730827) (lf 16040730827)) (node (lf 132507192090799) (lf 8560081960708442816524) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108257235091) (lf 85771570872336) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796951) (lf 139651667968076) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002017000365523092) (lf 1130500274499485732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 9445831925420820168724) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122707067016) (lf 9371648634557661675544) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 7896125293534955274286) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1130533262130511942) (lf 14832738461) (lf 14832738461)) (node (lf 2056427) (lf 127555697705016) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204357) (lf 17249067201) (lf 135253889826896) (lf 1204357)) (node (lf 846763051944411276) (lf 95667712540696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 105565196386356) (lf 4228309023) (lf 4228309023)) (node (lf 8657838173) (lf 1153049058358591592) (lf 8657838173) (lf 8657838173))) (node (node (lf 11476787339) (lf 3522861) (lf 8781532981377116962864) (lf 11476787339)) (node (lf 97318390292621) (lf 7822284264148849655836) (lf 97318390292621) (lf 97318390292621)) (node (lf 860229) (lf 139653010145376) (lf 860229) (lf 860229)) (node (lf 15503777959) (lf 9445615746041636225032) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398543) (lf 3408241) (lf 9445777915210640457808) (lf 44533509398543)) (node (lf 132504104607889) (lf 95669054717996) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510223437) (lf 1130494775867523092) (lf 6510223437) (lf 6510223437)) (node (lf 70926084202601) (lf 7674593210272011567118) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1237015) (lf 1179664) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 794711) (lf 1130517866820010022) (lf 794711) (lf 794711)) (node (lf 2023543) (lf 9445561710542689075222) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 8707655926492527198244) (lf 10000343173)) (node (lf 55528894341157) (lf 86871887822876) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 1594336947366314084) (lf 5534689829625983565832) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 112711552835723) (lf 3350935) (lf 9003056039848619868208) (lf 112711552835723)) (node (lf 1433647) (lf 94568603549726) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 882790748243132424) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 9003083039456151584776) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 3219847) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308920467) (lf 131953073193006) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 1153006726825377814) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363565) (lf 9076734911060837531662) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118208171532435) (lf 8855247882485865283600) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 7822338316140471222316) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 1130533260654116912) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781975) (lf 96768029491236) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617368583) (lf 3195157) (lf 7231916401692590342182) (lf 2617368583)) (node (lf 56628540203047) (lf 112160655638556) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620096901296) (lf 7896125303430559924288) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564517) (lf 129751499767816) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980976582788) (lf 3539277) (lf 8707800052675719594040) (lf 7527046286980976582788)) (node (lf 131403519221903) (lf 8855211861385427648542) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 10403020812) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080994218401956012) (lf 108861046964236) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 29139004465171) (lf 7526956208386795044880) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 1490998) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 16846028880) (lf 5704818709) (lf 5704818709)) (node (lf 141303419314353) (lf 135249863294996) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 31337759301641) (lf 9371864802941729341456) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 7527091332868290822190) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1130517868833275972) (lf 1810525) (lf 1810525)) (node (lf 17248886969) (lf 107763951239216) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1122313) (lf 3178789) (lf 8707908129171172032550) (lf 1122313)) (node (lf 7181017131) (lf 7084333436405832597532) (lf 7181017131) (lf 7181017131)) (node (lf 14430036103) (lf 116561923440716) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 8707655911099364409352) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671497359) (lf 3309923) (lf 9003083072441500418116) (lf 10671497359)) (node (lf 62126769446959) (lf 7822284265248361283614) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027382927) (lf 10403037198) (lf 14027382927) (lf 14027382927)) (node (lf 17114734831) (lf 8707691942095406694412) (lf 17114734831) (lf 17114734831))) (node (node (lf 86321931657349) (lf 6420178585559972954128) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 1736788) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839052823) (lf 891802896575283236) (lf 5839052823) (lf 5839052823)) (node (lf 9224480056519836713138) (lf 108861718052886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338624136) (lf 7526983234382605828120) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 7896161322331974303790) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1130538759688732742) (lf 6510338079) (lf 6510338079)) (node (lf 115457138711704186634616894) (lf 114362363281476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 80273610948740) (lf 17248821441) (lf 140753058660456) (lf 80273610948740)) (node (lf 8117414155484147122316) (lf 9371765728147973521432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 112162266251316) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474257) (lf 1130538762373087342) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 24740957921293) (lf 3178801) (lf 7674737344151785357360) (lf 24740957921293)) (node (lf 103915728511141) (lf 8855355975473992138780) (lf 103915728511141) (lf 103915728511141)) (node (lf 663561) (lf 698136016694919176) (lf 663561) (lf 663561)) (node (lf 16175145191) (lf 9002902895471056437256) (lf 16175145191) (lf 16175145191))) (node (node (lf 44533509398537) (lf 3195253) (lf 9445831958406169002064) (lf 44533509398537)) (node (lf 8855301943827497320592) (lf 112161729380396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750395921) (lf 936833944576983060) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856716849) (lf 7674638246268285353998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447049751) (lf 7084324422609508073488) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8855247897879028072492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256153) (lf 1071947981182058534) (lf 6510256153) (lf 6510256153)) (node (lf 69826975031351) (lf 9445624760937472376854) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 9445561718239270469668) (lf 11074117765)) (node (lf 1315106070263537668) (lf 6715326497336932417564) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11806492703664705601592) (lf 112162400469046) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 82472499068936) (lf 1925351) (lf 1925351))) (node (node (lf 95118293082253) (lf 3473729) (lf 9445831940813982957616) (lf 95118293082253)) (node (lf 61026049777679) (lf 105563719991326) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 936833943771676680) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429720636300764741676) (lf 78074720927756) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 936845489248256136) (lf 3408255) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987412517) (lf 112162266251316) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080987069898653840) (lf 11141341222) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192074449) (lf 9445804900524521013262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782210711) (lf 7527091316375616405520) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 7896161321232462676012) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 1130511270958104632) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 127554355527716) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4765048839) (lf 3326231) (lf 8781442903887011250214) (lf 4765048839)) (node (lf 10847144912193109417990) (lf 131951865233436) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377247941) (lf 7896161332227578953792) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 7231862342004387381256) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204103) (lf 3391835) (lf 9003074058645175894072) (lf 17043571204103)) (node (lf 131403384938639) (lf 7084333437505344225310) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 1130504670935449612) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574827) (lf 134149814779916) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801155093) (lf 9371630615761105649680) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 15973179502) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464107210014896) (lf 7231952420594004721684) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1677893641) (lf 117657408552976) (lf 1677893641) (lf 1677893641)) (node (lf 2056383) (lf 100067235512366) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 1071964473856475204) (lf 6241820749) (lf 6241820749)) (node (lf 135256306679992) (lf 129754184122416) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 84122371432581) (lf 3309861) (lf 9445804913718660546598) (lf 84122371432581)) (node (lf 11745452171) (lf 8855220867485170778140) (lf 11745452171) (lf 11745452171)) (node (lf 581701) (lf 123158993305676) (lf 581701) (lf 581701)) (node (lf 7449927719) (lf 9445525674049088651272) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 3260777) (lf 8560226107782356140102) (lf 11745222795)) (node (lf 62125695672337) (lf 7822338308443889827870) (lf 62125695672337) (lf 62125695672337)) (node (lf 13624729743) (lf 882790748645785614) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 8707745985290935238668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235077) (lf 7822131135164449013776) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 1835104) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1130533259848810532) (lf 118211661586583) (lf 118211661586583)) (node (lf 1675403390463148084) (lf 135249997512726) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1286299) (lf 98966247473176) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 8855401021365870575662) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1071971070926241872) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106302) (lf 134153572876356) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 2483101701) (lf 3260675) (lf 135255903092846) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 7822338305145354944536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 117659824472116) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668560) (lf 6493884492663606050824) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42334217805837) (lf 3424567) (lf 9002902917461288992816) (lf 42334217805837)) (node (lf 130304812916909) (lf 8855392004271011168284) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 10402988040) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 8781587002582412951560) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 3162487) (lf 9445840978799563292776) (lf 79724190736521)) (node (lf 3691421747) (lf 1409068) (lf 3691421747) (lf 3691421747)) (node (lf 7583965201) (lf 1130538756333289492) (lf 7583965201) (lf 7583965201)) (node (lf 70926084186161) (lf 7674674275065304383502) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118207768879251) (lf 94567664025616) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 7896026213243641315372) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 1130504673351368752) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 9445669796933746163734) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221798021) (lf 3211535) (lf 9445615761434799013924) (lf 13221798021)) (node (lf 125905692565637) (lf 7895918118056491204636) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691389105) (lf 116560447045686) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 8707538817509052563464) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3227973) (lf 8781532985775163473976) (lf 112710479093893)) (node (lf 97318524510375) (lf 1294366) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 1130533257969762312) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 81373255860236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 131953475846196) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 11812167728) (lf 16309199059) (lf 16309199059)) (node (lf 132507191877809) (lf 9445408587055846572052) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7896026205551489900690) (lf 7527136352371890192400) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 117659287601196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056415) (lf 1130531062167699512) (lf 2056415) (lf 2056415)) (node (lf 16577896681) (lf 96768163708966) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 8781532975879558823974) (lf 13355786375)) (node (lf 100067236438150) (lf 6641602571436743295004) (lf 100067236438150) (lf 100067236438150)) (node (lf 125358554316997) (lf 8855401031261475225664) (lf 125358554316997) (lf 125358554316997)) (node (lf 15906676901) (lf 9445471630853560107016) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 3408225) (lf 9002902928456405270596) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 9371729702649489375262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 1130512367516958732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666995246) (lf 6789149493632830849036) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 83418980732527781374738436) (lf 6641530507245635469328) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 116561923440716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 17181139072) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818463007429755056) (lf 9445624759837960749076) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 101715094462613) (lf 139647641436176) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 8855301942174068244526) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 936857584546742342) (lf 15101305037) (lf 15101305037)) (node (lf 1007731) (lf 140749300564016) (lf 1007731) (lf 1007731)))) (node (node (node (lf 83572078723204) (lf 3227943) (lf 8560118009296671146032) (lf 83572078723204)) (node (lf 26941055131661) (lf 7822230220953321111580) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094343) (lf 117661971955796) (lf 7047094343) (lf 7047094343)) (node (lf 16040927463) (lf 8707691939896383438856) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745353871) (lf 3309933) (lf 9445777909713082318918) (lf 11745353871)) (node (lf 97318524526737) (lf 8855392005370522796062) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040845455) (lf 936833944174329870) (lf 16040845455) (lf 16040845455)) (node (lf 16040911023) (lf 8707908114877520871436) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136348821) (lf 94567664025616) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 2080894) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 1153011674963247140) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662549) (lf 9445471638550141501462) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 9372026949020989390894) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 1130538760359821392) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 127556637229126) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1729453183866896480) (lf 127557308317776) (lf 1161938600137375748)) (node (lf 85837127663780156267462668) (lf 94568200896536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 7527136372163099492404) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 1130534363923857512) (lf 17114587295) (lf 17114587295))) (node (node (lf 9597722763) (lf 3391789) (lf 7674728336952530599984) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 7896026204447548293148) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 663621) (lf 9372026971011221946454) (lf 663621) (lf 663621)) (node (lf 16040911015) (lf 8560172030501967134728) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3309935) (lf 9445840960107865620550) (lf 44531361898509)) (node (lf 106114751766673) (lf 131951999451166) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978771065127054) (lf 1130534357884059662) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 70926084202605) (lf 135249460641806) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230218758660702340) (lf 112159850332176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 8855220876281263800364) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 891803996086911014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443416757) (lf 9445525681745670045718) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 8707610890496253411364) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 117657945423896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 139650057355316) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 6493893499862860808200) (lf 876647) (lf 876647))) (node (node (lf 112709673787531) (lf 3391803) (lf 9445669811227397324848) (lf 112709673787531)) (node (lf 8707709976289488486540) (lf 131951865233436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 792718755695558664) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 9445777875628221857800) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 3342711) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 116559910174766) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 1130512368188047382) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991730552880) (lf 9445624756539425865742) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118207768879239) (lf 8855220860888101011472) (lf 118207768879239) (lf 118207768879239)) (node (lf 1405158271937314840) (lf 8855301941074556616748) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 778267) (lf 1130517867491098672) (lf 778267) (lf 778267)) (node (lf 17114783975) (lf 9445795897723312766998) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 8781713118765142343716) (lf 2617319431)) (node (lf 125356406513796) (lf 95667980976156) (lf 125356406513796) (lf 125356406513796)) (node (lf 1153027620231151800) (lf 131953610063926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 108860778528776) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046280383705464964) (lf 3293515) (lf 8707755016679445807160) (lf 7527046280383705464964)) (node (lf 131403519221927) (lf 7084324430306089467934) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 1130538755527983112) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218402152652) (lf 96766418878476) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14161207443) (lf 6641512492847125954576) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 117659958689846) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089988771796639890) (lf 13288824902) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419347121) (lf 127553281785876) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13745439023113) (lf 7822338300747308433424) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 8855247898978539700270) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 891820488761327684) (lf 2056395) (lf 2056395)) (node (lf 17248985321) (lf 135251071254566) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 8707800042780114944038) (lf 13355901063)) (node (lf 1400875) (lf 94568469331996) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 9372026958916594040896) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7305703361494888349704) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 3162467) (lf 9445777908613570691140) (lf 96216999387271)) (node (lf 26941189365777) (lf 100066161770526) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027415695) (lf 1130533258238197772) (lf 14027415695) (lf 14027415695)) (node (lf 140203907735783) (lf 9445525676248111906828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626131) (lf 9371648630159615164432) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508531) (lf 117661971955796) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269653250196) (lf 1130504672546062372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880275) (lf 90170020102166) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165338640532) (lf 86871619387416) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 8855355985369596788782) (lf 4362575925) (lf 4362575925)) (node (lf 1008927826794610844) (lf 1071965573368102982) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 2089087) (lf 135252279214136) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138823) (lf 141304358904001) (lf 140751448047696) (lf 1138823)) (node (lf 990878240020267148) (lf 98966247473176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341879) (lf 9371810779537410097204) (lf 8523341879) (lf 8523341879)) (node (lf 8657838161) (lf 1130534364192292972) (lf 8657838161) (lf 8657838161))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 9002893910262034235440) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 105563585773596) (lf 130304007577771) (lf 130304007577771)) (node (lf 565257) (lf 139654083887216) (lf 565257) (lf 565257)) (node (lf 9076870068535266164902) (lf 7674737322161552801800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175837705) (lf 3457393) (lf 9003074071839315427408) (lf 26939175837705)) (node (lf 864788446912544912) (lf 98967589650476) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7583965261) (lf 1130504671472320532) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913489) (lf 9445480641351349747726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650343447) (lf 139647641436176) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 7527082324569524437036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272537) (lf 1044926383417786406) (lf 6510272537) (lf 6510272537)) (node (lf 69826975260759) (lf 7674728322658879438870) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 9445525689442251440164) (lf 11074084997)) (node (lf 1315079681447600132) (lf 6346391615862070296604) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 70922862534705) (lf 9371810780636921724982) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720901) (lf 3375425) (lf 9076843016143592292400) (lf 86321394720901)) (node (lf 26941189316623) (lf 95668115193886) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1130511267736879112) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 9445804897225986129928) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 936828446616682632) (lf 3416479) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089971177462849682) (lf 1425454) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085556881) (lf 1153059503383511062) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 9445669792535699652622) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782145171) (lf 98965710602256) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 8855355984270085161004) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 1130534360165761072) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 107763145932836) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764852231) (lf 3277077) (lf 7674638259462424887334) (lf 4764852231)) (node (lf 1324087980348203014) (lf 116558702215196) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1613893) (lf 8855355995265201438784) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 130851011411976) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3211609) (lf 9002947957855609290808) (lf 1171471)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 1130493675819008012) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 114358605185036) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 7822104113566684741648) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 139650191573046) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433429) (lf 15570526312) (lf 7852433429) (lf 7852433429)) (node (lf 132506789224625) (lf 140747421515796) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910025) (lf 8855391997673941401616) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 7822239238048180518958) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1044942876092203076) (lf 6510321749) (lf 6510321749)) (node (lf 140753999134952) (lf 108863462883376) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1677860873) (lf 3195173) (lf 8781713119864653971494) (lf 1677860873)) (node (lf 11745468587) (lf 7527055294175667142684) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 9371900864724097204300) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 8781442887394336833544) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745239183) (lf 3342691) (lf 9445804930211334963268) (lf 11745239183)) (node (lf 62125695688721) (lf 8855301933377975222302) (lf 62125695688721) (lf 62125695688721)) (node (lf 14966988943) (lf 1130493675953225742) (lf 14966988943) (lf 14966988943)) (node (lf 140203907735727) (lf 9002839847275296391180) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339658901) (lf 6641539514444890226704) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 139652204838996) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986667543) (lf 1130512369127571492) (lf 7986667543) (lf 7986667543)) (node (lf 2007157) (lf 114359276273686) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 86871619387416) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 8855392014166615818286) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 1044949473161969744) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186097745982) (lf 127556503011396) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1089541) (lf 1157564758318907584) (lf 134156257230956) (lf 1089541)) (node (lf 10551816850382935736334) (lf 7822284261949826400280) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 9371864822732938641460) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 1130538762775740532) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143965709) (lf 3211569) (lf 8560181059691454447664) (lf 42333143965709)) (node (lf 97318390243469) (lf 112160655638556) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094281) (lf 1130481580922486792) (lf 7047094281) (lf 7047094281)) (node (lf 16175145189) (lf 9445624753240890982408) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035389090457605750796) (lf 3228021) (lf 8781713156148537688168) (lf 10035389090457605750796)) (node (lf 1080969475564880016) (lf 116559775957036) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62127843418129) (lf 1130517865612050452) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 8560081961807954444302) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517546404981246148614) (lf 7527046280379342618640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 98967589650476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696345) (lf 1130534359494672422) (lf 696345) (lf 696345)) (node (lf 13798732086116386390102) (lf 8560226081394077073430) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 10773348927599370608644) (lf 7084261378811794538524) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11806492703664705601584) (lf 9371864823832450269238) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990887) (lf 6493929528659879837704) (lf 1990887) (lf 1990887))) (node (node (lf 112710479126669) (lf 3506497) (lf 7305793459875714990136) (lf 112710479126669)) (node (lf 91276186993368266130636814) (lf 112160789856286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 1130517864806744072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148748914294828) (lf 6493893502061884063756) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 936845489248239752) (lf 3441023) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638464533) (lf 116560312827956) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 16845684774) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 82473304375316) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145159) (lf 7822239221555506102288) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526453) (lf 8855392013067104190508) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 1130512370469748792) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 129753378816036) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 9445525690541763067942) (lf 9597689991)) (node (lf 100617059360903) (lf 1277980) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 8855392024062220468288) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 7305649318299359805448) (lf 15638241445) (lf 15638241445))) (node (node (lf 25839664226311) (lf 3490139) (lf 9445795916415010439224) (lf 25839664226311)) (node (lf 7010555477762724118670) (lf 7527055295275178770462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 882790748511567884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 135249326424076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465157) (lf 5829873768000938803216) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 131954281152576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 16846323828) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 7674674278363839266836) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 9371909838938003128336) (lf 3825410069) (lf 3825410069)) (node (lf 1466539) (lf 9371765740242601426990) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1130534361507938372) (lf 6241820701) (lf 6241820701)) (node (lf 140753999036600) (lf 130853695766576) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 684626317392527492) (lf 3326245) (lf 7231952435987167510576) (lf 684626317392527492)) (node (lf 15772016811) (lf 95667980976156) (lf 15772016811) (lf 15772016811)) (node (lf 7047012421) (lf 131955086458956) (lf 7047012421) (lf 7047012421)) (node (lf 7986798663) (lf 7231952413996934955016) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 3342697) (lf 8707800060372300988486) (lf 96217938911367)) (node (lf 62126769446929) (lf 7896125284738862252062) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040681615) (lf 1130511268139532302) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 9445624755439914237964) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136316053) (lf 7895918111459421437968) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 139653010145376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 1130534359360454692) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724904574675183108148) (lf 140747555733526) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302683) (lf 105563317338136) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 117659421818926) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 1130534362313244752) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 135253084520516) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1409392645) (lf 3293443) (lf 140753461313646) (lf 1409392645)) (node (lf 855771350710796430) (lf 112160387203096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 9371909858729212428340) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652176) (lf 7231754255613330292744) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 80999653353768227677749252) (lf 3178809) (lf 9076689893756261417008) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 16845438984) (lf 15772262603) (lf 15772262603)) (node (lf 7449960523) (lf 9002947931467330224136) (lf 7449960523) (lf 7449960523))) (node (node (lf 97316511015053) (lf 3211639) (lf 9445831973799331790956) (lf 97316511015053)) (node (lf 3557187603) (lf 139649520484396) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192721) (lf 16845553686) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 7305793436785970806798) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87421443301511) (lf 9371720687753653223440) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 100067101294636) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 882802294390292528) (lf 761931) (lf 761931)) (node (lf 13798732086115580952630) (lf 8707908120375079010326) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 7231862348606289805445) (lf 3244303) (lf 8707755005684329529380) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 8855148809891132719132) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 9371900852629469298742) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315726437) (lf 9445408580458776805384) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835717) (lf 3293509) (lf 9002893914660080746552) (lf 112711552835717)) (node (lf 97318524510351) (lf 139648580960286) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 1071941932593037320) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 8707529812508821061644) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10134659219) (lf 3211649) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 1474612) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 16845766704) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 101165002326036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026202252887867526) (lf 7822284257551779889168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516157) (lf 9371909854331165917228) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 1130533261190987832) (lf 1826971) (lf 1826971)) (node (lf 16577896633) (lf 107763280150566) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 9445615762534310641702) (lf 10134610055)) (node (lf 126456052433063) (lf 7527046286976412385308) (lf 126456052433063) (lf 126456052433063)) (node (lf 116561924366468) (lf 117660629778496) (lf 116561924366468) (lf 116561924366468)) (node (lf 16443547845) (lf 6494001586253917896712) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 3473761) (lf 9445624786226239815748) (lf 87420906365067)) (node (lf 8781505959783715618958) (lf 7527082316872943042590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 936833944040112140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182190) (lf 6789194529629104635916) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 83418980840614172431630340) (lf 7084252365015470014480) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 123158993305676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 17180917883) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1990771) (lf 9002947938064399990804) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462601) (lf 85772107743256) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056363) (lf 105564793733166) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1130517868967493702) (lf 15101304989) (lf 15101304989)) (node (lf 1007723) (lf 107764488110136) (lf 1007723) (lf 1007723)))) (node (node (node (lf 83572548509830) (lf 3260711) (lf 8707691961886615994416) (lf 83572548509830)) (node (lf 26941055082509) (lf 8855247889082935050268) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436399625) (lf 9371909876321398472788) (lf 5436399625) (lf 5436399625)) (node (lf 16577798375) (lf 8781478916191355863048) (lf 16577798375) (lf 16577798375))) (node (node (lf 6420178585566483398790) (lf 3342701) (lf 9003074066341757288518) (lf 6420178585566483398790)) (node (lf 132503030849709) (lf 116558836432926) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159878) (lf 1130517865209397262) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 9445777877827245113356) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136283269) (lf 95667175669776) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 7084333445201925619756) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 1153059504323035172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662517) (lf 7231916392896497319958) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478020865789331144716) (lf 1245208) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864795044384964764) (lf 139649654702126) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587351) (lf 1153035864219058256) (lf 17114587351) (lf 17114587351)) (node (lf 70927023743073) (lf 129755660517446) (lf 70927023743073) (lf 70927023743073)))))))
set_option maxRecDepth 524288 in
private def p35548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e4909528d8d421b2a945c38104c546ce0ee91b2a5132164431479f84ee0f8a3cdc79f0c521e6a943c67b04a54a1634191c8a5070abc12852818852181c11148f791ee220a93fd1e924cd0a6e14d828d07c549f62dd84d6a4f718e43804585856209422c1c5830b72161293cc53b0b0149de3b1865f0c7549d61ba926691ef22b447b8692a43300cc009808924320f8a418c8d9106149ce02c807ca4e31a241cbc05d08e10e561ca83cf072d49be015811d245149b643e883f924620fa935c00d001206e2934c0090375499e337805104a5499609d81c906d2094c0cb926390fe214e482885286bf14a48f741bd8f521eac0de435b86be0f1c1ad526183e21f6c2f584150fda44dc10d525f8bb649762fa8618a2f701a48bd525b834618042c0525982e2178c2b0491f8c5a1e5c474892d123d495e30186ed0fe546062139180a4ab3034929c3e707d22e5a928cb75249f200c5be41c183b2075479f41bd838200440de51c78f56471a926c0350481492e24e8500a493492479f81d11e6d49260eb81cb1ed1491e09f8180a48b204430e46d1802602ac8a746cd8da218c4366488992222222446c8bb1119490e13482baa483198c124523f850a2e4291ec5550b9548ee04380c2844b0f2c1e285fb044948e60798014a46f1b4c27f5235883e0e3a919c13f037548c631786310e01489e40a861c910f489c443516f8cb645ba917c021050a08ca916c08701fd48ae2fe85caa453021c0635227925e24d28aec1f722ba172a912c68b04c912e620c84b88c3f16bc30f49378bee186430fc5b309fd187630f85af0c3924a61bc8937113b24a444e522385460aac13880c4a30710948c1421383ea084a910c5fb0c31487e04380c4a43b07ec0fa80c4a43714f43b64915925a245290cc3450301485e1388014a42b0abc06e521386d6094a908c4190885483e07481348ef31de4906c8731233241448c520b86460f8a904c6870c7520ae8a2882aa40f17dc28052058d0e016c130486f90de24b4416489992462262901c92b1129480624b847d196547fe13782d69a37370c19b8d1aa3fb00c423147678c761f8c3b385caa2e345c411b4433880a10ca8fdc3eb086947e62db85c909b147de02c8078a3eb015c02e8500a3e720dc43851f1893a13628f7c5f70c3147b619b8643004a08d28f5c05106d209448f4c3a323cf21e4495889ea3cb09bc04680fea3c7478c08981051e09478e75a810d1d9d478609f8182819b181c21487f88193032400580cc822f145408b514b8842452a8efc7e10bfe1edc3fb51dd83e210340c7821a991b10743f087a1101a1fda645c611086e167e47088e3116d088e0fb8222897309bc17d82dc896b12d42cf84b88317318c6458801191906160c2800d03151136017844b8cc20d3c1234081889a0f14225407f8102002403f51db80b201fa8ecc03b08bd12f604584bd018d475e30887ef23ab44d446d516d85f645b28e9c4270ff5474632a845ca39f195c34c51cd8c8608ca8e5c68d04c147261bf8262a38f108c3fa51c587261604191853b0311470e2a985570b9547063418260a37f0cac1f151bd8bc213728ddc7870fa946e63408470a36f0c8c1c851b5a34622828d0c1f5234146ce09f81be8ff71f843fd48a3920a228a8d8c03d002946be29d85caa35b196c2678464a35717842e5484d925a21328d4c8f1120324ac4804d0789c613a42ba85ca9a0b341c68285caa34f468c47951a58cc600f423048bf91b222fa467c8cf234724b4437487782820f8a411c82310ed023e0fd808e85870b0c15e83e291a3241446851a18b960f3410a519f8bba127429084d890d713b427582dc905321ac308882911c946761e482dca317004c0e14861a31621828cdc6d305b9466646d8610a32f1f8413286870d161fea8cac68b04c5464e0a281b8a32304fc0dc512b8bbe44aa8c7c0fd05b946361fe8210a31724cc46d518982f605a400a417582ca05d400a42118bc608428c3c4f109f63fea8c2cfd11e0613b47e751838c0a07dc07e8224a2eb07d48ba51818fc2180c37f87f8a2ff1a341324837924620da8b9c1f522e5213e482884e91f3248c47c517d8e8a1d1c39f90a2a2f71a34131517990b223728bbc92f110d45d62f2917387ee084a8b8c8bf11b221d2896c5e522591fd63f087f4a2df1a84364490b92161c92498c26f05b1242e49889331215243e0bf84570acd2096412890ea2db0fd42215133876a44ca8b5c53f002945a61eb82e0a2cf02f4109516584de0a9a8b1c3c905b145864128847022d457e4588859925e21628aec1470445456e458889b925e226a8acc2f7086d455e191915584de0fe41f1515387f605bc21d5151862e0a9a8a7c213041e0fec0c3514d82ee07b28a5c1f70342088a8a4c65f08c5451e4369145925621e28a1d12f0871239e49e8433117320a445c48199032239c316489192222242447c933111d450609f8014a27f07dc112513d8a76158289dc8af227324cc4305137927621a64718868a26b24cc498513387e6110a898c437225f24c449988aea25b07d4060912b87fa084a413c40507d607bc1728437012a22dc102882710b944a60f78095040a045c42c892f108908460fa8171042110ee0fa8210887310ec1df8438a24f07bc2e983eb040544960f885ed080e086a891c39f080610e2890c4a309fd) (ReplayFast.packedGroup 6 0x195c9d6c34d048d4eae19c864d04694ea624f86aaa74f1a0434c53a586460e4a8dad1b50745213e427815e86f701a41bd53a382521d3c18c53a185160f8a9cdc04d27354e7e010827f04654e76013833704694a8602892a0a73702140829340a733198412353978646107c1c953958b5e16029c9c3f922c94e4605c84daa71f06740a4537f805e016c9bf538d8cae0912915c53b24554e2e2f092dea71316e430c53878f0e158a9c2c1db00ed4e0e02c807aa7030cdc8f691b5074d4dfe341865704c60984123915704894df63318246a6f71d3c34c53798cc609129bbc05903be01da9bac821118611a29b9c5fd253d4dc62fe857ca6df017403d484f909e21ca9b6c03100f52d1e1cc839506d22d1a270c16f07f6179421d44db89b616cc270536b8d1a03bc130492f8d861d5a132c68704c90b5616a892e875f0ebc22140898d4a02229b4c32306a94d9e3458260a6cb09dc31d53638b7217042825361829200529afc5bf0b9214029aec2b30db94d6e32892c48ab7156c232535988ce140a9abc6350d8d02260448278a6ab106c22453538f0e15729a8c5b90abd244620d8910a69f176c8f7534d8bba185a967c051259d498e1ba856f24c54d2e303913ea693177426b534782d60522996d32d01b94d1601893438caa11829a0c2af22cd4cfe02e807ca67b4514127533b8836087a99cc505093a4cde04580c4a66b0c940a45333805601ea998c05b00f54cbe1948148a65b20fc40d532b8b761862994c2c724094c9e230845f0cbe1582992c5fb04413d9e7d8856d1ecd4c8e32d92dea643156c8a4531f80ba46e298ec607044d4c6e32a88e10a054c66250808e9adb35b46b785caa62f18141104881903e220298ac65126271cac34c5311809a0abc3378250a61f1a1423847638fb21d8c3eb530d8cb61182985c13f03754c262dc85c10a014c1e28092e5894a005295ac0a300294a1e40a8080a4db17ec89f5219901618728f4c5df041d459e06e926d04a1453e2dc8560a25347bc2fb92f492670b1c497c68704c124b64098080925717dc92549258c0a10a489f4923909e001a0ddc1bb037e1084488c605227d243e3468470920b47bc2fb92e491df07ec90c48ed83ea453a475c3f12251238e023892a91c319f48f448d98e164ad2310c0510c41235e02a928691ab1784487420383de080a10bc1f1042d08760f8821c917717948b3420583de0812103c1ef040d07fe0f781fe840307bc100421b83e2086a10cc1f104311fae3ed87ea8fe31f6c3f847ed8fb61fb23f7c7db0fdd217e45d885e9157238c45548cb91c62382456c8e3119520864568820908322b442048a791b2229a40fc8d9103d20e646c8838908f244442348a9925e22a240ec92f1039232649788c88b5b24cc2d6413d926604f2469c9051249126e491849a906b24b441a462d91de18b2463c8ed0c592316475862c8b5b234c2d648ab91ae16b2454c8d50b59126e462849a914f231c24d43c391560f0a424c8a90785207645383c2827b212409e4007903a001a40dc81b000d207e40f80069043208400352a383ea4a8a982c5df2441486e3f1921aa45f192491752578fc2495a8b6c41922d9472603291c8a6071a0c8e7512b83ea44aa0a4c1f902911db63f1876c8fe71f843f947f78fc21fda3fcc7e10ff108360fa820c841f07d4107421583ea0852355c7e50d5508860fb8220844f07dc113421f83ee087a1c6c06507194b0e30192c2a57b1a2495e528580ca4a1294dc0612535477e21191de819b1f84066517f80d245fa980c4c708c14bfe1eb83d107214bf629d857ca5f7066400a52f9824201ea06fc0df00294bde02c81df00f9476e0ef91da855712942e542a5854a0f2415552f58b661412979c0310cbe47f423085570aa6141a978c6f10ead499e0a581e6a4c70144960926324cd4bbe36e92ed8c461a4a975c7b10b014ba60778132a5cf16bc972c5b30a014a5e32d9296a2af107c8ab485d90ba0f0c47188aaa5c7016c9454883915a220a970c0ff061e48b418b808d0e8e0aa296fc49d09b94a3e2ff91d290ab1e749478854a32b016c03e438d871a465296ec2ad01b90e061c092db8d16097a96cc60525af127427f437b84c609841bd82c28da3179436852d58662057a969d15f086148f625186c68ab3156491e52d1856a0942967c66f25414b3607a8014a5970dfc8bd52c98116172a945c68b25154b1e35185caa58b1a8436352c38dfe474a960c13b0396065a952c1e125494a5641580708af315e494a52bf89f2172a95ec0670af611c2932c05124c94aee2f08560800b001406e52b98076118c23085590a0d475e2f591d6a56f1ec48bd51e98e6e1a62283c49d0b95140e28185bb0a0d24ae1b591e9242520ee495883a9207248c48152b58506191c259929ca56721e417c52b1910622b448452af81de01fa452c933114a0f0a956c6510d421cac36552ab82de032a943c369250d4aa63d88394a54f076c03e4567805a01da2b1c5630b62159a952c02d00f94a8e2f1820ea40717042dd857c90f3480c43c485192562142310c62125430da4129434586960d141f1529f893a141294ec69d0d611b6e3f486daa5370b148e052998ca24a5e01b84d308c1130626884c10b954a562b985caa52700cc06252918f4218ea947c8ad124d23a649688e90c592476495891ca427)) (q (ReplayFast.packedGroup 6 0x7ec67a9529236254aea958491092e372aa95ccb5091232b2a94ccf51a7607ec0fb8499192232fc6508cb50e2209fc9db811310e222646ca82f9192a0ab4a93c13701fd33d624c8cf51a76324465f8ca10e2219a432194ef276d33d669d83dd03f20f4c0fd91b119ea324465f8cad0e2211dc65884ed192a0b7408282b32a522cb267ac1fb03f246c469d83dd07a612442428cd71baa371c087871109da0b7467a9527056654a6295897eaa4f37541ee83d305ba33d41598b2ca51b196c9465525822a043c66f55238b9216fc27f552189f604c2a8fc4eb1b8d547601d9246a51b1314946551b83f207d401c8182aa331a8490455178cb654562628460aa271d04a88c6510d31543e39592c4aa1b18d4367550b8d061a62a84c36b1665541e3828692a9f753ec69d5505822612bc4cb54fba9f6354aa81c045038e01c2a80c085020a0282a7fcd4708ee353aa7dd4fb199953f619c8b96a9f70a0c1e583dd054e2c72698c02f1a61225e8d18896a9f353e401e8031194153e6656802f1ad153c60fd81f729e13656159810505f134161588b0c90f30ac433a804705f221e41284cf199e20acc1578d9499e317242df85b70b8a33c41588d04a9ef07ec0fb852501fd53d66c182af19e953ce2038434a9e3048c07f54efa34623cc34954ed83f207ec00a54eb813a081235fc6b90d7e18eaa74c5931349539e32d86590ab9539630087b1036a1602459c89d11651a9e3f286a70b95538e2e993fea70f05fc9c354e1835a06cc00a54df84ea0b72a6ec4210c0206d411154db8ba65312a6cc4210342087aa6bc60103460882a6ac6010346088aa69c4210362087aa67c49d299e135aa68c5d3298a45e430854cf8cbe4c8423194cd817a0852a65c5c10b761602a64d13522721054a42821d0da6033c28452618f1a063493054c78a464a7aa62c3f1012a0812a61c5eb0bda2bcaa60c49d09bd4a36397928ca97f122c2448ea6a97b4394746849721cd52ee2368014a9731eac21186030fed52de0b7835aa8b716bc2d9945aa94b0fa417294a4a96b18e43c554b38bfa11b428454b1884e0b7e3d485ff0fed0b6e16f83d105b552be2fe819d0b0152b60b892a2a8fb0feca3e54ab81de1bc418282dca95320243d49256a94f1ea496154a584d20a22a51c7fd0c3952860b8855ea93f177c8a9549d816e083aa4dc5430291526620c8312a92f00b403d5495902a4faaa49c41907ee0eeca49546d877651b2a49c815088d5246171890ca91f0fcc1da8446a91b018412e548b85d209a4357809d051152268bd8502a90f1b5ca42c4150be61fbaa41c16302e60052a40c4a5011d51fe20c8301088551f60b7820ca8f7144c48554798cba0912a34c41928d149ee31b927aa8ef177c1af488584d22212a3ac37f00ca46428cdc0cf233551ce1db8446912721a444954718bb64faaa37c525026551b61fb8446a2eb02dc8ba546b88320c0c2245469860244caa33c26905d20a22a32c5f91016186aa31c5df2875518624e84d6a8bf14ac09a545b8a56516aa2ec8090dde471aa2dc6f101de1412a25c4a52895231e12b9234903f207c46354598d821aec31d540788121fb2943c8110a4e18721d7c417075d24361dd92868e4b242c39285a3280e2432a14c3fd016a08340b0816d27c616cc0398015242e50a4090808ea4cf063493354578a5e177430c544f8162513aa2ac26f05fa03bc37f842705b9514e3fe941aa8a31b5c3f7544f814a0052a26c80b2835512e071808ea89316ec26e54478cb6118aa22c78d031a0e52a18c8112861510e0bb8560a883177c895843b006602a40b08014a87f2274432543d8cbe118212fc68704bd50ee2fb94398a4e1862a17c3fd285d50de2978618a86b17e430c54338a7e0522a18c5330c3950be2ef93e2a85b0eec2215429816a0834a1482a6a857177ca065429854205b4a13c65d048d4fce1fa82fb27e5509629d857ea84711ac31d5421816a0832a0fc813283b0eec040541b8a521872a0cd32b09b9505e0bb8358a82b176c1af541380c20052a08c6d71215082e2a3820aa81f177c40a940d8bee186aa05c6c301720a9aa04c0672321242e48587eea80f232425b54058bf6452aa01c4170762111a9f3c42527cd500620a87ed226e08729ffc15104054ff61ae93fb87ae0a8a9fcc53b0ab94fde2d184b6a7eb05f421d53f3883211229f8c7950fd94fbe40a93e4a7db0c7445253eb8bea186a2eac3ed0baa02749f4c159040d4f9e075926ca7cb176c30d53e3816a084a9f0c65b054209cc36353df8ac215749eec03b26194f6e01c8240a7b306343c68392a7af177c109411781320364173821d022e211c43353d58c9e4e7a9e9c657005e09129e8d31f035201f29e7d3ab067246d29e6c043021201c2105c033031207d410585caa573195495c514180be45029e5c1430029212633d825085770aec4488848a79317e43fb42d580c20b529e3c033256a0622442c8a5110a0a229e2c7350d314f0e01a82448487198412153c1866e08ba9dfc6550d314ed633193b490df193419e807110de08d29d7c039275d4ef6300913e8ecb1d9419753bb807219841a98246a77300dc22f53b78c864e7a354c89905f109e63548278a76b00f4231484f909e08d29d9c65526014c8601d9320a60300dc98053b184fe0be295fc4f5257d161633a8584a75f) (q (ReplayFast.packedGroup 6 0x135a6b8cd71246d363e1a685609b070ad433a91669ae32c5404a8a4c9ad317cc10e4ced8d1211c2398cc9d1a9e125c6a5472f8e5e1d243a18d4f0926352a397c7310e5e33b26aad13b086933b62b280630b9216fc27f856500ae327403187410aca00246a78491090a545c6e347318e5e0f741e987310e921d0416e8ced0a56159400486a91ad232746aa8d4e9ad31b2c02e8cac9aab12446aa95171b3d35564bf82b31aa934d603491ca9a6322c42184ce3911222d2398cce30e5f1cc43978d3502661cc46984d358e62159402b86a90e5e04dc4c64d318d522632671c5c90b7e141266fd3b7112f225c17c4cd785624acc2c24ccd8ca2331633e931297a30dd45e84cb99246057a501c67b24c91aa62b28d3b199a04140878ced00ae32722b2d4fb1406159436586a8995b53fc6e384811b9d328602693408d97196c01895148d53280ca7686cb0d52159469d8d31199a350c13f93b710e22264a7f84eb09da355467687111b293256080807a8d97353c354c565140653ec2e483dd0b7e0f4c32887410d3219f4341868105b253c42844565a9f633143548c950aca32b46f74565940607e40fd8cb9192a337c69d8cc50d520b5467e81050d0e09841568a032362372ca7d86a10b9216dc26c83dd079617141508d8f1f664edca768b1510e200b444c8ca108a21b2c58b86590ac9325669d8c95198a280c8d886a90d0e09841ee81f9079607ec00a802f05421c8424486f11b062c6a64ad4fb198a17242db8a03236213643548cad1a7632541ee81f9079607ec6e784af002a00bc1508d7104fe2c52656c2d50b9216fc6564c95998a1aa4a7d85c90b7e0b5464a8ce3195b32b42804c95940646c466b46a99a6a17242db8a03198a46c426c8d3b07ba07e41e581f503f632546b48cdf1bea37bc388952323960054156802f05423ecc9db8a45162a21c404b86a89ad3280c0fc81fb197234ec5018cc51a6a32542e485b7236213641ee83cb07a60a84a9191cb055a0b746dc81131ad203bca824d699b9e35a46ea9315112e4eda6dccce319af122466b4c95992a363c8d88d830912338c13f8d709a6b17245018cc507ba16fc1e9868304c2098c16e8d3509fd363e66f827f1f65360e6fc8cd69a6b0f4c1ec931f255e32461d981a9192133c601681e6998b280c1ee83cb07a636e41508cc519e20b640fc81fb161a00542e481f50b6e00c426c8a47164a02746664cf199e24c0c9564cc599e24c0c6a58a031a76360c6628d351a75360e95691b11c0a363c2448d829c0b0ac46ea84891c0934d669a82b11aa94ab627d8d4699e30f2c1ee8db90542352c5018d3b29f64ab46788d151a0246c424494f49a0334041578d8ea55b352c69d93b107a60f7416b83cb1b720a8450194fb0b9216dc8d884d9255a2c3413f8d69091235c2956c5c90b7e4ab428253b187ba0f2c6dc82a11a96280ca7d85c903f216fc0fd8505002a00c42e485b709b2335c956848919c54c0e2338d4b1406548c66291b108fa11cc6e7523792b2261c8f9c09d12f946c601894ec998b53ec35083cb07ba36e41508651198937e613f8d689b7307ec0fc8a03197300bc00a4cb187ba0f4c0fd81f701fe13ec16c4ca18e060be413f8fb3192b00bca764a039962280c2e485bf09fe32c45018ca11bba32d464a8cb929f60f740fc83cb03f611e468a8dcb23620a82650d4fb192a32c45018cb90ca217240fc85b703f636e46fc8ca123621364a8795229bf3280c65885c90b7e13fc1e583dd04520a84a7d8c951962280c65c8d158ca234526dcd4fb192a32c45018cb90ca20f740fc83cb03f611fc2458dc723620a846dc8d151bcd36e62e485bf246d34563508cc58e561b2265cccb91bde11fc6f04a03992a353c8f98cb129f6280c656c6510d421cac34685c90b6e4efc26c86c69407280c6588cbf196a121c6564cbf891e12546e54c918f620e4a501cd3b196253ec8f983cb07ba07ec0fc91b105423244a928a03092a337a501c5bf0b92141448781fb03f2005401d91b1002e0f2c1ec84951f66345413f81d5197e4a141aa8db9066e264c50180ef035245fa65fc1d50b7e17146948581008a21bc3de8df8992316fc2e48505121e07ec0fc8015089e1a346488cb5197e53e4089827f239645ec9df80ef0e7e52a43d88cc9133e1fa466251f3a3e61a0465885c907ba16fc1e981fb03ee4c0c16c95270a094c566e58d690e2a4ec294ac047252a1612981d31529f547ce6588c951a760f740fc83cb03f6338c65c8def1b1e043c8f98e050916373c8d882a11ae209fca90897ca3e7011c08781f903f61c54158858510fa226417c827f091635c48d88dce996332546a791f3196217242df93030d021422981d51329f547ce1e583dd23e60a84a7d874119620f4c98182d929ee4a3632893570d31269e6a184791a8d26464c8899b132a0ba44e0499b85ca0bb44cd49919322269c17989a2a3e753ec32887410d9218d434c4cf5a3e60282658d4fb0d421cbc6588cf50ca21b2267acc951a9d32c664a8d4f0cfa53ec39783cb07ba0a8432e8698992b53ec1ee81f9079607ec67a8c95196246c4150928c996313ac6588491090a547a658ccb108ee32b264ad4fb19ea1a8469d83dd03f20f2c0fd952b0cb646c415084991922328465a827f00424edc23e8871196220dc27d8c952a02129c3674cf583f2) (ReplayFast.packedGroup 6 0x4552078c0f701e1573e11c817306b557368358f9d06d24342a66c179299955be06c84112add572e444885aab9301740f455c78472487aae2d22d001248a2ae1c2a90e8e0a82ae0c3f90d8208ec15455bf8c0e452aadec16702f20052addd15f086d56e60d0952aab6f44ec21b55b5a6f2158aad9d13b04394d2ea708222a32f465c030934aab630f5c1e4835681e303c400a55af82c60052ad6d59f07ae0f24ad455ab864e1db2ad4c35706b200e4122528f8f524a3aad3c4a30d55569619280148fa31e143e847b58bca08523d9c7b50f65568e2e084feab4300d41ae559f85b2566c16e4d958b6e17246ca84dcab3310ecacc8212a6cb4d941f1538d806a4e32acec0352475566e0308262ab3300cc0635597a2be10e28f1d1e31d8e3f440838f02a4cb2024932559582223b1aac9c32707c5564606c821cab1f55641ae558d91f221c2ac5c2730c75562690d863aa74344ec218434387f20d0c9d05587802606fa595c2eb165556160888e52ab07016c12e5581862a3f72abfc3191fb955f630384290ff555ee0be8214aaf31bec31d557786860aa23d9c7b30c7554de2f19536aaeb20248c0557384e64ea2ab8c7ab258555be2f8821caadb0ff406082a6aad70c5c7ee5569831a079aab3c32325214fd61fd93f4aacb06542f8821aaac70fe40be80c1042955860bb8562aabf019c00a555d8c76556eaa98259072155661eb82a8aaaf0d1c1545555854a0aa41378316aaa71e943d7863aaaa31b8c374863aaa9f0fec21d54ff8bfa1412375c3f905fe08ec13782a28dcb1b94375863a822f104408b5429aa4e50a2437c02510dd475e3ed91d6a8a31064a7f54439002510a1bdc68d06f51b4600586d0a647104ca284d9f893a4c8a66dcd9f19b52ca63268b2893370bac4cd54af8a8652baa50c53b2941540e00d9502a80317cca0053ff87de4ffaa05c30b28154f0601293c0a6d719549bd528380d24daa0f9c04d250504f60f9813caa9b0fc4a7555338be654ca9f8c40f27e154be2fb952eaa3f17dca8f4de78c06379a6f0c5dd1bc1552e02e8db89093015442453bf8d024efaa3ac1dd28e94f8e1fe93e2a7eb178c9fa55498cae091aaa3c41b24d95516385867305661a7436e48bb83ea22eaaa1c3f7042154ae302952a8ab7197c2ad5379807a4de2487c069121d490601e9240aa7f105489c91352a7d550620d94d4aa7f17cca99821b0f1a06342c0553d8ba2144c30854eb8bb253aa969c5d925a653aaa9dc5d9086a457ca755539a34a4a5c15055378876084c0439188aa6b05ec10a5533882a1fb29f8c5ef27e154c62fc84230fed54be24e85210a0954b62f99139226a086c1b687ec9b0717646c1552b884a03f411355298d1215cc2385323a6461362a20c3fd28814876192921caa4f02d4a3e5525816e52b2a91c7ab0725547e2ee85210c2d54561fd82109973021400f8cb8aa1f17c40c8821aaa0b03b409748eb85ea23aaa7fc30322c61112a7dc0cf043953e630294f781da44faa78d1d50fd9510e20486d705da242aa09c60708521fda9a0c5af0b724c763c394428b3f167c3085291834210841c752658dda033290ec2d905ba021ca094e0587f24fec1ab4de78df21e9c3f94de1893a148426e4ddd8f521f4a6e5c7a90fe5351e6a385049b8f00ec2ac94469b5317941094da58de618ea6c3c52325bd360e04b82049a8f48b403184fe8feb109c37787f49a531e9c9484d018852181c06687f70dce4a42267c429263912fe25f84cf0b9533f632c95188ab700ec2ad4cf9a63e17f432a91fd268a178429d850699b71954230806908c646e465fc5e1093a48aa656c683266214c434c4b29867a08d24d3c4c50d8d1aa64d38c9d0d522ca402b92649653354c354934100b6016402e810116521b2c6564b298b7e17142bf83d307ba0b5c6a98cbf252e336c6ee8cfd1a5215b45944cdb8082354c23d849319f2336c6c38de1010a33346c18de6997f32fc6ee84871b8d32fe23a847b1b9532b66a184751a8d1aa66a983dd07a636942b286a900ba016c02b82d7197e25fc6808cad1b5134066d285650d520f4c02d83dd00ae0b5c4bf8cbf00ba354c6808cad995a1b2c2498cfc997f36942b28d53199a017465f4da59b4a01ec6d28d53243a38129a0d4ed1b4b0024015856499fb33f46d2521d824e4872662c0290c9e08ca65fc5c90b7e015c28449a79aa64d043288cc529e2548c6a98cbf29e2545c4d34cb180c632c2a78ccbf03f207eca788063002953c66a98cbf1b3e4d041ee83d305ae53c42e485bf0a0a354c9d89340a9eb194436354f18d021944350872b0e0218ec2df83d307b217143d087f70f8e1db265fccbf1aa64d040048565006e53c43a084cd251953c6a78847909163772a78cdc708fe372a65fc0090aca00dc9a08d53276232fa9cec64f27394ec63409512a68312646a74d8b898a469267ecd8b055e33f298ac54b18314c4e01e8df8800b00140cb52dda5ba34d2981c0ef025d4ace0d481e6a55f1d0c3419510a43b133490e52ad8f7e1602932c11d024215928e5c02f1bf146c6095807ea2cf1d0c32893a69c0b17242df91f49bf30a64a3c484f8c9a0cf44274df586d24f3a6f7c8e10a1137568a382329b9f0f741e581f503f603140648035054536e609393329b3f07e40fd8069002936562e481f50b6e07ec06480c3006e)))) (q (q (ReplayFast.packedGroup 6 0x4f60a6813cac43108cb1057158d0218eab89d13526455c461e2913ea9d7519cae594ea86670ccc143488180aa220442442d1901a1fda046c2d1011924a6207879512524fc2b87c65d2e055c3612b82d6ae170e1416b5709854600d4aa4570786564bfe3be921a857b0af497f5705a27235a2b81c02f048d5c0689c913527b20f5c8cd56ff8f6206a49548d350b055bf632b82a4adf706a4b7cc5fd24f15bde341959aadeb1e0c3ec56f387de175c0ac8202ade3100c21a519b882a466aab2c40d2ac95bbe29d925aaddb19fc3dc537d807a4df2a1fc1950be20de4a1f821aa2b70c0c20c8444868310c48ad8340add7106417d844480ef00340088076add31e0c31d56e78be6086a788c5bb09b13b7e01a803306a91dee0858e408eeb1dec31287749cc73b7c7318f10aaf31bd4abc5643adc2590c06356e58012060ab71c35900720d5ab70c00f0012031aa96c40f2a5a215ab6fc5f3082a086ab6ec4152a595b6e01593309ad310546b456d9ad8200bc1aa56d782de4f0ca3e5683ad060b82b6ac6f1298d5b4e95e923cada309d40559318ad9f100c21856cd8cae194c1ad56298bfa58a2b65c6d3019e0b6aa44d48905b5568601995a0ad93196436456c782f208fc1ad56c584ea5202a6fd15529bd5b0e251922aad830d543308244ad7f197436456bd86461e143bf955c8f3f1f943cf56bb8dee1bf431d56b9a35e48ea0d8d13503621b4ca4241b18fb610340f89139226a35a41b980cf114a099c16e41ab836206ac00a56b781fa54acb3ccee300ca0b5aa6fc2db29be095c00a4373881e17cca9983730435564e3f19592a35f00cc01a835a9dc759e416e4ed18bc246ba75bc5b3094a566213cced11c36125c767408d811a09e270ece1d1d6e040c0858ee2a99b17941fd94ccad6b150c2e555ff8c0a57fab59c3e9086d508e28285030946508ab19c4212c655ab63c385e32d594f0e33093c306a90dc61b882b6a7b317cc20a9139226a4f62330c3550cc20d622c3c78d0b0d5ac62528508ac371814b0d56af80ce06faac8c3c32b215ab60be913c878721a41e148ad915a12dab55c409086d5aa6ae58288ad4f092c1c8538b8a464e2ab52c05f03715a8e0b58358901f107440756a1901a523ab4fc43722be59f2b4ed22d001248eab4dc41b227d5a662f084d6ad2f147408d56958f0a1dfcaa856938c0a531ab48c60522955a3e3a49120ad1b59949b38392ad17204c189480f901e574ab44c84702355a1e8af84348e4b14d480745178a2e0bbc20986d70e4959f62eb967cad0b48b4004921eac7b00acb1e5683a2f61422b40c19f262d59fe2eb83eb2cfb054c101425ba9021bf400a825b05c159ee02b805b05ad59e637e826305ad231e0d288c69cc7040c7314b2b96562d52b3bc3f904725922b3ac41b088d59ce3438700ace3025c100566f8152023ab36d239262d59ae2a087a30efe56aab34d4592ccf569c31d55f3882a17ccaf99484a26f105489b566586460e3ab31c1cb1c655986111805f227d597e1fc8179017608327ebcfbd1e060ad47eb4f15a472087a75bce271d6e044478a565d8b5e16cc284565ba5ca142270ece271c3a041c734523d893a1422785c501249648f276dce5f1e16040c76d5659a3ca48b41535657805601e2ad1c5fd2b45558e2f19562acab24d49f8565180ae594403b565380ae01ecb28c00b01fd593e2a385caac9b153c65c47f98c06379c6d287f8ac7717c420a93f1032a57ca948c4112c750d1e1a383e28d1706843459290ac1f1814111960f227d1a2e1c9868b04c2018410f564b86461eac1c8564980560a82b23c05f23c944de13782d71262033c36991371ad1591611d8e04ac8700340df564185ba0b5c343963f80b6098ab1ec00f0189489602d922484cb016c132563b8dae564489bd137290958e63d59412ac6f17bc991563585fe463e137918e8dd71b04375518f884a463ab19c7b1036a0e4ab18c18f06f155ee2f1957aac5f1bb48e3561f8bfa108c3db961eac5b0304b15c5e525bd58a6984857ea5b74b6c8bf825d00ca160ab13c8092ba5586619195e122ae1f8cb0c562580fe390ab11c3d706b958863db87faac3f1bb43fd518f8de2463ab0ec78d2a65586e1e783252bff48e489f46b78da657fa359cee702063c6a311c6b70c461acab0cc32322ae107c3f2955cac2f17f44875615a6f20d6ab09c78702ee0d6ab08d3b509b555661fc955906a9583e0cc9238ac1b1b0c1524d01819a1b84680560b84ee569aad1d5a30afd5826add8d82ac0f4b0cacf868b05b1465e2148607232d58161e882a8aba71bb4ae956038c06531ab00c3eb1b0557fe06794c6abfb00dc2af55fb80ae017c0f255f9838607a2afbd17b0b0557d604c84b58a22114425a521d879e0f5c90e55f3a26e086a9ecd53327b2086aaf5c6050de257aaaf8c5b10b82137aaf7c85905e257b2aebc177064a575aaf6c8b1086d57ae07e94c6a33752148cd8d68abd3068ca9555e7896642e2a24c5af289157962e69152abc71f9413983e2abc30fe411d878506ad577e2fe94c6ab2317ccac852fb833e4beaaeec05700f51ed606087b4abb708ec3c2835aa38f20248e35161a2c2219aaecc035018d575e0cc9432a47303e491c55d59012495aae9c6030ff14e0e0f6938303cd574629d9258a59b104410e515581f64b3207bc1f9064a) (ReplayFast.packedGroup 6 0x9e6bc28813019e1ff43e182790a161d4427698151ae227a455a8a19043206342c149e9af1e27a4bf94d71819e35c2bd2c0cf2f49605606780fd2f4b5de46b849518b1a25426b8d1850906390213cc7cd2f4a03246b88278b0273544c08c499193d5e960bc89872f49603e2d885af0c3e1604238580d9c8212647e9580baef25f1ac04c5eb16dd601e34a86970f8e1cfcad483d72ccd601635686a8a71f150c9c758038d1a1afac00ca591ad228b2bffcfcd1fa2122c72057fd930e5f36be69006aff7469422e91d90cbe0d6abfcc6530cae0d5a0bcc17908bd5fde39f84d72feb1954231564f8b9e316263ec40517fd289ebd481ec9433286450b858f18a928662ca85891431288e5138a230b1e31f2513c5950b12289aac7c5d30ba2173c54951f3807a563a5b7ca010b2a2dba6b8d7c31ae247ccb2757f3928616544ba49d793ae163c4aa564f92c616544a0417987f605e401b820cab2b5e9caca4325864a593abf8c7c906b9593e1ed83272c9d5fbe1dc81ecafdb0fecad295bd06b15fae2f284d696bb2d744fcc59513f15fa6bd794f2af2308141f89790afcf025c51742198bda20a410c49e9af1e0bc42cc89e8afcb3b7c06557e395d62b1caa68a36afc302cc00a5347864a4d1abefc5d314ad5f762f091f1257e115c8b5538f864a4e3aa86c62f2a1957f6065817f2bf95f6e0bf97c8afb3101c21b579d854a0a8c91183d71dbd0d4e8d28352869b0d34bce57d7818a042abeac77b0212043472457d3a00e121472457d18ba6174454b57cf9fa639042429184af9b39242488fecaf974de41a9c55f06a61572be4c16b00295f1e7e88fd3092e3902be2c00b001203fabe1cd71012e026452257c18c0655f421492bd04455efe0ce81e6af7b174c2e78a9eabcf579c86657bb805604caad7c0332b5d5ee642c954ca7fb0fe49fe57b78cb61172bdac02d2b5e01f2bc0d781156900fe0b9803e9c3704240828e1a9b9f373c2b257af87d60fa4533410baf5e042c76781031c91042e083810b1c355ece02e97b1805e01ea430c86104355ebe7828eb5022238923bdcf030ef63f42bd6c099012a28e2bd5c02f2bb94b8697083f9061d5ea60b981632471261e28d850d130d563e1fc80370076563abc3c96b2f0d5e9ebd38ecf021e3922bd3c113022a386abd2d007091a3fb2acacfd12b2a3902bd1c4710c6e151ab11d223054a0a8c0199622af43017c0309664955b0bc4556579f8ba22be2bbdc53b2456138c2bf5779aef25deabced1a5069e158abcdc5d118a15e66ad283e29f8b0acc1578fc4af2f232c3085787958e2b541738972aef72c8cbc38b12aef35de4bbd497192e25e42bcac05f00ae07a2bc9c969156a0bac5574da9816e36a2bc8c599140d25b628a8bb092d725b456082eb12d525b617282f112d95e3e2f684072f1b1844430821caf171014b598aceaf13043c94a578785ce2612bc2c5d10b9e31b24b8c43907d210d4b7882f1080e25c2bc1c52b016a04dabc0caaf05ca2ab2bbfc5c10a115df617589f2aef725f44bf577985e20bac58656b187d22672b21c57b2d625382ac3c00f2b0d25f6172897c837f0fec0df964302ce08328cdd135227209bc17e841f23355ddeb7992892ac95dd607694d6aee700440048188add31df4b745771893a02e429291bcad7714142e5853d2d755dbeaa6915f2d65221ea33888726455db621094f8aed703b449254eb813a1abca75563182ea07b2046c08d2c6153de302841b29ed52d632c94b50d8d5d8e18e9742870f069412b839485870e1c161439d881a0e72a50c5e329415a962f18212a8275d94b524b3b96922cec1cd8b54857709a415d51b381760e260b6820c87070e24bb1408da8260fdcb3a84290c0e088c1c19661124a03340fa87e12ec60f8c046829b041a0b7c8d957699d8e39040818f02aecf077c11157658026004407f5763828a1da21b1c36305751da63b4832ea87f0c74206943ea7d30fbc2eb93e8aec30974ac1806503c55d3e2f2816d2e9d239e47393f0aebf1e1ca0b4929832a24a2baec1a700ae07aa9a5c60126951ed61fe87b4aeb706343c680cf0da6532cb5355358bc60ff405d9534aeb30fd4a0157578c0249e2b80c41f2e015266a4c8446aeab0ad482b575380720a82ba8c5fd2a7d5d3e05e820eae9b5d2c3c5406b88da01aaba3c7a32e8d5d2e3d185410af95d263d187ad28b15d1e3d686beae8b114485c5681a4725a0400a47678d121d9a1cec865113a0e72ba1c26907da2072b18c3f726a955b6361956c873b0c741ce9630ad4f14d4a7f48918f621f4a15bc86310ce2074448831b2d4e0ada459c3a12b2e4ffa1bbc31d08065bc44598376a7430e6c9d057418b3a080ab9fc4230c065cec37987faae7b1ea493c4379873a0de29f6c40b27d95cee301863b0f661be43fd47b78f6e49e2b9cc03303015cde3b58543065d4bd62d792f4ae6b15143b64ec99d923f8c0898fcaae675ccc08981151c455cce77d810f1d415cc63f1832d07c55cbe009800d01895cb689c9135233558261f59608ae571d74278875486830c741cd8340ae5310dc8af96f2ae4f0e84b4393feae4b1ec43eb542d883650b2b91c02b01895c863178700ae3f02b4a70571d86520e4ab82d705115d5c6e3db92c2ae2f44e489a8d69290a033cb8b571980660622b8bc6d305c10b3606682cd1249)) (q (ReplayFast.packedGroup 6 0x1ce43e191852d32115446a95512b4a486a8c2c34d0f1127de07e87330e7260ac28d97d3230d275e1fc82a32b8e0a9a3c4c3f92c451e063c487810c7513be07e873b0de21ce43998813301509e620491d681fb09e427789d70a461d443a280fd27ea567207ec4ef13ae1d444fb874b0e8a148c285827901fa033c40487fd2b5a204c3c38e05234a46148dd97930f1a5004bc78b5aa43b38148d2856293af09e427789f70f0e275c9fa921d0d864e4c8d7921ea72709e44fb84ef13ae03f49fa921d0e7e46ec3c6914d05fe033c40487fd2b2a54ea90ec6eb04de0bfc3c3939325e2567405f86950f8259a490e921a93af09e427780fd13ee20243fe89d70e7e1d1c9fa86c32f8a487caca80cf229a46ec3c6953bae9225da4ebc0fd04f227dc06788090ffa275c3a6953b093a17846c38d470bfa4d0427c91bb0f1a25dc28d8ffb09063922a9dc9d70e9a60ca4ebc4ef04f21e1c07e89f727ea5f141fc87572cb2381434a86970f8260dc007805f00c6568c30f89d7093a361c6a382910b7260c24ebc0c52b2a25462cc895089df03f44fb8279019e20243fe89d70a16148c27784ed09ce204c3c398172af654eaad6c5d116c5275e4fb82790f0e4fd4b5c89d70e8e1d349c5983293af27dc13c878701fa4fd4b5c80cf2b2a275c24e85e109ba1cfc40487fd2e8d275e13c89f713ae60cc3c386950d2e1f0439f960b2f4a56b41e797c7878a56a2bd2c3232b11275e409830f13ee09e43c380fd27ea5ae440487fd2b2a275c24e85e109ba1cfc0679747a29a46ec3c6974712ed275e40997c52f4a1cfcc05497793ae50044a1858f12ed5e963ab869708c25de4bff521187e64842b51c5d312c958b61eb83232b3d03f64fb82790f0e03f46b8c3f91ae20d5c1ad817f2c3535c61fc80f901e608e491c95a52d4503f640980fd1ae2142c3a8874b2ef2033cbe74d7184f21e1c4fb93f52d7203e4079860503ee35c424e85e109b2367c27f84572fba56941e695a8aaf70fecabd53fb818a08e49fd8ede93ef204c4fb52e1882a2cc24fbc279101227dc9fa80cf0ffa4b84285852309de13b4273953bafa2605455e52e18f9a1f0c1d6880904f227dc97087472a760fe417f948d085658b424e85e12d32137422a8d47051a16fc27c95a72b261a3c31d562d8f9a60caa9dc78727ea60cc24e85e111aa48ec26e52e18f9a60d41dc82790f0e4fd4a9d88d524764b82a9dc3b904f24fd406492e1ab2a4a4e2cc8944944f14fc9a349f7877209e49fa80f301fa204c3c389f70a16148c3a88745069a5e94152929327f927de07e827910261f343c380f901e627dc3a3830f07f260cc24e85e111aa1374ad2829706ba05ac91c49f7af8e26342cc89f686870fc4a9d427984f2204cc0f87470e9a1d4417f8343144e58b40f5805f25c24ed4c1d97fcac5b5f14b16878508c660cc24e84d709b616bc6a3562daf8a5d94c19962d3076060c1ad4a278686289cc0f87510c0a03e4079834304f21d343a39819093a60ec27f98230efe1e14c1f828d305e59a2c1fc4db26425562c11c3f9307256941ab434384f2607c17f87510e9a1d1c409880907720eb4c11842b28260d0cc1d92e100c6568c5114343b02660fc3988342b07f5f1422f92e1130e018cc1ed0071fda11dc7fd582384f2607c3e487c307721d443a6874707f2181407980f9306658b4c1c95a530760d748f081830286608ac1dd3b5052e136ac1cc0bf23e6136ac0fc279305a0ee4c0f98390a461d141fc81eb03da017c0b7959d2cb160e613c982d303e60dc49797850772204c06787fd03da05bc0b9921f2b2a25a44c3978f130960de1dc83f90f8e1cfcae781eb03da017c0b191552cb1607ec0f982cb06b24bcc19c987303560c6ad59668b05b16644fdc59313f55df64a785990b265df450b57eb8bd61842acec3f901ea09bc9c982a3006a0312a67c3eb040927debbe89f684f309e41dc97eb0e8e1d343a8982d093a5674a6783b903da07ac0b9923b09b6361c990861f257a1f52a67c3fb0bca533ca5b582d84f25fac3a6875107726066bfd97fcafd709e41dc8813019e20243fe97eb0a16148c277874b09da139cbc297fb303260548c28aad955a2ad2c0cc3b930315fae13c97eb09c20ee40f6817324765654c15c59313112ab65568968b03f0ee451357eb84f20ee4bfd881303d607b409f81732ffe4554bbc427984f2148cc0f874d305556769da97eb2b3a136ac15d81b092a124c72558238b02288ac0fc2790a46608c3ab981f10261274be3977901f660b43ea877f30561afcc17c46b144560b6291849d304e60ae27f98298bfa288ac13c6892e8e11c2c12d66b0bfa13fc23586beb047204c13c8523093a1cfcc10977901f6582cc11861f2fee135c01b84dcb0471a5c34a91b92cd618eac10cfd1092a3902c0fc2790a461f344a7981d8a36606e80384991c91253e2cc8593129d27ae2cc89eab02b17b4bc7861111b6532463449e98b32286a13cd7851026033c40487fd04f25fecc0a850b0ea21d2c2769819230a27a455a8a19043206342c180cf0f1a50045b75819aff6033c07e9779230b3f347e984772309605613c97fb1ae25ff440997fb2f0a033c3fe874d0f8e1cfcc0a98172b2a261c4f48984b02f46bc91458159f963f447ea8e411fb23f340ec854b095a28726b8c81301fa0c3cbbc89871fa1) (q (ReplayFast.packedGroup 6 0xd4c06495b102165204a5d8950a3533ad43c3897101fa1d2c34a86970f821cfc97a93632f9656ac75bd5b12ccd3ad6409897101fa46a429187510e8a1d2c4a78eb70192386ebb48e1b1c4a043c75a4eb787f63adc90d98290a11486e1fd8eb72ff62d9ca59921b09de2d9c23594df05b65de42cc8fd713e5537e130917b2c16107cb1696bd2dc6537a90dc3fb041a56f4a4082752ef23f4c2468fcca35303f48d4894f0216486c064553ba6c6204c4b8874d2a7660841e283c905ba5de28d4c0fd243603f428183fb305e46a2a9dc7c10f8e56acc035401806e11828d4d2f50426140c75b96e11e0753fc2384a1987ae0c9cb33497181fa25c439c873b1e0525c60be8813077225c49fa87cd073203f43fe8a190a16148c3a897d12a76500455685ed0c22239445c97e913d128661dc87cd01fa27dec0d8987093a53fc28d895092e305f440983b90f9a1f0c1d680fd0ffa46a428585230ea21ce44fb917b2cba253c8bd97850732500455685ed0c22239445c897101925fa470d8a1b1c4a073c10c49718732553ca3a858312e22862a00ce4109063f3a8d4c3b901fa46a439d93fd8ef6253a8d4c3b90f9a03f4c0d91a924371274a7f8b66a35316642c9850d14393c0e3bd898c9db70e342be477b8ef65f5471281151e0906fe1fc8e0506b208eca00417d82fa1cec0df872d0e721ccc30280fd1e061e1c8d491bb1c0a3b6c92592e726120d4a8d4c7870e761cb439c86050f86461446a924b09e65a6422a95512c36486a8c2d185069a4ff2781c0fd037e05f439687390e6618148d48f0324965fec8c795512b0f59ac5b34f0382fa1ccc8d480fd0c0a5a5478151a981fa06fc0be872d0dc61ba439c87330c0a1f243e191a924964c24b8895ab231e18ea8d4c7c901fa06fc0be873b07f21cb439c8605235260e489f931707a2019c153971f261d46a607e817d07721f0c1d687c9037e1cb439986052e22463caa883272cd65cd4b57822092ef0d4cac44781a3521a4a0bec0fd0c0a531c0df817d0e8e1d343a885030f0225dc90ed7fb2f2d25de30285050b821e043e487c307725c44ad5918f2b3905f607e81bf0c0a531c1fc95d92e8e25dc3c0878723761d14702921d047205dc0be913f262e0f442109643054e561c9fd4977abb206fc07e86052e8e204ca6397fb12ee1d148c7979d0a1217045b397a5acd615f43d69658af3b06fc07e86052e8e531caec97fb102625dc3a29797a31e59a45b3c5930b1a2d9ab34d66b08d659628c7c7852cd125de8c78605298e261c4bb8593164e2d441758988ae8f1d2c34a86970f821f1c28285c12d7356acb2c55d981fa06fc30294c70f9257643c0834d0e8a1e249fec17d27f957661dc87c30f9206fc07e8605298e57643a297112d7214242e0857d14455c468f9845ead7306fcaec874507721f343e48a232cd611acb2c966984761992b2cc63b04e659a2aecc3b90f9a1f0c3e481bf01fa181428287570b821b04ad5959da846288aac4c3f92f39559e2f58c8aaa570fac64541bf837e181407e87872ace1ccc39c958923763b6c92592e7261254aa76dc6051db55626ab3873b0de21ce4399872d037e204c07e86050f865de4ace924b0dc61ba43c3860509e65a6422a913f079e5622ab3c1bf0f0e204c30280fd298e1e043a8874b2ace46ec76d85090b8216cca95c3532a55559ea9d91832ef23f3c2408fd2aa770eb48bd89f785b627da8bec62f08e11e0630287870a0a140c252830f02fe05acaaf9316861f17042d98560837f03f40df872d0c0a1d1428284a3298e140c39f830f0d9e1e1432e87d529d24af410f430f81fa18140df872d298e1d143a3969b075a5224bbc89870f0245f20dfc0fd0c0a0c3c0df4f038faa3b6e95e8220861f5a6c8c1830e9cc75e5c49d4b5da9e218421bdc593137d06fea9d8523037e0dec39c850b102603f440487fd1cc6460c06497fb2ef22d74a6c825d002200240cf966c9cc70324bfd978505b65de45ae8edb0bd6184446d9135131a559cbbc96231cc62d3276dd5d9131d2d765ae8ec71faa12cc7e641bf81fa54ec39c874b0a460dec78183fb0c0a44fc98b8eb707a2108428495a7257a019c3ea877f0f0a18ec2359587037d398e731836b1db5588ea0387ed1686102c591553b90260dec07e953b25e2602aaeccb5b16622964ae3c827163d54ee30297112a7556764c38976aa771a5c3e387332b520c9cc03552ba27e53a61e783c506ad097e12f94d304c1500619395509e0705bc0f64d71886e5acc1f58a4486f7181407e969b23060c3c07e86052d36460c1bd873313ed13f624c8e4086f70dec07e86052d36460c40487fd298e03243e683b90eae5de42858f031c823b1c08184fc86f718140fb80fd07f6204c3e48d710e761d4418794c70a0a140ca9584250b66171c252837b00ce0b84ade83d706ba576410a4d718f9a204c8c189f7aef260324bbd0a30f03126473444fd93d253a420297792f0a27a4b589809191513be009800d018d03f640487fd019e03f439687330e7213dc37486e30e7613f427783f913ee35c43c094011c0a08ec31d87e3064e14f490d83590f1a05dcb35983312ee17842e58d4b1a76045464e54018f021cec39c872d27ea1f0c8c2969908aa18ec193921aa72712cc7674d7189de03f44fb93f501f203cc27b87871ae2461e3c3872d0e76) (ReplayFast.packedGroup 6 0x1ff44098137026a024406780ed1d6e46be0be97df16fa46bc3f78935127621644349791300146be2048413164535c62cc8a008ae7361c2f0982c89ab03f46b880e301d213543a6803f235e60b43c391bb0d124af42388573268e00540bf9615270d46be07e8d7101c603a401f852b0c3e60b43c391af26f25f6c1ad51af8f0e4e1c9a993cb0ac52d4e5a9912196b62d0cb1d8ab49ae300fc6b88eb7a7ea60b26b8c0fd0a5604bc26a83050e9a1d1c18682e3007e20246b8860529f24d0428283cf078a1294bf24d718a064bd43fe817d1d6e1274a3094ff26f260b469a878706b653a40a591af0faa1e34a11916b1ae222bc458913510b2588c89054238b1a2d4a75bc50327f6531c2fe966b29fe508c25287851d6d531e2388689237660b28d7d1b7257a59928b5c409080a100c5eb5121a24e296275bd1af0195135607e852b026a038c074813709aa0fec05780b72b4a45ac9e144d581fa14ac09a80e301d204dc890803f1d6e1cfca6380cb09a61354c168787237654a42ae54c7a35e4e3e3c3982c9d6f1d5c34b87c70d2a46bc23882452cd63ada9a0c60501da531a890c0fd0a5604dc28180e301d2187c9c792972242127427f85b90bfa4d4c5b351218c3e4484ade954ea2434a5c0659387235e1e14367934122414e3e07e852b026e140c07180e90c3e1d5c34b87c7235e09141ad938f093a5f24bfb538fa35e5fb4065516bab7a5f921a9d16b06a525de2e98976847f141425280ca81670fc4102403f877200fc39d872d01fa02cc07480e3047e520c75a423f81fa00fc05980e301d248cc5b3966b23f608fcbf080fd007e02cc919852b01c603a437186e90e5a2d9cb3591fb047e136c31d8459002908fe399872d2ff61b8c37496950c76005411f8664a68317f45b341bf82ee1e1c0df523382ee1e1cada93fc82fb17ac2f68abe816700fc39d9586807f03f41dc803f01d2038ca4181ec807f03f49198747077214ac28192f5007e361c05980a703da07ac0b1955e807f4bd49b1931d07724d048fd97fb02fa59ac9c7803e82fb05f4281403f8bfa00fc11f9422a6834bd49b1931d16cd4aae1f88ba8a46703f4955923325cb14ac05c86c309b60a94bb893b4a4674aac1dc80fd0a56562439f86950d2e1f043e3959301da03bc074826125ca4d0491952e58d2a1a5c39f966b300e0f24b3352338f8e12741dc91b925ca187c91997f6ab274bd49b1813128c24c740598462ab134aac1dc80fd0a561d5cac380ef229a5624b7f8b66ab1303f424e852b304a03f407480ed07724b94a3c93fd16cd561ea2f80fca55703f495583b90a5604d407481ed02c6513c09b553b82e608e41aa5475af32564c237863aa5570ee407e852b026e04d404381ed02e64aaa9fec3b92c254fee007800901954e3e28183b90bfa59ac8fd942302fa1e148d7534186465f1c8db52e5801a05ccafc523382ee4d0418784fea43b5a1c10251fb82c64e3a582c5eb0bda17a458251878cbe11928c2c5eb0bda25ea525c4072a1d291e032923294330364523497794962964528963b145925c620391fa92a3036496644d79c3a0424082810d1c4105f6a7f846d25c903f64b889510e7603f43a8850325ea1d343a3817d07f260cc24e84dd09ae53fc14b8b670f0e46ec22a83570d1228624a8c17d01fa25dc39c8951229a1decc15495182fa25c44bb872d0e7203f43bd96951c0a254411d966b2aa125de0be897107f203f44fb91850a461d144bb914d03da05cc0b79223047648748c3497792e246143a2852301fa27dc0be8977129e25449fa91bb2cd61eb4ac4823b2cb125de70d93fb2cba56ac9fe93f512ed4ff6bfd918f230d4fee1fc921d27ea46ecac493fb0d1208ec007966908e146164b880fd13ee1d5c36091852b0e58b28c2c75726c64bd4497878727bd27de3a596af26c61a0434b87c10f8e5ae20bec3b902fa03f439d87510e9a27da511c42b07c51e262de85c70a0905f61dc80fd02fa1ce43bd8a2326121f0c9b8895082fb25c451180fd0a061d14291817d0f921e248c2823b230f54ec5b34a23877203f4511873902fa1dec279872d12e21f244a78951230a178423684dd015a461a511c3b90f9a05f44b887c9306a148c3a28789230a08ecb348a2282fb03f49fa83b927fa05f41dc881301fa596cb5793f52cba56acb21954f28ea4c1c5b356af8e961ccc281565ba7ea03f440987cd07720eb48bd964327fb1ce49fe5643a7ea0b6cbbe980caa7756ac2fe97a4a60f17f42bf4eb5ad2a06fa70cc115022638624b8ceb512e207b40b793070a4603248a687390ea2058c0b981eb01fa18242f3953b2c8617f40d3965aac8745345b3553b80ce2d9c00a856529020f7c6835307ac8654ec75a897103da058c0b981eb229a03f4b578b670bfa069c98356afa57a5a543ea564381fa140ca9d8eb512e207ac8a692bd0faa1dfc3c2962d96ce57662fe9422aa7703f4399953aab5716e4bbf559d80ce11c2a6fc00f0012030a8ccd53f233121864308610a9771a3431d529398b2162462f521b9606162457f51a98bda215c42c913911ba087408686109d6b204c75a87330e721bc439d980a9d6b03f475a93f52352148c3a880c91c364a4a8d4c9711d6a46a48dd93f50f0e03f428192f526c61a242b0817f24361274a7f847112a2003c061810aa43715840b5817f27ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4ffc03f94b7167d22f601493aa906320145ba47739cf205f432a86510d2e195c31e87c50f7a1f0474087731062121c23a8e551cae387c45e4e579f66395c72e4e559d623a7c74a870709d63ab270fc0290a960ce496393aa90631f043de87c50c7a195c34b865502fa39e43288e810ee63a3473b8e551d161c7438d83391cca3a14418887311460e9e48c87750b2e162c1d38b7110021ea45be4831a45e08c470f827b27451dce24a8483091e20c477887732172430438390b709d642f23b9c1d90ee53bc687890dd21c61c1c27590ec90633ecc81e90370e0e13ac81d4773803a0ce411a93cf10da21cc43a8361228a246441887730c523fac95e917b1de24a840238f9300e2094438e8101055a0c5c7bf4ef1a0be416438384eb20b93a067408483091e436c85d903921d24af40ec801d1f224f3c1b0836922f6416a740ce7d1d523964744854b067200a43ba920d04691ad673c817d0caa194434b87c50f7a1ad418c812b024a40d426d8c508d6b39e40be86550ca21f147408c510d6a4e4426d89c3005614749b790b908ea430a35ac17d1d0231440368e790caa194434b86570c7a1f143de87c10a1604ac18b8ef118b2466463186b523021ffc6344ef18b26547c6314e819cf205f432a86510d2e195c3e287bd0f82129c740903502560c5c29a826f23320e3462c8c0d1de2114419e8f552856505a81ac50f206a433485c8c5908ea12cc2b190c31dd600b4092936ea0f3420c83b907f20f61c1c23a908109d641e283dd08320fe1c6c83d5061867a3d5a81ac50f2e890e3603f86510cae1f143de835b07f252dc0b981db055201ec1c6963ca06709bc32886572a9613ac8d782a8a063433c2a590b89de340cc2a590309ddf56ec893438d8f8a1ef432b94e90caa1944319867f0f8217749a5946527d60e34b3287b89cc7398ca034e81a1aa42fc2438475091e12cc86790c91d02552c7774e839006309273fc803191d39e634b8b78871b0e3467881ea9cb7416c23a9060917b3a0c73d8e7d117a1c1c2758e7e9caf395c38384eb1cb522f673b84751cf11ad686b8e8321a2430481a85930a6a11d401484a72196114caa584eb117a3bc486c88f9050a1a7435a51d58bda1ffc30891d52a65395e72a84751cad537e2e085b30ab95326b3a808107ea0c4aa63c5db0aba51d62dc8616a8bf146c28689c89fe73fcc88f5417aee6525a9ffd4df26654f2e45f845296bb17ac5ae538f8bc215729a5c52f24f945c68b88452a6833ecc88a833921a14ade95b890e99e333c499852ef80225b92972c1c500fe4b940ec848f21814b967468e8308ea074474b92bd1c7d4aae88f90d7209243ac19c802908ea4eac8808873257a228c7d3921d83a20e9a7f9c54b21d505f63de86510f82195434b867f243a2d8c0be863123322db4228858b16e21ea45bc8ff91fe21abc3838b1d1fe64fcc38051998bb64aaa0becb7916c6143c5ba95ad0b1a16642c98b7113fe2db4aa087a90a762af45be817d0aba1ffc2d79198a5a71abc58e52c7a41a1dd290ec7bd0caa4b1c90e8b74a58f1f04a8f527d8bba49f430b52ab8aba16e430d521d8b1a164c5b88b6d0bc24fe2907d04108ea40f28d7c3c9078a138c27684e92d060b843d8890e9e07106c9a54eb7882e0ec42214eb58bb644f2702c3f907ae55da5a9d4e70d8e1f949634b47a7fe4a24a874b29ae0a10e2528c2f32d65287619183ab282d25761f3895c942f0fbc101406180c24702044cf030a0500fe044803f1d6d28161d6964a93ef1764b3846d183ea1b424f6c3eb2555278609296da93bf0fdcb3a4977804a2ca2477c3ef29c51b0607a96c4865b0cb4b9a460b8dee582a2b9c3dd0d521ab41e582a6852700747d942918be653220c1c18d168d03f633492ee8113022407e852b007e0c2c09b80a5016202e41fc8183052203a43e4982d2b4a513c1a6816b06b90a4604493cb01f902260c183ad01fa0224182874d0e8e0b8c4098183007e14ac40487fd052203b408f8573019e0e64c0d860b13d245ac21c88af22720874286859913d90a4607e852b01121cec1828183102600fc3e482e3073220243fe92f526c61e2409780910d8210ac148849d29fe25dc5a9916b06a60a4a148c39905221584afe834b11dd1b062958605268253e428283cf078a1294ad080ca85230a44bd7916b0b32164c4f08a0525a62872148c5990b26285a044c0fd0a560a4404444d5881e2f2a1a9c3eb2439022607e852b007e204c09b8183101204d407780e901c61f241d687cd08560d4c35680890d5213541a592970ac660b226ad297305a604c9c3979886a7060c07e852b007e204c09a80ef10121f34067813701221ff43ab86d3235d060e26a80fd061614ac90781828527277c2c78a50830703f4295803f09aa0c2c09b81830e5a0c2ca278eb502d660b2148c0ed0269060e07e84d506165e0c26a80fd0a5600fc1858813026e0294058880925ca0fe4149873f13ee1a5c3e087c70d2a03b407780e91c0a09840c195a506b1060e14880a5016214ac0c18395027e513a0c1c3f908564644c0783530306546cb9896588527135407e852b007e0c2c09b80a501620fe43ab86ad0d761b0414f82930d524e3c07485030f1211bca3a94590efe53a29c7d5a5271e0d5a9e5c30b28bd4d1e329964489ab135439d86f10da600fc07e852b1012) (ReplayFast.packedGroup 6 0x91c0298021279d1c6e0e28549066205dc7ae86b5827632e20dfc00302fa1184231867f0d321f143e093b309a61ad402993d32a920a5c05c8759037e01fa35ac00302fa1184269838d0f7a1f0435a827b01724dbc998936d00fe418c882910100b2071432283391f2a08c41b491b48d6b000c9d9817d08c61ef435a936f00fe57749ff930924b11ad60be84610f82029c802817d08c2118c2f087bd00ba4c7c03e81752279014e6bf8d7d19f24102001c47b000605f4230867f0d321f0402c936d0a62403a001c38d0f8a19fc3e086b51f3a07442b6800306c258fcae640038f821ef43e2817d0e263e7488a838d00a637fc70083a31142227c8d1914510a2235c0cb906b00064dfc9d58fb28e270cc412393408d6b05f4230867f0a461a6214bc29726f10e9e14b938c8577102c15d438d8f821f147f4417d8f8a1f0432a871302fa0e34865847521810e360be83a70ee639e432a87bd0f821ad4400880516fa2dd43d48b710b1646645b6417d8e260e9c3b98e7902fa195434b86570c7a1f143de867f0f8221244188faf0f7a18f432b86970caa05f43b983a70e3a1c4c73c87c10cfe1f14424871b10623fd419c838d063204ac7f6438d8f8219fc3de87c50c7a195c34b865502fa39e43b983a70e2621243288b59167e2014ad883f916ea0aa4092838c906311d4800854b16da2d648cc88309093483c5a288bd02560c5c18c92e5055a09ec42484751ced212686f90f1067208c44368873228a228c42483a31236417a5a2c48708f6437a45ed0e508ea43e2389c71d0ee639e40be86550ca2195c3e287bd0cfe1f0495e931f0e261ec43d4963f117a121c7d98029168a2d3cae68f9d222a07449e74b4f969e387c7cd836920d12d163e087c50ca219540be8e790e3a4af43898773263e1ec43d4867f2c7e22f424387bd21a240c45a283a70ee6494435a4b45a98e2db245ec8bd1caa2d141b490b90e3643025a2cb4f21ca14642878b4924fa2d1272ad05f0e36416245ecf930e363e3a38ec3a70ee639e40be86550ca21a5c32b863d0f8a1ef433f871d117a42ec81c90e90672395495e931f1f221ec43d4963f1dce2d3a72ad0db08f64384095807f062e0c640e282ad04f608c44368873228a228c42483a31cb6246e1b0963e917b194432b87c50f7a121c23a8ee10e3a1dcc73c817d0ca21f1433f92bd263e1ec43d4963f169e1c4c866906706d23e62389c3a70ee605f434b87128e3b0e9c3b9817d0caa194434b87c121d63a5424391110e2704ac18b903306310e9e32a86510cae1f143de87c1074e22848d1891b0e26435c82490eb117a447a389c91b0cfe1dcc3e087bd0f8a18f432b86510caa05f473c83a71142468c38e931f0f6258fc3d492bd169e3c040be8e790ee61f043de87c50c7a195c3288655074e22848d1871d263e1ec43d48b4f123619fcb1f92bd090e3a2c74087131caa433427590d29cab0da481388bd20e1246e33f87730f821ef43e2863d0cae194432a817d1cf20e9c45091a30e3a4c7c3d8963f0f524af448d8e9f0e363bc248dc91b1caa40f248dc4871d591c7648d871d241e395423a802921964eac8824e55a18243c48498339050208c238ec71b0e3a41e472b908f2052421c19c8e5492373a5448d8475218e40fc45e90fe9237436c85d908b207243a423d842f273e0ce48708ef50462049c17a8984874f195432886570f8a1ef448d83a71fe211d4770d0c7207e387c87f4e95a1d611d488043a79236195432b87c50f7a1f041d3920f1ff211d48658e779c3e44121d3c91b0ee639e432a86510cae18f43e287bd0f821c6c38e90791cae421c814908f067239541d388729cab40a491782311dc209ec72a4e5788ea40ac70f909c92371dcc73c817d0caa194432b863d0f8a1ef433f87c1257a4c7c3d887a92c7e3a542438e771236208c72b4e95a57a3a545a78e9f1e0342ec7c88ee786d2416a74ad0c121e240f47c98e9520bd3a7e38d87070e3a421c275908c9cef19fc3b9931f0f6258fc3d492bd1cf205f432a86510cae18f43e287bd0f82121c73b886d1caf3a2c72b8ead169e1c1c38e907906d23a7a756cead1f6640bc275870b20953ab60148cc5245e08d41408ee72a964d0272bc4870cfe1dcc98f87b12c7e4af473c86550ca2195c31e87c50f7a1f047408e5720924aac1798cc49caf4af43898e572a9613ac780939f208d3a2e7568e8b1f163e9445e8f7a9d5b3eac7c688bd1ef93a2e38e8ead20f139de243867f0ee64c7c3d8963f0f524af473c817d0caa194432b87c50f7a1f048a28e771d163bc6383871d20f22d3c74f83691d5b3e1470f8f789d3f4154275904e969f2d0c4008b4e9d1719fc3b9931f0f6258fc95e8e7902fa195432886570f8a1ef43e08e8b20ae3e1c83c902f216a3a560e8836906720e8a745d2bd0e163a547458fa909d63e7274ad06b09d641d2745d2bd00a23a2c1b495cd09d64362745cb4305da093a73bc83b228a121c33f8773263e1ec4b1f92bd1cf2195432886570c7a1f143de87c11d0239dc86b90491fe641cc88f8fa7067218a63bb862925413a0683c902d21623e0c829802903a237d273bc67f0ee64c7c3d8963f257a39e432886570f8a1ef43898e572a9613ac276906f1f463c047998051010a041490a4e579f6643348878f99067210bc90e4b5f8a32143c5af4e55824e)) (q (ReplayFast.packedGroup 6 0x4ed414c86410f0e330a14cce57195e198c6ff8ca511fe1a1466085bd0b6a1f942e383e10ece331c333937d066200f470f8cbb092632dc6c58299197a23ec47c869d114623143b08cc32776112c6558c9906d6075c1d1429991fe1a1466091a5094e4de413d86631c3e32ec1ef83cd1b164c041538cbd05324a7247bc8f72621396ea27944a9caf12347154e5591060952715cd511c3f195c6df4e0189d6384a6ffc7e50fc652ea6d7c4ad18ed1c3e390870f1b5d37d62498cb68e17369c98885850e1533fe2758dd68e1737dc6ef84fb19fd0a7e13d88ff0cc6011c6d586851c0e37d4672829f2602380c6f8870b022a335a6fac8ff0d0a381c13d80471b560f7c1e68091021e0a9c66b8d8b0e2a37c26dfc7e50fc65c5214cc7e50e061c1465e82992d7d18fe31f95069aff35fc65784831b9135fe23a848f196535f62408db6999712342498dcc969f124c6a64b4587be0f5416c83db0722376c6c28db51b42375c1b5871105622f4a124c3df07aa0b641ed83911bfa369c6c68dbb1bee0dac38882b117a624bc8dd824893e31eb42be491b8902352248cc481091a372248ac6cb1c2123fe3f287e30cc618ea46bc66d0cde362245ecde50d96377a450cdbf0d9636ea44fc2810465212602d97b0906f197c75a48319006501a411c813076e456a3afc9db0d5e272a39bc3f704191cd633e87330d311c26384869d050a1ac238ec3d72e151c6e1fa830908911c4e36b91d68d67101c2f68c8a8d5719fc34c464b88525a82168c41d05a118a62fd841b0445188624e91aa871b193c8b84237804a193411b42638ac614ec029855d0b5e5092029c059005a4a9a022c3690746227c02291450c410116450889f122a4514314402383e6540441b887c800705f43de867f0f821a640018009004600ec0188045256e0984131849f2aa61d0439a827727521aac18791d0808b1f041c68003004600ec01880530f7a1f1401e835b006e005c0be867f0d32192c9b587410e6a0a9435980450e263ac47558e7506720a045874713890642848318ef72f12440a359c17d0cfe1a6439a87410f820e3402987c508ce4af4276871303d20b6c29589f113e6251417386b28c97014c1ad849f257a07a44fa9341092a3ac419c8e5c893f127c241849521f1127e750847b1d2d014e0ec81d71c65011672e84832081008e001838d0f8a1ef43e08023052600b40178045263e4adc3d88045257a0d6c0298487093e40f2029d3412b9a2cca022c05321f2121c86f4023800605f433f8699071a1f143de87c10e821d3c011802d005600bc2b1835b054a011495b864a808b000c011802b02fa19fc34c874f0e8200bc15287bd0f8a00b41ad8563002e0e343e080450c97483c222864b066e0ce47b2464b966e2c3c1408ff2893f158c8788f5b0672153c59b4445a14211d4849404582fa19fc34c87350e9e1d041c687c50f7a1f0498f92bd09da1e8c16d852b09c618ec03f86ab038a0f441e484452ef242d482b902f1bea3e1a011c17d0cfe1a6439a874f0e821c0c3e080230c95000e0be867f0d321f04001804505261d040be867f0d321f04001804505261cd43a787bd093e1c0c325c7130e3a13b438d92b70086123c87590ef20be424c34e864a8e3b123c86f471b891e3c8a389c17d0cfe1a6439a874f0e061f0474b8eab1cea3abc95e84ed0d3a38fc715804b0c964adc730464b856619d412892b126b90a4e1498e8d090e3a82149c495091e4392127c019252901160be84610f8219fc3de838d0006127c34c824f092a07641498045098a134c39590f91c02429cb998efb2226336c00c929520d50116149817d08c219fc34c838d0f8a1ef43e085230cfe1a6487c8e010e26429c3ac92bd19b613ec7ce95cd20d60e8c7978045113e0abc99e429382fa118c23085e10cfe1a641c687c50f7a1f049b5874321f2380488a92df257a336c14b95cd05264f3c7d9424f82fa118c23085e10cfe1a641c687bd0f823ac46658e9719b64af47308e3f03a201441b4824f26d6459c39b92df1d5e0a5c33a8e5d06720e8c8f38252849f1f046658cdb1cc24af471f805102fa118c23085e10cfe1a643818e75049e131494c872b0d86388cb998eaf28f2335c13f8e5c849f1f04730838d1cea4af471f836900a205f433f86990e063aac32584fb0e6a38ac75092df055e0434127887d11320be413d8281271a3972325ce751cc21d64757930109da14c41588e231c560b6c082897e893f1a64381802308c611842a484a708f6120c7588ea12766545c9b587351c463aac73a8eaf0506191434e86b111f623fc48c8823273e3974aa4824506620fe43bb82a70ebe562a011c47509063a32001c7c10006008c0dfc4751ff1014e233847b1179008e00187c100464014aa580528047000c0be867f0d321ef43e081bf21be441477b864b090e152c01188bd26f61d0439a90a12202440c46c84b3279623f20dfd36f02fa19fc34c852b00061f04029cff9090e403a001c17d0cfe1a6423184610bc2000c0df871b0a62127c029805d304e4b7a24fc6c32ee1014e3e087bd220a05f433f869908c21c6c2988463071a4f4c02983390c9a3bdc01085e10a924eac43989190eee1d7c31d86bf093e137238dc17d08c61f049b7933126da01fcaee90631e4e010402c8f95071a0da43e08ef702fa1ef40e291050e36) (q (ReplayFast.packedGroup 6 0x363408782b119bd41ce17183df07aa0b648398497194941ce09c907320f2125c651507984fe125c6495073961a125c1588cc090f304e46b98df1197633947038d91022a09fc43c507182720f7c1e682a1252e3e32837d06319963542835c7c31bf941a609c8d32a0cf01e4bb3922ca0c71f346b04ccf8506333a82fc65f1bfd41760828cde91f700b447d505ba28210ea82cc14322ba0f1421d5055880e0fac2e9820510b246a4af64a4b8742292a6e3c4dd1b8e47c2829c2f70a3e322a827c41f04de0c8c8ab80f703f615cc76f80152f425c32825c3d707920d5266fc27f19bd1dce33f87730d31029e05397e09e7f02bc95a4e099ed2390c0e38f3e93eb38244fa50498cba5462823c00d24d141061d59396a07f0e64b80503d85e25aca81dc0eb29b140e613782fd05b93b861f39038906344e489a91251dc220c281cc3a1086940de3008e2aa06b17e43f94e0b87d6382a7e2c0cf1f891c4e3ff8712a0670bbc2099410a0571ffc815503185f60a827fac4171fe940be1d491b6a05b17ac991502b88261c4a78dcf1b2eaa42ca814c41905f624c27ebcfc7203a0ad47834fc59f8a3f5a38dc41b0e35409e0c788609d5f17ac7574ff587524e927f9c4152a1d3eaea4c80809f5307c43ed84152b213e9e07782da9f4b04e47d982811b4d3e361ef8f8c9f47200c13c4909876a2422715c0eb1c553e6e25784ad1da53e662038a509f23101421b4f8f9fda4e4c8044f8d82720a8a7c2d4bf297908060a5809104013e0e1f894ea9d030bec7404f7d880e0fac8ac4f7b81d62492525ca4b227653ca7bcc5d307d61aca7b2c41d1ec93db628c945e9ecb2034a364f5daf7223727adc42905bd3d562088b469e9710840d093a49e671e1cab04f2f8bca02dc10a4ef787e63bda793c42929a93c8e2f2949c9e030c8c211952288f311e47254efba2be080a77bc32307520d6277ac3230752105c1c74ef1883651ca773c51f0c213b860c6878d0b0528162118a049d5f14543084ead8bd620c274fc5dd0a4247ba74ac78b0fb13a2e20d93bc9d0310648ff4e79825601ea186c30d283d242618680809083242442080dc9cef3f7c2178fcc9cc3177c30d489f8c92227a72bc6690c7d0e36014838c90c317b420688609c57109489f4e1f8bee172a411c3f31045382e20484348d6312c47f84627824e595a0f9c71f03e6189c3584e0982aa054452749f5966e29240a989f49bdf016c9524dcd820601c26e4c5fb0c3536f619b8ab08c1f3c143078f089b1f363c7b6856f2005363e2b6856b1ee9362e6c58f410a963d2a6c5c54f0a9a3fd2693c55f287a158268cd1a501724de265cccb9200e12047fd4cb9892611ec7fe46a58bb61862309c65511c1155e262865908ba155c2a9874516a61b1c36686130d4a14d43018817060e0fd4a9c4ab38d425c8436349139bd215ac70a48ff9b4615ac6d942c5858a1e2247dc0592709238e15682b11a6a3292462c3df07aa21ac69a488180ae4be240cc05b26ee0dfc091812b1dc6560a3bbd25116b1191639e864480ef01dc0c346458fca1f841639672889b048cbd5424980724eb209cc139049235242418c9e889719f49e2429f853e32cc24a8dde853f120c23d8cb6844f480465b84851bbd04e6124802f027255249be82271232378a113c24902724df40179549044e11dc6a842279232374209cc13900ae16f412485c70a0209241ef83cd044e01fc093812b1a920a7c23b8d4526f21b2c153429f849204e402b85bd0fca171c3f1844b1aa1089e09c80570b7a09243f285c70fc60a7c1138de30897195c225863a844f04e402c82491a4e016c6c4805719f601cc0e283310b7a0f541ed88d7089a089c1cc8369071e260c55980d923d50a7e240829e889b09242da85c3123235f49da844d1b1d0a7e14f8d510272015c12485c70b7a195c6f7429f8272015c2de82490b8e0a7c6a8844b8cfa142214fc3d507be04e402b805b05ae01cc3f287e30c76195c11d8dab22665de209cc02f00f60f7c2e3813908960a666dc8123011d04e6017807d038a01ec12483df079a0f541ed85c3002a04e414c844b1b72048c14f83312f6a05240ef819b2db23b8c15397610d9619146c48cdd19f63724689804d0a9a32e2322c47519b233dc6c28da11a22007c04282af1101112e017807d049216d42e1829726fa4c749da434f892611ec6f142998492171c2da91cb0256049426e91a5052f0a5c24384751bbd0a5e6e4847b1b9909262e385b5052e0a64bd98e2b0492472c095812509ba469466542499cae0a5c14c8e2b005e017403e97b307be171c1ea83db0b860924aa584eb02460b740478d35002a0a7cbda91fb029249c40ef85250a5646945a2429f87be0f3412082470cba0a9a124ce571a8a0a5c14c8e2b005e017403e8e1f0fca171c1f085bd0b6a170c331937d11fe47f48d28dff0ece1a140bb8561089a124c12442979cae387c3f285c707c216f42da84991ba2198c9be91a51bfe1d9c6c88e0b053e4c4c14b8e03089619141a78e08853f387c3318dff1b220a7c9bc42978b8e16d4989829709b9112e24c8e1f1cae374447f86851c0e16f42da87e50b8e0f8433187671c1637fc6c88667276a4df46c58e030d3a0d3c2258e08869f0cc49dd834f1a3236f40ea88e28897152419887610eee206448942999cae387c65d8caf26fa) (ReplayFast.packedGroup 6 0x1dcc3e3835719860ce41b686830d3219542ae9315195d0db66638cab07aa0f6c65283912a110a7e6a882971ac207cc09c8d330e9a0a7c9df84831a910a7e3e3813907b60f341ab836d1aae0ce459f42979aa20a5c14f466b9b760ce46fd434f9b6a0ce46ec429f9ac207cc1a787c702720f7c1e6829f0caa1944151866b1952123c6d0466b827219ac1b6874b091e35aa3a5c74b0502123c6e9474b961e0ce42478dd88cd704e46558ca31b2253f4661429f8fc61f9439a87c11b7e18ec6bf90710cd641c41ef83d50d060b6434a85c30b7a15f43f0829f2766206458f8b0d16362c6436b891286db36d42478caa869f04e41e683db069d0a5e6a881f31ac204e41e683db052e0d3e3e38356852f35840f98d51069e01643e383cd0b6a170c14b865500624d14231856103b601e46d49246852f0f541e684430fc20db440b874b0d2e0a5a1b6cd3f1a8a0f541e6844308ea35242da85bd0c3204e41ef83cd07aa13b42758dbf05ba0d7c32882a32ef10d3e6b087c703e60d3c1ea83cd088616f42da87e10b861f0443c8581102e186446b855d06da23fc605858b181123fe98f88ff13250db62e185bd0b020f6c1ea83931b3a348c1b68db29327306c09c83df079a1484179899305462e4a47fc5c30f8e16d42ae813907be0f3447f852113260a8c4dc881905e60bc409389ac9373162c5c849938fca53d246bd31f276641c49a286cb103214bc5c98b8d172a264c17b88fe869f0cc43e3833b005a0f342da85c30f820d3c02c81db027e491c03c81871b524d142ae434f8f8e0f541e684430b7a16d43f083db072621e440b86190d920f5446b83cd088604e41a789a71a650d3e2e185bd0b020f6c1ea83931a4a36046e2834f06ea15bc0918c4118560bdc4dc49a78672355a46bc1391b3a359419c8db090f3170c2de8581263e171c399874b09fd0db61b6856f18010cee09c88791ace35e419d8d0a852f36fc14b48799a360ce419e8d0e8cd7194433548198272333c6b28cd3050a36b2364c6832c7d19ae39f86c88c4f04e46bd83371a390d3e1ef83d505ae37146798d9d1b0215bc1578bd0858b4ca41624299a92e079a0f9c1f3069d089e2de85c3044d07ce24c8299103207cc6b0887909d604e43e487c30e5a235caa588e30c4e33ac6cd906b1af5189e27588e30e5a04e4335869311e6189c8d189a71ac5238e38887191c1e12343658dd68c4f19ac02e872d09d623cc47891a3228a4c4493a88e3199e189c65d93b7046633a40008584997704e46bb8d790d3a1d8447448e382721b2c471939f09da33ba471c48d19b1189e09c8d2b1aea077c9db862719cd235e39682e307be0f5416c8ca5198e3304661866f0e22238c3b08693165a23cc47487450d3a32f243cc81905320b8c0f98d6119761f2439688791232235c09c80310d9612046b78d891bca1c6434988f311e2468c8a293b72622337467d8127098e48a265dd0711231269e9db8cd0853307cc14c981090f312046594299853212346a2481990f234fa14ccdef00b60f7c2e383d507b6170c018936d10320a649b048799ac207cc8348cbb0f921f0c43c8499134e46c40ef81e11ab6347c9318d08934f19bc6b087510fca330c6638761090212346598caf09d6330467291a311e618fc65e865b134d33963378977193200eca8b8cbd0d3a18fc47488f290f335840f987c30b7a170c240848d0932339443c8227196521e602d91b10256077c9b68879123133966c48d85194a01740188e7899771f24396434fa0c635420f9cd6120c607cc5a78dab088237c42e385bd0b6a1f842438495069e374465d805d0062186440b807b254a1d1c092906699c35d0c458472d8272190c3208d788e1f12646fa42c5858a34d2113d2cb0e1d07ce8318d610fca16d42e182e320de41c40f98031044e196c94b94470d921c0c3968ce11bde1f242b04ce19a0a33942498ce09a0b0b8c1ef83d505b204e47038d051f66124c6b94d059a6e09fc6824e078272381c6bb8d970c8641ae9db866f29dd419e26e8de2844f07cc2e385bd23ea3584831906f03e6089c65c4fa5869e1c2a6f1c5b50b864c9a113c03105c641c42de85c325ee354443c8d03044e1e249878d8d8f861602681c4931b1921e62de85c325c61c3e2c0890e844f0b8c1ef83d509f61d5c16c8879044e1c3c38c8df290f316f41ea811d20cd089e2e385b509ba333c5d78b870562383c6fb84b119d107ce83181f3044e37c465d847f1bc507ce83790631ac204e443c81f31b22340c6b982811c05364609c8ca3050232f2681cd6120c641bc43c81f305c6125c385cfa51be507ce43c813903e61c2c7d98df3196e190c00e8719239a468c47986930cd641aa385c1f3092e327a0f9c70b10f204e46b98df11c0632ec38f8649022a0074119886d10e2451447c889905f20ab483984a7253a381c27d8d0303e63642839c03705c641c41e6845f20e6340c03180872a6e032a839c2ad055e364669a8d908e1721e417190710b8e16d426e8ccf0e1637c47018cbb19ca1c7c2588115175e265ca9087568e1721e4249870a999f04e48398ccf1ae941ce140827f19cd1c2e23382e302723ecc6f98cb719c21c6408793b719be21b415691450e1634d46c6470b808e1c2a43cc2e320e204e43f287e30cb64a5c36486cf0e061cb4c01887920e63ecc65b8ce11bee)))) (q (q (ReplayFast.packedGroup 6 0x17d497e463fa29e4f92313c19b034a029a2abc60309461bcc28243a58bfe372a1d1c49d23490e4609195dc871f00c402e847123fa32fc230436d875a46da1a7c29f058b391c23a8e44853f123c2418fea852f00c422f4251a6ce0e4c12e4231821a03720f9c251052e1a440f98d6102720f7c1e683d507b60d3c3b78357071e08c4665891909d637fc27686650e8a12642468caf1ad6155c67b836d0672368443588e305662f1a118cd6103e60a5c128834f0ede04e41ed83cd06ae190424c848109260b146b7829f1966377c3658de5072237a4334863f11e6468c917823119ba0a044f08da2872304e46b786450e72368c83882810e322e52162c49309320d3c3b7813907b60f341ab86911bfe243c32d83a3074a0e4438782c50e163ecc6d38df70cd641c438c87d5172a1ec4378917e872313ac1c88cc0874b383c2758912874737fc32d8499074632f41c88912874719a42498499071e0d3c3b7813907b60f341ab86410e0a1a741d1870f194613b419c8c970c7e23cc47891a3120248bc118935d192609ec65484c70ea21d2a1d1c7050da637fc32d834f0ede04e41ed83cd06ae1a441b6839120e21c2c7d987570cd62e521c7cd7d071e124c1b688c51b750d3e1a78d7d1b8612346ff865f1b690d3e24c834f0902124c24683a50746189c3808dff117a2462380c65f0cb2374a313cdfb122a37621d2c48d092612041d28dff0aae197c7008dfa8aaf33fc66543a58fca1f8c48c8deb1bd2197c90443a3890204e433483a3123237ac6b793211a2618fc8d391ec8747124c24c834f1bfe0e446fd865f19950e46462836d921e0b148bd91b1025606a4678434f998612042468cb320be32ba128c29703e6358409c83df07c20f341ed82510e1e0db41c7834f0932328c661848d195e197c990855726020d5464c8cbd19260aa419b8285161d0e3e24c8caa86db1264652434f82720f6c1e6876f06ae0f5424c8ca3067212041b68cb3257a0e3c64d8369166509461288d61069e1d445a78296869f094414b81f31ac204e41e683d507b60d3c0298355123634cc69b8d411a124af419b83912a12356a1a7c3d507b60e3c09c83df079a246c5a78d1f1a7e34dc6a0954b0e8a0da41508ccf16210cee1cd96f084a30a5c0f98d6104a20cec01883d507b60d3c1c783cd0b7a16d43f085c3074a189c2bf805d00f60e8c22191ef102d189e938891a874b1a443ea85c30b7a160401890710d2204e43f283cd0b6a0f6c99096c906aa05246f183a51afa189c40c84c71f49189e3f08b11163e2c6458787950c4d0e9602e807b0a4a029c96f433b83e6358414b825106761eec48c8ccb09d612345a2433b83e60a5c1288d61079a0f543f089191996017419d802d00f60e8e2218529102d0cee09c83db079a0d5c19d8b3e869f04e41e685b507b6170c0298355069e157c1d1833b166e246495e88d68747014c2e185b5069e157c09c83db079a0d541ef85c70fc616f43c5865905460e8c015881909be46845878b17162a291422881591a210e8e1e685b500b216f41ea87e100f6110c40b85290c310d3e0298059079a16f41ea85b50fc200c46f1807b088650dc40b4251852e07cc6b087e104a241a41a780530746360468681d7091a4e046c2842d0062378c40b85211a050e8e6a0834f00a641a4684866f23da075c19b848d10e6468c45188f307460dac24984810f7637b46fe8ddb0d9613ac80c863f1c290d3e69b90691a82347c3f081d106d24b3c246887b10fe124c8d188a323da0e9421688171a8a00c49908de30a42345a128c29703e604e42e385bd0b6a170c39682511ace358c337834f0676014c69092cf091a45146b58493090223c47d98d6d0d2613ac3658d770e0a35d21a7c1391ace358c1a78d2103a20da493f434f82721a442e385bd0b6a170c24087d5257a35b2128c1f3052e1a44128805306761f5495e829703e6094409c83db079a0d5c1ef85b50b86246424984810062377c6f592730d96076c6f285611bc6344c263854f19ba0aa491f425183e60a5c47f805d0b7a0f54380850b025613ac111848d069e36046e08db51a4a228433780510c7e23cc47891a3228a48bc1288cd5055a0ad49168cf2869f0f6c09c83cd06ae0d3c6cc8d971b0a0ce43658d930e0a308a1a7cd1f0cde07441b492a110fe451445188f107460d3c19c86cb1c2618fc708470180ba0f6c09c83cd06ae1f942e385b50fc2332c01888810d0a1c043358993134e45bc26e812500f5269e665930d0e96244a4c9c2fd00f519ae249866a9103332c01886910b8e1f54938888129fd244e2498df291ff246c14b429f89020a7a14bc1f31ac235443e3829710f341a44d38d40853f37ac19c8db6852f07cc6a882971ac21d3414f87c70f8204e41ed83cd06ae16d42e188790caa00c49df84630ac2014c2de85c30afa363c59c48799aa2358414b874d053e1f040f987c710f2235c2e185b50aba04e41ed83cd06ae306246bc3db07aa0e4409c83cd06ae235c2a58dc31b32542470b48d787b60f541c88db51b0a54246ed487982720f6c1e6835707be171c2de83d50b6a170c34189e12c7e4abc34c82a907261954029855d09be0cec8d0874b1ba6339c43c854b1c2121e65c88a7d013a30423a5cc15172e1abc611429f9aa2358414b874d03e604e41e685b507b6170c14f8cab1946) (q (ReplayFast.packedGroup 6 0x1c220d5c41f05fa09bc16b825719fa278481c8c9914fa06ac2b983e307ea340c9f38da716b22cfc52b8b7516fa10246d14da79ef6340e20f82fd04de0b5c12b8a7d19fa06ac2b983e307ea2d6420f82fd04de0b5c12b8a7d19fa06ac2b983e307ea278481c8c990da62af42038b3f14ae51545be8da316ea340c4628da5a8622de2681c4071b462dd4af993d9031a215c4578ee113fe04cc0f3852f0296340c5b14da38c1a200c66589ff192236862c68b709b3b0a949be84da8357107c81c86f1083e0bf413782d704ae29f467e944f03f20f8c1fa83e50162029405c809113c240e464c86d316b2367455e93e70356133c5b18b7914ae2dd45be85d90a263e8a6cecb5916c62cfc5bc8a570bb2081442b8d9d0bb2101c20f8ccb2e0227fc5be819b2a453676462870b103133f620f87e305fa35f481c826f05ae33f464c8879167d29f620f83c706520caca278a7c99330fe464c42d58bfe0b526cdc7b12df5366640491c707661eac37086e72dd21f4a1bbc3e706ed0d061f383409af30eb46bc43db8fc60f6a3dbc3f31de11c761e7871c85ab06a43db425f85aa097a08bc5ed022d34de1858d3699df176c6774d978ffe40b2668c3b319a12cde3008b369b270fd4b754d91882e40ba6c4c5db27f136161d68f00846f0cf411b4d8182724dfa385c80b0e1535fe32b97029afb0f347c64d7b8d7a55ca1bbc39b06ed0d0620183409af3107cb5e41838496060a6bbd7b72e21097e343825e9aeb5544b2c432587b20c92211c4232e7535ce21296b69adf0eb4b0c4179a7ea05e26b6c651268d35ae1dc975e9acb0eccb924d01901234026abc525197e4d7c0fd81f908da029c00a845723f135262fe96d4968b05c43da4a4b880e40f2306c5d30b9e295cad68b6d0c1a2d1455e8a4b131a355c5b88d6516fa10546a489ff02e2550c3da8b59163a0fa41788437115e44e489a91250ade3ab26a4cd571a9135966ab8b71168a2af4525898d0c1a173c5b695ad0ba6295c2ce8d651acf163c4ff4d659eca05c45ac87b5080e2c741f482f1134e10dc59788af22725594ab88b4c9ac7107440682de9aaf18342e98a5703ea173c5b68d512b59292e5a28abd2b5a174c52b917516b2173c5b680b72af62cfca9289ff0c1a0f9c5258b711aab07d46a8c1f3197d2d162e98a570b9e2db4ad68b45131a3c8c6d4817b02d20f14aff4b458b9e2db42e98a57168a2d64aa183f7083627fc59c86011a93163c5b84d41a7e22d325a2cb4516f2040430685cf16da56b42e98a5705ee35045be84290b3227fcba7960e9a83350458e83fd042235162cc89fe9a83182421687e7102e09ecabf4b458b9e2db42e98a57168a2d649328b7d0c1a173c5b695ad0ba6295c6a084091a8a10dcb5983e7163a558c59f4d45a4ca2df42e78b6d115e44d4756878d0b3216344ff96ef16e1350617182eb05e22cbc58e826f2ad92d161fb841b168934fe194819b246934de05c960c9a670f14a7c4ce985c633a479a82af20e933d66b482b3290908ce0108cf5046534c62ec83529a57101c9d095649a4b1e346554d2385da450ca434d2187d6101c2f68f79086e041cad94d1f8bd640ca68ec3eb1ddd34261758d089a2310246884d1b90b22374a9e4d178ba6209a689c3ef1b05344640195669a1f47bc0d194d709da160a389c51f0e2534361f38bd09a170ad48054d09966603648b04d0587665bfa681c3eb0bb2080a67fc30b026533ee294912899b314bc66c4caf995e3b4c141c2831d8a0a047634cf7a02a12347fc4cf385ca10c2678cd692d965212677c5f50c2d33ae2f587ee99d31b4c78d82b305623c3a673d80507c5339618b82a499bb1ff4a154cd98bba506266ac5f528ad334e2ed853b255a44f2668c1a92551333e40e8d3099970fbcb934cc78bfe5cf2661c33723da075c8da4cc18206394a65dd717115d32ce0e88e34995f0a0c7db827f1fa90a0e14282831f590de618e837899570e6ca1f49e1883e09bc16e81f507fa0f8c194832b13c2329605480bb0029135e70e84d71c3238a40878eb89947017c03392e68ebf1d7c4ce4c9b957a2d3481389fe99330c8c82787e302723e3467e8356992f003c00480c49927355410d4c8d9e6646949fe4c4186460eac1ac4c0b8bb2025c1a94c09a7de1e2a600c40505ca5dba4d3c40705d656dc4a84913901617e43d4891328ca18742d889a697a3174428a86b2978f03b498b4b93884a03ac10f4b91902e3f7247fc42511fd2d3ea9f88ae842f063410b443385ca10ca314c3f70bbe4f5c314843a968b181459cd13f2cc254da59bc543035a1602314c62910fe551a599c5ed12a12c461f580952bde02ca586c8031dc1278613789e094fb09bc81c82fd13c30b5c8b29049054126e613780a901ea52024d6c3b903cd269e275857c9083210436e491d87d63bec705491b8ac254742ae4919831a245689c9124922717fc3f948ff8bf649b48a0822291c71be46d248d7803a011c6ea8252918b2df44008b58917b4eac3b0886d123a1e72451c603191922863d881a90b05220614180a090ff021c019914090d744fc415c3c5042520665ba876f96b220145bc472d8c6a0eb419186370c5e5572387c2f12b2e5312385c7ab2a611c161378931078a0a8a380d31110564f32335c6a10d0a18ea00cc043003237321edc3db079a04e41aa878a8c8b) (ReplayFast.packedGroup 6 0x1b40c681eb008a160c6c789fc808b006400d901300923ee49d7806d031a07ac7f381d90caa00ec6ac8d5b0b0a336c9a1932108c600447e390210a9201141989241225a0602024c0190076006c8098d5b0906400c66d8fc7003a3f6c340849526d64032023c6550076118200dc01b07321a4400c93210fa9006e00c8fe7008e006c7dc40479fce01a400c8def254a07847e3805d003a400c7ed91b1013d006e33182488033006480980690062006c7ed8019202612042499003201a017473c401b8092400c02780471f7200f400d8f070032404c1c8809f88fa4032024c04f008e3ee4331803d00363c1c00c90131ab2356c27d91fd071e40748d2868d0e2217847e382b1257e13e4979853f22aa01243ea406989323942023c01b1e0e00647a68025008e394480984852006125c276900c808f404c02391a311e603f480c871900d2027c8014069a032404c27d806881fb00747e38d591ab6196c365900d08fa400c346838e808f4edc8e6889f1dae09ec80c84d324dd006e00d8fb9003a3f1c00c90131e9a009402382ad05664074902804f809e394204fc6430cda1a4a027c0190932404a023c0471ca204240279019252e3b5c82e87210e221214806901d09d6400a027c719113e0a0444b40478062013c76b9297008e40648018719113e0a0443891a3113223cc17c810d201a13ac034ce572039013e3218105010a417413f82330e32129c9869018808f19b4321929720321c64a77889e803700648098f4d0cc6011c00f801b1dae39440348fc7055e4c4443e9145120623c4027900308fa4c048064069819e0b8c04f4047819e0b8c0238e5100d2027e8d288491a3251ba034c0471ca2198c00c90131f8e0abc988887b10fa451441a890311e2013c801847d201a1b2c8d293012032129c76b8105010a2202027c0192026198c6ac8d5b071e1a1480e871101f9012602e92f7048a091cbd98b2d144e485c1a4940a808f00648098f4d03aa1c047e38d591ab64ed48d28047090a400a023ccbf121d00667a68d591ab6011c783804f1fb601248018cf91ca2006c08480191f8e00747dc803d0b0a4ed403385491eea071c09d9503105a213496a95488033356c6ac8cf91ca20424021806919b6161401b8fb91dae09fc04292dd010a006c41e883f106a468c417809f045e054400c4049809e3f6c0238f071e9a08c480693b31dae007c1d39345234a39440248fb8874f4ecc76b8085020a195425384c52032220441989010896551480e4231808e013c7ed86550a160e9c33e847f00624d1423184a70a9208c47e3801d1f724f4c6bf8699199a09ec19887870e06406481087750c4623e448b4231a68a00c4118447f88fe39421d3c0470a164d62118d33102664cc402d86832c7e01f41d9862703cd013e0238f070caa3d346ac8d5b0462394467c803111c2400c80e804f0ce60e8c9d9812b1dae01ec00f808500b23dd46c7813b26e90e8e6ad8d5919f24c6a118cc990e9e4efc1184071874e37e4340934326d64ed41d191bc808f011c02b848a808f356c6ac80471f72161480180711055161601e91b9268632fc9da40719ab200f46ad8cf9072208a480140618f0e1f4a023cf4d008e3f1c94d8fdb00c240349d984ed1dae400c0248e5100620e42024c27f004a043c0ea804910de01c4810882d23464f043e58fe680c3011c7e38061092a4db4728406181de0182023c585200613b4023900c8b0b00747ed80231055122e72880630463120c80140838276213a023c01d1fb6008c24a8e508047015c090936c803b35646ad80232006007472880471fee33e48098083201a1c841188f0709f64074158848b0202047466f8ed68917011c7fb801d1ca2008c801832d80624dba118c01d1ca2356c01190031ab2011c7fb8cf92026020c8068721055e4c4482e810d10fa3b5c44c929705f20a0480c4083803a39446ad8023200635640238ff719f2404c337864309d64074388808311ee3c1a023c047090e4032023c0471e0e020e01184ed2005011e0119003003a394402e80471dae00ac64a801d1ca2011c76b802b009a0abc014802320060174245900d0912404c2c286cf198a21b4438883b113208c417c80830e3e1c8c80c90250ca21f1c335832d00291b3e13d82811a2a40622c2c02320060074728805d263e17f4340900d009a033c80e8089253e1c542518cd704f60a0480c86510d9d122e00e8e51008e3b5c015804d0046400c2758127203a19d42c2887b2346227c662901904f6133406380831941011e026864f0046400c13f93d5020a02144368233228a12bc2c289e0803b0074023848b1fed278653e901c808f011c011900313c2404c67e85852622407427d8f0699fb007443d91a3276e227c76b92972031326624a900c93c312544f0900c8917008c8018c99113e406424890130916008c9d890028917122c8064c99808e21b48a28585203a122c53ec4eb20192786011900309da3c1c9d98ed713c213ac80e49e18cea4e6a011c0231057120c728402380460a0e23a8ff68047008c114c47b2019008e4159345094e19ec02a82e304521b2c9d990191dae0a0c9178021004621b478391450b0a13c480e482b8902404a3d2c7a506560e4a29ec53d0c4115ce0be96f480071f4c00187d88a5b14b4922421f8442087c2d7882a85af12c4324922f2b1a))) (q (ReplayFast.packedGroup 6 0xcbc2db83e280a70284276806105920afc07d80f505fe0c0c1828229010a529c02a80530c721f94318860b0e861d1c35f87cf0fb203243d8872f01fa158c1c781838eee05fe80a8e53092e403a07ec1750465014e07a80fb00aa0284276806105920afc06782ff06060c1411491830de2021429d94a70bfa014c3d89279035e005404f80fd007605fc2ae83ff0b6a16dc1f1837d06561f5434b863a81fb14ec95d80c901f9027e9bc80390ac5014e11480610606460c18280f501f6028427a84ed019e0bfc3788085294e17f404f92790f4618ec0c186630ac600e402993da830749e4182853b03060b2415f830302ea090c3bb81f2848705f4117855d0cca16dc3a3857304670d141de422f8ab2116ca76418382fa158c22d865b00f61d4c0f287c3249227fa04fc0550a7615ec04f92bb0ac603249bc80fd81fa1f543a687d281fb0e648ed80fd0e9a1d0c3bb901f1db23eec80d82d7201d03f617187cf0ffa60cc5bb8b5516522ae2050c0fb01ea0184181822923061bc4042853b294e17f4ba5857d284a1ec404f80a12dd218ec187913d0ac6116c27f85cd22aa142c0ce823281431bc4b47860a813f05d48c840618de202142fe809f01de018204fc53b05b6027c8bd80492849027e16d87b1083e49e416e91c90e3a0f241ee83df0485021629d85fd08d627c2030c0fb01ea01840ba82290de2529c2fe82ad01fa1e8c3d880a1013e060c3bb80848307204ca28408582ea02140f381ed0af600c413187bb0f7a33da04fc2290e061efc3e287c30776158c3aa92970eee027a07ec0fb01ea01840ba81c5019e08a48c186f10a76529c2fe92790afa52bcb7d818d009213b427a80151962005c07e81830b96173412281df07761ddc12487c90f9a158c9789297045d09267ee901f1ca63f248078115252909166468245078a0f4420c81ed2f6600ac01882a10ac609243e387771fd2403c4c38b3a84931d6c3fe898d1d922cec4c38219155a3f42122c0fd2b3e0f5c1e4824384ee4bfc9b296e90d2e1f5207ec3d507be567a030c53b0bfa03f43d892790afa11ac121837f00c21f940f996e90ffa2242030c243059e17f407e87b124f20e141bf853b0afa13b4235841f01f603d4083892d00c24bc41228ce680c34bfc34b80610c760f8cc02860a80c31a5c31d8d750c160ffc39f8060848b4bc43ea91bb0cb21df46ba83fe848714ec07e87b100fe17f42be84ed083e03ec07a86f112620b6465883df197e041c064822fab2a263207ec6f10bfa028407e83d507be0b6207ec5fd014203ec11491830de214eca5380fd0a1613b42739425037207e42e585cd045e08ce3bb8c9b16e908c65aa8ab510c22d0a114c5db287503f637885fd0142060c11480f501f6041c07e422f8832204c8b1946a845303ec8c1853b0bfa46941179279045215fa117d26b2322158c3c39398845311ac3d1857b0452158c01c9155144e5524a1392f084531e0c3c38d750485060e2fe849d197e32c427f41078a7617f40fa85e300aa462491592bf0abe128c2be89f124ed03f68c185fd014203d4378807f131a565406480c50e0a49acba49278814314ec8bd89f12b35027e76c8fdd2046407c80a86410cd21a4c47988f1234624049db86dd1f761a6c32e863a810b05d4bdf801480e314ec97a94e72bb101a663d8d83155501562f191892279014e5139154809f200c4ee4049a2f63b6a022c75b0d421d7201ec38b070a0f8a013c0451c91008e0138023007a01c2013c01d1c92009c9d78f4503aa012403180670ef604d40f28944809300747248d4b1a9a0122013c01d1c92352c6a68fe303b2009c024c585008b123c7f6402780c6019c3bd813503d62512011cfed003a123c724401b8096021499640198036404c00c848d1fed00766bf93d30cae4c7c34086992cd635d200dc0231ca200647fb848708ea4034801868100363ee432b97b30a561a6200dc0231ca200647fb84752006121c806954b1dae1a04a8990190966006c7e3801d050a3f6c095937b26de194c01690211b163d3419e838c8037011400c8ff700363d3401386831ab23604b1f8fb900923b5c0278f07010a014c80684af020e01547ed9329203a027c050828500d1027e257864f107223f43848069a55e406202acf071dae403408380191fee12bc042864f04fe08ca029c0191fee009ca89901909660a1402a8fdb2a02014c41c900311fa13ac46c901c80ab00647fb91b126f60ecc3298fe720420cdc2a8838c80a70064141404f80323fdc027900d09da11d4801404f8032121c7fb404980b636e4015805b0d0658fc00d900d009201f41d981e6809300ac00c8ff70d0658fc02d93d108e6400a00dc01b004637bc728401b8036011672880238032123c7fb401b80a6016c8e086832c7e107c9cb8393005a016c341963f065200541eb80191fee4cc403e847520064c7cb7d93c72895006600c803b008a394402490030036404c32a934500463f1c65682288047006400d9013008a394402490030496015433d80531eea363c0278fdb0046184c1d18fd7236207842348fe711860da472a404f8092006400d9013008a39440298d8f0b063dd400e8fb9275e060c7f34049808a39446ac8d5b19f2006c80940459ab2356c00d901300923ee40228f750906400c0338584808b006400d901300923ee49d78fe703b2) (q (ReplayFast.packedGroup 6 0x5b7c458889b06e61dc4116834086e744d4a4286710f22064c1b9862d02b620821b9c3ed226a521433891390f225b741b98193067e08ae115822d103d168ea94923c896f065c003c853000d0a261f4851f0ba202643578ce72a7a168c25b88cd117222341444ce787d22374472917711720a2614483c114a10a2604c86af0511337e1d6939699b7106c66bc81328d9333e20f83b300c21e944969803289133362e88c72998b3a7c6394cc18fa609fc3ec4cb18bbe32841fe94410876003c2734cad8ec2247a650c3fd23651cbe2b187e10c0e188429f853d08521cba64dd42d07765a2cb3a4c99815216c4b4092fb02910c0e181941e91b31814ba785e506924c5c46c886a87bb0fe40fb832303421084a6c95e32f520f7226fd37d09bd32564a88c75a512536a14ac3bb101a5322145c28b052a0f8a5bbc7c706b52d560b680bb0e6d2d0e3f191be8aa3177c2a848f991f2118a59ccde1288e467a07ac0f51f1d2cb603796969653073c7bb4ab9a2c235a255ad3630a7e455253ed3b923b247a2523c4a52cdd27f6178832e93e30bac4f0c51b1a2125162e98aa2914720244514931a972310a089d0551a420414089978e925b44d4a99878d22725b7c0c6839504ae4f6419480bc84bb10744069472811b20340464065a91a0974032933a9257177ca3249179fea291c6c84901a26a587247fc09d294923f6406941c8493597c8a9947d02de16c405492fb04920f3c0a496808ff3180c3fc439d873a477247cc00d0a8d1fe63fb87a10ff123de1dc95da91e710241769131264523864088dc891b302ac97d48d785da230e2028c8a9147495c37687a11bce51646ba86970ea5227e4059180913310543ed81f1227244d41b988a4912f3d74a9e488185f60edc90848718bb21054698952d299d21be43189352a665b7c3c6818d1fe90e2679f838890db197c22e484f8f0e3bda426c60311461fe42b987f690931eb43d1863a907f149494f483d8a765d4241cc7b11fe920d61f581950be2324a397c45508ae238c33d8f152da655f2245c405091518c62f0863088ff150c00a417b841205ec397887f2a6e018c23f48338a1a1842417d4cb29fd02f605580bd002920b62369306905708441e294d48f130e2c02a9261260d1de631c857c8eeb34cc1084749810e0794afd802b00291d1e0b791fb28fa3cfc0d3807303c91cbe300853b0bc607d4110913f10d653841ea92c8869303cc1a4472387fa508238ed65f24711c4e0d1816f1359059e2a181ad02ce4cd2373c6e70749188e65f8d5703f607e46a180e90c451c260778d568e030ff410646cf8336069479f421f843e037e07280de8d27536434980de8d97106cb0746b1915e1a861d9869b86325c02349c0e529a519ee310853f247119ce8c492a28cdf0fdc20d8b388cdb01748be91fc8cd30174987465990261eda321c803086902363db808c8c83177ca1c4639924a13ecbe04631893a48ac29d81fb03f218c40d3846d284918c60ba801508ae157a311c4570029184e2b795328c171ff42e4c1f30b95161e2308d888b0b0e64933455187fa44ac054843b017623fa27cc45f08ba00248be44f580ba01e2273c1612d01134e17b960889670c8cb1944a38b624c1a245c2eb2c1111fe300942488b70dd446b43dd86460eb4330955327490f3620487db04d20fa466743a78a3631d21d1d139226a33d21c9c2ed100a3de21c8c345071b45e46894055810a178c0fa8054871702142fe85e303ea14ec2be805588da07cc02a43858a4224aa113c063237103d607a822686ff1314bdb437d8bd617b45804369ab7608121a4c605093a179491c834907aa0f3482d8222869307d482c85ca868b1744757432f87d23442195c125061f09d404742dd802a06040c380a92d490b5e1fe8212859f09bc17042c9879e45a215fc80b20690ac62fb852125ad0a0e28f94d0850323145bc427f8cfe05f49bd4235867a1de411a42778cb21a8c31d4263841a083c1e282498b5e088a041c54f004a020a122c3e71a21090e2ef91ee8483477489d912284670f9c69542279f363b2a0c1d4bd1f0a44342488ea0820f149405b962a81fb052c77740f59f1e3e6c35840c79c460a1475540a188261c4a04fc6ed2c05018689a91390be6018410d4071831a161a030d4452a65014e042853b0bfa1bc40308053014201c43a787430a0a182c2e496e929be4ae418740718a7617f4038857d08da018418280c724f2476c02980a1010a027c0fa85e300ab48ac25284a32dd2015204fd6d505fe0c1404f87510e92041c3e7409f819203f2038c0c700a61bc43d187c3013e01c43a9409f8bfa014cb6a806105fe0c1418180c70306032411487bf0f861e8c04294a70e92182c31d809f0cca116c07a8777131a3c246608ed883071efc3d8853b2d5a49641de40f580f601748ed9424813f027c1a68240818f1bc403080530bfa5b5417f8305010a03d43d180c70ae61f64aec8749020f182cb7440c781ea14ec2fe87510f76141428192f5227a1574252846d0076031c03d80fd8216263207ac7d70faa1d443be87832bb1028637885fd07aa171c1ef87890a125a0c17087510e9e1ec411387d680a7018416482bf01f603d417f8303060a08a4042853b294e028427680530efa1e1cb7487e50c16041c3a1874707fe060c03f807b02ea359400680310abe) (ReplayFast.packedGroup 6 0x15ec2358853129e13b43754853817e3b6426e8e530206044478484ed201d13760ef8ab90005130e26180312b0a403a056c051305a182405684dc89bf07e4b5a44dd89e6160c69885fd09e616042a086c50b8a369ca57849d08da07cc26f894f22aa13b4699922d09b9137e2798d310bfa02fc12984c99b4e1604a6085410d89094e018803b03c902b630480c1305a068c0d3819d00a202b4264964704a6455491681892bba12742fe81ed0f860c5c2be95950b62205c27884df0ff615961e282a084a7094cbe244c98bfa48f49258853102d02b60f98609305a068c0d380510aea02b403d849d0bfa00bc12980bf2f8a0c5c8f18565054a13242e540ad8346069c0ce88fb0f12253c05684ed22aa32e618b959491f7094c05f97c511f51e6e01d818889e71ea440b4253a94e205a028c6090a6a3db48078609305a030440b86090a6a3db42b487e70f52529c00c84f31ede160c0288d351f810146028867906ea1e6c493888304a51ed618b8fd089e718242f385351eda07cc0d4859317e213cc65c87b51ff513ce6a585fd0aea45fc2e592bf1f8213cc6858f04968b31bc5508c5b09162fca4d1c60902f73db40bd485389d613c4429894f99ea02b400a48fb862e386a429c0bf0df21ea42fe974b0afa238c36284592be11ed68e8816788ea3fb2060c167018254d45a28da28c7310444d1416990a62602060c0c13055059e0b38169129e03060b383fd0182178ca9a8cc702d205c43c480a9042905a666387a90bfe14ec2be80670bc65ab4a9a83fd0c7205a416e463987fa10ea060c1670f520304a5786390b06369c2368da88e0317b4bc6463982ce0304a5486090c72076c89685351eda009e8ec80268c73059c3d480c1295e069c65287008183059ca5487a90bfe18246da80c10f6a14d47b6863900ce23ec05d93b900f2009a47dc1671b6a0304380463987fa15f410685432612017c65240c1a95217fc3f08609027e23ec0608067194a364431c9191021613ecb104d9183ea14d42f28d06818352a43d485ff0afa3644060887f0a6a4c226dac1670f5217fc2c18da70b0211b42a18da894170bac17b8a0a9b670bdc1758ad89b63147c28a8c4e928716644a14dad8812236c47296dd1172190a6d5c593138d059e0b3898c89670eb42594da9994a0b5a6d1cda32941369e2d893949b4750f4ae84d918b620b5a6c0c53b260d35961eb95568d8b1b1435e863a99eb33d400a44dfa84e137a6adc2eb16610d663dd87c306b10d1e09c83469ab30f4411d95c1062e0a826a6c40909ab104c26a4c05902e570c1eb97f1209506ce0d994e1242e023a5b7c0a916dd28566028a1507362842699d2390a864afc9834d3188d61eb42c14c05873e0e846024d2b8f82160a690c13905513466317878a8d4f1a9c6bd4d158a765ba44248455271d33d690b931896df02eca704ab98fae194c34c4a098b66023a446c88d14111db62a0876c9437102432183e7167d283ead5930693f706a4820433b87ce0cea02ac53b00aa4c1a3c4c1a719e91bae28d900e8b2b174463d41678dd6059c6b8447fa8b235d434b918e82cf059c23f853b0f1111fe0b386eb16b227ecb2f912d08fe16545b6447faf0a287c2fe85ed0a2a3abcbc788db01b22834418953f137211b423f49fba25a061c2fe841513f654fc45788db161a0d142ca8c10830f0ff42d8854305ae10ec05d818693f3184441e88da8dd72df40b386eb225a0ff41088a2913f2164c63649f9a25a0ff41089785082a32842f685151d5e5e3c46d88e5019e44e441888b9224a063441483e7086a0e6455c81eb00ba485c52380149053164c60c471d8bda03644d3978f07ce145460a46eb87fa08440bc4279957200520bcc59318b1059e0b3851f0e0644b438e416793f220a40b38b0b225a05e49fa89ef15f210242e88eaf11ca22e47708ae282f344b44f78af9225a283c68c8a1b15fe3abc46d91351d5a1e3428a82790da644b45838ae32cbe59ac37581791aea01bc228869508d61a3c9988e44943744b428a8b0715c62bfc56d82eb02f211447fc8fed0ea23f32507c4091dc222dc46585951a2927e64148af102cf44b40b3851f0e061c76304817b902e1c920b3c16702f62dba0b3ca1b02f653741fe81670176597c1068039141244b41fe8609111a1c74623881707360ef47f44167943603c44fc817b02ce28265078595183127e60bd912d111b5e144468a0918d9223644689f894130f9c20485151d5e344447282eb11723b84504488d87ce102428a8eaf1a22239417588b91dc2283238ec26f05fe0a820b3c60102ce1c74b36888d07a2598490b40f18c02109489f8223035a03c250dc17b1436165c62c4d198b9e174457a4d15868a2bd2414c8291579340e29d85e1263933f6236858299f31bbc9474cf5833a0052673cd6316161ffc5834ab9833a05840f34a29acbe28a2515d21707c528a60b791fb28fa02a400a81a71359260e51587ff145105ee1fe85e305ae05ec21d488d948e538238ec1670e39013e02789c290a70e6c4c148299942207a410cca129ae068c2c18b3724b6018c2d88015010e0b5a40fd4d5079e535c0d180f32d02139ca4d47718bda20a45994077805a01da316c51115710dce008847086d30fac1b44341812e4152199d17707ce101413483332e8508b61f38409086e22bc89a95332272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8223bc2eb1f210f662e98112874f5d5c122c7ad1a2908f662d8c0f2de62a420dfc5eb1cc506064048f5a82d31e2c3e74023893a148c27f4013802617f401181810a7605a42f086c30a46361ca3081f31aba13020b4c1810026014c29d94a901820914a7281688303008c00981810a46403c28d982a830360ac5ac80c1030208f40094181b056004c01181810a461baa0c0d82b02f2004cb1a802301820f6444681a31a6217acac783a708ee0efc30888db226a3ab43c6925b0fae150434b8d7480d321640344023802617f406080230a7602140df8245093a178436185232d3207cc22b84550c62137c0c08d750efa4aea122c05329525f4412294c3090a25cc4e2847913791216a6197d10a7617f424284c911b654fc57844c98a361842242caf318a62f841a0c5150ee10916be894a9068209148c289dd090a13244bc883d10ae22bc8938e0b02960e641cd92b3137513264d5847912dd12164b0895708f314344fc4245afa2014ca54845b048a0fac23c8391022627c456b447995c61c745e44245950252a4029845b2fa2091438e8a76848b28e4518850d05d6091222dd7d11556044c57d848b15b90d06a5483412fa2116c204848508f2332c4a9445b92f6101c22d43418a7652a42fe8d710a3610242f597d10c22236c46e88e52a7e216445c89ef0682332cb008ade837f008c0fb81f3197e004c011853b29ca014ca5480c102d306fc92d878d099226148b58169131e17aca03893d1172190c705895c89935f44265851b16b617ac26444cbafa2132c2f594071276232c1df8610899729645b2849189162cc20dfc53b29ca06fc248859912951246be8916b08b617ac23c83eb090a332c4a4894d073614342cf8642890b16644a344798b32250222dc95512ce332c4d841bf8a7653944f4916b2fa206fc2f5851b0c222374472885911720d04b0083eb1a2210d61758be88683278c5868a80837f45ac50a81bf086a0fac55541bf916221642cc8a211422344c4f24023802603040df834130565ef4a5485fd0046530c28d86110b26236c57681b918b5008ea5484590a3617ac291849d2f7a17f47d186110da6236c46e88e509fe44e489a8859117211e40ce8477004629047f18fb31b7a449a1a0c0c1037e004cc158179047b52a411e8593105231b41c88a9e847b164c6378b0106822a820dfd82b002660b411e81a3037e11b424887b10f1a58d406097bd08b617ac242851b0993184426a94f089231b0c0d194af1b4e09fc05f8d86890b0304009982d047a116c29184852f7a146c23ccfa30da620a449782e30489116ea5484598b26320a0dfc5230d8617f492592d9260e03e4079873b0a8606fc00a423d802660b424281a303e6030430485e7305611643a887450e72132469881f70bfa5d2c2c193071aea1eecad58d33047a0a949dc866488b3030400986090bce60b424281a303e634c4b1a81f72f7a09ec22c85eb08f2146c5ef86110826236c46f91d7226a211c36986d90fda568c3c6925b105e15040678d3328b235d411e87570c7a3ecc17181191a6a124422d849920c9124624c8f9688f358d41df8478890b068c69887c10d2e496c2a08d74877f18241df44798bd65ef430888dd1052216412282eb17d2344c53b44778732286a1d3c5eb2f7a182445b88cb0c223abc1d344598182004cb1a83d9a952164c5a243bf8a2a0e9a0dfc0bf1b3906e689c9135033b35a435b9484822300c498640518c120442009c0510026041630481f31aba32fc08840138c1217f402881b9031a03040f9819d002618c40d48f6d0a6a205ca5397d1037e04144bc41bf837a17b410c88610c2203645e988e5179629ac45c8f7c837b5e4c3da401383e614ec2fe8609102e06f40098cbf0bc20f641e9891b25fe1fec3c188e28373331c40b40138c123db429d85fd031a205c0de94a70afa5f4400989430bda184446d91390436449431c401380ce5f440c686090a6a3db4009962109f63c140dc80d90bda184446d88dd2272216410d9125077e2f646c18a6c83735f445718a4113d636cc45989ee802749aca0981b900f2004cbeb419d8a76205c0c1c7a90ef10146028982a82233db439241058bda184443088db122a26ca056c0ad020a11dc23c41059ffa124472340ad9fd63fbc2428e4480a306740568051305a17f40608d31020a5d2c2c1857f0d8a150c80281110312079c3e284812029044605f82532be104160ce8d3100a202b424e982d0bfa030423681f3037e060c22c94af09be1e8c362810509961baa082ced9020a3c24276976509b6403c9da8111054a264c7294105820a040c7ee8e5313260c5a22cc189129e57740f24183b05a0144056819d037e07cc2368d31093a17f413f8b3709be1e8c22c84cb09a2535c27d8d7b0c7605f4aee818288b334c4236827f166e1e8c36295e908b2136c264c4ed29ad11669da8ce484ff48e44a741bf9a6202fc0df87a30d8a11641298ed91e123fe426d81051fba09fc246901488b31b1405f84ed09f6136c6bd84590c7506fe05f85fd1b4e1604264854108b21b1431d92df09d635ea0ced82d015a06fc0288853033a069c4a790050906577472941bfb05a02b402880bf1db2214c8028d611aba12742fe84dd0aee172c26181be89bb60b4056805110a640142fe974b0906394c0ef84dd1a32000a429c1a7033a) (ReplayFast.packedGroup 6 0x1fc21f84431d6e1f0c3e69183303a13b42fe82dd0b8a15f221fc4b91d021a1c8b683b10f864724afb43838ffa004c4098d630706033c22d95410a36183421f877125c21c0222dc0131026116c3fe8d630b31116e0098813004e358c31e845a8c874e9c2c1463d8026204c7b686090a6a01fc3e6981a8b3307cc28d859903ee167e65f982c88b701fc30485351eda39247f181d92fa22de422d89f28707004c6b1802710260e0caa0859f0ffa07cc2fe86310c1f164c5b6459f8ffa3db4272d7d109c90e0e009881300fe0e0c3bd850b0ffa358c7458598888348c439a438380263a2c220807f10261ff46b183830a16166630684e5887e1dc459743838a3618341c18fe303b23922260c1f910ed12ce35194fe887b1dec8f18c972cad0f7e3b18e94804f004c0138813061250746a2428d88a22c920c3c4e50b95009e89680268073511c8f840278072004c0138d63145201da013d12d004d02ee65f80850fc60f7c09c86c50551009e01c87fd0026358c013941d00ef260c02fc6090a6a3db403f806f1c91009e304853500260bec01c87fd07ea009c05d80a9051a500c7818077245a017c23685fd03ea0fd498394250536061c21e975c80ef00e40138013015202ec78182fb0ffa183c03b954319ce036416fc59317e101de00980391ac616644c1402780260bec01c87fd07ea01dc10987370bc609e44ef8f6d2ca6009a13cc013077660b2085c7d30fae194c16f407780260fd41098737021613542f192e700ee00b423683bb04f110fe55f84b3155d0e2e916805f19f90e0e4f9877113cd0b7e2fe87d70afa11ac34c4039807228a4b56982c807344b401c4055854e1974150403980a244b40fa801307ea00e402a826f05f610648b68eb70f860eec16ec5fd05ba07cc1f141b784ae06dc954429b8b865cdc1f14055802613042f191730a7607d46b185fd00aa0e2c5a987bb0f860e0c2ae859f087e0a6c16f88791641167e1fa844307a24df415142df887e0a6c242860d10f20b7a279c015194a023a26ac271148d13062608b2e898721243b495e28983146c0098d6300725e143b89785161612ce8158b0689435d343ea445ba056280216ed7370afa160423691928073004c1fa860108365504111966116de06b439b82dd0072116c137903088b7004c300866f2f0a358c242845b165d121628f851516c1116e5bc902b16f90b7e59e902b1681004e16f8013074f18243bb42dfa952004c16f89c3100a276a1aec3a7100a39fa16fc35d08b6004c3fe83a729621ea416f83a5079e0f141e892ff11c61e0c3e786510cae0c5c151445b86ba05e21d3cc690ffe31921aec0130ffa201440183a706ba004c4018805191e59ac1fc8013100a1ff48c082df074a2fec583851b11c634240488d58874f0e9c0098803100a1ff464791df23020b7c623840117f6308c58382eb16660f9c9d043a78026200c40287fd06bb3d6c64742ff8a764d4a139c51518a508ee289902a8027004c5ac41bd96662f7a0c1c75b0eb21a54a2c418189be4552009c013131905ee3c286970fb1044e2018405134103f628689b48183117432f8d7680a714ec2be806724f100f66b08d5d197d004e139803d00a609cc0098787007a59ac29d80c1271e1154078c0851ae9030601e80c101e25f4407e811315f2122c56d40fda952116c2f597d10992135453b403d8c1203c4139803d01fa529c0bd403d80261e1c29d83f90c12340c95d88d5020a07cc0b584f3102e17fc663857d00ce485c00a919103f600f450240fd81e2030407e845b0a365f4424283eb022636cc68840fd8c1203040788273198e146cbe8818d01fa044c29a81bc81fb5f4428d8a4114320862078c27300260fe406086010306060407e826f084a0bfc078913f13ae54e49c341818c0207dc3c3853b257617849c788d503e6156435384a129c20e9a07ec181096645ac26083eb2cd61e1c1fc808508fe51646ba91f30476586c911835d05c603f2260d7d10302130446d913515563ab43c6853b24b659ac3c3808508fe35d403f8655007e1f3a260c51b0c2217ac52c418384e618240c1881702091216be884cb155617ac24286108307180429d818284e709cc26184c08a8710242018ae88987174c08984358b262bfa1dfcd97161509ce139963504e6004c259818122d6004c26083eb0ba60efc3618523086a2164458843705d6237428d859e886b174c1fc8609299e449c048814b25be136c9da8c052ab238141ae84c322910efe1f583bf11ba239442c88b92c0210d421b43bf87d6174c2a188b1086e0bac1df859f8c2217ac59845438ba62164b0083bf0a8509ce8c1827289a30bdc688427389820fac00984b309a245ac13988e51172167a139c013096613448b584c107d609cc2cfc43709bb0bdc1758bfa84e7134426e88b110b21304893814b0ba6533c04880132cd60fe42cf81a311ee34c4362863b04e645422cfc609102e167cb3f8a0b2ad518e628f8d1e8b3f174c2cf851f1901167e30885eb0b322892268c4dd09a2004a26ec4dd1345150e30885eb18f513763d4957d124a004cb3588e309f613c43c28f6d1aee059e0b38ffa890b236c89a8485154d135646d913916662902268d66b0f522494abe80f309e21be447186c50f0a4a04c1c94e08997147c28a8a948983030452b4485955640b453b44798b26)) (q (ReplayFast.packedGroup 6 0x17641b448819202220208fc11f02524bd24f4d4ad02e21b3c0f34661a076109433049e780e600524f2c0e900d5085e067821703c9277e138944a93af177ca4a49b5847200524d9cbc701da328c97a930f25cd26c607794fe8f4f202c0664433a8ce338c21946ef8dde1fd43d3959e8f571eacb9f49ab844e14124d1c5fb27dd14de2f981f10fb614dca9f43a38812215c42c83a32bd909d61e482752b312686aa68857081240fc1a1499b8f2a32aa4b3c40507360c746708966879b0b941cd831d0799145e04c86af0a2e221a4cbc2e50465145e2ce85168c630e6c318499385e608ca4c8cf7f0ade42424c1c899115d1b161fb89828c9b59fc63642358d8a31420aac64d046905460a88a7b02aa2a4a0a8c15102a630424c1c7fd280525ee5d894c5139525be13a801492cf0fa42028cf292bf460c5ff495d8cc62b6a4abc2ed05d6276a4aac51305e61aca2ccc5991321252e289894b112d228e29588a2929f1004b13494daaca2e62430c861151d252e35793f690f309d443c494987d22f12396c9952a9a257a37bc96510b255344ce466181d659e45c943a19ade0f8437b43578812100c61b434787422cd20dbc409080e2bea0d7c7b1083e07d41fd83ad0e5a0c8cb358cdf036e1e7c31d81af1af21984b63801506ae09d41a34947900631ea4a1c3e907d6297a4a0c9c9298a2eba497c09b0035246e2bd87ce911b22345e2491585e20a22374c6af05e61ba22d6c6af18c914de29b85ac8dd30fa4bb783c10dd123ee04296e891e7055c0a6801a91670bc41f48bd0911b200c5d44881a26a44e4b6f8cf1031a57da43cc41f241521de07080e7002921ae57888031615218642c954d175121762f5953c8def0eb437b485394ba3e6453f46a78d4e2a42424c0ef106b1bc4a444831826604d401580ca8fff1abc55346e9aa9a0274b54447f83de2174a624183acd603040c186e908fd1f9620987db2ec51f8e0bd95508f6b55344b2477981325f9a157c5eb161509967e882b3019e3f4415782648edb1abc56747638d5e2e7a148d17f141d01c689a91390bfa0a44b6f95330b8201c23aec3e917611d6e28c8c768b73146454a44418e661102279d21709e506fe40181be8b4716e42d14759900223ca3abc8011a4518c62068834871300341c444e782da139a2cfc5f519a5166631881010b3d0d4693d8598868f0d441a3475587f2359229ec7e30a7918e63ff863883170d740c54543880e150a3a2c01316e11b9e40486e684bb0fcc12e472d883e1cb2392c5fd2ef51c762038c928dfb17ac418425ba2aa096a31fc5db0c7d1be60e289f48def0fe482746db8ce21b6a375c4050812101c56e46d98026265a362c39f18691aee1f58a968d6f24d44319533290a5b7c6b4878d0da60634067882e8d4f55345d544c38f62130a351c18d1b09099609a900b04ca3f0234acc7b0d0f3004555466f82a63472331c40505ca5aca32ec6af288510ce1f484328c7b513c67f45358a6a3f42318c63117ba0bd45bf463185de0b9c5d3460da27e0f44504886a8b8b59ac3c2863a8b3f0bdc4cd82f1170d1666918866a89cb1f0c2c144b9805e00b48259676890b341496d44658062119211dc5d10475116e28c902a8027004c4c644498ed228aa21fc7e52d8510f628c870087ab4694a9c82a28707178422a855e85f733a478d41039e2e39ac0818ee485370ce483042798ca25bf2085c53b008a00cc03c405184e2023a022c031005a157a019c05900ba5092013c5fd0c61004e009803327e6004c02880330102004c013803307ea014402286970d2a1f143e58d750eda0f3c22440f1ae120a9a022c5fd00260eec03f803307ea01440138279010a0114085875509d61124ba583d101e20a8c33180ac82171aec08540458eba0114085d7492dd21f3a013c03300260144013808080bf0f8c14d87690b01009e0138013077600cc1fa805108920f4c1ea86090b3e14d2013c0270bfa004c02883bb0a3660b429d808500be352c310405f8fc61b146be402780260eec02880270706004c01983f526aa014600983090066017c028860f0a76042c082c7ad02fa1a6203bc031230d017e009803300a21f5c3d687d90bfa017c18480271ac6351430796e90fca18c405d82fa80a3004c1dd83090066358c03f982d00a204144c1806f193e327465f405180ee014205dcb790ffe2df202fc6010026106c11181ad1d1648e4aa081f7061200cc6b183f5305a10f44c1805f017e02ea21ecd61197e01421c1c6090a6a3db421e8fd12ca25a14bd341c1838238bc0eb8e4285f7121427242dd8a161c0202ac62f26ad00ce00988130ffa009c1fa860903e60e0c17d841905ba0eec22d843f00aa09bc3d881a9295e07a48aa80332ea501563048013004e204c3fe81f307060b741fa82fb0832116c21f851b00a9128631982198c6e1a6202ac7fd2a820eec20c82fb110209bc1fa85fd00aa40a4acf917b0c5e1eb40428683094101562fe80cf04de13ec37e86f72e9618ec02a821903d250942609718843318340c682191579116e137967b00f600bcb24443f89720eec20c82fb110209bc21f853509d617f445086311dc65dcc0d381e8887f3a041dd841905f6135c21f87b1114206a4a57961703d200cc8e2443f9d02106417d826f1dc645ec0d3962885bb004c1c1841905f6220413787fd07ea) (q (ReplayFast.packedGroup 6 0x1e1c3dd87c706aa07b41ed85470bce5c8c19292bf2ab213dc34782768c7319641da86cb02e608e405f95590d5a259431c8aa68e47196420d8313226509261da915309c205bca3e82490b5e25b4b4d4713951e1c4c5b883fb04221a562c48c588c7b1454a68446f8a365342034c695179201a4bb580691a8a1a54548846f0e4618f4540838981da1814a7c8bc7078a06640cf8f3f07121834b404723900a3a0a31ec5d3080a5dd431e8c25182e287460f463d87d617ac3ac8b3c88df1a542378d450d2a01a431e8a48843f1c8c9f18ca102c216cc10f4a49978e14ac0cc819f0bae3cfc524463d80d2351434a85d301da2f1c2958199033e18f42eb8091299e21644588663161d175ea7c83d1178e5414a2585d6952301a44be8d4494ff17ac36b86af28f529ee05c86c32c2234da513d23307f20c9a0b5ca2702d6051c95d4695965e01a4bb58694943b144c2f483eb05da322a34ac69500d228746a24a6d87f253e44f583cf2a7528761fc94f913d60f3c0b9823907720d524bed77501da18145e3819f12f91a5692780691a8a1a54072d15328fa02bc05180e48d2b01a434a8d44844308840b98221034601d40f24695963a03b43029775178e067c4be97d12f5e10141728663115e44d434a80ed0c0a2f1c0cf8ceb1a221b4c2858505094a520c97d80752fdd25f6292924b261e4a7a47fc1f31aad1cbe015923a8227174c4018409162101a66a2806902261cbc3a289af179217a420289e1150244b460a8ca10ba2583c0508429184d1cbe6a28069022626bc0348703085a16646a28113179210b492a880508ee22c442c8b970512536c60a88d91501044e47f874500260fe41ee824912fa17a440281f7143a26a44b296a302260bb41f58d1d11ae052c2c4851313a21cbc4e54a1d87ba17a450e8a7717aa100c4f04a1d8bd2101452b89e1900a174c1f5905292fb17a4381842d0c12205c8b583272f7a25f44d489dd13ca25924bec8050a3e414c30883eb11b62aacb898a7691ff20144be8a1d11fe26a45c48a770a3e29aca6848ff8e0610b42cc8405100a25f450e97af086e22c48bb885903ee27844ce89652d4623fc68e897b02963c9c5b885890e5e27424f0c97d143a2784535cf2714f528761dc8a7e93c3147c40281f72f5e235cbe897bd02ee1cbe3c3872e92fb1c0c2168599062a20143048b908cf72aac5e294db13b901a60348b2e88f30fac2e989e088df200c613432787721e1c6b58a1d0fb21f4c19396ec80d301a413fc58d0e89062e2918605077207dc0bb93fd2bae1e1c2f088d50ac214f4aed813904fe19ec984846f1ae901a603489af00d2276c2168a6d1a8a062c0b7871307f6553c5b882110b5e452c93296b1080a11e41728589133111e621b88af0b1244d41b8c9d327e226da0c5cd450772062c680880902f5062e4be899d1a8a0ee413484052d6210dc4588859115e223c89a96a312ca27740f78c010fb617ac3f78ead103a25ec369878d2d263d2c0678371137501a60348c230316200c535418ba4ca062c216925508ee22dc4658d45184e0d141b1c8d91829062e216925508ee22c442c8a8129b62e5a034c2eb080a35142168609077201a4932831508f21ff40c580cd232e311c5e086d307d209a44928d3d1a723f2c7de80cf06c511e61dc847914ff13840b7947d124a25b693781ec88f34994bd78477116221645e094db154d01a66a2924f12da2524175840508f201a438983fb16e20844bc285e9191614542c48c6e80d35ebc23b8069116111e64b684e11b42340cbde95c708f125b61dc8a7f16e22a4454983fb0422454cbc285af22962abc5cf879512da06fa557c8030cc627f445785150b1244d49f88c309527200c2f582eb080a5ebcbe88477191622bc28a913527e23ab43c68f4b18692a4640183b909c25ebc23b88af226a4fc4756878d1e962e7c1dc8f4b08ee22c442c84e129b62a2253fc8030bd60bac202860103461c4cbd78477115e44d4756878d24f25ef428d8c8a94f717a45b84a6da4ca013a535d265184d062e3fe96390315189e3138a05014d291e03a81e126c128ae24e85e1237a45bc8f84a2983365c722d0c5e50b41289600680090385288609089248aaf20242ab8d2924ad286ebe68487092612547434a199e6e073c7174a159d3212047474a1193be00524f2c3eb0eb1206e8fd881b00e6513a40dc0a523f61e2496d89e5289d0ebe18383ae8443535c8fd80de81cb4bec2d885af044608841e780e501be56bc0a445d780ea4bea0a7c3f104d2198c45788990bae0fc445788b1227221646b496df299e080c025809b0126053a24dc49b1035282eb6c81e294130c143788fa6940b0ca40b2943294031f9449a49f98a1604ba480c3b3120127d61f8948a910b0ba444245a193e63cba13ec27d114913664c18662896f115c26c4333862234f20ffc859016607fc2d08332829f053c25b48939126490a41fc60301de20fa4f9c5fd016e07d424e85251b8d20fe37f883e88670fa421945d993d601d42ec49f188421a2a103c2e507d607bc42c8333040d198617e826f0cc1087e05a80df043e067c27944ab81d20052024d17b2b5617f40248a0e895312a4255944293d753e45e383d10332067c72d92fa91cf10244734929863a0e6c4944901835207aa47fc6af11fd17665e380ed0332067ca27812c86d3) (ReplayFast.packedGroup 6 0x32545db4313802618248a984e102de16cc2e6947d2b8a5a9c3698313135a0634af98c7908d22732189c013076a0fcc20e83130885136e183808089b3127429185fd0046351c235844f8d7e361a1dfc2e724850e9603a89e686932c1c22d8b0a8307204c0a7c17b1a0659ac2fe852306925544be2969d0046118c23586bf09b5041e43f81ea810b019455e404f8bfe1f84292849d0bc2188c6ab8d5109be113c07480a723f100fe01f8b70808354545b3403f810a010459780650c120e943bb804f029e060c01f81071a8a0e94bd78d05077e2c7413486631802260c54443bf8d0e2f12083c5d1068235141d28747020e27744ce85d105ca14341974183830600fe01f8012830735141d281831482300456741838e8e004cbc3978b116e232c4bc83451615013e0a78d45074a0ee4b3594c303061ff4435817b009e1d1c01f8a8f009e1044446954d10ae14acaa8913929f65762027c013009e045c4464183874a053c2e88af10682060c4e183bf007f35141858c8d1a0a47ec01f43bf8ba20d044e1852b18d2218435b41838ba20d046a28747138500fe295803e829f0e94628894718a235141d291fb15f213fc1df8d05191a14ac0a7830b007f060c01f807500e6206c508414f8d7635140e284d918f62ec40a78c6c89b3297c54c8a8304d213621dfc4ff1a8a32341df44ff8bda35143a396ad020e1d744d38daa877f17b46a281c50026250c4d38961138e1b640a789cc820f549c3a24085810a2dc205bc8090a62127404f86ed0c06495c6f380e909fe1e848dc80b6810b010404294a9074d02de35f87528073179408380b7007105ae1d69724810b0104597816b0aba148c04283bf0bfa52a422c81b9115e198c2bcc593177115760208179010b148cb35855d1aa2021400985e682d70104032816b160652a4435416b80ca2c0c020966b0af21e1c46a816b0b42148c6a8855d010a179e35f8d948b430fe43a286c3281602e418592170a62512401981368af3019421a45778b262b2a1dfca7b0e890e96b3588090f521b9c1d286e10b8a18ec34b87ce86bb14c453d40a18a465182020c04106ba0284642435d900a317c050c7fd2cd635141dc835d074a02846ee437d8a320e4a020cb7100822de21aac59315390ba628d877080832cbc03282e900820d541be8d45191a0efc1f583db8b262a7a1dfd7d105da16821bec3551a8a0bb43a396ad00265e1423496b10d66144c4e543559a8a323421a4053a26a0efa020c2ed06aa010468185e7077207cc24e85fd0c1207d43a385e502de0df400983150b961ea43d885790aee205c8508f8703d23d4c84192251406415a020c35505da182402980410e8a0f6c2f3c5930a323de454f40539aa2014c40b8d5c80830bb41aa81f300825ef4bd785a18a321aca020c6090b420c542f38041102d0d561aa8d03086913de567809512f10df68fd83fb0bca53340b78215015602f43c48cfc86ab0bb4202860906aa205c2f383db0aba13dc1be45e7802656021aac05306aa1d141ed8aff05da101427bc9ef0cde29021aac05305da13dc458885906aa0f6cbd789ef148259f457f435580a60c5402097f30b260d52280c5cf15fd13de3318ace85d32cbc0328af10a025e6c174845b18d10ba6bcd84f71a8a0ee48fd84110bda1ea428c861111b6237c89c882504360634698858308da0ba4a2789df2906005403a81e885d31ea41dc86cd0bce1b4c37985c50faa1a4439382e91625179e3d485fd077259ac3fd83cf078a0f44ad385c50c765fe43ea44f7af3613da280c5e70a0115763c3853b0bc215740f9844f0c45179e2f385250c12205c28c900e87b70fec1ed8f2e8bcf05e4029c7a90fc217f43c38cbf11aa014ca7645a187f61682280c065165e2bc400983150b3234ec6a8964f09ef270c234c51f0ee101063d480190fce1274b3583fb0bca10ec36882132b7a01042368fcf0cee11a446088d30f2e1d847ec878511c60e2ca59441b83e6009a1eec0e30a010df651d8b0106fa27921edc5e503e627ca1aacacb1a2e28ea1a4c523077259ac3f19372864b0fcc1dc816f19ae1cdc1e793c284ff0c8c1fd816f28fa1b3c505425f8bda44e4b6e9125043a0d4c48e819304bd09de28c861084bf007c00d42518b9e2fc2110c2511de901960328b2e81db174c076418b8c0a0fdc45d83492d3501960328b3e80d3181469a825f004501960328d450c9601a45ac40ed8a3e23aa050c78511c501960348d4500ca53dc1dc82210142318453692330b12316a050c0a10c12205c05082210772289c536897d01da02841ae40ed882603b42c48c57189603945d140ed882631746268ba501cb0ba453f40a187720394076860529f214ac5e38a6d12fa0f3c1e285d71dbe032c9e184a503b6141401f817b2d2a56a2032c0691a8a01940c58b7d0836523caa08b710bd21ff489982e30cb20ee420980a10e461b2c0b9823903da00acaac86ad13161b5c28c890a8143106ca47954116e219641dc85d301421c8c1ee86cb2b9e1eec00c87951695062e6a28069031631a413f835d00ca270c2f585d3014211bc5d3418b80d231a41d380691a8a019413b801316e21a540c58c8c84ef01a44e18ba9049317ac23740658e26092455582490836523caa083b507e607dc304872307ba019431c86cb0c0a002c00681732b9e08e489f95db0efe)))) (q (q (ReplayFast.packedGroup 6 0x2be2065ca2527f6462c0654215a30601920d7c1f90a7e060a0cac8dd11ca216445c86632fc505ee634963b18590106198804100e105be63a956e817b294452a40ab98be065461640419a8a48cc6a282af01561d1c02040af91ca22e458380bd14a102ae8c180ab243602bc0bd918301563514157850102de0fc44bc851b13fa2c2a0bdd18301562b3a05ec40315cd02be8c180ab1a8a0abc2708af08157351415780af0156516c8a940af855e02ac6a280af017a2dc4aba81ae817b02ac1578d4502f602f4bc2417b9a8a0abc0558231017b59ac05783b923f605bc1fd94cd0bca5b0410a83cf07ae02f40d3979503d205ecb204231855e02ac13b8d450462033c4c3978e84ef35142b480ab055e02bc192837b04ee1054206855c84ef351415780ab2bca08c4067851b0e0108c637880af07720fec02482c92dad05ee02d82e10e7605ec37240ab855e02ac020c0411a89078e1f4905313a106be2c48290815f05bc1fd81f50646107c25b8c40815702bc2168d45055e0ee43a381af01565e140f140aba3f605bc1fd94cd0bca5b0410a83190155078e1f48f6d0d660bc417989da835f02bc2168d45055e05bc1f88747035e47ec20383b90bda0fec13b831903c6220446d86110d1e3db20f1c949133e414c5e140af8c1235148c182af077205bc1fd95e50b8a51a4a3e8f2304fe028c05796d72b4a01cc0f1818d04622d7c5ab45c59a8a0abc0b785c51eca0fc494945c59a8a0abcaf283b90bda17145b884e106321a1c46d91392aca31a4b808c2c8d0f16243088c570a3e26fa2e2cd4523f60abc1dc816f07f61a1c18c85c50d1f53342f296c1042a02ae1e783d7015602f43c4967b03d11a1e6a282af09c30ee40b7873709c219beb70933303d917164e185ed0c1236c430888db227244d463484152dbe1fbc5ae975b1ad109de2e78bb884bf17b413b415f8ba60f64203825e81bb0f642e984070bda0bcc5288d1d115e22c489c8859224a0874059804b0276026c049815f01ba20ec4254579929a2e92157c2af0af10fc61dc966b0f524a3c37d86f52af21714b6687d4855f0abc8c18434855f0f6c2f682af2f7a35141f8866f0d0e208c2c98c59190627445b38691187a36b4308850b0a1a31b4378849d13611a1eaba866f8bda0abcbde82ad0cde164c62c8c81080e3e6417988af1162347489c8859224a0874059813b125d19be1578d4528d260aa32ccb712aca55c454442af8af20f6c15785ed08dd0abe337918314821a1c4119183160e147ca688659055d1a1ebde91830d0e29046a294c50d1e21642c488b116e21a4457882f10a865aca348c7b113f51a3e576811316011a1e8c1865995fe162432c466fa3062b3a32cd4a716e1192eb6f801b1ad118f62e98a668c730bc452246238ef25eb4564436f832a1c72195c323118e520c0cfc1fb10f106665c9819f033238ac2dd903b01d6109403a92fb06560dba2ffc6a718a5179e39689bc8abb30bc67c8c2a8a0f312467c8c4289ff0bcc28c8f7889b72a8cab28a88899b35445b841818bfa12740c044b78f3e35e222dc2f116350dbe4b78ee286cb0fc42e9820285f704d4266812c85d318cc31787b8814f178424e80e901c6029c25b801484bb097405d4291990658ec61e41838fc2180c28340718b1a01c2042c58f13dd01c65b8803f807e02140c1807104cb0c346a2407180ca2cbc6a2801305d248cc03880130af101c6132880f002601c42538d45076a1ff40bd966b019210442f681f104d2045c4b2809d2a9a0fc442b9139043a086c067818d107226ec4ee87db114a0d941b7955105223b72038c0130ba20d044ce85d10682203c20885ed1a8a0ed422d84db227244d4038821d043654cc67580cf031a1e343698ff522fe204c17d87d70e9e20ba26dc8570f69116e2e8834113b909966a283b508b61ff413292330869116e6a2830d0026203c1748a41161617ac567863d12f10ba600983251a89060e01f8d4505d2060a132c4db0025060e5978183007e02146a283b507e601942ae845b00260ebc1838b791a8a004c20885ed23f61744289953d0e02236c1329139043606344d681eb02e601cc0938a1088b735141da845b09fe179c5538bc104d255341f88c8f10ae216444c886f188d179e11d8aab1f062f1222dc4a70d9a17441a085ed1a8a0ed4304875f08b6454caa1816f28fa16cc7a495c52d4e1b4c91889ad03da063423295f31fe215344e9455d9ac600fa22dc0130dee2374a9e89da830700fc0428b2f00ca358c585823b160d053e5178a43147e104c07240859a8a02142f6803f165e01940c187fd05d22424009814f064a5f444e5855d152d0c4e54c85ed139a32545d9414f8ffa242400983b509c2053a174c7fd291e107405d4183807e3514189830d062635145978085007e01940c1845b2fa2004c17489cb0bda15764a8886310b225ea174c2e912c1116e00983248307138400983b503050c4e01f8d45165e0c4c6b1855d18ee0ed427f8d630aba5f4422d8c7a8abb340c2ae85a18b2632022aec3b509fe5ef422d845889ff47ec0b7947d014602bc79f878900e6078a189cd45010a00fc5978065062613fc6b197d1002615744e489cd1eda40aa2aec5ed12a21dc42348863099621644a044ff80ca2cbc01f80851a8a0c4c20d80130bda164c27f97bd08d2274227fc9cf153a) (q (ReplayFast.packedGroup 6 0x4040e296f302b2215c42c8d1d227222c41729125043a0cec2c48197063e2ffc5fb961f17a90c7e5be945d0a0d09b60208b3e84d70e6c1b74197a26a012c0f887db0fde1fb4338826b114a065c44c832110a909ae135826d1081065e0f887db1132229418f819686ab0c6c1b3958f06aa0e1c1b883770b262eda1bbc3eb0bda04041c48bad2a7a144c46d88dd2f1e0e4c89c885906ee44921c4c5ed2de6216446e953d16290e1e1f58041070e2e3c5ca851306a61aca1c3c5ed00820d5c308851918450dee05e953c86ab02f41aa958f0bda1844a9e85b886cf0c6c1ed836706e22ee42e984072de6056442b88591a3a44d446e8b1b0bda18441768715290a2c7c41f8b8886e3164c1b88b6a86ef080c479820486e30c6c27f83da800b20ec428800486cf01044144357880e010447288b92d660d4e58782f31679092e21391d305c21e34125837686672b24566885d15a10ca637481b714a10c965708ac315be1ba4519431b818610d2166c40515b50aee15d8ba32de62e3215dd54d06ca312c0ac8c06852b01045cb42918cc62b5c3748ad884ff2164b798afe842b030c51640bd91ca22e405e41bfade62d4207ec041156102f620380bd148903961d98387083e28a400a40c381fa460c06180e5052903f60619265052203947b680e50522460c18a85990c1214d2061c58d04fe0a4410a858d01862dc430081a3105649e4af480fd0a365f443c6836716b903f614880c30b1a03945b8882b0c02068c93c95e900ca1e3410a81bf0f6217ac6a680fd0fda24d449e885911720cec2f341bf8522030c2c680e516e220ac30081a324f21e3410a97d1037e270a10ac58d042a09feaa08b70842b0a4410a858d01862dc441595e904fe29a45d98bab09162e2a13fc291018616345b885952bd220ac10a8aab04fe1244634427f84fe314a148c58d018607dc266427f904e2c445f595b906ad09f61c68610842b03944ee420780822e841c88b8c8333147c2e983eb09a103ae006807a81cb5dac4be80eb0342085413e8291040e30d48c180e50331081e0758215052209f42f5820704fd0a460d09775173909fe10a80c301d606843ba9775150d09f60d09775188908560d080eb173e25f4075821504fa17a40d08207230630d45ea80e588260394623830d1859081e2e987db034210248c1806517aa0b94331952b1162142c10380910bad068681d81a084fb030c3ba918303422a2210ac0eb12be0ab40d08c4881d7163414880eb04fe09f410a839b06f62ef213ec0c30eea5dd453140eb92fa163414885eb042a103c06182bb03de03ac8c181990fca24d43f6878d2dde09220ccd77517ed03ae2e981ef081e17ac1cd837b079a0d4c1a1827d01222f9430880eb033227e215dc58d01861dd4bba8aa2852316341489775177d0a46061858d059a0aec4af8291061a31a215dc0c30b1a0b3402082bb12fa100c1cd834318f50b363ba977515490aee0329037183d0a46156806507da0c74205897d052253dc2e981ef18a6319c04e86af0a2627d4442888b0b5622b2148c1ef055a10b4172833312cd06861d981a084ff2ef4aa08ba883c70f9c19440c381860a4479395bf11b20aec13f8b710bd25e1404692651772316461e8c810806078a148d18304fe030c14883f719350a4616680c30522098c5b8429185760a448c18c8317e20194020969106362e8c5cd925305d60ca218dd785155e3162166c2bb04fe274215dc58916e2030c131d4d70346207c006816d0e92098a148c8d9018509fe1c480c28493317c1668c72818709245358291162e09fc12482912306019418d82bb0852181c192809505060dc41dd880d044644fc76c8087018621fc01581ec86e3499462b432585222a7a15dc99912c626fc1f681ef2b7e20344db8d5f063a0aea18dc2491e4e460c03283e70522092413f8b710bd20c6c4cc8a611706174c202905324ca2eda18dc5e906360c942e98283104e49945f7432580ca0f9c538840524ca2a74bde9052863717a4b5189a5080a49940f189ce85230a4479382498b260f6c2e982492a82460c18d83250bd60dc42378ba286e317ac2e983d6864b0dc462d431b87b6460c03283ef049255040f7859304fe26944cc89d3137e104c3318269079a1f6c458881d136e0c6c2108c9084930f6c2c9832507e209245dc43f198fe2eec2f4846e864b460c03283db03de164c13f89a513aa0c944cc43d78812044c5c182eb0a3654aa1b8cbbb104e2fca1b3c7b11a9909f620487db07d607bc46d88dd11ca44d442c88b91d5a081470596b306ce09f213fd76b04fd068621081a084ff5db41b891830b2653dcbba827e86f753541e781a329ae174c48e814b29360dec0f2427f83de01944be827f18fe30e45da8bed079a315213fc1ef07ae09fc62d43d787ae0fc45cd8bcf180230c21f8d3f1225e0cea1b8d18300ca164c550976d150a0dc4bba8a9a86e34fc449e88b906760dc21ebcbbb187e31bc201839b06850dee03a80de852b203c14a427fa3065db45ed8c2904fe59521b8d4f715190ca61cd88e6859b2fdc5de8413061a039464242bbab7e26dc49280cf101a507406682e3059a1b4c15d89a4864b5a444e989b714020dc2157d183052909de13b8a88852316245b841a1834207ac345807506521a4a13fcba30fca30a213bcaa327e22aaa118cb070a26) (ReplayFast.packedGroup 6 0xf64061862301923b6440481fe8227024c061800700360fac2e983d90332188ca678859116211dc46e80c900820c9419d81130666055c5608249958a17a4b8d8b708227174ca6788591162216c4448ed907b20fac1788b110e1e044c14883c1050e0ce476a82490f764b0a124c3291611066600d809307b2030c0038199013e07fc5688aad08f107fe1ec8113157d06661ec80c3017a2b340cc8ad10fc2055c2f48b71004e15da0abc3d9159a0664568851f07d6174c4f088d708062b04ab88ac4817b0f642e98095298a0bc4588870f10b6100c1cc8847160e0a0c28f85e902362dc403681eb03522b9a049c0071319006e0618007017a032400d815703fe024c1248a5f0ba20d04aba8a5a849317b41f482f1134e2f44aba8a6e83ff132c0ff83e905e25f4435941ff8082299452e8a5f05ee34320abca39145e188c28a82f11db23b1c76782890ea228fa05ec04100360854049809f017a299452e82f70a3e0f9c31e86b2817b17b41f48a4b134e22bc89c80bd0b9e1f8454f8a77004e196205ec5ed07d2269c1788603013e101c35990530a1629d437f929e8127299c00d8215017a173c52588af2272449489a8aab153e024c75640bd85e20fa428d86b2812715bc41e8b7080372594003c093003602f40034053863a0f0cab240078126001c0ab8053040a2a3c0cacc6917523144aa68857227244d441e96df2a6615bc124405382ae014c00d41578126055c003c01b0126001c05ec52b0dda4bd49b188090aae1a5ca738752800f07fc00380bd16c60654597826d07d61744159426d98022f120caca77032a09b40ca83e70ba229a4159c50d052b5e3c35982b31f4509b61f385d105ca143435941958ba2010452e850d07d20b9435940bd83fe030c375800701260c6c136819507d62cbc6008ad10bd6143405e4195863628bc5188a430a1a0654bf5426d8186010456b8a3915be2b2457d81ef0fb616344b38af71b362b920ffc01b000e014e182852b14121bc44188503001e12943468088800f006c04f809300a607fc136841b165e0a542c682d5000e2ef216ac04118390a5620d858d191109b6049841b04bf163455141ff8186024c0a7c41b0b1a2c0a05ec0c32f02322a029c01b01260c142988135026601cc31388488037006c63281ff00a6006c0a780bc83ff006c049815783e6009ca11414f975217b444b8c50829b066c00a40b3974e5534627409b91b644e4b6f88dd10b2174c1b280b3013604ec06ed1390c9502f600d8a8e80a7030c578801b817a2f040498053003602f45538407008203740a6858d04be053c600866318e2055c457414f97ce2fd41a182d507362f4a0a6c7e107d607c4020858d0a4a180c6ab929f17ea306c1728663116207fc0488a2a81bb03740a68bfd17ce553442b9139226a20f48928ead0ade2fd20a6cc0118f2001c60940dd8b1a23fc5fa8c1b000e321a05ec01b00a6024c05e80dd029a053c2c685d30bda14641c98611170a236c0abc919198d053e1f585d30bda053c289953d0726236c5c5913923aa20f4892856f1709053e5c08759176505362c681f30a320e4c6ab8b8481bb024c029801b09fe02f62f6804101ba297452d83e7017a1d64a9e8a6914be013c2c68a6281bb3e644579139224a06341f485ed0b1a03746638aa281bb03743ac8aaa81bb29e441e8a728037014c049801b029a037458d814f04be055c13683eb080e17b41cd871d068606346638c7082af097c1568295188e366c2038c7102ae321a14ac40707360c7c1a18c7884bf174c2f6804118260d5c419414f8082053c318825f04db55c4623425f8082053c318840716962dec5b08157aede0b8c4d0414f880e304c1a9976e829b006c04981f30b1a1c2464240dd954e006e02980930a92071400d80dd0ba613fc0a6814f2ae2529c9618bbd0f1a32ac5cf414f89fe174c2c68bbd04be236c41e8bc4829b17b40208b8f0a2654f4bc788db11ba239489c8859117209b489240dd8bda03741bd8a5e81bb17b47cc88b7119654f454b401b855a014c04981c50c12053c00d883f102e00f42c68bbc8037174c20385ed0a92040406e82f31f32347445788b102ae053489c8859224a087400d94ce829f014c0498a671f3222bc89c9135224a20fc555883d1d5a15bc55140538126030c17c8b070186014c0a78295159d053e02080c3064a0f9c18d8a2f147228c4289814f11ae16942d385e912ce28f416a8a3480a7030c10a8525159e174c0298603253e28ac04894cf10b20c86458895c80a71bac52888af00a62b6a17cc0c3160e0c8417c435581862be2190c0c3042a0c84197c0c3159d0c862e9883f05e62c2c28c832e8637174c2e88a3885f3030c567821501860a563748ab684db012c0208853224e1ad4a67420581862bc20bcca37158e2bbc5758f8315a9024e0498178832f2b1c5778aeb013a252a0afd139226a184cb6f40db8baa572c4fa40938202071418d83550e060f6c049829501b62c5c002c3eb080e17b4b79815910ae0e8c68e913902be449410e858905f2012c002889481b7164c5dd8809295252e492b8bb51a4a2e6a049c3db032e09b2003c32107d6174c20385ed0cc60b941d188af1a3a081489c913502ae05340499125043a1fb42b780db000e4b020cbc19716d90c860f883cd063f0cec0af88ae832f0fac38184070bda))) (q (ReplayFast.packedGroup 6 0x2d8a059cb0b081240f445b88cb068a2be2055c98d16ce001c10883c507d2005c020801b007207c40598ccd0156322460e8c4306760f344578bf7060a06c2055c3e9015502ce01c80c3000e006c10883c9078a2c1400b8041016e0fa405e963b016652ac5ea40bd984e09ac62440b787d2010430488170d9a406c3a580b7017a17444aa40bd988e266c64740b798f658ec0af8c33115e3e62059c0610cc502ae6398955190901860af88ae8073030c55e40238462184200dc3b313d1005e011801b000e17940fa80c3002e01846d04017800e07d46d08d510186006c00b89c3007202cc2f68593015502ce2c98aec8157593c7738c5680c3060c37685412aea136201cc8db2272008c00b80c300c200e4a5381bd15e1018646d91390046005c0618b710bd200e457889512aca2f7cab88c2c8047008c00b8ba88047001c0fa8da11aa2030c003801b002e530c01189c300c2593c264406193861c0ca6184a711b6237489c913518d21f6c57881f112a235a4b6f9533290a033c06886d30ce202cc0308d55226a521436991392dbe06346b480cf082a2f7c05585230372333c2814061ac9e22a42b8806081671a7c36e88a7120d0186aef8b708047005c63280230072030c00b94c3000e07d428f86112c9e35446d04023804600e406180172986236c46e889b18d2319489a94852a6619c400d8017227235a406a80d12dbe2544253800703ea010460686d507da2f7c3508c2d01560c740c996dd0f2235442fe822b067e593c62c853702b6126a00bcb1d00460fa40038039149622bc89c80170bda101c10e80cf224a06344d385e503ea01840b88cc716e2559430181830a7a02cc5ea87ab08aa1e0c2b140b38c061bfc9619181247a1f0cae485a280c317b44d3806116e2529c16f4061aaca162461e957117e1005e2c68b71000e07d46a8858d16e2008c2f684070072292c4579139043a033c89a83e9134e005c2fe8d49033a2ffa00bc5a1003616345b880070bca008c2f684070072292c4579139043a033c0f9849d0bfa137c06a80d1224a0634458889b226a0fa44d381fd038a010482984590b9e09447568ceb0dfa018460c96d10f261e4436a846d063a0e6c0c9822b002a0cfc00b892302b901862f28bf1187a320c20f83b300c224b43d2869b04b2113a04fc8af0675024e13589ba8073006c4c640238b26001c0fa80c31b42354457f401b800e5d3ca9285250071001e04980b70ba6006c0118007017a2ea2003c007019e024c05b801b0046030c57880b3013e17b442b9139129e0872059c5d30166179c2ff80bd040d02ce2f6885710b202ca05ed4c50bcd02ce89c88dd1ad2184413989c48047008c00380cf012602dc04f801b033217b440495d3080208744318ba910b255346284023800e033c04980b7013e006c0778199032a17b402082bb10ae44e410e84012c4e03f200dc09f016e024c00380c3093a148c00d8af10166178420d80bd0c061bb4011806301da5a7407f938b1b3e07ec35c87672ba903b637686030046018c67692c2817b030c0038093016e006c57885d3019e2ea405e88631ad231a205ec859298a270a059c041019e02cc63488092aea5f14bb2969d181a062405e401b813e02dc04980070332006c2f0841b014e044c0d7817b18bd006e076801b18d103b606780b2817b3b647a78159017902ce0208d6910c621640df8c0c813f02dc0498007019e030c076809f01de05e42f681570822087443188590166001c0618093016e03b404f80ef02f217b406781570822174c21e415797b22dfc44b8bdc81db024c63280b70126001c0678157175203b44e141578332030c0038093016e055c2f085d3019e03bc05381af01fa10f20ccc0c301262bc20abc04115e22ea406780ed02ae03bc4e141578bda303462c96f310ae2f7c89c92cc814f149405340fd882a10445f040bd937e02545d140b7951e024e05e80b701260f644c640bd81862b3c05b80c301fa5e1c04985d3017a055c458885909ee533a0abd6b30cc6100c375962f15a503f60618acf01fa030c05b809302ae55d42048abe82af174c588896881fb030c05b8093017b02f44bc40b7800e03f405b414f98f631b46cc8c3481fb17b40678407043a44e445780ef163a198c59740b7865e030c04980b7000e03bc56d8c0115f102de0618acf0186024c05b80fd029e09fc19041138336281205bc0ef000d024e00380cf0082024c10a85ed080e087489c88af016e256c52e83e70c7210da05bca4b12b1024e00382150bda033c203821d227222bc0778a670cc629da00dd4a9016d001e0618041000e006c08985d30126055c563899517422e340cbc5ed0a2a09f20abc0c3000e006c0898af10bda11bc4e1409f8082027c563899517422e345d385ed1a36344a04fc09f0bda055c6d894d082af26f444b89c0813f174c0cb8973119a217ca62409380362ea4061801b02ae027ca61811308de024a0abc1130ba6006c06180070082055c5638995171a2e9c2f683ef0a3e11a43088b7f11b6237489c885904065bcc0a58ba303e6009c2bc957101862b1c2bc8bab2dbe0eccab441578226006c00381570bda270c1418c6482af006c1024113951e006e06180070082006c2e983eb01260f640cc8623299e216445888dd08ee044c0ab8ac915862b0428a8391067618441248ad082af) (q (ReplayFast.packedGroup 6 0x1961f396ce809349349ed820e807f012401f80ba8093099401e403f807a358c6d0403d8ede0e9c01cc58d29522dc2013ca570ba627fc7aa8abc803f02cc5b6400583364cba001cd45000e000c18383f5077602ac22183cf07a2001405c82a1054e007cb878331016200fc5b3401f8072007c0038003060e0fd41dd844307a2001405c82a70802174c17d8137019e0b72002c003061a001400f8003000e0c1c1fa83bb0886100447e80ab017a00e42e980272b062df438091d70da63f145974027803e17b401c85d30006001c183861111ba21641fa83bb0886100438080cf03da0804096401f8006001c18383f511fa0c34055942d0072174c05b400396b2001c0018027007a001c0249455055a019428c801e80cb029c2868c768007009c01c800306fa2cba001c007000601945bc4003804e000c06180058a1a1d6a001c0071146030c06e809f0186000c00280710b263042002c50d0185000e01c87030006071408080050a1a31b204fc0071146030c04f80dd8a1a31ea04fcc8d0a1a30542c68c731b3620f404f8c34818700e40618b2f07262de2061c0390ba6001c1f588a3165e0a545be40b587be08643c5401f807217b42e981010c22236c46e913910b24494a6791270276007c06e8b7c814f17b401c85d30c22236c46e88e52272216445c9125224e16144b84027957a001c05382e30072009cbb594f9014a5dd4200850b28460fbc2e9952b1a2217a45b940b187f235aa053c0070bb22af2052c9eb0162175a01cc00700720c2c52b94292f050196361977106b9013e64680c0809314ac185826f0de203bca55841f291100e601c800707ea0c1c52b9429016a08345aa812d02c20294255403996b200e400380b507fa08340b093e30b9a3284a9394290092001c59f83e7014a0054074812d025e0b8c28586b2809300e4003918d043e10d201cca8f154e00e41f38007009217b420380650b9a5ef4be880b9014e29dc1768759086e2aac4578525009e5dc489c8d9f0d7a136c3d997070845029e00380390092019401e97d080cb029c28c85ed07ce019453b40a7800e14642f683e72f1e184406788e5117253cc19d839903562a22024ca412eea044a01ccaa7027200e42e8851315020124597803f02aa041a024c5ed2a7a236c2e88513000e515400382fd226a44e4bc780cf15563e8c8cd8cf10da6012426d4039950204e401c803f029e001c1fc860302ae1734bde97d1263a030c0bb8d6b2ee214943b580a711ee3c2c335929e82af14640aac4070bda184446d913904361a8c26d414f800e0fe43048817029d041e8158aaa807b02e429281068073001c17e86090742515440b815502ae00e4bde97d1007a25120abc0070a162a5c05c81068073001ca2a85ed0c2229647d186d302ae1aec01c8a8282af03bc17e85252911055600383f90ad2053e19380928273001c0138a408227001c10f825e820f0bf497440ff87560caa034d5eb00d103f609c828a818717840d7403f8ad200fa05ec3f5075d000e13d800280e30cc403840a5814a277a04dc1c51a89019640288d6808306b40d94039900636b2012c02502a9009e3308064800f000c30780070186550c013809b007202f40208a67159e26740cb8b9681db299c6898b9681ab0eec0f540bd8006009c5d84039800e0c3430780070166000c0138bb11782000c06180070c1e550c0138acf178a105404d823b0a26475c38086d3019e00e45c4409b8ba6174452f402783e6183c0138da080731064180919d0155000e01c85ed017a11bc4c68007061a001c307809b083a0eec40680030f061fe204dc101007202f45bc85d30bda1464308809b16f902f6003860f2a86295a05bc34915b502ce20e83bb101a2132057c10703d9026e815809a81570eeca3f40939546162454f402398063074b1d8c26802f1abc25a400796b22c7401c8007016e22cc4c64007802e001c0208039167e0fa42f680930046183a049c18d03521c741cd8b4c804705c429d82112546079c0f283c7014601cc523401b82e2528495180371b45005e5b88023002e22cc2f68007015602f41f48041015e006c0598d990125006e2e883e912aa006c10883c52c4e2fec6238997184502be0118017015602bcaba80b28127024c4d740b3916617441f4895513b502be0558427002e17441f4802312aa17b400380bd0082006c10883c901aa311c1358c22802f005c6398023000e02ac05e8017008202cc05783e90bda2fa44d389ca815f006c10883c52c4e02ba059c023015602f42a487e7002e010405988090fea1e3460a8cab029d02ceab880af982a31dc4c98c348047030c581801701865e7c1f485e9016603b4011896b12f22b6c28a88c28047030c00380ab017a17a400b801b04220f14b13979f015e008a076c0c3015602cc0769575160e24544bc40ed8156109c02080c3000e02f42f480b315c6006c10883c901aa02bca9e8c470c0603bc37f824a81ab202418286ee817b00e405583e9008202dc2e88955017a035460e8c851012357c2e883e912aa321440481f117ee259c49840d58ba20fa44aa9575190902f602080bd01aa16242e883e912aa32044048d5f0ba20fa44aa8c81101207c45f88967297230f206ac5d107d22554aba8b78817b162460c40b7802e2d8a059c01706a902ae05580c3002e02cc1f482f117a2) (ReplayFast.packedGroup 6 0x34e8f481e709de070a066c9dd178a0bc406b405b80e21ff4059892b00c21544a2080cd00b6015c5ac854316fa037436982db05c6034a06ec5ef0fde24f445c80bd818602f4623899b160d035e624823316150336038918d288203340f540d383c62d32066c06714fa0d3a061c9bb125225e2059c071016650aa05ec3e722b102ee6328ba90d5e3142059c0710ffa0ecc0308e9f03e602cc05d8171231a19ba05dc06100e20ecc0598e9f0bbe47bc2fb8569017202ea059d1e927ae1b040b68161016502ee03885df00c209d41d9841f0ad207d427796e1266607b40b68209097a2d0c10540b98bee107c2ef81f507fa09bca208b4307c6004412b80fb0a8e061c16440b38166005205bd18300c102ce1e388c6815732ec21b406180e2527c0308bc900e2503c05980711256177ca4f8061015637244708cb1184e49545cb87fd1846145c1b140ab816601c403080b7017202cc038949f00c22b8c6069255015502e6a4f912b225a02445718c0d182a0364175862c816f01c4495949f00c2309a059c071293e01844d740b180063082030c061016202cca0286290bbe372449588e119622f545ef87fd17fe16640f140b380062fe4058c0b100c201c4a0286290bbe372449588e10ffa4c1428580b71962236417580b30bde078c6238b9f0cba30d2059cc8f178a312463d8099073602ca05bcc6918ca17bc81980b711b2314205bc5ad007e2ea2059c6af086502c64d48061014e177c47080b1014e177c03094051b9224ac4dd89570ffa078c4ee40b180c2029c31489c2814f000c4ec409580062d22030c07128c602541f38027014e26a45fd8adb05ee02c45ff880100c210da058c003014e24ac5fc40a7812a0f9c038898d016217bc0538abc816301c4058892b161502c64c6809507ce01c4055c5f1014f33744d34095812a503c0384095812a026e74f8070812b0254001946318c5025657889c317be314463280d905de024c8c694ad0d9a0c54ae28ba90d5e3c62049c58b18b102360018c6280e3000c5ba4069987656e457e4053931e0bdc5bd40498fb607c420f869b06320124b968fdd1f5a099c3e488a5066a3f6201ec6ff084e581a00fc3f90756067c07f832326d2231c4da4013935e3054b008a80800f0bc417b8acc8007007c0018da1003e35140098006804f101c166401f807a007c12e87fd003e0fcc6a283b522b601c200fcb3f004e007c05d403f80a60584273803f001e3292029cca12c1e0f3c1fe820d193210ea01fc60502da058427392390c1900e61d9955a804f00e46a28303004e00e600f83a6804f2cbc04d89ff0072336c0134039804e026c04a89fe804f026c3fe8027061250744ff4027963a009c04d8039007e287c08b89ee807f00fc01c80270ffa51b420b8abd003e07c4599811710c6023463d403f9a8a00e4013806900a62dc46828abd003e00fc0f88b33022e218c189808d8fca30d2034cacf06622ccc431885901da2ec2029cabd02de045c54b4027804e014c5974027a25a009a029c0270316014c5b88b1d0072009c2f2803f07da0b9c13480a70fb6104c55e81f1166603640498fa90da60c7426c8b4d0f46105c1d882b680a7009c3fe80a70fb6104c1fb9403163a0fb41348abd00a62d32013ca57004e00fc2c68b710e8a00e459780a70fb60fbc58e80690119029e00f8b7c812b00e43fe83bb0e3659d41e383e513e2295c597801f16fa1f6c58e808d83de536c134885727da2d32013c039007e02340138745165e295c04a885722722ccc55e40958ba653144778a06804f009c56d8a77003e174c5988415168e2832046c039003e00fc2c68b710e8a023456d8a770bda025420a8b8929b6215c89c91352dbe35a40c680cf2bbe17f436987f10b261e3493c8bf0812b17b46828b8b17ae536c20688572272086c10e818d019e17f4aef86e30b262fc41229278811b341401c801f011a290454481f11666218c55587e514cd0236682803903de174c1f78095014e1f6c055885722722ccc573808d159d02aea6296f31771029e2e9801f014e215c89c8b331615029ea6296f3177502561f785d31a0a00e404a87db0826029c5738acf063a02aa053c53b0bc2174c01c803f1666218c42c8a17029644f41c1877d2aa2136204ac01f161600e400f803f1666218c42c867a811b09a49f64069836a0ec403492a8807300fc4c6401f803e182401c8818810b05f4355401f807e021400f8d670e89007e3fe9181010a1ff400f80cd0da658e40468d6316e2029c04d8a13141a278c04a8a06814f00fc2c78952810b007c01c803f055d007e0428d63003e2dc42f48f650c060b443c68abd13fe0e745a64093966603642088892810b1b1400fc085007e1d146b38085007e1d142c4801e810b1ff48c080931ac62dc40538a57010a163c506816f140d024e3fe9181014e358c5b880930166486a049cd630166024c2c48bf102de2ee2055c26908fd029e3fe9181014e3d9401f87fd1ac627544bc89a912a610440c8950f10ca180ca5c889d05a226ec3c68378814f1ff48c0803f2d461ff46b189d512f225944d48f5512a652e405989bb2eee2742029c1f100a50256205831d07de07bca6d809504d20b9c42b885b27da223c44485a90fba1f7c1df82b9050e033c06980d7049a133c115818d0279027e15182a50cca09c401b84c70189))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c91086190b7616fc02883a5028b066c0a28a2282f71774788945682f301c4095921882ef01c409594a282df202c2fc93e4823f48c4aed95e11ada047c3aa416da93e27fa09cc5df000e04e20b0c7871d690576a27827882b701840384159811e0e920abc5290d4905563fe93ea80c314a4bba806082a72eb40a989fe829f20543db413d83f234fc1618a28825b127429085f7025904e69f589d4825b0e141a88504822f3afc0eb8eec82271774a304107820e3cec7c581d31c79041e0838f59038e39f2083c1cd039238c207fc0ff03b2075c71640ff9c72075479c40ed978a323c3578c7a81d31db457c40e594ca1ffc54a40dd80920ef206dc04916b1035e08294ae81a7077c52340d18a9e08dc46780ba819b1fa433880cd0f3218ac31287810db50336338892111a6240c47a92ed0db500061b58761117a1e7400089271106484a061c56d1ff9000e0018b2a817b000c40340bb8006166a05cc00316d102de0018a5280d701ac89e40b39652394a055c087023a5c8a052cc971b71005e2ef9153002d027600784a5045d02668ec803b1671024e21393c880bf000c5fc404b8e861b32024c071289a006c52b804900963a7c63d88c50dd1012ea188c8e8093006c52b8da50092200417984092ede3312024c80107d250c42f7804b0bee14a474f835f0d4a1734024805f27ce2af202fc2f31002078c04981a1186a30f406d8bd4809309ec57180490e964f9c04e88871791012e4008f99115e44e489a8d69290a033c3698cfa80933a7c60a401b94ae0124644805f00962ef400d8b0280970fac2f9875917ee012c17e8b1880bf50c4642404980922f1452b8da50092006c02f8c2707d61bac2fb852928361a943fe8bff19060bb4b9440499b4a295c024852900c326cc1af404980c22b3c40085ef08120fac04c852901de012489482e305960b0416380aa81330fac3ac8b8881272be440085ef0fb607bc56d8aff2c6e14e449a893b1156216425493e880c317bc02f83eb0eb22cba02fc2fd009714a4024c35f01de4b9c894813500e64c3a00dc5290149005e00d8e9f002e023200dc00716e207d400d85e300d6574200dc017000e2dc400d80610119006e0018023002e2dd453e86cd18a2316405d80dc802f01c40038b711d3e006c53e82630bea177c30d88110046005c3668af915fe2c1c3b680dc802f01c40038b710bea177c30d881100463a7c53e801717722ec45e0845105ee0c647e64017800e2dc403885f50bbe186c3fe8a4b1162232474f88110046005c60c8c150e9657d200bc00716e201c42fa85df0c361ff452588af227224ac4088e9f1162232400b8d6901a25b7c0258023226a521417891ef0a16012402f8c8118ee311c04c84b50d3a08b202fc2f1012631b461e80990d5e0e6c02f4093949622bc89a94850daa44e46b480d12dbe012c45888c905e208b461a87632be901260038b7100e217d42ef861b0ffa292c45782f1080e2044011925319a20124242401798f6323c6418099002d01ae21f88fa80bf10e445a8847104a046c24c872880b7131c9dc4023800e2dc4011803f93ae01c2011c3fd000e2dc40fa8ca1004609bc01f80710bea177c8f79441225624ac30d850b0022069c04887fd102207cc02f805b0802024c3e186d303d601b44c68b5900d602a617b8b7880d71e343fe8b7d0fd65a2449c405b937252bc3c48cfd002900fe65083fd0f6206a40728da70152084a011c03f000e2dc401187b10f5210ac059805b00c317d4320405b800e2dc401187b10f5210ac05997490f461eb4650912d07fa08440fa8d7500b65d943b480612eba117c05b4061aeca479405c405b800e2dc401187b119420ff426a878900c20e0402d843b03ca16c4416807a80b7016c0f0806a80c3000c650800716e213543c4802301661ec43d481e703d6016c02e882d167658a4ad58061014e1ce45958777210502ce0038b7100461ea41fe81f500e2177ca208011098648c4049c1a70bfa186c236882d0f861704bae8508804732840038b7107fa07d441080232eca0e2c04982d7041a47942da8da70352077405e94a9085602ca05ec00716e2208401185fd07160b5c2d8857d1b4e13b41fe820d03b644ac65c80a68047001c5b88ca107fa13543c485832996369c21d846d004502e69168d21089102de0be87c30f7e5cac07e866481670f8c3b287d30faa5524ae14093834e018c2c14061941e1cf4b14405b87fa07d40b681610046171c224402382da05842794007800e527c038400780c201c4a4980710bbe50ec003805b012601c4030892b0ad202cc6118c27172e20048c18ae314961ac401140b3800e26ba049c0710bbe50ec03880610aa2001c571892b0ad2309c8c6892b0bbe308c40091ef004607cc05c405b981a001e0388061292601c42ef943b00e250ac0388e9f016601c42ef806100b61f2405e82750632001c0b88211295a158c1e296e1006e48a4771400780e202f405b87fd016624ac5be809314fa001a05ec0710ffa02cc49580610aa2030c5ac8543017a22bc89a8d40818701c40308551016624ac63489dd191e0bdc06b405b80e21ff405980610ad2016c8c180d314fa033404980078d9a030c0038c47173e30d461e86af01bb11447f840079336001c0f140d382e252b4b7080d2819b0184038918300b602cc49580cd18d1) (ReplayFast.packedGroup 6 0x5de5838aa7080e5dba075d0f708ea438206fc41f06d9028e1dd820900af01c40ef81e1033a028c2fd932501be088c02b97ab2bba0f141e88425006200ac0e181871d3e000c27682a108e254340d740a380e2028c01880eb1d3e117a075c07103be07842cf820116e2363c3e1820a814701c40f080a30ac61f240bb40a3814601c40ef81e101d6062c57f8d8b0f7e2dc4102cda727d5062e3e48d8b15fd05a651d897515fa134c57a40eb833a061c02e807103be07842b4847124e217dc31b862f003205a410281f319ee055427186150a5203ac0c54195832a3dca0cec07103be1f343e285f70c36369c98f81f88147028c0ce820100e2077c2fb8e9f052e176c30d8b710f86363a100c03100e20174336941500f506760ce80a303be4c7c3e281f8833b028c0ef818724e200645b882050ade12347b5418b8f92158cbd185cb091a350a0b4c7fd0c36176c1dc8168830f08347fe84751fdd055624684931fd9029e24390068147082403881df03c20e641d98201039201748bd8e9f0316028c05381550f86061c00c850b0a5236e427684eb2f66276c4e189dd0eae26a416d82e3063210e413788af116a0b8489c8825023e5b7c4dd86ad06ea1ca42468fbe82ab503467b87c51b4d029e3fe941b014d028e0f080711d3e062c0ef81c90bea082405185b11b4e36343e2828119ed028e0ef807103c23a7c2cf83b90412028c1cc815516b2101c0ce8c7718162a9a0cec10105ee067452b418b8062062a106c481091a3faa105c7bf0c7d08269438070840f3a7c63b42058ade3dc2100c5f50afe13942d8861a83ff176c69341fd8bee0f720cbd30f01c633ea0a4c5b3032d04e643b830e824f422423a909681a7120484240a380e2077c0f0801723d200ac051800702722dc49b784e4814707842ef843b078e47a409380a3028a034a091cb57130a0bbc59140df8bf6088c1e7932500ea048c06f81450291030e0618f7083f3363c5b84039883e00e20c4c3a90311030609580c082f714bc0bd415d80360572024c42d009107c608e872e8163013405841ef8e564d6a00bc101002d078e01d846108c6155431081f30ffa074ea8f8070839b177c8f4802d11d906b6823924682c706b40b141cb9f6e3f0c00090168393244c03841c7aff21f420e1c31100360c5a0dfc80b088106f60fc80f2837303a458341b590fe07020d9c1ed038227fa07fce0903a203fa0a0c1e5028106b60ec81ac815f02bc09b41b18962579a0d7c0f518ee06bc7ea90090e4240420d7c1af0e2e1c647e841af9fde3f4c803871f1b5d06b60e88e3a83570174271808d08e1068e3488d0481ef010477484ad1dd5007e07b801e83435cbcb9c419f8b3a1d620cec3eb086222c442c80131b065bcc63641998b6251d20a0c14113fd065e2dd861a832b15b4800418b88c220dc22f41898646105c11041838be609020bcc185028103e607c89fe81a701cc06941778bb64d449f24175a7ca061207cc185038103ce2ee849d1c3d02e65bc92d316c502de04a8586816319d496840a793b6270c40089dc812b362401d8eb4811b176c91540018cf20002032c3eb00c9000ea6b8003034607ac0f380f32f5203e40ba82632eea505a032cefb08ed000eaa095e92eea0e641d983b9034618040bb92791b4e343c13180a7011a025405b80b10172000cb79915f00c905de3e181a329ae01c49f5861d0b6213b498341639f12073c73d415b82b61254249847b1d21056e50a8499090643d20a2c5b12711047e1e2960481830484973866925e9010685d90cd095e3bb2013c36914ad006e1838b59018201c4095942f00360bf417180410c3a1ff44ff85f70d4a295c1f580272d3e2db2020c0c1024201c467d812b120a1a1430e87fd06be16dc2da801b1d3e27fc2fb86a5032650bc092830b05fa0b8cbb68a21178e53e41128ab3246245ac1e783d105520e3c0178247008247841ac80f500321aec21b88b110b2047cb3f8a4c823f31ac618879518dd030600d89ff00e214a430e880b00e20d7c294861d1d3e051418582fd01821f34220928d0c3e047c9d340c180e214a42fb86a5028a3a7c0608a1a80bf0ad402f4145803601c4a1785f70a521874352818503821f3437c8f471e8a125c7174141943207540e58e34803701c41838b59028a0d7c2e6941b0ffa14a4a17801b05c6101c52b83eb086e22bc458913910b205020a2c15b1579050620394cf040602440a58217025d03f602880db8bb601c2028c35f00e1006e0bc807102420494095807500e618740c98051074a006c0ba85db0a7e15842af87c90f06079c230814519b1006e0928121025601c40bc807506160bf40c1807102420494095819300a20e940c4816328520bf4183801b1a0a036a00dc075024a01c466c845f024204ac0c98051074a062409f93250282050c0b181f90c3a05e40bb942906160bf418382e304f610ac07e818b00361bac2fa85810f1a04143dd87a30f5a199431d8cfb2bc61b4c1f2819522621faa0cac0f518f5062e1838b5883130484038812b00e604940c581e700ea064c02887890311064e2d9932a8317187403987c303be061c0c4c905261e33ea0c3cda723dd060ea23817b156644a20a2c29d051e05dc0f98121024a01d417e8307030616cc2db8051074a4bec0a24183853a0a3c0bb81f300e20484092812b05fa)) (q (ReplayFast.packedGroup 6 0x60424084991d250606751848321f5037601389ff04220ee406e8b5882ab1f3450d40c1a3b20302065c0f700360b8c09881b901ca5ebc2038437115e22c489c88592e82086a060c0c11d2611d474440c1891e120c86d402793fe030409f80712862072410881c30286497430e85b50ffa032c077812f012203dc1718b630262150c01340cb80e2064c108801b0242049403a8073061e33ec1d2878905960b040aa81e6818327fc07b801b018204940f580cb027f51dc03840c1818204fa0aad7b507fe1302060c07101820d7a09fc9ff042201c4a1881c301ee07ac0d98a25027e21dc0aa4161825e085411f41558a5204ba0a3c1eb0366286c09f879a81ef01c4a188146808301040d880f6828f08448c181c2828714a403840e581ca299c3578a96826308445ac41278902391a01ac0351c95043e0878ff8822b16bc2d892ea821f123c7294109875a2dda080d3b9052e04da06cc11d0369029e67b861502aa029a069c7b106d902f61d68787112102dec1e80b71fde11cc7fe40b7891211f47f540a98bba372204fc127091a034a00ac3371ebd004600889ff0b2e2db403885db002a027c92e8b70813f00442c889fe802b004406c89ff002a01c405483bd16b20d343c385db02020b8c178859116e2058429d96ad05fe02dc023834b27be027c58e40a9802201c44ff85970a4e02f200ac01113fe01bc05480151c85036603885210a5a04c4110826f0bba0b8c6b9943524ba04245b840bf8b222dc2054cb59002227fc21782f700e20054037839f169620447294015820201fc008c0150022491403840a19c42126477c4053a33e01c200ac21901522d62008c2e3002201c410c801500a6149c0988221010e061c13786c904f2112c16d82d9089a1592029c0710a4e014a045cea7091a3a32029c0710432004400a82e30442014c0c3808789da08c2029c13105c609e434c8681058a043c24784831de500d62468e44802b0b8c2908527002a04c4110865b04de0f541e28055258a567a00ac2e31bc2149c8d282a5026100460388219002e04040458011243e00dc00a852709da00d401ed28d030d00d61118219011600540808071002e0044b4282e3019213c4276921f006e00d406c87052dee02b200ac08b020201c410c801704460044b4282e30192325c8f2803d243e00dc01a80d914365bdc30e8a1b002a1cfc94640158ffa088c08082e305461c141e286f116b20bdc029913715750046080808b01b2086403885dd002202fc01b813101421484a8f873f14350046080808b01b201c411180150022018c04341098502040489082f700a62d2cb1d8aba810f4554290951f056206fc0ad40158bba0364043922d002a1484a8f87fd03e606040de8143028e151429f81e90212089c2388a1b0c5e23e2084d51f0a421f340ad40d980565772045c0710432005c080808b005601ec64b805d0709022e0388219002e088c08082e3022a042404581310442036411782310589043675384811d2d0366171877a81170434084810105c6149c65a8cb70a5a022c74288352f260364114828d0455022e64b803727720314116808b011904560388219002e389408a82330a4e123c24c8f211e5200dc11497f48467045408082e302620884119848f090612647908f25277e3ca2119c22f091e120c78f8231a2f613ac16d422f84de131c1ea8c97078a3b8a003c00716e108b62fb822d261e4ce2116c5f724964cdc903422b96a20bac5934223841208648c18221820213740914219a92201c2098c13105ea0bdc589413188b62d5a05ecb5105ee2daa02fc0bd0d02086402f959d026238dc5b8856f0f8a39ca098c48f23720024340959d0f8a01c427584ed2a5e4d0c4c88b7080bf02f410c84ed02623eb423684e309d6017c24782210f9601c46c4952f012a4d0a110c7cd09d613b42b487c50f9601c4a9791d1211a422c8499091211e1a743f486490445017e02f82211cca4ecc8e882259bc201c202fce6f1c4e32a465385fd011a089416d805f1cbd0896942928b24f108867368e6f0d3a19242b487cb1ce2152c11087cd251639d473987e9044719c465642219cde389c16d8e5f056a2fc210cd7ff0caa02f410c91b90012118410ec0710f9a547a10cc7cd2ffe06660388cef0bea4d348e84131817a4ec434087c50f9a06647348e73090e399410c92970ca236fc35686a9026106663288dbf0d5a1aa43408495091e42948439297043a04c6098807119de06642fa84bf2f6d04c611384d70262275210ec5690ade56747c042198ad215bcace8e36817b02f410e848308ea399410c951700760dfc3e687cb043f18fc038421d817a120c10c84751cca19547d68e6d0c921f143e687cb1ce639d4738856b0cee1d842258e6f0d3a1fa448f40bd8432399c3e2848f210a02f42628741251902f684f848f210a19547d690990c921f3485087cb213a1d84225909b0ce21a743f4870711d224fc05e4219843239a42419094843311ec24a8e66842f17d476841ab8062118414b862f0355029e0538fee842b1a1427d847104274fec097421180e22054a0d41e18bea176c30d853b1d6a157c32f87c903c1083e2fb8070841b390c0e78f688417149c038419d833a01c2100d22700e107862309321008a06ca0d7c5df000e4fac5b8419d8a4e489a0c5c3f3076a3eaa00fc41f003d) (q (ReplayFast.packedGroup 6 0xbc01681e70052015c2468fde80af015c2bd90c50416041202bcfe51fc215d40b740298146011401681e7005604c4017824b034601842b481c5005215d48bd857b02de06c412680bb00ad093e0b387d681774e7443988d10a9a02ea02bc24d1fde330c02b8fbe849b3d1c2468f4083633ebc2468fb482df068c340816f0136082ca8986990482006c0b383cb1b9e555418c4029805e3ec40168f43034601841258033005600b47f5864f03623b342a6939d149e262443a8097117e00a2022c1a300c201ea019c1a300c2036c29d8033008a01ea125c1a300c2092c019936c8497068c030803101464e0c0d18061065a076c983814500b60262007c1050482190a005c00b001d05561f597d88273153c19e8c10807706940d48139007605140d18155143601840ed857f00ba525a0aac0f70336069403a928c8273069403a80f703364a340d481a500ea03dc0aa813904931ff40534155834a01d40d497b702a9091e3e680f682ab07b40aa80f6807700ec8d64245800a0c62121c20f00c10906329817d0fa502f678b848d1e2501c605e80708227044c0384023804601c200dc01b00e1029e0538070836b06d403841e183c201c20d7c1af00e108161028070835706ac03841ff83fe01c210bc21700e108b61168070815302a403841cd839a01c211fd34900e105260a48070847724dc0384095812a01c211bc24300e105d60ba8070811b023403840f381e601c2119d21900e108c64d18070829f053c038417b82f601c2117c7a700e105160a280708327064c038412d825a01c2115d3eb00e1026604c80708453515c0384093812601c200bc01700e1088e53e807084433984038421b913e01c210cc2bf00e10856a1a807084270ac403842118e1601c2106c64500e1081e604807083fb1a9403841d9a7de01c20e8d19900e1072e9f28070837f519403841bd921a01c20d8d1e900e106a692f8070834b47bc03841a38bea01c20cdc81100e1065e29080708303202c0384167902a01c20aec61b00e1038e30c807081c3185c03840d78c2a01c2044c5df00e101d62ee807080c301c403094570a5201c400286a5020201ce0b3847b090e3faa030c071286201c40c0852928361ff40a28193263e497c030868128ae01d49a1807301ae0414a8887c70d32202c1d2858102ba038c0c681db0112362c36980e115fe57cc076418180e2515c00281430c3a1a9430c87fd0202029a050c0a10e2a1c8424a8ea4814302840c090652216093c74c41818e22126474e4177a86201c20abc15700e105ce03885bd0b6a186c1f085c70b86006a0b7c4e3240505b62bd80ac826746e4099416182c2598c71f416183aa073c79e415b9ed215b47f041599a0e4c2a099c583017d037606e8133139505360028134828f46e40049342825300140188128827f002c004802b0ce504f603681d9041904e632d84648267143c06e89da826304cc1d988a102622402099c071035214a408a91ee826311b4a4b92b2825f126424790e6817b0ec44d188150f0e213c05e89170fb21ebc2b9869882573e542b79106825300dc09b412589023b32007c00f00f5048624690a28047527c01140eb897600ec2ac97f481d3120c24084751c823f4c9a28fcc81cf3b0c0e88eec81c3050c070805d09f6039c01580e9014601f2074c14301c2007427d80e70056017498f867d01d6048439987c701d21b2413082d300fa041495981a31b3628a49e34121828603de30e807081d7433424390ba81d315a43e081cb2031039e002813281c303ac243847b21b5037e002813681bb14742888c768197341cace40019e3a3c3479580011e59023e721848f1fbd015e1b58018805300a4229401b8ffa18542e44005811e2dc4038943100e20d7c00d80dd0d9a01c42948057000a176c06590090a1e165c63640cb839216c406e807128ee032c02b85f501ee084400d82e301d2039409880ed080e27b45a7843681bb335403840cba8a601c202bc21116b201c4a3b8057042207241404057803603dc03882e300ae081a060d47100e1023e2c88004809305bc0384027801211c2002c0711d3e01c44ff8027000a14a40244063815a4c340c0404b9a86123c01a404980e218743fe8193009204fc108801b28620ecc0e183ff0096018c09080e101ce58c40a34063883e04bc18783a503e604f2025c071024a4d3c0a34049827e012c0928901009204c2025c21100e2050c30e874d0386107c03881930c3a0ecc3e082bd14524c0c0908158800b009c4ff804b00e604ac092812100e2006c0a2819300c60e94a41800480c70eac191808f061e0f441e496d903b65a32025c9ff004e0eac038816d03d606cc8a6818d035206940cd81732906018c49980dd00964a0c894404b80e218743fe814b0036056c025874d0196030206ec1b302960634108801b00e204a429997fb032e02b40e1804b0272030406e814880c70eac03881eb034a06cca4181a9229a084403185332ff6065c056877301be070a031c3ab00e207ac0d281b32906064c0fe83ab03d606cc0b981a9121e01c400d806308e217dc0b0868901c605341ca406380c6084a06ec7fd0195009e0389477004d015e0bb8bc0804f0374013807113fe015c3e6941a80af01c410894310386015c29481b0836b17d40f094710a7607746c641b1a4be286c9dc93028303) (ReplayFast.packedGroup 6 0x49c405187d680af0824019931f16e202146c74033801608ac23384a2802b0054100402380ea038a00ac015013600ca00ac1bd0046028c00a931f019e015c9bd4033804600540518033030e49c41274033841e008c0ec82968047026c01181670776093c3ec81ed03d6156c95e80ac804700cc1048167077606f412080230d3100ce34080152b3a035200ac209002a059c1dd8241274e00540b3822b0b6208240829370802b005404d80330146059c3ec80770016119c0c34015877607ac0f6809b002a093c8ec816c802b07ac0d380ef0346036c29d80152c6103be2da81730349012e0258e4b09063ff2075c09b1919037e10580f681b31be475e40cf8ca605f40b387d2819b050c4c640bbaf8648da057c041052d02ae03a815c814f03a47e74029805213e2052c00103da00c49c1408d8136000464b8471237218bca008a1b015600ac1164081813600a414b406b81020016002807e808f0c6416781c280871c3406640259c9a120c0128ffe806f03ac0234025804a123c72640259aa60094052806b008601d41078197093a08940898037014e195434097f503c648acace821d020e07a44ff4043804a010c035ce031ba619546df4043814a00946a9806b09c63fc404a80af08d6023402191d1011e032c06b87ce815f354c04a91a509da13ac48784f9028e022c05740439aa602548d284ed09c6023402d91d923a23bf47b090431e6244647cf813b03aa010c19e964c816f07ac3e287cd040901ae03580a5092a4382035c0a5004a354c03580b7011a4744053406b814a009403580b7828e029a057d0431e62445c83691191ec202c48a3897680d716cc05280251aa601ac053c495221101ae8e8804700d502960128d531d123a8c65e8655014a117423080db001246e491584e30349029632a8cbd1aa6083c0cb849d044a00dc231821703a61cd44d540259aa612647448cbd09263a6c0128ea9032e0256436820f09c6470a012c4931d3632f46a98025203213a495e8e3d032e469472c84e3011e13e42ac8b711c621644041408f832e138c95e808d00e747640a0402589263a6c3b0819709263a6c65e8d53234a39640398549004a38c4045c20f09c61562039d1a51cb24764718854f0049014611280f3006e118c319862f06e6151a016c07f0003083c0008143000a07f41148100803b026c9a2400180a200043408072800305dc0a180f7014a27fc2c88597012a014401687c70f821f3404591cf1f6601cc00e808f0001022e0a180f7014a27fc04a808b01be03640b140a580a2050c002824301161f340574095890e12540528e44803b050c07b811d02f600640288005003a03f41528caf01ea2eb2028c14301ee0924028402d819e050c0028135014a00b4053824313fe02dc0eb8143012a3f8a05bc1431e89029e05280a702863fb2053c143014a123480340a5814a00b60168073828601ca016c02d04864cfa052c493090e3fbc12189ff014a121c0eb8f40814b121c7ef80958286091a047c08b0486050c00297bb2329022e0a1814c8037068c06d853b003501f6097808a8037006c0ae406d9a8612346a7401983360062031d04723ed01862768d07037500f603384ed02b100e6176897e8033006401c8111007900e601c801900aa119c1cb803b801601fa00cc01903664f7401d928d143500ee00c81b327ba01543fe81f301ae023c1a7803b019607ac4ff813d196500ee6a1848f193900663e68019143600a4bdb40198f8600643e487cd00aa1ff40f980d700c200ec9ee8035806a12642478fee80c31ab4056806306fe02545b8804b0ad63ff2025c499024d00ee0a080cb2b3a012c0f0837e8073050c03e803b041e02943fe8051014e05143e08581007100ee0c0805500fa02943fe959d00a2029c3e68651007603bc030403b80aa0014028835125ea1b3410781572b3a00ec4ff857b00ce036409b806d296a4a343ea407d814a01f405b40a582524c3203ec1ef047501b625c807c80c31b1c96284b28083068c06d810a8073001498f8227026900a606d81a4804719f411d8213041e018406b80410ffa015c01486830cfe001409881c306321f1c01180a501760014109823b0632008c05281c323060864051806d00aa03741718039019e03ecaee97ab292e573caaa8d8b07ca2bfc09c811913a104e64218845108e44e442c88b51ad25f6411e4039a30618d431795ab05924dc401c8b7100f6363a098c67d042608ec107806101ae01041a7406180ae00a400283190c5e19f4109820f02ba036c22e802900aa001402b81490a1206bc11d834f000a028c05297ab198255541fc80b480af00a433e862f0c6e00141008167077605240d78cc100ae083c1098509040e4a34052806080f70164512807a80af00a410083bb02ce330433e862f0c6e00141dd81ed277607ac0b38149041e084c2848207251a21fc02b40bb84de083c79981cb1afe1f1c9468563023e00b40b2825a80c35eac02bc18b023e523a020d345008e05743e681b280531d343a780f6802b07ec155400b80ae00a407b87fd0496068c071806100f6525c01780a7046e064c01d823f03460184005972301ee00cc05187c703360d6c06e8fb3002a3d5c8678041027100567d9835b167e0a6c00a40578496068c02c805d260e16c40ae80459a56061a014c24b0146068c03080450056)))) (q (q (ReplayFast.packedGroup 6 0x59c01180348053083c0b380aa8023059c00887b1049e09043e9820900861a64340820d016900460b381d302ce004406f80308023083c0008011005202140b38221002a032464b8d930312595c0d080fe8063059cbac820f0002004401480850422059c110803102962dc4366802d01ce263407680e503723fcc431885913ee2d8a018c20f002200a4042816704422dc4366802d022e06e40c88ebb03ae3b02016c001017500461078001010a105c0b38221002a24440088231029e111c07c817507ea07c405d80d88053000400a8063010a07041078015208e059c11081ad23c206740384021804207aa013ca8b08125b9c51c402599020bdc0c18c828047001c8e8886d0fb100460b380a8800f00b400380250095001e0118007007500260fb8061262d001e00080230146001c0048025032e004464b84710c5e4c0401a40118012008c05183b90766009401a800109d6138c0cb820f002a13b4105890f26fa13e4008802707a60f2c023805301721aa2013c0db0416172c3f0828103e50046000819709f24df4275801509da082c48785530aaa00440438245008e047ca8b8055004d004600a81c30052004401881028053000400a81c300523eb401889811ea20cf485640298002276c01c812280130004011890f004a00b450d8731007e071410480150766083c02f802900ea1274039803709f600240288ab50386603400880a113b500a60128023005a00a450d4073841e01d40e9849d25be367c10a87fd006e04b40f996bb00a1017e00080070119014600485c3288e0142004c00d0012115cbd1403f804600ee05f89fe805b028c01640378c160382011c0370046066c3e18167004a000406b87fd03e6119c01d809b08d611b427684eb003200d401f91c901960f4c0238dce807f5be403940238346008c0008467007600dc0cd800101ba0094c0d4037806e08040008037076200fc1db801508ce00ec01281d309da27fc488805f010603040bc4083923615d4935940903fe21b202fc00108ce00ec0128034806f074c01281a3006e017c0e5886c80bf08240e4891b0502002a01bc00108ce00ec01a4025804a08243e681d3251a005401b87c50772028c1408001041e12843fb87f301260f141e888e3038603c432b977900bd02061048280806f009405187cd0f96002c0ee821f03a647440874025806e00b43e689ff00de0094729407d81b6341c10640258f9a00b4123803700fa074c946802513fe01bc10781cb23a2165c1a784eb19021c1c727407d8f9a037a01bc7cd006d016e000898c806f033407b400b8002002c010807e8017002c24f829302fe06640e981468017020401b800b00b601f40868499090643f203ec09900fa07cc0cb808f012a4694045809f0932397475880831c65027e88d904501063d8a04cccc909323832047c197011e13e202dc081006e01f400580a50ade2dc40d19279276a0dfc02d80250132065c4364099814a15bc03e8099013d029675984992239027e04f84991d62397471980c701a1027e88d90451dfe3d8c14280d0810300dc03e81f3001605849908591039e2dc40868cc9011e1f3a01bc03708ce082c005856d01022dc201bc20b006e02045b887730255021600a89fe810304142c140378166020400480372371020604280b30102123c01b820b00162dc42b787731d6502160cb93428103082c005808116e215bc3b990f28103002c74681cf006f02dc4ff400b81023e740cb800b1f4202047ce8d2d1a5e123424084991f263e540d58e3e801702047ce8085268a3e4c10784751f2a00dc005931e810b02047ce8e3f1a5a34bc24784831f263e548e8814701b61c92040c50b01ed00de0a1807f1a5a34bc71f848f09323e4c7d0803702c227fa015c00d00560732030c06700c1014e9f082a4809b4bbc2b3404387e60edc20b83230f6205ac06981c72a1500c627e801d803a00041048031008600ac02980dc806300c4021c0a3000202749c1401d8086065c00e80810159010e051801d0186010c85180ad090200c423090950c5e0e5a021c043013a0292021c01d013e13ac27680c3003a027c1cb8667121e49c45b8802103be031402680bd010a1234021404da11242ac78b90af20a241f4854836b009a0ad412a887b10fa240c05840c584120152058c6470d3a23a43c786de80874224826908d212202c41b59145008623c48498e570032422a00ec01d16e2026c061c0e90015007600e8569263e028c04e80150b16030c842856b21221f043de8445043e39dc62c40c38ad24c7c23a8fce815b0484843409d83b60082042d077091a41f203bc20f03950126024802103d60ecc04d81e5041e0054104807704a646948ec93dd08c205c40fe8173036a009404e82e916e202e40628d8f054a047c48784ed09d6011a03bc02103d60ee40f28035069e1f343e580b7237206bc0e89772809301dc3fe81af03a6008402481c903d607948ec83b9006a0d3cbb991b880ef00840c0804903ca026c8ec810e80bb08245534057836e10da019c4d314ad0086121802100ba028c14c4021806600843e080568043008402bc58303f10086019809b041e1ff40f98243038a061c129845f234a11846c0865f16e2001c0ca80c31ece060405182e903ce056c1b0809d279e03140108124806703dc0cb803300ae083c0e58297030e) (q (ReplayFast.packedGroup 5 0x948ab8c30802b0004104805b08120bdc06d808900ea004c1f584d32d5622c442c967f17c64a440b440138112004a008c001000a022403a8049031a0044006401380262902008c05b000201240c6840905ee1f9c03a83eb09a65aac45791390029003602d82f70fce003401386bb2276015a006c01900b500260018b71000a036c044858b153d0016002809b037e003c008800916b2003400e8d5b00b5007663e801b80b65824555400d8412016c008809b001e00140048b59001a2a9c00cc4090065004e104805b14ee4a44553400d80b60824204848b09a62fea004c00f16b2460c0df8009001a2c2c02d82090812134c583400d80b60824b0088591162215c04b80071efa0554171800d10e25c04623400d80b608247be8c8e8013460c00381bf148200344ff8aab04122a9c02d800100de03bc17b81831512107c00483e72f5e2a048ab807f1939002600497d9031a0644457924916e24f6441e8323030900360df8aab041e0004104805b000e00840c680dd01de057400c80e3037e5b7c4318867227221a442c8847115e24ec5258a6700120f9c0098aa701d6007c02782f7153e09dc00684510122350c08d8d07053d0026104805b2dbe44e445797d905ee2a9a002c09b001e314402d82090022026c63b8007037e1aec17b80052306015c4579139001200840c6801595f25b7c63d400d80020fe413780210d820aa411c9383013a520c033834e8013082402d80010d7631dc17b8057116a211c003800f13fe01bc5968009005a01fc64e8e431ade08d2004c05b000227fc03783472c49001604d801117d2082402d8c7705de0ab400381bf001e00240a581b3000a005400e4005841e0824000805b000e06fc004814b036631dc17780ef01c605744ff9249000a0164031807903c202bc935802f02a204240368d07030d002663d8a97041231dc0078c5100b60fac0cf8064800b083c00089ff01de038c0d9924900b201e40068009000a029a008c02b0076000402d801101de07d406081a90036010401884e30f82012a015c20f0002016c008803b0136088c0ae803d005613d403c8059008900f6107805b0136038c00889ff00de088c07781f5000e07041a78e43007a32ca01dc05b002200ea01cc925045e13c4119400989da002201bc20900d100c603e96f88037006c0d4402b827e00aa014c2090d31005e0c08de6802b08240e14011802a005a007c007041e059c0e5820f000202140088167044200540148209006201340c292ef029e46440078773026500c60b3808503820054035402982ce00a401181870002083c1278167044200540148031009a4af492480848063) (ReplayFast.packedGroup 3 0x122c5fd40038412016c03a8c7701b6022462b8bef09162a72000c0090006001406d807518f600e400040098006001406d808900ea2d6402d82f70012000400d840716150006000818103920844011810f00f6002a004d18300720072001cb5900b6001403a82f7081200348c1800907d6134cb5588af116244d400889ff00065a445b893f12c6e2f32008c85901b601d43264009801a001406d8089153e165c00489fe801b00140448075002227fc00a800d031a29040c78191151204545b840158002082402d807513fe005420482f70fce036c2e685b70b6a02241f584d316225aac4588859040659fc0a8815302d2))) (q (ReplayFast.packedGroup 2 0x162c00140098012016c104808900ea31dc005800d01b6004402e96010026215c5b891350b22162c0af93f115b600dc4ff401380b6083c104807518ee16c4b0088572a7e2c1a008c209191d003602d820900ea31dc04482ad0916004c554400b84123192004c20918ca08248c18089154e016c104807518ee) (q (ReplayFast.packedGroup 1 0x1ff40e98007004600240c3400b802e07243fe81d3000e008c9388035001309040144005801e0202001c7fd00ed00060078005000200240e4821b16e2) (ReplayFast.packedGroup 0 0x21ff400280170006001c00487d680070014001800b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35548 : (runProg 6 (evenMask 217) (s35548,get4 s35548 0) p35548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h80 h84 h100 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have u36 := (R (R (R (R (R Z5380 u20 20) u62 62) u84 84) u100 100) u126 126)
  have good : Claims4 f s35548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3273,(R (R Z7458 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),(R (R Z4951 u20 20) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,Z5592,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6628,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3505,Z7639,(R (R Z193 u84 84) u100 100)⟩,⟨Z1108,(R (R Z5125 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5848 u62 62) u126 126),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2604 113),Z6836,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,Z3818,Z7790,Z353⟩,⟨Z1235,Z5297,Z1235,Z1235⟩,⟨(R u103 Z2025 103),Z6146,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2835,Z7027,Z2835,Z2835⟩⟩,⟨⟨Z506,(R (R Z4786 u20 20) u84 84),Z506,Z506⟩,⟨Z1395,Z5422,Z1395,Z1395⟩,⟨(R Z2238 u108 108),Z6408,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2982,Z7335,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R (R Z7486 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),Z5028,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6723,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z270,Z3582,Z7659,Z270⟩,⟨Z1142,Z5177,Z1142,Z1142⟩,⟨(R u109 Z1906 109),Z5974,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6862,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z385,Z3853,Z385,Z385⟩,⟨(R u29 Z1261 29),(R (R Z5327 u20 20) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2058 103),Z6240,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2859,Z7129,Z2859,Z2859⟩⟩,⟨⟨Z544,Z4814,Z544,Z544⟩,⟨Z1425,Z5455,Z1425,Z1425⟩,⟨(R u45 Z2300 45),Z6456,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3026 124),Z7387,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨Z88,Z3390,Z7538,Z88⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5071 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1650,Z5694,Z1650,Z1650⟩,⟨(R u49 Z2524 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z293,Z3647,Z7696,Z293⟩,⟨Z1178,Z5208,Z1178,Z1178⟩,⟨Z1957,Z6016,Z1957,Z1957⟩,⟨Z2773,Z6921,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),Z4733,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,(R (R Z5351 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,(R (R Z7192 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z563,Z4855,Z563,Z563⟩,⟨(R u29 Z1474 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3083 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7600,(R u65 Z126 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5095,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1761 u97 97) u100 100),Z5742,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u113 Z2557 113),Z6817,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,Z3762,Z7743,Z329⟩,⟨Z1200,Z5243,Z1200,Z1200⟩,⟨Z1976,Z6072,Z1976,Z1976⟩,⟨Z2815,Z6972,Z2815,Z2815⟩⟩,⟨⟨Z486,Z4759,Z486,Z486⟩,⟨Z1360,(R (R Z5386 u20 20) u84 84),Z1360,Z1360⟩,⟨(R Z2185 u108 108),(R (R Z6348 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2895 49),Z7278,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z605,Z4914,Z605,Z605⟩,⟨(R u93 Z1498 93),Z5541,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6578,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7435 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3295 124),(R (R Z7463 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z714,Z4972,Z714,Z714⟩,⟨(R u29 Z1557 29),Z5601,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z6664,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3531,Z7646,(R u65 Z226 65)⟩,⟨Z1119,(R (R Z5136 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u36 Z1830 36),(R (R Z5862 u62 62) u126 126),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2615 113),Z6843,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z359,Z3825,Z7803,Z359⟩,⟨Z1242,Z5309,Z1242,Z1242⟩,⟨(R u103 Z2029 103),(R (R Z6176 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2843,(R (R Z7081 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z510,(R (R Z4792 u20 20) u84 84),Z510,Z510⟩,⟨Z1402,(R (R Z5429 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u44 Z2243 44),Z6416,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2992,Z7345,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,Z7502,(R u1 Z45 1)⟩,⟨Z883,(R (R Z5052 u62 62) u126 126),Z883,Z883⟩,⟨(R u93 Z1595 93),Z5656,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),Z6740,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z281,Z3594,Z7673,Z281⟩,⟨Z1146,Z5189,Z1146,Z1146⟩,⟨Z1928,Z5984,Z1928,Z1928⟩,⟨(R u113 Z2720 113),Z6875,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,Z3861,Z395,Z395⟩,⟨(R u93 Z1292 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2065 103),Z6262,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2866,Z7146,Z2866,Z2866⟩⟩,⟨⟨Z548,(R (R Z4824 u62 62) u126 126),Z548,Z548⟩,⟨Z1440,(R (R Z5462 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2307 45),Z6470,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3031 124),Z7394,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3401,Z7560,(R u1 Z92 1)⟩,⟨(R Z934 u81 81),(R (R Z5075 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1656 u80 80),(R (R Z5707 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2529 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z297,Z3672,Z7702,Z297⟩,⟨Z1182,Z5213,Z1182,Z1182⟩,⟨Z1964,Z6026,Z1964,Z1964⟩,⟨(R Z2782 u126 126),(R (R Z6935 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z455,Z4739,Z455,Z455⟩,⟨Z1344,(R (R Z5358 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2136,(R (R Z6316 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2882,(R (R Z7197 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z568,Z4872,Z568,Z568⟩,⟨(R u93 Z1486 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6536,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3091 124),(R (R Z7422 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z7609,(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z5101,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5752 u62 62) u126 126),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2576 49),Z6821,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3767,Z7760,(R u103 Z333 103)⟩,⟨Z1205,Z5257,Z1205,Z1205⟩,⟨(R u103 Z2008 103),Z6088,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2819 103),Z6982,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z492,(R (R Z4768 u20 20) u84 84),Z492,Z492⟩,⟨Z1368,(R (R Z5398 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z615 u108 108),Z4922,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6588,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3216,(R (R Z7443 u16 16) u80 80),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3307 124),(R (R Z7474 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4990,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),Z5618,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2459 u16 16),Z6680,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z247,Z3540,Z7650,Z247⟩,⟨Z1127,Z5147,Z1127,Z1127⟩,⟨(R u36 Z1834 36),Z5954,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2628,Z6850,Z2628,Z2628⟩⟩,⟨⟨Z366,Z3830,Z7811,Z366⟩,⟨(R Z1249 u84 84),(R (R Z5315 u20 20) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u36 Z2043 36),Z6196,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2847,Z7107,Z2847,Z2847⟩⟩,⟨⟨Z519,Z4799,Z519,Z519⟩,⟨Z1408,Z5436,Z1408,Z1408⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6428,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3012,Z7357,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7512,(R u65 Z65 65)⟩,⟨(R (R Z905 u17 17) u20 20),Z5059,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1627 u16 16),Z5673,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),Z6759,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z285,Z3615,Z7679,Z285⟩,⟨Z1155,(R (R Z5195 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1940,Z5994,Z1940,Z1940⟩,⟨Z2757,Z6882,Z2757,Z2757⟩⟩,⟨⟨Z402,Z3880,Z402,Z402⟩,⟨Z1307,(R (R Z5339 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2072,(R (R Z6294 u16 16) u80 80),Z2072,Z2072⟩,⟨Z2870,Z7158,Z2870,Z2870⟩⟩,⟨⟨Z555,Z4837,Z555,Z555⟩,⟨(R u124 Z1446 124),(R (R Z5479 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2314 109),Z6484,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3035 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3422,Z7572,(R u1 Z102 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5082 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u36 Z1723 36),(R (R Z5723 u62 62) u126 126),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2549 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z302,Z3729,Z7711,Z302⟩,⟨Z1190,Z5221,Z1190,Z1190⟩,⟨Z1968,Z6052,Z1968,Z1968⟩,⟨(R Z2786 u126 126),(R (R Z6940 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z471,Z4745,Z471,Z471⟩,⟨Z1350,(R (R Z5366 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2156,(R (R Z6328 u16 16) u80 80),Z2156,Z2156⟩,⟨Z2886,Z7232,Z2886,Z2886⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4887 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1490 93),Z5526,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6548,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3100 124),(R (R Z7426 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3491,Z7624,(R Z162 u20 20)⟩,⟨(R u93 Z1076 93),Z5108,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5803,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2586 49),Z6826,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z340,Z3793,Z7767,Z340⟩,⟨Z1215,(R (R Z5266 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u103 Z2013 103),Z6118,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2823 103),Z6991,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z498,Z4772,Z498,Z498⟩,⟨Z1375,(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),Z1375,Z1375⟩,⟨Z2205,Z6378,Z2205,Z2205⟩,⟨Z2966,(R (R Z7301 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4937 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z6608,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,(R (R Z7448 u16 16) u80 80),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3318,(R (R Z7481 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z5006,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6713,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z263,Z3547,Z7655,Z263⟩,⟨Z1134,Z5164,Z1134,Z1134⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5964,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6857,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z378 u16 16),Z3847,Z7834,(R Z378 u16 16)⟩,⟨(R Z1253 u84 84),(R (R Z5321 u20 20) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u36 Z2047 36),Z6212,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2853,Z7113,Z2853,Z2853⟩⟩,⟨⟨Z539,Z4806,Z539,Z539⟩,⟨Z1413,Z5443,Z1413,Z1413⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6440,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R Z3021 u60 60),Z7372,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,Z7526,(R u65 Z69 65)⟩,⟨Z926,Z5064,Z926,Z926⟩,⟨(R Z1631 u16 16),Z5687,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2515 113),Z6768,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z289,Z3619,Z7689,Z289⟩,⟨Z1170,(R (R Z5203 u20 20) u84 84),Z1170,Z1170⟩,⟨Z1950,Z6006,Z1950,Z1950⟩,⟨Z2763,Z6893,Z2763,Z2763⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨Z1322,(R (R Z5346 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R (R Z6301 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2874,Z7177,Z2874,Z2874⟩⟩,⟨⟨Z559,Z4843,Z559,Z559⟩,⟨(R u124 Z1455 124),(R (R Z5492 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2318 109),Z6502,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R (R Z7409 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,Z7589,(R u65 Z116 65)⟩,⟨Z980,(R (R Z5087 u20 20) u84 84),Z980,Z980⟩,⟨Z1757,(R (R Z5736 u62 62) u126 126),Z1757,Z1757⟩,⟨(R u113 Z2553 113),Z6801,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z3756,Z7729,Z308⟩,⟨Z1196,Z5231,Z1196,Z1196⟩,⟨Z1972,Z6064,Z1972,Z1972⟩,⟨Z2805,(R (R Z6945 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z478,(R (R Z4752 u20 20) u84 84),Z478,Z478⟩,⟨Z1356,(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),Z1356,Z1356⟩,⟨Z2180,(R (R Z6342 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2890,Z7243,Z2890,Z2890⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4896 u62 62) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1494 93),Z5533,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6560,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7431 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3498,Z7634,(R Z189 u100 100)⟩,⟨(R Z1091 u81 81),Z5114,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u36 Z1822 36),Z5813,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2590 49),Z6830,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3813,Z7775,(R u103 Z344 103)⟩,⟨(R Z1224 u20 20),(R (R Z5283 u62 62) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2021 103),Z6134,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),Z7010,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z502,(R (R Z4782 u62 62) u126 126),Z502,Z502⟩,⟨Z1383,(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),Z1383,Z1383⟩,⟨Z2232,Z6392,Z2232,Z2232⟩,⟨(R Z2971 u62 62),Z7308,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4943 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6618,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3261,(R (R Z7452 u16 16) u80 80),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3274,(R (R Z7459 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z694 u16 16),Z4953,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6656,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z194,Z3506,Z7642,Z194⟩,⟨Z1111,Z5129,Z1111,Z1111⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5852 u62 62) u126 126),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2605 113),Z6838,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,Z3821,Z7793,Z354⟩,⟨Z1236,(R (R Z5301 u62 62) u126 126),Z1236,Z1236⟩,⟨(R u103 Z2026 103),Z6148,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2840,(R (R Z7070 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z507,(R (R Z4787 u20 20) u84 84),Z507,Z507⟩,⟨Z1396,Z5424,Z1396,Z1396⟩,⟨(R Z2239 u108 108),Z6410,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2986 124),Z7338,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R (R Z7487 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),(R (R Z5040 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2491 49),Z6730,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z275,Z3585,Z7661,Z275⟩,⟨Z1143,(R (R Z5181 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5976,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨(R u93 Z1281 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2059 103),Z6248,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2860,Z7136,Z2860,Z2860⟩⟩,⟨⟨Z545,Z4815,Z545,Z545⟩,⟨(R (R Z1437 u20 20) u60 60),Z5457,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2303 45),Z6460,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3028 124),Z7388,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3392,Z7552,(R u1 Z89 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z5072,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1653 u80 80),(R (R Z5696 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z294,Z3651,Z7697,Z294⟩,⟨Z1179,Z5209,Z1179,Z1179⟩,⟨Z1961,Z6020,Z1961,Z1961⟩,⟨Z2776,Z6927,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),Z4734,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,(R (R Z5352 u20 20) u84 84),Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,(R (R Z7193 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z564,(R (R Z4857 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1483 29),Z5505,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3085 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z7604,(R u65 Z127 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5096,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5745 u62 62) u126 126),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2558 113),Z6818,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3763,Z7745,(R u103 Z330 103)⟩,⟨Z1201,(R (R Z5245 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u103 Z2004 103),Z6078,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2816 103),Z6974,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z488,Z4761,Z488,Z488⟩,⟨Z1362,(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),Z1362,Z1362⟩,⟨(R Z2186 u108 108),Z6352,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2921 113),Z7282,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4919 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z5552,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6580,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7436 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3296 124),(R (R Z7464 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z715,Z4975,Z715,Z715⟩,⟨(R u29 Z1564 29),Z5602,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2440 44),Z6668,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,Z7647,(R u65 Z227 65)⟩,⟨Z1122,Z5139,Z1122,Z1122⟩,⟨(R u36 Z1831 36),(R (R Z5864 u62 62) u126 126),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2616 113),Z6845,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z3826,Z7804,Z360⟩,⟨Z1243,(R (R Z5312 u62 62) u126 126),Z1243,Z1243⟩,⟨Z2030,Z6180,Z2030,Z2030⟩,⟨Z2844,Z7095,Z2844,Z2844⟩⟩,⟨⟨Z511,(R (R Z4795 u20 20) u84 84),Z511,Z511⟩,⟨Z1403,Z5430,Z1403,Z1403⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6418,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R Z2997 u126 126),Z7348,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7503,(R u65 Z62 65)⟩,⟨Z900,(R (R Z5056 u62 62) u126 126),Z900,Z900⟩,⟨Z1604,Z5657,Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z6747,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z282,Z3595,Z7674,Z282⟩,⟨Z1147,(R (R Z5192 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1934,Z5988,Z1934,Z1934⟩,⟨Z2731,Z6877,Z2731,Z2731⟩⟩,⟨⟨Z398,Z3866,Z398,Z398⟩,⟨(R u93 Z1293 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2066 103),Z6276,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2867,Z7149,Z2867,Z2867⟩⟩,⟨⟨Z550,Z4829,Z550,Z550⟩,⟨Z1442,Z5463,Z1442,Z1442⟩,⟨(R u45 Z2309 45),Z6472,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3032 124),Z7396,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3412,Z7563,(R u1 Z99 1)⟩,⟨Z936,(R (R Z5076 u20 20) u84 84),Z936,Z936⟩,⟨(R Z1657 u80 80),Z5718,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z298,Z3677,Z7704,Z298⟩,⟨Z1183,Z5215,Z1183,Z1183⟩,⟨Z1965,Z6028,Z1965,Z1965⟩,⟨Z2783,(R (R Z6936 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z459,Z4740,Z459,Z459⟩,⟨Z1345,(R (R Z5359 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u44 Z2150 44),(R (R Z6318 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2883,(R (R Z7199 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4874 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1487 93),Z5521,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6538,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3093 124),(R (R Z7423 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z139,Z3467,Z7611,Z139⟩,⟨(R u29 Z1050 29),Z5103,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1808 103),Z5796,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),Z6823,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z334,Z3769,Z7762,Z334⟩,⟨Z1209,Z5259,Z1209,Z1209⟩,⟨(R u103 Z2009 103),Z6096,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2820,Z6984,Z2820,Z2820⟩⟩,⟨⟨Z495,Z4769,Z495,Z495⟩,⟨Z1369,(R (R Z5399 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u44 Z2197 44),Z6364,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2939 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4926,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5558,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6592,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3233,(R (R Z7444 u16 16) u80 80),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3308 124),(R (R Z7477 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z721 u80 80),(R (R Z5000 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1568 29),Z5621,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2469,Z6692,Z2469,Z2469⟩⟩,⟨⟨Z255,Z3542,Z7651,Z255⟩,⟨Z1131,Z5158,Z1131,Z1131⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5956,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6851,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z369,Z3842,Z7814,Z369⟩,⟨(R Z1250 u84 84),(R (R Z5316 u20 20) u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2044,Z6200,Z2044,Z2044⟩,⟨Z2849,Z7108,Z2849,Z2849⟩⟩,⟨⟨Z524,Z4800,Z524,Z524⟩,⟨Z1409,Z5437,Z1409,Z1409⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6432,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3017,Z7361,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,Z7519,(R u65 Z66 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z5060,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1628,Z5676,Z1628,Z1628⟩,⟨(R u113 Z2508 113),Z6763,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z286,Z3616,Z7684,Z286⟩,⟨Z1158,(R (R Z5196 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1943,Z5996,Z1943,Z1943⟩,⟨(R Z2758 u62 62),Z6883,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z403 u80 80),Z3881,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1315,(R (R Z5340 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2076,(R (R Z6296 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2871,Z7163,Z2871,Z2871⟩⟩,⟨⟨Z556,Z4838,Z556,Z556⟩,⟨(R u124 Z1449 124),Z5480,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2315 109),Z6488,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,(R (R Z7403 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3427,Z7573,(R u1 Z103 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5083 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1737 u33 33),Z5724,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2550 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z303,Z3733,Z7723,Z303⟩,⟨Z1192,Z5223,Z1192,Z1192⟩,⟨Z1969,Z6056,Z1969,Z1969⟩,⟨Z2787,(R (R Z6941 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z472,(R (R Z4749 u62 62) u126 126),Z472,Z472⟩,⟨Z1353,(R (R Z5367 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2170,(R (R Z6330 u16 16) u80 80),Z2170,Z2170⟩,⟨Z2887,Z7237,Z2887,Z2887⟩⟩,⟨⟨Z579,Z4888,Z579,Z579⟩,⟨(R u93 Z1491 93),Z5528,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6552,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7428 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z172,Z3493,Z7626,Z172⟩,⟨(R u93 Z1077 93),Z5109,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u36 Z1819 36),(R (R Z5805 u62 62) u126 126),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2587 49),Z6827,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3794,Z7768,(R u103 Z341 103)⟩,⟨Z1216,Z5267,Z1216,Z1216⟩,⟨(R u103 Z2015 103),Z6128,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),Z6992,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z499,Z4773,Z499,Z499⟩,⟨Z1376,(R (R Z5407 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2229,Z6380,Z2229,Z2229⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7304 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4938 u20 20) u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),Z5571,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6612,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3258,(R (R Z7449 u16 16) u80 80),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3321,(R (R Z7482 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),(R (R Z5010 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5639,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6716 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z264,Z3564,Z7656,Z264⟩,⟨Z1135,Z5172,Z1135,Z1135⟩,⟨(R (R Z1894 u33 33) u39 39),Z5968,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2681,Z6858,Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),Z3849,Z7841,(R Z379 u16 16)⟩,⟨Z1254,(R (R Z5323 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u36 Z2048 36),Z6224,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2854,Z7117,Z2854,Z2854⟩⟩,⟨⟨Z541,Z4809,Z541,Z541⟩,⟨Z1414,Z5447,Z1414,Z1414⟩,⟨(R (R u44 Z2265 44) u60 60),Z6444,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R Z3022 u60 60),Z7374,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,Z7527,(R u65 Z70 65)⟩,⟨Z927,Z5066,Z927,Z927⟩,⟨(R Z1632 u16 16),Z5689,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6771,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z290,Z3620,Z7692,Z290⟩,⟨Z1172,(R (R Z5204 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨Z2764,Z6901,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R (R Z5347 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2875,Z7183,Z2875,Z2875⟩⟩,⟨⟨Z560,(R (R Z4847 u62 62) u126 126),Z560,Z560⟩,⟨(R u124 Z1458 124),Z5493,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2319 109),Z6504,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3079 124),(R (R Z7410 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,Z7592,(R u65 Z117 65)⟩,⟨Z981,Z5088,Z981,Z981⟩,⟨Z1758,Z5737,Z1758,Z1758⟩,⟨(R u113 Z2554 113),Z6802,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z317,Z3758,Z7736,Z317⟩,⟨Z1197,(R (R Z5233 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1973,Z6066,Z1973,Z1973⟩,⟨(R Z2808 u39 39),Z6959,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z479,Z4753,Z479,Z479⟩,⟨Z1357,(R (R Z5372 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2182,(R (R Z6344 u16 16) u80 80),Z2182,Z2182⟩,⟨Z2891,Z7256,Z2891,Z2891⟩⟩,⟨⟨Z593,(R (R Z4899 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1495 93),Z5535,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6564,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7432 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3500,Z7635,(R (R Z190 u84 84) u100 100)⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5816 u62 62) u126 126),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2591 49),Z6831,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3814,Z7782,(R u103 Z345 103)⟩,⟨Z1229,Z5284,Z1229,Z1229⟩,⟨(R u103 Z2022 103),Z6136,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z7015,Z2831,Z2831⟩⟩,⟨⟨Z503,Z4783,Z503,Z503⟩,⟨Z1388,(R (R Z5414 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2235,Z6396,Z2235,Z2235⟩,⟨(R (R Z2972 u60 60) u62 62),Z7315,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4945 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6620,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3263,(R (R Z7453 u16 16) u80 80),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3284,(R (R Z7460 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z695 u16 16),Z4959,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z5597,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6658,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3527,Z7643,(R u1 Z195 1)⟩,⟨Z1114,Z5131,Z1114,Z1114⟩,⟨(R u36 Z1828 36),(R (R Z5858 u62 62) u126 126),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,Z3823,Z7795,Z356⟩,⟨Z1237,Z5302,Z1237,Z1237⟩,⟨(R u103 Z2027 103),Z6154,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2841,(R (R Z7074 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z508,(R (R Z4788 u20 20) u84 84),Z508,Z508⟩,⟨Z1400,Z5425,Z1400,Z1400⟩,⟨(R Z2240 u108 108),Z6412,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2987 124),Z7340,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R (R Z7488 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),Z5041,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z5649,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z276,Z3589,Z7665,Z276⟩,⟨Z1144,Z5182,Z1144,Z1144⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5980,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),Z6870,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z391,Z3855,Z391,Z391⟩,⟨(R u93 Z1286 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2060 103),Z6252,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2864,Z7137,Z2864,Z2864⟩⟩,⟨⟨Z546,Z4819,Z546,Z546⟩,⟨(R (R Z1438 u20 20) u60 60),Z5458,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2304 45),Z6462,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3029 124),Z7389,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3393,Z7556,(R u1 Z90 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5073 u20 20) u84 84),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1654,Z5697,Z1654,Z1654⟩,⟨(R u49 Z2527 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z295,Z3665,Z7699,Z295⟩,⟨Z1180,Z5210,Z1180,Z1180⟩,⟨Z1962,Z6022,Z1962,Z1962⟩,⟨Z2779,(R (R Z6932 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4735 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,(R (R Z5354 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u109 Z2128 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2880,(R (R Z7194 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z565,Z4858,Z565,Z565⟩,⟨(R u93 Z1484 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6528,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3087 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,Z7606,(R u65 Z128 65)⟩,⟨(R Z988 u81 81),Z5098,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1763 u97 97),(R (R Z5748 u62 62) u126 126),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2574,Z6819,Z2574,Z2574⟩⟩,⟨⟨Z331,Z3764,Z7747,Z331⟩,⟨Z1203,Z5249,Z1203,Z1203⟩,⟨(R u103 Z2006 103),Z6080,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2817,Z6976,Z2817,Z2817⟩⟩,⟨⟨Z489,(R (R Z4766 u62 62) u126 126),Z489,Z489⟩,⟨Z1363,(R (R Z5389 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2187,Z6356,Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z7291,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4920,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,Z5553,Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z6584,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7438 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3297 124),(R (R Z7466 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z718 u80 80),(R (R Z4977 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u44 Z2447 44),Z6670,(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3534,Z7648,(R u65 Z232 65)⟩,⟨Z1124,Z5141,Z1124,Z1124⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5868 u62 62) u126 126),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2617 113),Z6847,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z363,Z3827,Z7807,Z363⟩,⟨Z1247,(R (R Z5313 u20 20) u84 84),Z1247,Z1247⟩,⟨(R u36 Z2041 36),Z6184,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2845,Z7099,Z2845,Z2845⟩⟩,⟨⟨Z512,(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),Z512,Z512⟩,⟨Z1406,Z5432,Z1406,Z1406⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6420,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z2999,Z7352,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z7507,(R u65 Z63 65)⟩,⟨Z901,(R (R Z5057 u20 20) u84 84),Z901,Z901⟩,⟨Z1606,(R (R Z5661 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6748,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z283,Z3613,Z7675,Z283⟩,⟨Z1148,(R (R Z5193 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1936,Z5990,Z1936,Z1936⟩,⟨Z2734,Z6878,Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z3868,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1299 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,Z6290,Z2070,Z2070⟩,⟨Z2868,Z7150,Z2868,Z2868⟩⟩,⟨⟨Z551,Z4834,Z551,Z551⟩,⟨(R u124 Z1443 124),Z5474,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2312 45),Z6476,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3033 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3413,Z7568,(R u1 Z100 1)⟩,⟨Z954,(R (R Z5079 u20 20) u84 84),Z954,Z954⟩,⟨(R Z1658 u80 80),Z5719,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z299,Z3679,Z7707,Z299⟩,⟨Z1184,Z5218,Z1184,Z1184⟩,⟨Z1966,(R (R Z6042 u16 16) u80 80),Z1966,Z1966⟩,⟨(R Z2784 u126 126),(R (R Z6937 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z465,Z4742,Z465,Z465⟩,⟨Z1347,(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),Z1347,Z1347⟩,⟨(R u44 Z2151 44),(R (R Z6320 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2884,(R (R Z7200 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z573,Z4875,Z573,Z573⟩,⟨(R u93 Z1488 93),Z5523,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6540,Z2329,Z2329⟩,⟨(R u124 Z3096 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z141,Z3488,Z7618,Z141⟩,⟨(R u29 Z1051 29),Z5104,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1809 103),(R (R Z5800 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),Z6824,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3773,Z7763,(R u103 Z335 103)⟩,⟨Z1210,Z5261,Z1210,Z1210⟩,⟨(R u103 Z2010 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2821 103),Z6987,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z496,Z4770,Z496,Z496⟩,⟨Z1370,(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),Z1370,Z1370⟩,⟨(R u44 Z2198 44),Z6366,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2942,(R (R Z7298 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4928,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z5566,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6596,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3234,(R (R Z7445 u16 16) u80 80),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u124 Z3309 124),(R (R Z7478 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z722,Z5001,Z722,Z722⟩,⟨(R u29 Z1569 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2475,Z6696,Z2475,Z2475⟩⟩,⟨⟨Z261,Z3545,Z7652,Z261⟩,⟨Z1132,Z5161,Z1132,Z1132⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5958,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u124 Z2659 124),Z6853,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z372,Z3843,Z7816,Z372⟩,⟨Z1251,(R (R Z5318 u20 20) u84 84),Z1251,Z1251⟩,⟨Z2045,Z6202,Z2045,Z2045⟩,⟨Z2850,Z7110,Z2850,Z2850⟩⟩,⟨⟨Z531,Z4802,Z531,Z531⟩,⟨Z1410,Z5439,Z1410,Z1410⟩,⟨(R u44 Z2255 44),Z6434,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3018,Z7369,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,Z7521,(R u65 Z67 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z5061,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1629 u16 16),(R (R Z5678 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2511 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z287,Z3617,Z7686,Z287⟩,⟨Z1167,(R (R Z5197 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1947,Z5998,Z1947,Z1947⟩,⟨(R Z2759 u62 62),(R (R Z6886 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z404 u80 80),Z3882,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1316,(R (R Z5343 u20 20) u84 84),Z1316,Z1316⟩,⟨(R Z2082 u100 100),(R (R Z6298 u16 16) u80 80),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2872,Z7169,Z2872,Z2872⟩⟩,⟨⟨Z557,Z4840,Z557,Z557⟩,⟨Z1451,Z5488,Z1451,Z1451⟩,⟨(R u109 Z2316 109),Z6496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R (R Z7405 u16 16) u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3430,Z7574,(R u1 Z104 1)⟩,⟨(R Z962 u17 17),(R (R Z5084 u20 20) u84 84),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6796,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z305,Z3735,Z7724,Z305⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨Z1970,Z6060,Z1970,Z1970⟩,⟨Z2789,(R (R Z6943 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨Z475,Z4750,Z475,Z475⟩,⟨Z1354,(R (R Z5368 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2171,(R (R Z6334 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2888,Z7238,Z2888,Z2888⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4892 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1492 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6554,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7429 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z178,Z3495,Z7629,Z178⟩,⟨(R u93 Z1082 93),Z5111,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5809 u62 62) u126 126),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2588 49),Z6828,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3797,Z7770,(R u103 Z342 103)⟩,⟨Z1217,Z5278,Z1217,Z1217⟩,⟨(R u103 Z2016 103),Z6130,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,Z6996,Z2828,Z2828⟩⟩,⟨⟨Z500,Z4777,Z500,Z500⟩,⟨Z1380,(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),Z1380,Z1380⟩,⟨Z2230,Z6384,Z2230,Z2230⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7305 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4939 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5573,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6614,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3259,(R (R Z7450 u16 16) u80 80),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3323,(R (R Z7484 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z5022,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6719,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z267,Z3575,Z7657,Z267⟩,⟨Z1136,Z5174,Z1136,Z1136⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5970 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),Z6859,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z3850,Z7842,Z380⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u36 Z2049 36),Z6228,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2855,Z7120,Z2855,Z2855⟩⟩,⟨⟨Z542,(R (R Z4811 u62 62) u126 126),Z542,Z542⟩,⟨Z1416,Z5448,Z1416,Z1416⟩,⟨(R u45 Z2297 45),Z6452,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),Z7376,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,Z7530,(R u65 Z71 65)⟩,⟨Z928,Z5067,Z928,Z928⟩,⟨Z1637,(R (R Z5691 u62 62) u126 126),Z1637,Z1637⟩,⟨Z2522,Z6774,Z2522,Z2522⟩⟩,⟨⟨Z291,Z3635,Z7693,Z291⟩,⟨Z1175,(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),Z1175,Z1175⟩,⟨Z1954,Z6012,Z1954,Z1954⟩,⟨Z2770,(R (R Z6902 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z429,Z3886,Z429,Z429⟩,⟨Z1327,(R (R Z5348 u20 20) u84 84),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R (R Z6303 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2876,Z7187,Z2876,Z2876⟩⟩,⟨⟨Z561,Z4850,Z561,Z561⟩,⟨(R Z1460 u84 84),(R (R Z5497 u62 62) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2320 109),Z6512,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3080 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,Z7593,(R u65 Z118 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5089,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1759 u97 97) u100 100),Z5739,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u113 Z2555 113),Z6805,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3759,Z7738,(R Z323 u39 39)⟩,⟨Z1198,Z5234,Z1198,Z1198⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨(R Z2810 u39 39),Z6960,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z481,Z4755,Z481,Z481⟩,⟨Z1358,(R (R Z5383 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2183 u108 108),(R (R Z6346 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2892,Z7264,Z2892,Z2892⟩⟩,⟨⟨Z594,(R (R Z4903 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1496 93),Z5538,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6570,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7433 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3501,Z7637,(R (R Z191 u84 84) u100 100)⟩,⟨Z1098,Z5120,Z1098,Z1098⟩,⟨(R u36 Z1824 36),(R (R Z5841 u62 62) u126 126),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2602 113),Z6834,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3816,Z7786,(R u103 Z346 103)⟩,⟨Z1230,Z5294,Z1230,Z1230⟩,⟨(R u103 Z2023 103),Z6138,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2832 103),Z7022,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z504,(R (R Z4784 u20 20) u84 84),Z504,Z504⟩,⟨Z1389,(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),Z1389,Z1389⟩,⟨(R Z2236 u108 108),Z6398,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2975 124),Z7319,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z671,(R (R Z4946 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1534 93),Z5583,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6624,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3264,(R (R Z7455 u16 16) u80 80),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z3285 u60 60) u62 62),(R (R Z7462 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z696,(R (R Z4964 u62 62) u126 126),Z696,Z696⟩,⟨(R u29 Z1556 29),Z5599,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z6660,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3528,Z7644,(R u65 Z221 65)⟩,⟨Z1116,Z5132,Z1116,Z1116⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5859,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2614 113),Z6842,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z3824,Z7796,Z357⟩,⟨Z1241,(R (R Z5308 u62 62) u126 126),Z1241,Z1241⟩,⟨(R u103 Z2028 103),Z6156,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2842,(R (R Z7080 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z509,(R (R Z4790 u20 20) u84 84),Z509,Z509⟩,⟨Z1401,Z5427,Z1401,Z1401⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R u124 Z2988 124),Z7342,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z7496,(R u1 Z44 1)⟩,⟨Z776,(R (R Z5045 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1594 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2495 49),Z6736,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z277,Z3591,Z7666,Z277⟩,⟨Z1145,(R (R Z5188 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1924,Z5982,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6873,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z3857,Z392,Z392⟩,⟨(R u93 Z1287 93),(R (R Z5333 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2064 103),Z6260,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2865,Z7144,Z2865,Z2865⟩⟩,⟨⟨Z547,Z4822,Z547,Z547⟩,⟨(R (R Z1439 u20 20) u60 60),Z5460,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2305 45),Z6464,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3030 124),Z7391,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,Z7557,(R u1 Z91 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5074 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1655 u80 80),(R (R Z5703 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z296,Z3668,Z7700,Z296⟩,⟨Z1181,Z5211,Z1181,Z1181⟩,⟨Z1963,Z6024,Z1963,Z1963⟩,⟨(R Z2781 u126 126),(R (R Z6934 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4738,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5357 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2133 u97 97),(R (R Z6314 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2881,(R (R Z7196 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z567,Z4869,Z567,Z567⟩,⟨(R u93 Z1485 93),Z5517,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6534,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3089 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,Z7607,(R u65 Z129 65)⟩,⟨Z1042,(R (R Z5100 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1765,Z5749,Z1765,Z1765⟩,⟨Z2575,Z6820,Z2575,Z2575⟩⟩,⟨⟨Z332,Z3765,Z7758,Z332⟩,⟨Z1204,(R (R Z5256 u62 62) u126 126),Z1204,Z1204⟩,⟨(R u103 Z2007 103),Z6084,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2818,Z6981,Z2818,Z2818⟩⟩,⟨⟨Z491,Z4767,Z491,Z491⟩,⟨Z1364,(R (R Z5397 u20 20) u84 84),Z1364,Z1364⟩,⟨(R Z2188 u108 108),Z6360,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4921 u20 20) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5555,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u126 126),Z6586,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3211,(R (R Z7442 u16 16) u80 80),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3299,(R (R Z7467 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),(R (R Z4989 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1566 29),Z5607,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 Z2452 44),Z6676,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z244,Z3536,Z7649,Z244⟩,⟨Z1125,(R (R Z5146 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5871 u62 62) u126 126),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2626,Z6848,Z2626,Z2626⟩⟩,⟨⟨Z365,Z3829,Z7809,Z365⟩,⟨(R Z1248 u84 84),(R (R Z5314 u20 20) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u36 Z2042 36),Z6192,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2846,Z7106,Z2846,Z2846⟩⟩,⟨⟨Z518,(R (R Z4798 u20 20) u84 84),Z518,Z518⟩,⟨Z1407,Z5434,Z1407,Z1407⟩,⟨(R u44 Z2249 44),Z6426,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3011,Z7354,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7511,(R u65 Z64 65)⟩,⟨(R (R Z904 u17 17) u20 20),Z5058,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1624,Z5662,Z1624,Z1624⟩,⟨(R u113 Z2506 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z284,Z3614,Z7676,Z284⟩,⟨Z1154,(R (R Z5194 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1937,Z5992,Z1937,Z1937⟩,⟨Z2750,Z6880,Z2750,Z2750⟩⟩,⟨⟨(R Z401 u80 80),Z3875,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1304 u81 81),(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2071,Z6292,Z2071,Z2071⟩,⟨Z2869,Z7151,Z2869,Z2869⟩⟩,⟨⟨Z554,(R (R Z4836 u62 62) u126 126),Z554,Z554⟩,⟨Z1445,Z5477,Z1445,Z1445⟩,⟨(R u109 Z2313 109),Z6480,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3034 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,Z7570,(R u1 Z101 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5081 u20 20) u84 84),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1712,Z5721,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3726,Z7709,Z300⟩,⟨Z1186,(R (R Z5220 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1967,Z6048,Z1967,Z1967⟩,⟨(R Z2785 u126 126),(R (R Z6938 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z466,Z4744,Z466,Z466⟩,⟨Z1348,(R (R Z5362 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u44 Z2152 44),(R (R Z6326 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2885,(R (R Z7201 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u44 Z574 44),Z4885,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1489 93),Z5525,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6546,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7425 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3489,Z7623,(R u36 Z159 36)⟩,⟨(R u93 Z1070 93),Z5106,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1810 103),Z5801,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2579 49),Z6825,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3774,Z7765,(R u103 Z336 103)⟩,⟨Z1211,Z5264,Z1211,Z1211⟩,⟨(R u103 Z2012 103),Z6116,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2822,Z6989,Z2822,Z2822⟩⟩,⟨⟨Z497,Z4771,Z497,Z497⟩,⟨Z1374,(R (R Z5402 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u44 Z2199 44),Z6368,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2946,(R (R Z7299 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4935 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5568,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),Z6606,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3235,(R (R Z7447 u16 16) u80 80),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3314 u126 126),(R (R Z7480 u16 16) u80 80),Z35⟩,⟨(R Z745 u16 16),Z5005,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),Z5624,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2482 u108 108),Z6704,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z262,Z3546,Z7654,Z262⟩,⟨Z1133,(R (R Z5163 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u36 Z1837 36),Z5960,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u124 Z2665 124),Z6855,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z377 u16 16),Z3845,Z7833,(R Z377 u16 16)⟩,⟨(R Z1252 u84 84),(R (R Z5320 u20 20) u84 84),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2046,Z6204,Z2046,Z2046⟩,⟨Z2852,Z7112,Z2852,Z2852⟩⟩,⟨⟨Z536,Z4804,Z536,Z536⟩,⟨Z1411,(R (R Z5441 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6436,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R Z3020 u60 60),Z7371,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,Z7522,(R u65 Z68 65)⟩,⟨(R Z908 u17 17),Z5062,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1630 u16 16),Z5679,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2512 113),Z6767,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z288,Z3618,Z7688,Z288⟩,⟨Z1169,(R (R Z5199 u20 20) u84 84),Z1169,Z1169⟩,⟨Z1948,Z6000,Z1948,Z1948⟩,⟨(R Z2760 u62 62),Z6889,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z405 u80 80),Z3883,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1321,(R (R Z5345 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2083,(R (R Z6300 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2873,(R (R Z7173 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z558,Z4842,Z558,Z558⟩,⟨(R u124 Z1452 124),Z5490,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2317 109),Z6500,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R (R Z7406 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,Z7577,(R u65 Z115 65)⟩,⟨Z979,(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),Z979,Z979⟩,⟨Z1756,Z5734,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6797,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z306,Z3739,Z7726,Z306⟩,⟨Z1195,Z5226,Z1195,Z1195⟩,⟨Z1971,Z6062,Z1971,Z1971⟩,⟨Z2796,(R (R Z6944 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z476,Z4751,Z476,Z476⟩,⟨Z1355,(R (R Z5369 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2179,(R (R Z6340 u16 16) u80 80),Z2179,Z2179⟩,⟨Z2889,Z7240,Z2889,Z2889⟩⟩,⟨⟨(R u44 Z581 44),Z4893,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1493 93),Z5531,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6556,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7430 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3496,Z7633,(R Z188 u84 84)⟩,⟨(R u93 Z1083 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u36 Z1821 36),(R (R Z5812 u62 62) u126 126),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2589 49),Z6829,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z3800,Z7771,Z343⟩,⟨Z1221,Z5279,Z1221,Z1221⟩,⟨(R u103 Z2019 103),Z6132,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),Z7008,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z501,Z4778,Z501,Z501⟩,⟨Z1382,(R (R Z5411 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2231,Z6388,Z2231,Z2231⟩,⟨(R Z2970 u60 60),(R (R Z7306 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4941 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6616,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3260,(R (R Z7451 u16 16) u80 80),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3325,(R (R Z7485 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),(R (R Z5027 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z5642,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6721,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z268,Z3581,Z7658,Z268⟩,⟨Z1140,(R (R Z5176 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 Z1905 109),(R (R Z5972 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2693 49),Z6860,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z382,Z3852,Z7847,Z382⟩,⟨(R u29 Z1260 29),(R (R Z5326 u20 20) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2050,(R (R Z6236 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2856,Z7128,Z2856,Z2856⟩⟩,⟨⟨Z543,Z4812,Z543,Z543⟩,⟨Z1419,(R (R Z5452 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z6454,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3024 u60 60),Z7383,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z3385,Z7534,Z87⟩,⟨Z929,Z5069,Z929,Z929⟩,⟨Z1641,Z5692,Z1641,Z1641⟩,⟨(R u49 Z2523 49),Z6778,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z292,Z3639,Z7694,Z292⟩,⟨Z1177,(R (R Z5207 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1956,Z6014,Z1956,Z1956⟩,⟨Z2772,Z6912,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z434 65),Z3888,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z1328,Z1328⟩,⟨(R u109 Z2116 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,(R (R Z7191 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z562,Z4852,Z562,Z562⟩,⟨(R u29 Z1468 29),Z5498,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z6516,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3082 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,Z7596,(R u65 Z125 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5093,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z5741 u62 62) u126 126),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u113 Z2556 113),Z6806,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z3761,Z7740,Z328⟩,⟨Z1199,Z5238,Z1199,Z1199⟩,⟨Z1975,Z6070,Z1975,Z1975⟩,⟨(R Z2813 u39 39),Z6971,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z483,Z4757,Z483,Z483⟩,⟨Z1359,(R (R Z5385 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2184 u108 108),(R (R Z6347 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2893,Z7269,Z2893,Z2893⟩⟩,⟨⟨Z599,(R (R Z4905 u20 20) u84 84),Z599,Z599⟩,⟨(R u93 Z1497 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6572,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7434 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3503,Z7638,(R (R Z192 u84 84) u100 100)⟩,⟨Z1107,Z5123,Z1107,Z1107⟩,⟨(R u36 Z1825 36),Z5842,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2603 113),Z6835,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z347,Z3817,Z7788,Z347⟩,⟨Z1231,(R (R Z5296 u62 62) u126 126),Z1231,Z1231⟩,⟨(R u103 Z2024 103),Z6140,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2833 103),Z7026,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z505,(R (R Z4785 u20 20) u84 84),Z505,Z505⟩,⟨Z1394,Z5420,Z1394,Z1394⟩,⟨(R Z2237 u108 108),Z6400,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2976 124),Z7333,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z5586 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2420 109),Z6626,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3272,(R (R Z7456 u16 16) u80 80),Z3272,Z3272⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35548 ok35548)
