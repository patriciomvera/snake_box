import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34127 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880279) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 1071941932593037320) (lf 4094074925) (lf 4094074925)) (node (lf 9076798001593970114710) (lf 9445480640251838119948) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110512261111943) (lf 3244301) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160359) (lf 98966247473176) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747289221) (lf 1098963531296833558) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 7969732111551181389844) (lf 14832804045) (lf 14832804045))) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (node (lf 1071961176664227982) (lf 100066161770526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8560262138234951729288) (lf 1071964473856475204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 130854232637496) (lf 15638241477) (lf 15638241477))) (node (node (lf 7896026205551422750854) (lf 3277173) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 98967723868206) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 882780298319101960) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639725) (lf 972868784883105830) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 2483134469) (lf 141304224719085) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284316102788) (lf 1474612) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9298023808193998979228) (lf 972862741059141644) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12691792317210438467608) (lf 7674737324360576057356) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 13624254603) (lf 3490077) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 117657945423896) (lf 15772000427) (lf 15772000427)) (node (lf 117661167575174) (lf 747687708499165220) (lf 117661167575174) (lf 117661167575174)) (node (lf 1827031) (lf 114359276273686) (lf 1827031) (lf 1827031))) (node (node (lf 117110136283283) (lf 3539277) (lf 117110136283283) (lf 117110136283283)) (node (lf 1089971177462849682) (lf 6715389554328785485864) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 59928551661581) (lf 1153035864219058256) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 134153707094086) (lf 7449927719) (lf 7449927719))) (node (node (lf 119307280507029) (lf 86871619387416) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558569) (lf 116560312827956) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632852) (lf 7969885227341442498568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958119) (lf 1071964470836232240) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1105927) (lf 1729453183732547648) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 1638472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 891797947900542990) (lf 1564847) (lf 1564847)) (node (lf 1008925627771322520) (lf 82472901722126) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 112710479093893) (lf 3227943) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307602444) (lf 94568469331996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 891803996086911014) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005191888) (lf 91270471270436) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7822230220957885309060) (lf 3293529) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 7896107275837910876200) (lf 101716973625493) (lf 101716973625493)) (node (lf 130306960629901) (lf 76974940848136) (lf 130306960629901) (lf 130306960629901)) (node (lf 1621353597059760168) (lf 135255500439656) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 253979) (lf 100066027552796) (lf 253979) (lf 253979)) (node (lf 106115288703129) (lf 9298077853035035983936) (lf 106115288703129) (lf 106115288703129)) (node (lf 8117540287063797563540) (lf 6051198665889813790732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753462198504) (lf 7674737355146901635140) (lf 140753462198504) (lf 140753462198504)))) (node (node (node (lf 10134610055) (lf 3293443) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 7895918115857467949080) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441906360) (lf 936833944576983060) (lf 140750441906360) (lf 140750441906360)) (node (lf 999920077649821850) (lf 9002839848374808018958) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 783713206178758790) (lf 3195187) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060967) (lf 9298077833243826683932) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906183) (lf 130852286480432) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990887) (lf 127554489745446) (lf 1990887) (lf 1990887))) (node (node (lf 118208171548823) (lf 3195235) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 7822239236948668891180) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712209) (lf 108860778528776) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 972867685371478052) (lf 16040943819) (lf 16040943819))) (node (node (lf 8117414155484147122316) (lf 95668786282536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 138552693194836) (lf 1564861) (lf 1564861)) (node (lf 119311441748119) (lf 127552744914956) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936101522781667380) (lf 9445705852119044259910) (lf 13724936101522781667380) (lf 13724936101522781667380))))) (node (node (node (node (lf 1138821) (lf 16577650871) (lf 1138821) (lf 1138821)) (node (lf 10773348923201055662084) (lf 100067235512366) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8389107757) (lf 698136016963354636) (lf 8389107757) (lf 8389107757)) (node (lf 48934106603545) (lf 972854491231944716) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 110512261243017) (lf 3522835) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 9297978751853001097240) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026932878649892996) (lf 1269808) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14832738461) (lf 7305739396888977145876) (lf 14832738461) (lf 14832738461))) (node (node (lf 15944596496389) (lf 3547567) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737416605737) (lf 109961766567966) (lf 35737416605737) (lf 35737416605737)) (node (lf 630859) (lf 936857584546742342) (lf 630859) (lf 630859)) (node (lf 15906676901) (lf 114362363281476) (lf 15906676901) (lf 15906676901))) (node (node (lf 48929945346069) (lf 3187075) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 7822338317239982850094) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 1044909887320358920) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 8560118003799113007142) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4630814725) (lf 1153060608667254972) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 112162400469046) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 1071941932861472780) (lf 4362592287) (lf 4362592287)) (node (lf 119311441764505) (lf 9002902897670079692812) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1155085) (lf 3440927) (lf 1155085) (lf 1155085)) (node (lf 1053937981860438154) (lf 6715326497336932417564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1646665) (lf 891802896575283236) (lf 1646665) (lf 1646665)) (node (lf 70925010313297) (lf 738672805482364950) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 99516071190661) (lf 3244369) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864371) (lf 94569274638376) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724082885) (lf 1153040262265569368) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927463) (lf 127557308317776) (lf 16040927463) (lf 16040927463))) (node (node (lf 101715094446217) (lf 98966247473176) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 105565330604086) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470319301) (lf 8560226073697495678984) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040911023) (lf 1062958370958917680) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4764803079) (lf 2105569) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583082487942) (lf 138552156323916) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11806208975238779568176) (lf 1062934733740933134) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778323) (lf 101164599672846) (lf 778323) (lf 778323))) (node (node (lf 918820095354028164) (lf 3391789) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304812884133) (lf 7822239228152575868956) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 1062940781927301158) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153045214564909264) (lf 108862657576996) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 47830836387863) (lf 3440987) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859460773) (lf 116559507521576) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707854109071898132620) (lf 7969624018563054534664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621353596925313064) (lf 140753461313646) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1269907) (lf 116558702215196) (lf 1269907) (lf 1269907)) (node (lf 864792845495992472) (lf 9298122889031309770816) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9003002018649834291348) (lf 675616913140924428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753327947984) (lf 7969930296323065118788) (lf 140753327947984) (lf 140753327947984)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128485) (lf 7527028270378879615000) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940565911115726917) (lf 1153006726691160084) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 8389402717) (lf 9002686729286012026900) (lf 8389402717) (lf 8389402717))) (node (node (lf 95668115988614) (lf 3424567) (lf 95668115988614) (lf 95668115988614)) (node (lf 91277957943850287122169894) (lf 138548935098396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035269) (lf 891813891691561016) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 13153894448) (lf 7315726437) (lf 7315726437))) (node (node (lf 100615985488019) (lf 3228009) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 7822284272944942678060) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 135249057988616) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792478765) (lf 1107975676205858852) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10551816850382935736334) (lf 109962437656616) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 698136016694919176) (lf 1564851) (lf 1564851)) (node (lf 119311441649815) (lf 6125057699778824273932) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 9445777919608686968920) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1204363) (lf 1007731) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 116559910174766) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559197) (lf 738675560435449868) (lf 12953559197) (lf 12953559197)) (node (lf 53332287332425) (lf 8560117989505461846028) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7379454317793297612932) (lf 3162391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044928033423917192) (lf 109961363914776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839069255) (lf 13959913552) (lf 5839069255) (lf 5839069255)) (node (lf 794719) (lf 7305793440084505690132) (lf 794719) (lf 794719))) (node (node (lf 29139004465157) (lf 3293509) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 9298077834343338311710) (lf 3691421747) (lf 3691421747)) (node (lf 15772246155) (lf 1071965573368102982) (lf 15772246155) (lf 15772246155)) (node (lf 9003074085041038983332) (lf 134153572876356) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 31337759285257) (lf 3416479) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 117659421818926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972369477) (lf 8560117987306438590472) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104127590605) (lf 8560262118987189125158) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 13221568645) (lf 16040845503) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012546469894) (lf 109964048269376) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12953575607) (lf 698140415144149006) (lf 12953575607) (lf 12953575607)) (node (lf 123709622493385) (lf 8560262104693537964044) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 42334217805837) (lf 3178789) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416811) (lf 9297870667660967264284) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 1062939680268189732) (lf 40136939708425) (lf 40136939708425)) (node (lf 12987084341976450695256) (lf 1062931982679670806) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 117108525670533) (lf 3539285) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864341) (lf 7896026211044618059816) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886871693) (lf 1099005862830047336) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 140751448047696) (lf 16577847527) (lf 16577847527))) (node (node (lf 828746454143238280) (lf 116558433779736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11511056563710483300376) (lf 116560447045686) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 121510599237781) (lf 78074720927756) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248936169) (lf 1044953867785797680) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 2617434119) (lf 17249050817) (lf 2617434119) (lf 2617434119)) (node (lf 26940786663461) (lf 1835104) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806492703664705568816) (lf 698140415546802196) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1810635) (lf 118756785979406) (lf 1810635) (lf 1810635))) (node (node (lf 918828892453707908) (lf 3457327) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062944631225090188) (lf 7822284264148849655836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745161) (lf 1153012774474874918) (lf 57730333745161) (lf 57730333745161)) (node (lf 942181) (lf 135250937036836) (lf 942181) (lf 942181))) (node (node (lf 47832446984211) (lf 3318163) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 7379481350381815316524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449747527) (lf 81372987424776) (lf 7449747527) (lf 7449747527)) (node (lf 15638241449) (lf 747687701318516772) (lf 15638241449) (lf 15638241449))) (node (node (lf 10478164998020038606868) (lf 94568603549726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 7896161336625625464904) (lf 516157) (lf 516157)) (node (lf 48934106488855) (lf 90169349013516) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 9002983993249698086980) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 9740061028098481635332) (lf 3178761) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339370061833) (lf 6715389545532692463640) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565911115702276) (lf 85222217875478) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6241820701) (lf 108861583835156) (lf 6241820701) (lf 6241820701))) (node (node (lf 3422740499) (lf 3277113) (lf 3422740499) (lf 3422740499)) (node (lf 131403384971407) (lf 6641602572536254922782) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 1062950677531951160) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 16375513136) (lf 7852630117) (lf 7852630117))) (node (node (lf 118208171532423) (lf 3195245) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104703966975552176150) (lf 7527172396562072010796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206733) (lf 7969732104954111623176) (lf 15101206733) (lf 15101206733)) (node (lf 13429788191944845590572) (lf 8707755005684329529380) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86441664369572064459407374) (lf 123156577386536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 747682759421771784) (lf 1466523) (lf 1466523)) (node (lf 135804653068487) (lf 7674584201973245181964) (lf 135804653068487) (lf 135804653068487)) (lf 139104664330421)))) (node (node (node (node (lf 1409359877) (lf 114852675792889672658419804) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 882790748511567884) (lf 16980091061) (lf 16980091061)) (node (lf 12691792317210438565960) (lf 7969876222341210996748) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 1006739467) (lf 3375389) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 9298077831044803428376) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858438) (lf 15973179502) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 778271) (lf 9002947938064399990804) (lf 778271) (lf 778271))) (node (node (lf 99516071190675) (lf 3293511) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 9298122870339612098590) (lf 16308936883) (lf 16308936883)) (node (lf 42336231399437) (lf 1044949473161969744) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274567) (lf 118760544075846) (lf 7047274567) (lf 7047274567))) (node (node (lf 10330573028832560988180) (lf 3539325) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 7896071253637961613364) (lf 1515577) (lf 1515577)) (node (lf 64327403610133) (lf 7969876220142187741192) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 936856480001851440) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11074183301) (lf 140753462083774) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 138551351017536) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292335) (lf 747682759824424974) (lf 12819292335) (lf 12819292335)) (node (lf 1008925627905638600) (lf 8707908114877520871436) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 95118293049483) (lf 3309861) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416781) (lf 6641602571436743295004) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745223) (lf 1153011674963247140) (lf 57730333745223) (lf 57730333745223)) (node (lf 123710025179345) (lf 7674737329858134196246) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7822122132367603810436) (lf 3178841) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 8265006128515753967656) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306155323533) (lf 1099009161364930670) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 134154915053656) (lf 16577781927) (lf 16577781927))) (node (node (lf 972878684850667656) (lf 92369446043676) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719529) (lf 138550679928886) (lf 106115288719529) (lf 106115288719529)) (node (lf 134705007206597) (lf 7969633027961332547596) (lf 134705007206597) (lf 134705007206597)) (node (lf 15906709713) (lf 1153049056546455600) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 9297861658262689251352) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231151800) (lf 85222083657748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826971) (lf 828740400520232974) (lf 1826971) (lf 1826971))) (node (node (lf 3154370575) (lf 3211569) (lf 3154370575) (lf 3154370575)) (node (lf 1433647) (lf 7527172387765978988572) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 114359611818032) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 107763280150566) (lf 1892581) (lf 1892581))) (node (node (lf 100615582834835) (lf 3490145) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 6715425585324827770924) (lf 1499191) (lf 1499191)) (node (lf 6375923727) (lf 91268592222216) (lf 6375923727) (lf 6375923727)) (node (lf 7449976939) (lf 8560036937906308562980) (lf 7449976939) (lf 7449976939))) (node (node (lf 846763051944411276) (lf 112160789856286) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 117661435084876) (lf 516147) (lf 516147)) (node (lf 103366625961301253300994070) (lf 107761535320076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1108019665060905138) (lf 9002947965552190685254) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 9740205152083657170950) (lf 3293449) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101716168335525) (lf 94568200896536) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377215173) (lf 972862741730230294) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305045) (lf 135249863294996) (lf 15101305045) (lf 15101305045))) (node (node (lf 14161191059) (lf 3473723) (lf 14161191059) (lf 14161191059)) (node (lf 855780147877691534) (lf 95668115193886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128107668906121) (lf 936856485035114564) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 108863999754296) (lf 7852564517) (lf 7852564517))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669491) (lf 9298113870836938735660) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839167571) (lf 7674593206973476683784) (lf 5839167571) (lf 5839167571)) (node (lf 16980484331) (lf 9445705833427346587684) (lf 16980484331) (lf 16980484331))) (node (node (lf 999886538786652302) (lf 98967589650476) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 891797947497889800) (lf 4362575925) (lf 4362575925)) (node (lf 8191327264458147414166) (lf 747674507178983436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1135041812513849524))))) (node (node (node (node (node (lf 90119) (lf 16577880247) (lf 90119) (lf 90119)) (node (lf 29140078370853) (lf 116559775957036) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074909) (lf 1098963530357309448) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 882782497342357516) (lf 1777753) (lf 1777753))) (node (node (lf 92919001325701) (lf 3293453) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 7084369463003828371480) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907840311429) (lf 11007123492) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353237) (lf 8560027921910960783380) (lf 16980353237) (lf 16980353237))) (node (node (lf 15944596496403) (lf 3440961) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941189365801) (lf 7896071241543333707806) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560262142083443769480) (lf 1098986071620747332) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 135252279214136) (lf 15638241445) (lf 15638241445))) (node (node (lf 1253401) (lf 3309941) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 100067235512366) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 891787497708060680) (lf 16309199059) (lf 16309199059)) (node (lf 130307900154029) (lf 1044926379994775590) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 4630618117) (lf 1153060609204256988) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682362613892) (lf 138550545711156) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1564735) (lf 1044920335097200652) (lf 1564735) (lf 1564735)) (node (lf 12691792317210304249880) (lf 7969885229540465754124) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 11476787339) (lf 3522845) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 9298122867041077215256) (lf 11745452171) (lf 11745452171)) (node (lf 126457260597382) (lf 90170355744804) (lf 126457260597382) (lf 126457260597382)) (node (lf 14967038111) (lf 118757322850326) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321931657349) (lf 3359055) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 7084324435803647606824) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947140) (lf 1044953871208480856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798663) (lf 135253218738246) (lf 7986798663) (lf 7986798663))) (node (node (lf 101715094462601) (lf 92369177608216) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558553) (lf 117659824472116) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307530437) (lf 8560181037701221892104) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040911023) (lf 1107993268392067120) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1006706695) (lf 2105597) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 138551887888456) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564831) (lf 936833944174329870) (lf 1564831) (lf 1564831)) (node (lf 778333) (lf 6789077437138304417806) (lf 778333) (lf 778333))) (node (node (lf 112711552835717) (lf 3260711) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 9297933718055750565916) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 936839992360697894) (lf 44535120437257) (lf 44535120437257)) (node (lf 1013431976714764496) (lf 11006246948) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1237015) (lf 3342681) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 109962437656616) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898132676) (lf 630578717843881992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282128667113555558440) (lf 140753058660456) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 221203) (lf 105563585773596) (lf 221203) (lf 221203)) (node (lf 101716973658265) (lf 116561118134336) (lf 101716973658265) (lf 101716973658265)) (node (lf 9003002018649834406036) (lf 7305577262904345001996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 130857723298000) (lf 7969885260326791331908) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 86871619387416) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 972862741596012564) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 9002902898769591320590) (lf 1810525) (lf 1810525))) (node (node (lf 86871016292486) (lf 3391797) (lf 86871016292486) (lf 86871016292486)) (node (lf 61026184060943) (lf 116558702215196) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502125705) (lf 134150821412912) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 135251071254566) (lf 1990891) (lf 1990891))) (node (node (lf 100615582834823) (lf 3309923) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 7896026213243641315372) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448841) (lf 114358336749576) (lf 5436448841) (lf 5436448841)) (node (lf 1071986469458493610) (lf 1044925280483147812) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 138552827412566) (lf 1548467) (lf 1548467)) (node (lf 122610110881991) (lf 129751768203276) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724904574675183108148) (lf 8560262142076933308496) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1204357) (lf 135805189939383) (lf 1204357) (lf 1204357)) (node (lf 10773348927599102173188) (lf 105564793733166) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8389107741) (lf 698139315498287116) (lf 8389107741) (lf 8389107741)) (node (lf 53332287348809) (lf 1044912086343614476) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 756688309476966532) (lf 3195157) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128105521160329) (lf 7527136356769936703512) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026937276696404100) (lf 12349300792) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16980353181) (lf 7674674278363839266836) (lf 16980353181) (lf 16980353181))) (node (node (lf 29139004497941) (lf 3178821) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369121227842879528) (lf 7822338308443889827870) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 614411) (lf 972886381565771846) (lf 614411) (lf 614411)) (node (lf 16443547845) (lf 118760409858116) (lf 16443547845) (lf 16443547845))) (node (node (lf 31337759301641) (lf 3219847) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 1062924286098276360) (lf 16309182611) (lf 16309182611)) (node (lf 16980484301) (lf 9445561719338782097446) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 9463472261) (lf 1139544861982818492) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199943) (lf 116560447045686) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309039) (lf 1098963530625744908) (lf 4228309039) (lf 4228309039)) (node (lf 123709622509769) (lf 9445624755439914237964) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 24740957888523) (lf 3473695) (lf 24740957888523) (lf 24740957888523)) (node (lf 1417261) (lf 7822131141761518780444) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 972867689868099620) (lf 44535120453701) (lf 44535120453701)) (node (lf 70925010280529) (lf 882787994900496406) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 117108257235077) (lf 3375445) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412501) (lf 7379481348182792060968) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724082829) (lf 1153040260453589080) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577798375) (lf 129756331606096) (lf 16577798375) (lf 16577798375))) (node (node (lf 119307280490633) (lf 100065759117336) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339638497305) (lf 9298023804341949300790) (lf 31339638497305) (lf 31339638497305)) (node (lf 117112149942421) (lf 9002947931467330224136) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040960233) (lf 972891874627551280) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1543626759) (lf 2105537) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981128999046) (lf 1736788) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 96718788228421268288241712) (lf 1071941932995690510) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 104576584825608356753915930) (lf 107761669537806) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918828891447050372) (lf 3440941) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739076749) (lf 100066027552796) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 1071947981182058534) (lf 57730333810761) (lf 57730333810761)) (node (lf 1153045214430691536) (lf 114360215797796) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 47832447000599) (lf 3473755) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 8265105207707556298792) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854107422429315212) (lf 8559919828922833928200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257865) (lf 135256305746036) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269899) (lf 1277980) (lf 1269899) (lf 1269899)) (node (lf 833265998702641304) (lf 138551351017536) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1761367) (lf 7231799293808627335180) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 8560226106682844512324) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 7895963151853741735960) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953868503918762827780) (lf 10403102742) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6510321693) (lf 9932505108) (lf 6510321693) (lf 6510321693))) (node (node (lf 783713206178758790) (lf 3473719) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122169870) (lf 7379454321087469649950) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 936849887965347896) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 13288128560) (lf 7852597349) (lf 7852597349))) (node (node (lf 118208171532435) (lf 3260777) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 7896071249239915102252) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1513262256791060552) (lf 140746616209416) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68726792429645) (lf 1153011673150652452) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10551960965571011592206) (lf 112161460944936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 698139315229851656) (lf 1564843) (lf 1564843)) (node (lf 135804250415255) (lf 738667307924226060) (lf 135804250415255) (lf 135804250415255)) (lf 134706483601589)))) (node (node (node (node (lf 80273610948740) (lf 1007723) (lf 80273610948740) (lf 80273610948740)) (node (lf 125906229469349) (lf 117659421818926) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980123837) (lf 747682759690207244) (lf 16980123837) (lf 16980123837)) (node (lf 53332287332377) (lf 8707691942095406694412) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 900812294652502150) (lf 3211543) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8560118005452542083208) (lf 7822338305145354944536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6912925767) (lf 14496784472) (lf 6912925767) (lf 6912925767)) (node (lf 6510338079) (lf 8560172037099036901396) (lf 6510338079) (lf 6510338079))) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (node (lf 11289920813158069854226) (lf 116558836432926) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 128656552321162) (lf 1107994370387132486) (lf 128656552321162) (lf 128656552321162)) (node (lf 1892455) (lf 135253084520516) (lf 1892455) (lf 1892455))) (node (node (lf 48929945329673) (lf 3441021) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 123156980039726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135158341) (lf 9445561702846107680776) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127590573) (lf 8781623047872106397734) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 10000375941) (lf 140753999085790) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794660253702) (lf 112163071557696) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953575599) (lf 10403037198) (lf 12953575599) (lf 12953575599)) (node (lf 123709622493337) (lf 8707836057283482812428) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9887652997285959254020) (lf 3195173) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538393350181) (lf 6420223628153316507676) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933703852103) (lf 1071946881670430756) (lf 48933703852103) (lf 48933703852103)) (node (lf 12987084341976450695248) (lf 7305739397988488773654) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 117110136348821) (lf 3359063) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987297813) (lf 100066832859176) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510062301381) (lf 1108013062084804712) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911047) (lf 127557845188696) (lf 16040911047) (lf 16040911047))) (node (node (lf 972861642219094152) (lf 117657945423896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719541) (lf 117659958689846) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704738771141) (lf 6051171644292049518604) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040927441) (lf 1062968266563715120) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 4764917767) (lf 141304224555201) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 2064508) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806492703664571351088) (lf 10403086356) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1810587) (lf 135249460641806) (lf 1810587) (lf 1810587))) (node (node (lf 1171471) (lf 3506479) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674252) (lf 7896071240443822080028) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912455614661) (lf 101165472088112) (lf 114912455614661) (lf 114912455614661)) (node (lf 876647) (lf 140748495257636) (lf 876647) (lf 876647))) (node (node (lf 47832447049751) (lf 3375457) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 7527055302971760164908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436399631) (lf 7969660047360073564168) (lf 5436399631) (lf 5436399631)) (node (lf 128108474212521) (lf 6789149506826970382372) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10478164998020038606860) (lf 95668115193886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499763) (lf 117661166649416) (lf 499763) (lf 499763)) (node (lf 65426915254295) (lf 91268860657676) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 9445705851019532632132) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9740205143286557491204) (lf 3211529) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 57728186064937) (lf 7084324427007554584600) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 882790749182656534) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369933) (lf 118757188632596) (lf 8389369933) (lf 8389369933))) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015105872015) (lf 7084324430306089467934) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668971721) (lf 1071957876786708536) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 16509747248) (lf 7315693637) (lf 7315693637))) (node (node (lf 118209782210711) (lf 3244397) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 9298059827641410191404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206729) (lf 8560027915313891016712) (lf 15101206729) (lf 15101206729)) (node (lf 13429720636300764741676) (lf 9445624768634053771300) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 105014031999119) (lf 1376296) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 85221278351368) (lf 1400987) (lf 1400987)) (node (lf 122609976533143) (lf 7969732107153134878732) (lf 122609976533143) (lf 122609976533143)) (lf 134705544077493)))) (node (node (node (node (lf 2483101701) (lf 114852675792889672658288700) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 109963242962996) (lf 125906229436549) (lf 125906229436549)) (node (lf 12684992669) (lf 882782501033508876) (lf 12684992669) (lf 12684992669)) (node (lf 103971162662587912732344344) (lf 8560172032700990390284) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 80396297311661228071944203) (lf 3391773) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 7896161310237346398232) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 16509747227) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321431) (lf 10066722838) (lf 15101321431) (lf 15101321431))) (node (node (lf 117108257235091) (lf 3342663) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 123155906297886) (lf 12282388627) (lf 12282388627)) (node (lf 59928820162629) (lf 1062963871671484496) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 127556637229126) (lf 7047274535) (lf 7047274535))) (node (node (lf 10330573028832560988168) (lf 3383707) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 105565196386356) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 8560172030501967134728) (lf 64327135043605) (lf 64327135043605)) (node (lf 1648378493627318318) (lf 972885277557686320) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 13221666949) (lf 135255903944894) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 112163608428616) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292319) (lf 85221681004558) (lf 12819292319) (lf 12819292319)) (node (lf 1008925627905638552) (lf 9003056020057410568204) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112710479093899) (lf 3326245) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964745) (lf 91269867372582) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709890961617) (lf 7969885235038023893014) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7822230220957885309074) (lf 3211609) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 105564391079976) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306960629957) (lf 1108016360619688046) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 135254426697816) (lf 15503777959) (lf 15503777959))) (node (node (lf 972878684850651272) (lf 94568469331996) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719513) (lf 7527172407557188288576) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510330671253) (lf 8707502790911056789516) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248919761) (lf 1071986461069115440) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 6346391613663047041048) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 828747553519894548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1728715) (lf 882783596853985294) (lf 1728715) (lf 1728715))) (node (node (lf 9961448981879698046982) (lf 3244337) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189349415) (lf 109961632350236) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013063) (lf 118757658394672) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925349) (lf 108862791794726) (lf 1925349) (lf 1925349))) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 7527082324569524437036) (lf 31339772796967) (lf 31339772796967)) (node (lf 7449665551) (lf 9127198728) (lf 7449665551) (lf 7449665551)) (node (lf 16040960235) (lf 828752495148138532) (lf 16040960235) (lf 16040960235))) (node (node (lf 990878240020267148) (lf 1294366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1007679) (lf 123158993305676) (lf 1007679) (lf 1007679)) (node (lf 103367511432038939215151126) (lf 108861046964236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 9076734941847163109446) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9740205152083657170948) (lf 3326217) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 92919941079177) (lf 9297933715856727310360) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 1044920335768289302) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305037) (lf 140747421515796) (lf 15101305037) (lf 15101305037))) (node (node (lf 12013723795) (lf 3506491) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176664260774) (lf 7527082316872943042590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560262142083443769540) (lf 972885282054144068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 114361557975096) (lf 6778560549) (lf 6778560549))) (node (node (lf 7896026205551489900690) (lf 3482023) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 117659287601196) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933395) (lf 7969741112153366380552) (lf 5704933395) (lf 5704933395)) (node (lf 15906726093) (lf 828753594659766310) (lf 15906726093) (lf 15906726093))) (node (node (lf 999903581552459926) (lf 100067101294636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 936833943771676680) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571222) (lf 7231871351402665394188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1103514964915290292))))) (node (node (node (node (node (lf 1161938600137375748) (lf 16577781975) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10773132750418941878276) (lf 1409068) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8389107765) (lf 1107970729612066824) (lf 8389107765) (lf 8389107765)) (node (lf 53332287348821) (lf 891789696731316236) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110511187370117) (lf 3162383) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168319113) (lf 7527091320773662916632) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026937276964864197) (lf 11006861348) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14832803997) (lf 7305658332095684329492) (lf 14832803997) (lf 14832803997))) (node (node (lf 29139004465171) (lf 3506497) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622125) (lf 105563719991326) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443753096) (lf 1107993270875504708) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 140749837434936) (lf 16443613413) (lf 16443613413))) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 105564793733166) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 936823494652854280) (lf 14295916691) (lf 14295916691)) (node (lf 16980484325) (lf 1062940778772693030) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 2483200005) (lf 1153060609204256956) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682631049348) (lf 105565330604086) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362592311) (lf 1062926485121359884) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509781) (lf 8560181039900245147660) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 13624270987) (lf 3359007) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 138548666662936) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789254) (lf 828752501791981604) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1826975) (lf 127553416003606) (lf 1826975) (lf 1826975))) (node (node (lf 99516339658901) (lf 3457359) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638579237) (lf 7379472340983537303592) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344237589254090412032012) (lf 1071975468972752984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798631) (lf 140750776959046) (lf 7986798631) (lf 7986798631))) (node (node (lf 119307280507017) (lf 94568200896536) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772715033) (lf 7527136373262611120182) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704738771155) (lf 9002902895471056437256) (lf 134704738771155) (lf 134704738771155)) (node (lf 1958063) (lf 936857579513495600) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1543577607) (lf 17249050849) (lf 1543577607) (lf 1543577607)) (node (lf 819750800968704134) (lf 116561923440716) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1581121) (lf 972862741193359374) (lf 1581121) (lf 1581121)) (node (lf 761931) (lf 9002686725987477143566) (lf 761931) (lf 761931))) (node (node (lf 112711552966797) (lf 3309863) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 95667980976156) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 972868789379727398) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153045214564942040) (lf 101166076067876) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 17044108140563) (lf 3359067) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025301) (lf 7896125290236420390952) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117504253868195217548) (lf 7231754255613330292744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282128667113555558440) (lf 135255768875116) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1286299) (lf 109961632350236) (lf 1286299) (lf 1286299)) (node (lf 106115288604825) (lf 9298113881832055013440) (lf 106115288604825) (lf 106115288604825)) (node (lf 9002984002601856041108) (lf 9445399575458545303564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753462198480) (lf 8560181070686570725444) (lf 140753462198480) (lf 140753462198480)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061861) (lf 9297870665461944008728) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 1044920335634071572) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321749) (lf 8781623034677966864398) (lf 6510321749) (lf 6510321749))) (node (node (lf 95667109314694) (lf 3424565) (lf 95667109314694) (lf 95667109314694)) (node (lf 61026049777679) (lf 9298113862040845713436) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 135250333057072) (lf 128106595147913) (lf 128106595147913)) (node (lf 133056612319460) (lf 140748629475366) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 118207768879239) (lf 3178857) (lf 118207768879239) (lf 118207768879239)) (node (lf 30239992635415) (lf 100067101294636) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223437) (lf 118756383326216) (lf 6510223437) (lf 6510223437)) (node (lf 1941613) (lf 1071946878650023972) (lf 1941613) (lf 1941613))) (node (node (lf 34636696838159) (lf 100066832859176) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548459) (lf 130852286586990) (lf 1548459) (lf 1548459)) (node (lf 122610110881943) (lf 135249326424076) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724936101521842143284) (lf 9076770976141740277840) (lf 13724936101521842143284) (lf 13724936101521842143284))))) (node (node (node (node (lf 1138823) (lf 1112522164304265398) (lf 1138823) (lf 1138823)) (node (lf 10773348927599370608644) (lf 109962840309806) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559221) (lf 698140415009931276) (lf 12953559221) (lf 12953559221)) (node (lf 53332287348761) (lf 1107962482066325516) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 900803497552822404) (lf 3277077) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 828755251310133384) (lf 105563317338136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026937276964839556) (lf 13154607172) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1826911) (lf 7969822183543728963604) (lf 1826911) (lf 1826911))) (node (node (lf 46731190542357) (lf 3195205) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369129474381430824) (lf 7896125284738862252062) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15772262603) (lf 1044943975603830854) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 127556503011396) (lf 16443547813) (lf 16443547813))) (node (node (lf 48929945346057) (lf 3375485) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 9298077843139431333934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1089988771796639890) (lf 1071931485487235080) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16980484269) (lf 7969885243834116915238) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 10000343173) (lf 17249001711) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 1490998) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309023) (lf 1107970729880502284) (lf 4228309023) (lf 4228309023)) (node (lf 123709622509721) (lf 7969930265536739541004) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 42333143932939) (lf 3490079) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055131685) (lf 7895918118056491204636) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964805) (lf 1044925283906158628) (lf 48933166964805) (lf 48933166964805)) (node (lf 106390194929471084095537232) (lf 936831191234248726) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 117110136316053) (lf 3391829) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 7527055300772736909352) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871749) (lf 1062977065811017832) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257863) (lf 130855843250256) (lf 15638257863) (lf 15638257863))) (node (node (lf 119309428007061) (lf 109961363914776) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953443865) (lf 109963377180726) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510599237829) (lf 8560262102494514708488) (lf 121510599237829) (lf 121510599237829)) (node (lf 17248936173) (lf 1062963868517138480) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 2617368583) (lf 17248821441) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652230) (lf 138552693194836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11806492703664705601592) (lf 1098963530759962638) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827037) (lf 108861181181966) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453707914) (lf 3457325) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 846771849111306380) (lf 9297978754052024352796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933703852041) (lf 1098969578946330662) (lf 48933703852041) (lf 48933703852041)) (node (lf 843877) (lf 118758262374436) (lf 843877) (lf 843877))) (node (node (lf 30238650327059) (lf 3490139) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 138549740404776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854109071898083468) (lf 9002641686692668473352) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257833) (lf 140753863966836) (lf 15638257833) (lf 15638257833))) (node (node (lf 1286173) (lf 138548935098396) (lf 1286173) (lf 1286173)) (node (lf 864792845495894168) (lf 7822338331533634011208) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 48934106587207) (lf 9002686724887965515788) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852679219) (lf 9002947964452679057476) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 92369177608216) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940561512800755716) (lf 738675561106538518) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6241820749) (lf 101165002326036) (lf 6241820749) (lf 6241820749))) (node (node (lf 1543675923) (lf 3178809) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 92369580261406) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906181) (lf 972878684984377400) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 14496235568) (lf 7047258181) (lf 7047258181))) (node (node (lf 118209782145171) (lf 3309929) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 105564659515436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556937) (lf 6125057697579801018376) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792233005) (lf 8560118002699601379364) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10551960982613777399830) (lf 116559507521576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 10402988040) (lf 1564827) (lf 1564827)) (node (lf 135804116164807) (lf 7231862344203410636812) (lf 135804116164807) (lf 135804116164807)) (lf 139104664461525)))) (node (node (node (node (lf 1089541) (lf 2072701) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 1425454) (lf 125905424130181) (lf 125905424130181)) (node (lf 12685058221) (lf 85221546786828) (lf 12685058221) (lf 12685058221)) (node (lf 48933972287513) (lf 7305793435686459179020) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 900812294652502148) (lf 3277079) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1044936279962468488) (lf 7896125281440327368728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5839052807) (lf 15570526312) (lf 5839052807) (lf 5839052807)) (node (lf 778327) (lf 7969885233938512265236) (lf 778327) (lf 778327))) (node (node (lf 83418980840614172431630340) (lf 3162439) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 9298113863140357341214) (lf 12282405043) (lf 12282405043)) (node (lf 1679437) (lf 972891879123910736) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 140750642741316) (lf 7449944167) (lf 7449944167))) (node (node (lf 48932092846101) (lf 3473789) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 138550143057966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 7305793433487435923464) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127393965) (lf 9445777892120896274470) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 11074117765) (lf 140753999085758) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192706764806) (lf 116561118134336) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953575583) (lf 9530466318) (lf 12953575583) (lf 12953575583)) (node (lf 119311307448473) (lf 9002983962463372509196) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 9887797112474035109892) (lf 3227941) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941055082509) (lf 7379454319987958022172) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 1098968479434702884) (lf 57729796874311) (lf 57729796874311)) (node (lf 12987084341976450662480) (lf 7674674279463350894614) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 117110136283269) (lf 3424599) (lf 117110136283269) (lf 117110136283269)) (node (lf 93089501971846011145191444) (lf 7379562412976084877352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306155323589) (lf 1071986464089030764) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 129756868477016) (lf 16040911015) (lf 16040911015))) (node (node (lf 972878684850667668) (lf 1245208) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974313) (lf 9298122883533751631926) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311307415701) (lf 7231763265011608305676) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248936145) (lf 1071975465952673840) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 4765048839) (lf 17248821441) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 7379400274593406222360) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728441) (lf 738675560972320788) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827027) (lf 140747018862606) (lf 1827027) (lf 1827027))) (node (node (lf 2080497675) (lf 3522863) (lf 2080497675) (lf 2080497675)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 107762541953072) (lf 119310502125765) (lf 119310502125765)) (node (lf 942183) (lf 11140464678) (lf 942183) (lf 942183))) (node (node (lf 84023517546404981246148614) (lf 3408225) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 7822203208151649861676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7449747471) (lf 82472499068936) (lf 7449747471) (lf 7449747471)) (node (lf 15638012073) (lf 7305658340891777351716) (lf 15638012073) (lf 15638012073))) (node (node (lf 85837127663780156267462668) (lf 105563719991326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499755) (lf 116561923440716) (lf 499755) (lf 499755)) (node (lf 65426781003847) (lf 9395634188) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880275) (lf 7969930297422576746566) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 9740205152082650513412) (lf 3227913) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727649128457) (lf 7527046284777389129752) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840344261) (lf 891797948437413910) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 127553281785876) (lf 6241755165) (lf 6241755165))) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746023) (lf 7895981169550786134046) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013001) (lf 1153022670079524920) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 17180917808) (lf 7315693605) (lf 7315693605))) (node (node (lf 118209782145159) (lf 3309933) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730988573316399126) (lf 112161729380396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159329734856) (lf 747672308155727880) (lf 123159329734856) (lf 123159329734856)) (node (lf 13429788191944845393964) (lf 8560262117887677497380) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 122606218043535) (lf 138549740404776) (lf 122606218043535) (lf 122606218043535)) (node (lf 855787295240175770) (lf 828747552714588168) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 135804116066455) (lf 8560027917512914272268) (lf 135804116066455) (lf 135804116066455)) (lf 1135041812513980628)))) (node (node (node (node (lf 4630585349) (lf 114852675792889672121417788) (lf 4630585349) (lf 4630585349)) (node (lf 810742502202318980) (lf 112162266251316) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16980091053) (lf 891797947766325260) (lf 16980091053) (lf 16980091053)) (node (lf 12691792317210438565912) (lf 8707745985290935238668) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 9597722763) (lf 3440925) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 116558433779736) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 16510050422) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843423) (lf 101165136543766) (lf 1843423) (lf 1843423))) (node (node (lf 99516339626131) (lf 3375437) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308953267) (lf 138549069316126) (lf 16308953267) (lf 16308953267)) (node (lf 44535388872717) (lf 1071971070926241872) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 129755660517446) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122774184073) (lf 3244417) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813353) (lf 7527172400960118521908) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632900) (lf 9002893888271801679880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1958123) (lf 1044942872669356080) (lf 1958123) (lf 1958123)))) (node (node (node (lf 13221798021) (lf 2105473) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 116561655005256) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564855) (lf 828747553117241358) (lf 1564855) (lf 1564855)) (node (lf 977398781112287384) (lf 9445777877827245113356) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 112711552835723) (lf 3162407) (lf 112711552835723) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 7527046286976412385308) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 828753601303609382) (lf 57729259986953) (lf 57729259986953)) (node (lf 141302345474257) (lf 7969930271034297679894) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7822230218758660702340) (lf 3227993) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573477) (lf 7527172394363048755240) (lf 134702322573477) (lf 134702322573477)) (node (lf 121509793800333) (lf 1153052356893474926) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 140751984918616) (lf 1908841) (lf 1908841))) (node (node (lf 1269787) (lf 95667980976156) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 109964048269376) (lf 101717107875993) (lf 101717107875993)) (node (lf 134704470204565) (lf 9002650696090946486284) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248886993) (lf 9002947957855609290808) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 7526983234382605828120) (lf 57727649128487) (lf 57727649128487)) (node (lf 140750441922748) (lf 882790749048438804) (lf 140750441922748) (lf 140750441922748)) (node (lf 1728667) (lf 972855590743572494) (lf 1728667) (lf 1728667))) (node (node (lf 96217938911371) (lf 3309873) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189349391) (lf 9298059818845317169180) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035271) (lf 127553751547952) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990885) (lf 114360350015526) (lf 1990885) (lf 1990885))) (node (node (lf 87421443301511) (lf 3539297) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772796951) (lf 98967589650476) (lf 31339772796951) (lf 31339772796951)) (node (lf 12322848423588385046542) (lf 101164197019656) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15906726091) (lf 882795691481890852) (lf 15906726091) (lf 15906726091))) (node (node (lf 990895282651873428) (lf 138549069316126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417835) (lf 138552156323916) (lf 417835) (lf 417835)) (node (lf 103367511432038939215052822) (lf 114358605185036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415253) (lf 8560262136579375169606) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 92919001325703) (lf 3457291) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 6715398552731947221016) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907571875973) (lf 1062934734277804054) (lf 125907571875973) (lf 125907571875973)) (node (lf 16980386013) (lf 738671705970737172) (lf 16980386013) (lf 16980386013))) (node (node (lf 14161207443) (lf 3350935) (lf 14161207443) (lf 14161207443)) (node (lf 1071952929991475342) (lf 98966650126366) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7969930299079227113608) (lf 1044942876092203076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 118759604551736) (lf 15906709733) (lf 15906709733))) (node (node (lf 7896026202252887867526) (lf 3178869) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 123156845821996) (lf 135802505339063) (lf 135802505339063)) (node (lf 7718232147) (lf 8560036922513145774088) (lf 7718232147) (lf 7718232147)) (node (lf 15906726061) (lf 882796790993518630) (lf 15906726061) (lf 15906726061))) (node (node (lf 999903581552459918) (lf 105564659515436) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575901) (lf 972862740790706184) (lf 4362575901) (lf 4362575901)) (node (lf 9076770979996205891734) (lf 7305658327697637818380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1135041811574325428))))) (node (node (node (node (node (lf 1106053) (lf 16577781943) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370633253) (lf 138550008840236) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 4094009373) (lf 1153006725885853704) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603593) (lf 936825693676109836) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 110512261111941) (lf 3490067) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160357) (lf 100065759117336) (lf 128105521160357) (lf 128105521160357)) (node (lf 954875284611965060) (lf 11141341222) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16980353229) (lf 7231952420594004721684) (lf 16980353229) (lf 16980353229))) (node (node (lf 46731190509587) (lf 3522881) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416622121) (lf 9298023791147809767454) (lf 35737416622121) (lf 35737416622121)) (node (lf 1663051) (lf 1153029267149291588) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 108864805060676) (lf 15906676933) (lf 15906676933))) (node (node (lf 31337759301653) (lf 3449251) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418967) (lf 7527172397661583638574) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 972852292208689160) (lf 16309215443) (lf 16309215443)) (node (lf 15906676941) (lf 1153012772662280230) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 4630683653) (lf 1153060609204125884) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 1062934733606715404) (lf 4362592303) (lf 4362592303)) (node (lf 119311441764553) (lf 8707754992490189996044) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 6198817663272125448220) (lf 15771984011) (lf 15771984011)) (node (lf 126458200121478) (lf 882795697320525860) (lf 126458200121478) (lf 126458200121478)) (node (lf 1843297) (lf 135249997512726) (lf 1843297) (lf 1843297))) (node (node (lf 117108525703317) (lf 3539279) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579221) (lf 7527046293573482151976) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344827939109294114947084) (lf 1153040260453302299) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6912794663) (lf 118761215164496) (lf 6912794663) (lf 6912794663))) (node (node (lf 119309428007063) (lf 95667712540696) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953542185) (lf 7822284278442500816950) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311307530389) (lf 7969930263337716285448) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040943791) (lf 972886377069330480) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2617319431) (lf 17249050817) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531660455) (lf 1671244) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 70922862534705) (lf 1044920335231418382) (lf 70922862534705) (lf 70922862534705)) (node (lf 1007709) (lf 90169483231246) (lf 1007709) (lf 1007709))) (node (node (lf 774704907278172292) (lf 3326247) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915460010125) (lf 98966515908636) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 1044926383417786406) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153045214564942032) (lf 107763145932836) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 30238650343447) (lf 3391835) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 7896161319033439420456) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707800064226900869260) (lf 7305541231908302716936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621353597059530792) (lf 135255903092846) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1302683) (lf 112160655638556) (lf 1302683) (lf 1302683)) (node (lf 864792845495992488) (lf 117660629778496) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9003002017000365523092) (lf 82472767504396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753462165712) (lf 9002902928456405270596) (lf 140753462165712) (lf 140753462165712)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 7379454317788934766616) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042086981) (lf 1071941933398343700) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321741) (lf 82473304375316) (lf 6510321741) (lf 6510321741))) (node (node (lf 95668115988618) (lf 3359031) (lf 95668115988618) (lf 95668115988618)) (node (lf 91276186993368266130636814) (lf 117658213859356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013061) (lf 882806692436803640) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 12348489776) (lf 1876069) (lf 1876069))) (node (node (lf 118209782161559) (lf 3211625) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 7379562415175108132908) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510223433) (lf 127552476479496) (lf 6510223433) (lf 6510223433)) (node (lf 68726792478797) (lf 1098968476816900132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 52228882882575) (lf 105564391079976) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548443) (lf 698134917183275016) (lf 1548443) (lf 1548443)) (node (lf 135804250415303) (lf 140746884644876) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576213) (lf 9003056061838852423768) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1204359) (lf 1024123) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 112161863598126) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559213) (lf 10403020812) (lf 12953559213) (lf 12953559213)) (node (lf 48934106505241) (lf 7231952416195958210572) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 900812293645844612) (lf 3293461) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044936279962468516) (lf 9298023787849274884120) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1630279) (lf 13288824902) (lf 1630279) (lf 1630279)) (node (lf 6510338135) (lf 8560117993903508357140) (lf 6510338135) (lf 6510338135))) (node (node (lf 46732801155093) (lf 3227973) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381414440) (lf 112160789856286) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 13758980235) (lf 1062958374113345606) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 129755526299716) (lf 15369543845) (lf 15369543845))) (node (node (lf 48932092846103) (lf 3391869) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 116559910174766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 1152996279987863560) (lf 1744981) (lf 1744981)) (node (lf 15906480301) (lf 8560181054193896308774) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 11074084997) (lf 17249001663) (lf 11074084997) (lf 11074084997)) (node (lf 56628003266567) (lf 138550679928886) (lf 56628003266567) (lf 56628003266567)) (node (lf 4228243487) (lf 1153006726154289164) (lf 4228243487) (lf 4228243487)) (node (lf 119311441666201) (lf 8707800028486463782924) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 42333143932933) (lf 3522847) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131661) (lf 86871887822876) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 1062939682415673380) (lf 57729259987013) (lf 57729259987013)) (node (lf 12986944728738600517712) (lf 972859988790083606) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 99516339626117) (lf 3424597) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864357) (lf 98967321215016) (lf 64325255864357) (lf 64325255864357)) (node (lf 112713566560397) (lf 1071984265065775208) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 135253889826896) (lf 15638257831) (lf 15638257831))) (node (node (lf 119309428007049) (lf 112160387203096) (lf 119309428007049) (lf 119309428007049)) (node (lf 11511025036863824265240) (lf 112162400469046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134705007239381) (lf 9445777875628221857800) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040960209) (lf 1107999865461932080) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 4764852231) (lf 17249050849) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 1753174) (lf 1384489) (lf 1384489)) (node (lf 11806492703664705601584) (lf 1107970730014720014) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1810643) (lf 114358739402766) (lf 1810643) (lf 1810643))) (node (node (lf 7527046286980775231620) (lf 3359023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763674276) (lf 7379562406379015110684) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874249) (lf 1107976778201088038) (lf 57729796874249) (lf 57729796874249)) (node (lf 876645) (lf 127554355527716) (lf 876645) (lf 876645))) (node (node (lf 47830836371475) (lf 3539291) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759972) (lf 6641611587432091074604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436432455) (lf 639585917098639368) (lf 5436432455) (lf 5436432455)) (node (lf 15638241481) (lf 140753998184566) (lf 15638241481) (lf 15638241481))) (node (node (lf 10478164980977407000588) (lf 92369580261406) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845361676440) (lf 112163608428616) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 65426915254343) (lf 9445408582657800060940) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 8560262135479863541828) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 40134926082057) (lf 3358983) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 9297915701458217795608) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565910847266820) (lf 747682760361295894) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 8389369941) (lf 107762072190996) (lf 8389369941) (lf 8389369941))) (node (node (lf 3422724115) (lf 3211577) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971431) (lf 9297915704756752678942) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502109321) (lf 1044936279022436408) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 15570108464) (lf 7047258149) (lf 7047258149))) (node (node (lf 100615985488007) (lf 3342697) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 9298023798844391161900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 6789140484234552836104) (lf 14027432137) (lf 14027432137)) (node (lf 13429788191944845590604) (lf 8560181053094384680996) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10551960982613777399822) (lf 117659019165736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 738675560167014408) (lf 1466539) (lf 1466539)) (node (lf 118211661586583) (lf 7305649320498383061004) (lf 118211661586583) (lf 118211661586583)) (lf 139104664461493)))) (node (node (node (node (lf 872488965) (lf 70926889558125) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 138550143057966) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 828747552983023628) (lf 12685058205) (lf 12685058205)) (node (lf 53332287234073) (lf 7674728317161321299980) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1138699) (lf 3424537) (lf 1138699) (lf 1138699)) (node (lf 1044936279962452104) (lf 112160387203096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 56630687883271) (lf 15838961772) (lf 56630687883271) (lf 56630687883271)) (node (lf 6376054815) (lf 8560181044298291658772) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321931657363) (lf 3211591) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 117658348077086) (lf 12148170899) (lf 12148170899)) (node (lf 44535388921925) (lf 972891876976427088) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986815079) (lf 114362497499206) (lf 7986815079) (lf 7986815079))) (node (node (lf 48932092846089) (lf 3506557) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 7674728314962298044424) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298226494919463764140) (lf 1044936275599491120) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 13221601413) (lf 140753998954686) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 1572928) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581247) (lf 738675560569667598) (lf 1581247) (lf 1581247)) (node (lf 123709622395033) (lf 9445705820233207054348) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9887797121270128132100) (lf 3260709) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59926672416805) (lf 92369446043676) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453641) (lf 1107975678689460260) (lf 44535120453641) (lf 44535120453641)) (node (lf 12987084341976316444752) (lf 9002839852772854530070) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 6641530511650192507012) (lf 3539287) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7527136365566029725736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724033677) (lf 1153051257381847148) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 130856380121176) (lf 16577781959) (lf 16577781959))) (node (node (lf 7969822186296669536392) (lf 86871887822876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974297) (lf 123157516910646) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704738771093) (lf 7305550241306580729868) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248919785) (lf 1108004263508508720) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 79187223900077411688054791) (lf 3162371) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727112241189) (lf 85772107743256) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304824) (lf 747682760227078164) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827019) (lf 7969741115451901263886) (lf 1827019) (lf 1827019))) (node (node (lf 3154239499) (lf 3178801) (lf 3154239499) (lf 3154239499)) (node (lf 1062952877763625100) (lf 9298023790048298139676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147973) (lf 108862053597232) (lf 128106595147973) (lf 128106595147973)) (node (lf 1594336947366314084) (lf 101166210285606) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 87421443301523) (lf 3440993) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 95669054717996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5033746447) (lf 90169080578056) (lf 5033746447) (lf 5033746447)) (node (lf 1049465172316979368) (lf 7969741127546529169444) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 103914386137229) (lf 109961766567966) (lf 103914386137229) (lf 103914386137229)) (node (lf 1007677) (lf 9298113888429124780108) (lf 1007677) (lf 1007677)) (node (lf 65426780905495) (lf 101164465455116) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 8560226107782356140102) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 79791760605869319544422404) (lf 3260681) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 7895981166252251250712) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 936833944711200790) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369885) (lf 134150351650836) (lf 8389369885) (lf 8389369885))) (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 94568603549726) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 891820488761327684) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 107764488110136) (lf 7852564549) (lf 7852564549))) (node (node (lf 6715326495144419672198) (lf 3211631) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 116559775957036) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 6789149491433807593480) (lf 1728595) (lf 1728595)) (node (lf 13429788191944442740780) (lf 8707836070477622345764) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 855771350710796430) (lf 95669054717996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 882790748243132424) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 8707601870102859120652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1135041812513980596)))) (node (node (node (node (lf 1409392645) (lf 114852565098911132447113276) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631073957) (lf 116560312827956) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16980091037) (lf 936833944040112140) (lf 16980091037) (lf 16980091037)) (node (lf 12691760790363645214744) (lf 9445615748240659480588) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 11476770955) (lf 3473693) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 9298113859841822457880) (lf 11611234443) (lf 11611234443)) (node (lf 126458200129735) (lf 16509788278) (lf 126458200129735) (lf 126458200129735)) (node (lf 15101321375) (lf 108861718052886) (lf 15101321375) (lf 15101321375))) (node (node (lf 117108525670547) (lf 3457357) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308920467) (lf 6420241649148895789096) (lf 16308920467) (lf 16308920467)) (node (lf 59928820162573) (lf 1098992668690514000) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927751) (lf 130855172161606) (lf 7449927751) (lf 7449927751))) (node (node (lf 101715094462613) (lf 85772107743256) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813337) (lf 112162266251316) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 7674737322161552801800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040943791) (lf 1062957271447273520) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 7231862348606289805445) (lf 70926889394241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127004935774343) (lf 117661166649416) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819226783) (lf 882790748645785614) (lf 12819226783) (lf 12819226783)) (node (lf 1008925627905540248) (lf 9445795892225754628108) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 95118293049477) (lf 3211559) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651596) (lf 7822194192156302082076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852101) (lf 882796796832153638) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345441489) (lf 9076734915458884042774) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7822230220957683957892) (lf 3277145) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 7822320299542938452008) (lf 103916265447589) (lf 103916265447589)) (node (lf 130305886822541) (lf 5460866824533992112136) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621353597059760200) (lf 130857453863016) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 112163071557696) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002018649834406084) (lf 9445372553860781031436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153052362330144976) (lf 9445777902016500924472) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 13355786375) (lf 3260675) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 7822131139562495524888) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922744) (lf 891797948303196180) (lf 140750441922744) (lf 140750441922744)) (node (lf 1663131) (lf 1098956382188994574) (lf 1663131) (lf 1663131))) (node (node (lf 96217938911367) (lf 3162419) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 112160655638556) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614601) (lf 129752774836272) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 118758396592166) (lf 1925351) (lf 1925351))) (node (node (lf 100615985504407) (lf 3162467) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638441930791) (lf 7084369473998944649260) (lf 34638441930791) (lf 34638441930791)) (node (lf 12322920488879407054862) (lf 107761266884616) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15906726059) (lf 891802890870849572) (lf 15906726059) (lf 15906726059))) (node (node (lf 990895282651873420) (lf 94569274638376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 94905178124558540946620442) (lf 117661971955796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441748167) (lf 118756651761676) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 9002983994349209714758) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 110511187370119) (lf 3195149) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335497) (lf 95667712540696) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377247941) (lf 1071941933532561430) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101304989) (lf 7231862348601457147924) (lf 15101304989) (lf 15101304989))) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176664260750) (lf 7084369466302363254814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560226109437932765320) (lf 1062957274601717828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 127555697705016) (lf 16443580645) (lf 16443580645))) (node (node (lf 7896026205551489900678) (lf 3195253) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 138550008840236) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151123) (lf 9445480638052814864392) (lf 5839151123) (lf 5839151123)) (node (lf 139104127639757) (lf 936839987327270950) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 8191210140077751713934) (lf 109962706092076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 1044920334828765192) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002144061472918) (lf 8707610877302113878028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023543))))))
set_option maxRecDepth 524288 in
private def p34127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe528bdc02b227945e637f8756a2ef10dc81b51758bd212928b9c00b000e05da8b8c25f0466447c03b516f8e36014411a497981da061c1b0823502aa230c44ac979112945b614584f901250d5e03284a286a70d5c1f18352a2d719e48b4c69b0d8541560359054a2cf058435185faa2cb049c34285c2a2c7179c24f51618c9a05fe21e883682f705fc007817aa2bf0e9c8ac515da2ba457c767826b1dfd457e13782771d8945766b38d5d04da355a7a6cf4d1da60ccc73d515b88521a4c86b515995020eb45cd47fd81ea04da3fcc7fd0dba1fe28abc0110176404a8aac67d0ae6454e42786c6919b25ec46651518e321d128a7c70f044945362d58660a297027406351498f9e1fda1bec7cf0e161fda0fec3e707c21a7c0fe437986fa0de41fa5147887610fc126514588720e328a1c8fd12dd450601082bb041144fe3ad8796a27b02740655027838e409c3305139823e44e289dc73904991b2e33c867b09191b26365864d0d9123a64c388e8a2731a142285137859e0b5c14f80c883bf07140ef5135813a0322899c1cb038a0322898c5830fb125fe4c5897ea25f0274071512d853e004a895c363046944a62198456a24f015424c498192f22602892c31507e9448e39a86e4a24308d488fc0e910e1447607e85e10b19446e13f91198e6a0174124511780ea22ce4599115931621ca889c96911b7261446d51118e8608cc887c0e912c9235e4c488d6a21b24544c48870a2170a7417c492f930e24ba884c4ef220f00c42455105a09e0832225c427089520663348818a20722c4880c989122943fe87f91011dc20944767510184d2097476050ff9d863bbc12b8ed4a1fb000c05b50fb80b6023240cc80f103126ce4d989ab02a6268287cc6ed098211b287bc881116943d63e88660a1e70cb43778025041543c637684c50e8943be1d788bd131223b2876c7f1104d43ae07a8138a1d3058435181fe81a31a942218838819b033400480d092bf10ec4af50d7a1ae1ac2873c68108e61512872c6a1101220da871c83507020c02870c1c1085a051c0f650df838210bc06c81eea157109c85550dd8fda1f9c37250db88121db440e50d98d66435e22790d592b2256c48241fb838e07ea869c4370d3a213441b8731082619f4868c8290eb60502867c69d109a433621b8838a197176c43388a8a19306fc358859903a1118634388288283209c41487cf0e0a1b9209dc13b0016050222fc02f0e1a0d0c1428222812b11841f0845e812702540038092a18f00ec24350c58b12003c2fd85f90e6e128a42ec87310b7001442e885aa1871d8428950c180d2430244bc987112d43062fa8737094d42fe220883aa17b1c0424250bb86fe0a0412550b98e2a1d1a85bc6ef041142d621e8834911f16dc31d486390c6223a2dcc5e7094916a62d485b90cc142ce05182ed01c142c62d185ad0cc142be3408548a15b0c541c750ab87fe113a854d09311dd429e4c48964a14b03d40be48f192f223c2851c03d002542862c08660a107420c30f509f89ae422284cd0990e89427614e82cc9117262c445509b9896198284cd09312cd425e387803d091124464a88910a12b24ec849c98b116542463e7880ca11f0c8c1e4508d8bd2136c250508b89ba422639684a2a10f17a426d84a4917700e41a5813c90cb219445d40a78396029a842d04708dd420e4b5893f92f224fa840c73320db1cec17d48a5a0da229283fc55d20fb21a4455507b849a1cd483cc739107541de39d84a2a0eb1ce4125507381f605da838c0f502ed41be20d81dca0db266c4a9506b8262047c009412b823604ac00941dd8d0a0772834c6810b81419e39d84a6a0cb1cec126506388221172830c90f11032614440505f88261172491c99b124522364bc888c92e726144b9505d8f9e1fd282dc67b0a8926764c2899ca0b319f420c8828a0af262c48650558e76092a829c9531267266c499492591362552434c869124923264c888c8a0a3263c4aa486790ce24d2821c1c52085413e48889511171413630f890d131624ea450c6891141412e47289871139410e3459042a0931d14823c90d1316259a822c1c70396038a821c41f03bd41064728987132540fe14e82faa07b21ac4cb503b81521d948195039881e115a81bc3c11fed40d606081dea0670a74169503187ca0bea817c41d0f2a20aa807c80f201d40462129010a05b4064226502b9202226e4c8889aa053037c0fe502781fa07ea471c99111c540962958660a04715e42ed502182021f6c2e1501f862a407614e841507e9406e0df867703a140664c78900a02f105c0928450a02b03644eb501383be076c20b813ca0230c441b7500f8cee206a806c12d0375257e0e3815f03f5241e385848a81d3262445e40e781ce0034074486d90da241a46ac86d11a9216642c895f0dad23464bd88d0919f266c467500b81ea004a804c09d200f028c1695005838e07f2801c5810b8540061088292931f26444c74fff91fe3ff64cd88a4915b256c4564ffb81520b4a7fcc3bf1fef103422b4ff5882a0b3a450c1c5018a106c0ef486b90d622827f9ca050162291a0eec1c5024e0772229c6e30dbe071c0fd816102be2032228c1c503b90f4622983d108a13fc60df866b07fa07427f7c1c10d2610a40f64fed811206ea35bc50d0a851ad635b86430d693fae3b183f30cc1) (ReplayFast.packedGroup 6 0x1d1e3a486cd0e8d4936076801f0132216a925c5bd120d48f602f84a0975b2f4c0a98baca46f017c86949f18ace27c2053c50f014d48d66548660a457147423652059ede3d5412e8f5ea403411c8e8510fa21e4742842d1d10dda009c84251df87ca11428edc04d05be1c6c11951d18dda1d0a8e3c7330949471628e90f8a373154c764517d90aa02528b8c43b22bf1a7c8024f638cfe076a7a8cf511ec609647ac4f5184c209cc7a851218e6a0922871c88d0009436e39d84a4a1a71cb425250c98312471a81ac66b219140a60239170a02712f48be501184be44824cdc43d21c526460e2901293171c6c91a49898dd248f2392c71b0e49261e0e3922a930b01548e8497b897248024b1c0432409256e02391de92b301448e2495180aa46e24a7c05523b5252e222915e9293203c86d4947a1a6433a0e8c1bf03a107a60e081e883df07040f749458d1240d240fc80f103d074e0df81d283ab06fc0ea41cf837e073a4a0c39b202107c60e081f083db07040f641eb838207aa494c43f2051206e407881a903b203c40e4909898a48da079c90901e522be48488ae91472424451485f92b6217a47ec95b12b121ee47e887a90c32544430491f92a2250248cc9511231220e4a88882813725ec04d48fb92f6247a472c98711c9237e4c888de90fb264443e48e19336238202bc99b00ad239e4cd88e691f32614494431393160c4a43fc98b10fd21be4c4886e90af262442b46d792c61b5a325c94f0c9523de4a4864a91eb252c32548e1928a192a46fc9470c950f7e47d83de911323dc1ef488791f20f7a43ec8f507bd0c4e470831290df237c18940f3911203ca42fc88701e5026e43e809a80af21bc02b400590be001242bc857000921864308004a39f07148e752498e66127a8b5c62522d545b60d7916ca34b01548d251418dea4502874c1c721d1437e34c90dea1e709b4879508d80d24232843c069210d42ce03190b281ff072407f41d9838a07620edc1c503b507860e281e083f3071c0fc41ff838e07fa0fbc1c703ed403e205900ea0eb019c83a51f78e6e47da85dc0672175491e21e90e4a0cb01ac832502f8d0e40ba922c5370911490e1e5840d079949060ab8012a463131491842d78e3648bc11a42d185a20f9416b523989b2128a4a6c05f094d0bd632583df05ea253290ec4c5243948de013921ca46b097491a51dd80be46de39984a2a2371c5c9179180a14f1c6491c90a722a1245638391b6917b262445e891523ba08d280fc439203d0bd64ad88fa85df09fc02e911b0e6a0bbc17a9236a47f0c8c09e48c791fa231a91ec2730e85483e130920ea477193c2fb5239917a245411a849906b2172c0be523784960dde1bb83f4a46b0b84888523380220392918c02721e2411c90e50ef84c243ba392c2610e4a48be8878744a45b00240725075871641d2915d14703ed48a63769150a44f216c48b52258702488e39c8246a2af1a248ab51638e6e458a910c955125b2644496521f8646045290ec6ed2309486e8158448a4331ce41c09090a42f43d433080fd0b1948560359066a29b03e433045bb8b764532909c2e5046548463758744a41f1c6c8e1520d80ce0e2c89d520b8032064c03b52098ba2126249ac64b126a261c4a4520786fe4152902c71b23bd480e37687150e8548063759150a3671ce48d9514390f6450c3a151ffa28621ea8fec90d00ed47960d491e4a3f7447c03845b98be216e28fcc72d0952128a8bac06922e9169e2d38660a3ef01a42fa84a492f301444bc51f58d02170a8f9c72d23e3017c25151ef8c222a724b8c98b12e122164c48884a3830ae43798521238147b646b830aa3d703ac16c830aa3d3004407551e7835647960168090a3471c048d151e390921a7436351a38b6a468a479c99b11e60f7a8f0c437109611728efc25b234147760a58498a3a3174412f872723a2476e1b091a4a3b306ac016808ca3af10dc7fc51d5922a262449c861ea3a71cb427284a28b93067404845c58b8a193c2e451d1a32e12628e7c68503b5473632d86570bed472e1f782f891af235c45e51c98e5e0a0c8dac4f12369471e013859701da11bc0aa890b1123262444851c58d9a470e1b08234a36f00dc8db51c18eb21dca8dfc345027546f60768154a2eb1cb42709174a3770b6407251b986d245fc8d29197a32e24628dbc53f091117b629e852f0cc116e62f6866087131cac27085b8870b0e141c483f492c3262c4b086d6a36b1c043ab512b8022033a392c725225501ee22083f480f301e4000807aa3670e0412551b1803a11ba852c19f2149445644d88a6921b445448651af83ae04fa8d6c01d231d46ae3928369046946a639691a789c2128a8d1c03b234546963938234a1771cbc85d51a389da122a890c18b06c2448403c51a185be08ca8cfc2d901d5467601990ea8e471c8c2e78498a337110c8b7c6a503f525be4b788c6a1df0d8419890ef22dd46664068731219d465e4a888c48bcb17942f08660a32b44044b2519385c208ca8c8c6e30fe9463e37b859508dd17fe26c91068bfb17f432a85fea31b01ac83b518b8c5246262c085faa30f1f3c38586e4a30b165c23751838e1616cc884518186d245ba4b7c8fd12de1d026f8c01b002e37c28bfc7230bae12628bed151009225b403b887992a221e21cac1a500b602421c9c39307d2)) (q (ReplayFast.packedGroup 6 0x10347b75397886611729cac5a50cc1249e34d8926a727100433680b1022607529c8c6790d894e3e1e28094a71b21349c5c43720c54e269c381d4924f189436248d591aa249a9c3c8fb113d4e160178090a7071cdc8f853818a2619827fbc43107663fda9bfc23705f14df6381821e843b087c10e86d9000e09229bdc06909414de621883bb08b5443602384bb0e4e01dc8868498a6ef1bec96c49a1934e03644d05375805e088291bc88709ca059c048488789ca48da285d2fb065e42a21b3c04300e10d960c892d502a322cc03c409b90e621c484980e9220208248d2849905660ab41b3836502a2221c42d850b0135402e030900aa6e71c9c1195371a22e4b629b7c87900f14db611280c502754dae0319208a6d316dc45d51e980c247a40c053678036445c99e53658e364d8e3778742a6c31a7441b535f80ca46da8fec01d032e47f48c7535d8032482c486921ca4cf166c933512180c644829adc71b0e894d6638d90f0a6af104422b453d806e14f424453558032131c8c25353806a08829a8c4cf0e8d4d3e1968204a6471c3c991534d84ce1be41998071269722cc105530780724c1a91fc6fb247d4d263519004a68f111c1d851af806646ba9a2c70f007a4ab29a1c0390e1a0d2c1115341806e121a932c4d524c94cfe2f984a6a67b1bbc96c533b8e1e00f424653398142430a99bd2bb00f14cd603a92bb90f24aea999c719097a006c998c6ef26414cbe00e8076a65b1bbc38a909925b14cae00b9329808601d2993c279240d4c962f484d521b54c8e01e848aa643450c03a45df8bc6177c3305293a526082a98fc51508d94c7643c896d21714c6e0cb8078a633134c92253178df611b41048515055644f298ac70109d24912989c03d255d492e01d924aa48b00dc922531188de11b4987c66d0af24c3629388f591f623d2985c2b506154abe13e92aea5cb1c0497251938e42464a984c2b5016d4c1e1438703260b0d04111530380d6427a980c72112b54bee19792faa5ff01a484452fd8df611b2976c72d25d94bc6390801725e14bee37c820aa4571bec91552f98a1a1d8a97bc315072142a685483aea5274a4c08a488d911a230a97ac70109da1d5a979c721008e4bc61728075223e08ca977c7030ead4bb626e8356a5d71cb42708756a5d31cbc3ab52e780ce4aba972c4d709114b8e39d8248858f0cfc16352e180ba024296fd22d01194b7625a8742a1f7069487d5049a09211b296dc059013a4a2296cc021056a082296bc36116654b56013832d04150e5627c802f05120e528e1c05123854b4e2f4923ca5a31c3411152bf805212bc95f820aa5334a644b352cf862a10e41c851138616444c3a352cd8c9a17ea965c6d904414b2620a9032a58f056c07f52c580b6068c04852c3851200bc02e92aea5831c0c1104ff988663fe295fd09312ce454295ec73b24714aee4b68746a573195436152b780521bec8c2832d256b244c432820aa56309a426292b0858f0b1c10e52b38ba212cc24c52b18df60824827846ea55f1cbc38192ad84960924111901f044105160a28856a55728fc4d6814913ad4aa61f582d2a54f00c4275808ea54b1c3c11052a39c8e17448ea522781da026400f9226a543016c0d1808aa44f489c723529f805e087294ed0f325371bbc84c5299a126082a94bc05f09ca023a94ac05f23a54a4e44688b6a52300c4278808e96630e641c9836116614a3e092928d882e1a24228528b80521bbc3a1896720ae424c23682090a2a0aac8bd523f805211bc105858f247d3aa638d8ea88a9b1c6c13182328a8f151c328854ca4d703a494491a5002249aa93dc02724f54a26393805501d246ec1195287949e2944942c60514954a0e3c787c2a4130bdc900c7350499448617b91208b6348048e2458b8b161f5c07f45a78b62169a723c05324111d7e1398a6a8c33186472342c5858a1d7c04f52818d62237c4aa5257862a0d32902c60d149d46e618e9130a1ff0a943725067a08e1d1a30cd2570c3141862de848c813f027c15446198c323b2239fd0470e7d186630c805d20cd3dbe21b845c9cfb10d422e46199c8e495c30c47498de6026401182b9016e418423646199d8246e490291b90c3212a494084e31edd18663a491b909523b2c7b7805f09b243fc3018ecf0c3239f23a4cf51237212a476187491d9d48162728ec89edf48147b752819ec23dd493fc25d0e913dbe7af87491edd49f628d90f8a4f7165c23552798cf61b0293bc43d07e949d633e8822a41f226c7f8511b8dd61cfa887c6e90e7d3da6028920e9ecf0d142df4f658e66129a7aec6790b811866025871b0e923d847ae86ed21e2446c16b896512d63da41ac80e9127e1cdc119909105ca3d9c7b28595105a3dac355862302961862754d10f23b539f63a48f611cfa3d723a4c74923b539f638d804d0dda43c491882d712ca0d6407491db1d52429473e474981d21d22939c44324e31a94802526f92ca4542936c75b230d49ae1ac817ca4d3048407f51c580464712933c6f708dd49962da848aa4c71bb44c552618062497e3808488a4bb195c363525b8e361c9c7b752598e561d5a92bc5531d9546568ca87469eb70a0c02e808e9ea33d447b68f5304ba3d6a8dcd1b91c8d495634481daa3733b2c91e91b8a4a71704928c65b0a89493e32b86c28e4b1bb4392474992ca) (ReplayFast.packedGroup 6 0x148450040e187e60fb4070908da08a0bfa83cc37f22e53fae0e481c7030606440c28ca518da235e1bf817681c3235c0708c828f971a4ca0f4389a3fe01d2070c0e111ae0e24127945f04ce09a4124872f17fd0e261c488d71932513c8a088b511b651340e581c701d630ca1c4c0e128a2235c64c944f0ca6196432f865d1fd600546088be70dea099c10488b101d241e41c48c13008e464a1c4c75918221bd400a8267041222d44b987732126259c45c8879116222448468c230e5e0a041268c17237a518c1c488590f961c763a886e487131c7438f8c2d183a0e249768c211812065c1b351bd8e021b943e588590e3a200c616508d8e2a1d0c25484c9097a134460c8c1d184200ec99290db20ca302c60685cb06b201140c291bca0f30f9c1f982d30396071ca3a8b1e81c3303c329865f28a200c42a583e707e60b4c46b8c99289e072c0e39079211a450445a897311b64704a2680e1187d5136171830aa11b00c40e581c7194e14845a982e301c230da83cc031049e4234653852116a60b8483c8ca0a11b093c018826904a228042908cfd157a32fa46bc8d719312af6397824891af194c32f81cb0392428c2a59451007200bc00a83e707e60b4c46b8abd18322f9c60586f3211a304c12487130e5e308c13a944ca11b096c8464abd8396071c15c8abd0a422d4c83c80eb28e141e632c83ed20f2092255ec2b917ee2af465f82490e5e33f413a89de957b0b8412d8b1e91af00e401781cb0392428c00a824f042251dc15c8abd17ee3174a3c8cbf05c21c84023830b11ae08caa3cc24f03960724851827904fa339c67e81910e2a51e4a3ec98928f747fc03c547987da0fc425484bd099e134467b8cf919f6419486d873b210e179c1c84abd8572071429086f323822d4c55e8b5b12ea0b84488846d08e2044c62b8beb04fa13246325477849e00e401781cb0392428c00a8c1917ce302c379908d182609f46118715289942360e581c705c21c840238233117e231482b887926aa30840758c090ab60d9c2aa8c1d030a307c8468c0ca8eb0b8c0758c08a89f51cca278c26a8e70ad415c8caea8e351c417182df199551c632f86590ca6197461c82e1213551be0e581c701d551b665f82df187d51ae1278c1304a2097460892c1184551a688f8074a8cf0ff4a32c4290899518ea31851f0a363062a31cc1f0a4233e2a30d45d09e2517ea2f825104ce2fc2a2fcca104b62fbaa2ed45d04d20974650545d995a0944663545b8da61d02a2cc0490e32515e3769320a8ab09a484c90b6a8a7424c4b38740a8a307240e58012a89f0adc608544d839607248518c19002a00bc01c8be71816132484287430b3625b461588790e1a512c0c88c1704f2087aa25c1cb038e0d9c0718c08a3ab05240f550ed8d06106487647238b9e475439153458e7601ac9a2421f8686087aa24c0b103a5511e09683c3036d51163d184a2a887184452054418ef61e1c372543f8aca199c05881d3270e4f6aa1ec7070e0a16faa1dc83f0cd240b440e490391d2240aa1cc7610cc150de33593a088ef15bc23b8504a86b05ac0b88012a867160431385c0a8070d2ca01543185460bfa9edc66727b550be3c287790dc950b63f487ef0dc950ae21d86a302e607ea3fdc6e10db21feaa14c50509fa1cb425354278d4605840fd54258f620beaa11c74b093613eaa10c0c103c1507e0f7941d914a1ac2a0dc629281150667e58da909623f5aa0bc23705f950563ae8512a827107c41354118af218242d053e18d164f82a00c68b28010afe1fd8305057d500e386822486031a2ca0142fd86020fac17e53f3824e473a9d4c41727e5252633393a912910afe14d82bea81f15e4470540d846e0e4aa05c849280f1e94a0353f990124fe2a04c1270b814c36336930ca80f110441c54058cfe405aa01c1252801454e33e869d22a5500620f84508d871a6c31686c290a719f442953ff88660bea160c3030581115e21b8456a7fb00b404753fb882620a24c9d1f721b60e3a497c92f13254fe60b38390a7ef1a7436253f58d4243329f9c12503b14f8e384822091ab0bac46a855ea76b04049da5037886640da9c9c40727261f7c451899927c5214e4298828a7e31f542c653ef885a051c1b953ed86fe019c83853e9881a4e5a465d3e905d50b062008311073a080c19a88cb05814fae384821ea7d322b446953e78ae219ec8f149278cf2249a9f2c85101294f8e3b68673103d4f8620f8828a7bf19cc4a453dd883e0772465c8e511954f6e2848526925f24bc2d048618482451236bc8610dad4f66401880727af1e243be86e4a7ab10143ef881aa77b10749de53d3853a110417f53d18cae15229e7c707091508f611e838ca79b406440e45238a12148a9e5c69d279321143625041880a410440d53c791d222a29dec67d27794f163858488a7871cd412353c18f4a110417d806305fd4efe2c280fe9263228c49853bd909e4eaa0f8c69901b207c29ddc40b0cee1d9440e53b9841e0d3a9dbc5810bf14ed63ed835086db08a41b653b38d3618b436253b18a12157a9d7d24f0a914eb6031801291d7234447553ab8f1a20a29d4c99711fa1ab29c2c285270941f683e855ea74f1a7c4af53a58e6e127a9d1c8290eca149a9d0c10b03a141068208336a73f03642af539d87de0b3a9cdc0a903a94e6609984509edf))) (q (q (ReplayFast.packedGroup 6 0x72c8518013007232046808c5d18da42e2a52c6e30f2d31b600b896712da415c43c8079237a060ca4f8c6c9903005c13a8c8112ce25b482b88792956471403c91bd0306527c63b4c81a40647443898717190234ea95dc27525765292a55c1c90396428c009803918c2471462e4c6d8392072c6368c772146471463954a5802e01e499580750306011c022949f18de521c618545784ea0ad499e9367116a22e4021804511b621e4185807905b2060ca4f946f1861512e13a8c2128ae5294608801b289621e44b682750e8d512ea25807503060114a5554a584ea515c0e481cb0e12428c0098c19002a00e460594a5289646f40c194aba93e3032a52c87310f2415c4b69267240647446158c290e2e1c6c3ad8c2d18261f3c89154578392072c60e94a90e3201248518c19263b0074a2b438997da529400187af191209d432f86590ca619741c494a9263a48d49968d10a63b005c13a8049266601d498e8cb2a953304460e933380924cca1c4c0030f5e322413a81c90396428ca548c191852307400e920300920e22a54c1cb0392428c13a94ab1a02344438c94a8a957072c0e490a304ea1c5464694a9802e47444b68879294f01d40248c8ea94b32245f682750e7e324c00187af208a136c64483f307ce0fb41f882ff13d22834a38873b049a436c84385e7072209e41dc82cd14620c144ff51bf80aa262a640c5e7094d235e134933c8ffb179c90c473f991207240e5873f0ffa2f9c5fb90a317de09a499e909312ce072c0e490a317de09a43a347fd991a322413a81c9038a072c85188d718221bbc00d874712ce25b484988790416512c1918183031a064c6068c0b00761ff246bcc810396072485182752576005c0e481c700f201d40c18197031a011c6528c6d11ae3282640c275267a424ca53473f8e7e3222602c04909311cfe39f827525761cfc13a94a520ce09d400e86ed08c62424237918f0b1e322c03c80750306301402381c5199a46fc62b4c0580f206340c181c90396301413c8c81007e004a640c1c5038e3202602c1c5038e01e403a8183031a01246028c81a7da04ec1a28c80980b317c9038c50980707240e2803902711cfea5286ed17ce2fd401194a9049e09a412e8bef17e21cfc484918f17d64d0c601473fa366301438b873ea95352a438987170e3630145f883812366093413c82d917de0ad488954a980461bb40e481c50e8a48c44b38beb20ae424c237918f26ee163c6018bef068a00e409f54a584e65294a53c9670e8d529613981c90396415c84989090e8e25b443c931b17ce2fac9bb8bef0072004aa51c75b2245528612b8ca29ecf07240e286530cba04e47b38136a93f07240e385e902f1527638384e7293714d42445497809209aca4b549984be525e0cb807697b71aac5ed54958dbe1e5a974c70109da4ba2a49c8b300e105460a891408007000c64454918a3a2802001c003192d523e26d91b69573099c9bb88b910f201e41b384c90962130c55c51bd808a06140384ab99892343c68d92ed1a59038604c80b680070f9c1f982d328a203840018bed157200c464686530cbe00c42a582b92379522664784af19292ae600a865f0ca62f9c018802f005a152c60c944f1822302c55c948f18454876a318b7495731bcc13490b71172424c488896724fa487460f8c2109ea46dc60e84af22a1236625487468007000c60740b398221bd4a2782091821000e0709451002a0f9c1f982d300062ae446c80b32642520e8228c46a64301243748275097a1c6499040b380920ae400a809916b6347c67e803d007632b46328267228222c445a88b910ae220443c80b3020601c268fc4b10e912d6e3748275097a1c648a1932a91b300545ad82b91a1a09d468f8873117e236418582d9290600ec62f946f1882476c1b38cc1030a064439a824d18ea0dfc67454838cbe194c2a591bd19ed347e374865f03921964329865d0396415c8499141246a428c67b8521099211b25adc65f0ca61ccc25184a909a6152c5ad90451a3d237643c88dc9a3f0ae48de8c3e96b71d2467e827525764caa55cc0030572514400a83e707e60b4c32f86530a92524c28f94631a3200f413a8ecb267a22c445a88b911b621e418582d928de310c021949106cd000e15c80e128a200541f383f305a6197c0e2865307e2520c10086f504ce4b6445888b910f25224a4a8549000601249b88071096212dc67c8d1f00760d54630833315722d6c056810310ad000e32f86530a92099c37a92d9117221e445a888111620ae400a83e707e60b4ca4b84a9000601c4a48c015038a28044dd851f28c602b401d885702063182001c003008602dc28f9490a92f099c37a92d9117221e445a888105724dc49958003016e147ca318c431a12135c9af54958f660382a44d4890f66524e15c83e707e60b4c32f86530a922dd2a44c2670dea005428f94890076524c25484e909ae4dc40248d08a927147c28a82670dea4b6445c8879217a16cc3d98c611a2a064c03c836709765246621935f1a11520e07082b907ce0fcc169865f0392194c0e594832146152ca47d48916e95236236948b921a01d2a44c7b328c5521e0e581c7290b0bdc07554838572520a3a4c5210e91520e3d9948187ce0fcc169865f0ca61524765947f8a3e2802a3cc2b9140151de4ba891108d951d684988d8a37b) (ReplayFast.packedGroup 6 0x2c44ff4c01810e26e44f580b113bd2ff60e481cb0062004a5fdc3f307da4cf25fbc2b5194d2fc65f3814497df00bc0094beb86160ad47658be7805e5142596d493269d2b665c38c1c828b32240a294ad165a2b640018bdb8cb20fb43d58b9d8f6e20e25c3c55118512b6632f81c9038a194c0e581c718462ffc68c8d0d002e12dc0248b87173a0ad465690a30a8a13fc67e8ad90156004c01c8c6517b621cc03a807304b609c40c18185198e52cc6774bdba0ae216c083846a973b308c5ff8d191a1a2e1c02484b7002e197c0e481c50ca6072c5ed8cad2146151427f8cfd15b22dc40098039042e31945ce810b022601cc486846a97b72e1c02484b7002e099c03a887310fe0384a414b87809212dc00b81c90396071c28e8cfd214632b413382b500ea21d446d855323d6311a596c145165a325259bc4c3297e2fe2596c0030dfa2cb4a5686590cba427c59b8281240e4bac8d985fb2852434a59bd1f9213e072c0e48b2d002652b4644800307ce19641f68653211213845c387b70eaa116436092e305b22cdc60f8c17184230bc1388b39888e1aac59c4b378cbe194c2a28bdb04e22f9c67d8d151a5214742238b3697cf09c40cb807910e621d48e3905711b60c342238d211a0e32e428e803924f631a25edc6530cb21b046758ce719ea33b428e8bda979b04d42e04b878cbe52b4329909f0a8a000c6448be717f62fdc28e8bf507ce0fb43db8c0708b2111c5df4b5198c6065c62d4b2d979a47e45e680030f562fac6928bf1295a2f9c5e68c8907e607241f383ed03960bec60082e1165a428c26b82cd17de0ad45a84b2d97f62f9c32f86530a8a2fdc28e8b2d0eaa2e1a5f5cd2517e252b45fd8be7179a000c37e8c890cbe0fcc0e483ed0ca619740e5824f04b2517c5fa90a3260e4bac2a28bf717d617045fe851d0b2e1eac17d8c0105c22e22692c003179a1bf4a568c890cbe0724329865d03963494127825b04e2517c6098cc3197a428c98392eb0a8a32fc2e08c57198a14742cb8a449a4b32245e680031a4a304c02394b92616482403a887101d2464c3d58c28a61752e46928c13008e32240e481cb21464c2c6f88c2900ea447c8c954b99a4a304ca568c1f19122f340e481cb0986133460c8c2121464c2c8d191751be230a46058c0d030a469a692cbcd23f23492985cbcd23f71eac00151a9a616329a8d3c04723f6464a692cc89295a2f3400194b90f56005c0e481cb297a004c01c91a7008e01d4439887120ae03a48c98d1d1a02319c28e927b235234928d3d4bd039607240098039002e1cb46618cbf18ae1474a60887320ae49ec8d38cc4a98301e48de819318de45d466254bd802e52f46618cbf19424ddca5fd04f245552f600b804700ea21cc438909301d2464c65993771a0152ee6618cbf1942147415a8b70a973427c5e6d4ad028a32241f981c907ce072c6118bff1a32331c12d8bcd19fa428c1668cad05220ad44ef4bcd808e096c00b851d098601d4439887120ae03a423686cd12b608cc5e68c46a95b0514a568c94a96f07240e28039068206b409b54b584e233baa59d07918f531b62738c6ca95b1ee400154038e5620ea99ec2fb28dd482600b801d18311c8e2cb8722a38f21d446d930aa1ef099c1388ca4a0ef43dc05b4df18036005c6084bf984ce4dda5f4c0392805179e2e58c04828b000c83b87af02890e2625491b70712134426484bd24110e265fc84af17ed051600190770eb60e242548c8907e607241f383f10cba072c8cf870721460b340a28be717de2fec15a802104d24cf425a84cb116a2fe45fe88810e664d7c8e38be90bce038428a86e5090a1e5c3f387d8828b0f9c1f981cb03920e248cf90a3059a41dc2548c89038e134413a84cf097a345460f8df11d96342415a933d26be471c45888b9188617a443c89d10132010c63b814506cd41de1c481c9039652b483b90a3233f467c26484cf19f1467e5fd84c117ed41dea5683891912072c0e3907717ce30045f782b504d24cf445a88db289a0c2c8cf8be8a0ef07240e584d104ea132426784bd19f2345460f8df11a3a3b2c68482b5267a22d445c88db10f20c2c1708cc3264a004c63b803b237a3182559d077156552c613a865f0cb2194c32e92351a221bbc99e871528a552be05889f6a95b000ca55c65907da41b63dd883881d70fcc1f681cb038e03ac8368356a8b3312c6338c7f12c603b40c28ccb02aa0d6412654579a4a480c67d4c458086011462290871861512e0748962a41333eca478cf6a0ef41dc1484c6d8b6612125e6c2d928dd1cfea4f8c72871332245f682750e7e000c1c4944b179a31b490493331d96154c8228c36a41309d439e865f0cb2194c32e923526ce4cb40238043008a34446608c4118ea448490492bb86fe0a5a640ccf72666329a636c2750e7a197c0e486530396428c2a284ff18da33dc67c8553208a30fa636c01718da51646844c6d839207140e591c50a3a16c44898b3d15b21c6443d8013042201e401c8b9d0216317a5e6cbed0006322439f8389289609d439e865f03920714329865d039631b468a8c811956428c0098cfb0a8a141401c91c50a3a1704631891315b22f34086887b00f1320613a9367265a011c0218d25198a521c6224c6d8006322439f8bed2896515c6418389000632245f6873f28964aeca2b82750392)) (q (ReplayFast.packedGroup 6 0x236c059830f2282111c65c48dd8006001c5f68c6313be2ae458f8003000e237432f86530eaa1d445908c2f8a9230ba590c3ed07e60be43d9947116ad2ae658f8b5b0006001c5f68c6311ba0fcc1f68c271892277c3aa875115720be466482df13ed2ae600b8041000e019c13e8c7d195e062c0388ab910e633fc43f84890a2a038258fcb5b0006001c5f68c6311ba01045908c271892005c58f806700d631f4687818b00e2156c43a8d350aa6236c68d830f0f6a111c69b4b1f98920fcc1f682f9163e3322590cb5b0006001c5f68c6311ba0fcc1f68b211812308c61e82f9163e304a61ec00300ce01ac6068c1d031612f438c947c931347fc4c44b2196b6000c0038bed18c623741f983ed002e2c8461e82f90472277a590c00718c60fb41f88c4726423104035806918720e3414a8c3106c22c8261ec9f7038e03644e84c1799ee4c8467e4b5b8006001c5f68c6311ba0fcc1f68c17187a33c46688cef16b633a403582f9197a2c7e14a82df163d33466788c1711ba197c3298cd10f661524a3f8cea99a330f41f983ed05fe33cc17189f696a714845a94c63849e09d413890f7258233ba46ecbed0006018c46e825b04e232f246ec00300c6237414a89de91bb000c03083f107da018c1c6806517da010400383e71806318c692801719ea1ef422c88dd180233cc63f8d3d06c2111c5af48dd99a232f4637818b088e01c446e830e99eb33d46608ccb1a5315446614cf5980234746798d1119ea31fa692c0030082304c6008c2898c7000c030806300ca0104003865f0ca61ecc2a48c63199231f46878cf11a3633d639384b72021318e3d98b290eaa1d44617c4892439300e12792c128bd300617091ed23252fc687181148a3314644704985897626125f7c18d0ba244320a2c0290df630049bb4087828a021c25784c51a15051667b8cfd097233ea043c1451a19000e00180870cb20fb43d7906c96eb1c1c01884eb29352b66a448c8c828b12b4691408780062b6404381450f5634620a2c1450392072c5f78b7497d7163c0868c0318c12dd60438c1f19122fc456c8b750e6a092416c81451d9609a446b88b511b62faa5bac14517e2021c64483f303920f9c0e5827f04f60b346318b7500252fde257922896eb3b2c67583e707e200b4630834d065a27e2043c65f0ca605145f88bfd0a8a32241f981c907ce07141f881cb181e2dd4141827f04f60b34009802d010e020c1a68c07185e13045fb8c5d1376269408589f8985f33f467a8cac9803413c2364b87a536235a5bac14517fa2dd45c38c01181712d42608cf69803072c0e48013170e32245ba800317e2197c329814517fa151456c87ab2242303c1f983e7005e0b3460091c51226219446b8c370aa632a25c3cc8916ea000c5f8865f0ca605145fe854515b21cd43d58249181e0fcc0e483e70396004c01782cd170e30048e2891310ca235c6414c01805e07145fb908518022c925c3c4a928892dd6001865f0ca605145fe854515b21eac6448c0f07e607241f381cb19fa1474009802f059a32b415a8b7495b305145f88bfd191207240e28c2f170e093c13f827b1a522b646088c231852306460b80290dde1304901896720ae424c237820b21e6163c1918c0b005a04fa56ccc89028a2fc45fe8c2f170e093c13d8d29211a2b646928d0695b3197c644814517e2194c5fe8545185e2e1c1f383f304f60b341278d2915b242360e481cb0e76004c04384a29a53307c67c8d1d1a323b2c9bb87150dda514a5c3cc91028a2f9c644814517e230bc5c3865f0ca62ff42a283f307ce0b34a288015005a423497182d91a52524467e8ca7210a46a4a3a88d69a53308c60c84c11a51423632f86530a8a2b62842ccfd04d2329a56ccad92922329667b85511a012e1e5f38c6317fa2fdc5c384c118460ad46564b8797fa2fdc0e486590cba072c5c38d070e76004c00a802d1a520ad46568cb30e2a16c41398ca5240e46cc25384a309c617ea694c1c51822308c6148c0b0df609a438a90852406165c4b38c212126138c105811315692e1e5c38d25856a15446594c63983e0ad47654bf797ee3062617c3f307da2fc43978145050642341244bfb990609946454bf1985e2fec6178c63028a2fc46478c5b89b24d7a5f8cc89028a32445f883e707e60b348fd865f0ca615146078c8d192a130462d4d078cbe1964329865d183a0ad491a4c69990e0b8464c4c2f97e232440a28c890006341c61794710f5631a469088d7117224445fe91c528d9348662382df198d31a665082df186d30be6488c891a0e0fb41f982f918c60f9c5f882cd028a07240e58bfd185e12a40098c6913ee0ad465384c1195931a632f86590ca6197463490891a4130be6448d0707e6318c1f38bf1059a051432f81c9038a1964329865d039615140098c2f28ba34942728d219a423302692d45d0cbe1964329865d211252ec690c2512469341e1f683f305f22fc464881451912304c6048c1104a20b7c0e481cb002631a632f86530062151450789e10ac6021c5064c639922318c6348553181131a61f98c630cbe0f9c5f882cd19220514644865317fa15146348ced19eb0ad4a484ced8aa630da634c553187d318e1f383f317e20b3464881451912197c3298c0f17f647ec5fe854518b612d42558cfc98b751740e29451185f3004603ca3b138a) (q (ReplayFast.packedGroup 6 0x26416f8cf4989b325c3ad87090e661b94032806900d601040598c8b187230c4604871b002e01d4438887901d225b48c08743189e1bac3e78c4c991701ac0598c0f10e203a48ed8c86981f4cac6074c7f8006019403580690166325c65d8c3b19ba30546388cd90e36005c26792f326563384439887110f21d6c399905701d225b48e2918119aa33948c3921119c5314e29a9096980702cc4f94bfd99860b7c62140b3992e093c5ed80b318062ff4391800300d6093c5ed80b317fa1c8c0018c0300c6314c13a8c471a1a31ae2ad85531a5e1ebc68c4c5397b602cc601824f17fa1c8c001806319ae30ec2ad855319c2305e3d78cd897fb2ff466e826f19452ff613a8267195902ce0598bec97f72fec13b827519a52feea5a8cdc8e4700d43914beb82ce06d25f3c19d01151c8e38482cb044102ce3918c8700ba02cc6448be717f51c8e0598c8b04b2322217ac72b236902ce12786590cba0bd40c181a9035e068c60b8beb23662ff42fd80b318fe436c0438c6b191e324c6298c8d193a014c3914c7f8392072c0428012982314e489940b387e60fb40e3872f04921eac3dc80b3225e0bfa5f5cc1705ea093c6088beb010a31a60e281cb1a36000a60bc2f5049e01fc02e8c1117d71bf43d5925907da196441d42f585ea2e7402c805d00be016c6378c71186231d412e8c7b0f56156c63f4b9d800600aca2842f585ea2a6e003802b00050bd65ce82f50286093c1f383ed07e2305c634805900ba017c5f586fd19562a6c27c9259072e1edc22e83cc9537050c32c865d0bf23d9c54d82510c3132ae0e281cb1956346e8998d0f8f1e031a634c24f0115305e5ce82f517fa1c1c0a1824f0cb2197402c805d00be305c5f587ab24b2180430c8d0f04a2330c6348c389a1f33646348c3a97d751745f54c1789e251845f5ccdd294232ea5cec2f5049e1c2411182210596000c02e8b9d182213c43c79260973b0b2c001805900be0fb41f9805d05f20d0422f81c50ca619742e38cab182e1eaca3889bd1422269c5ce8bea982f305c0014cab8006016402f8ab99572336217acb750286093c32c86530cba024c04584a909ea13dc26f804100b201742fc8f670b822a6c655870904420b2c6878cfd18ca343417a8d229a1f1c6c12e8c3b182a336c66b922718b132ae32e86530b8219640a185f91a1e346c68f82f51956095c6914d1f9a1a095c6544d1b994e095c67e4d0f98ca095c62a4a9b8cba194c2e08659028617e46628cc1197e315c17ac5d10b2e062454d41e7921a482a0f2c1e503ce0bd267fc6f906664a4a67dc0172656026467ac0db10e133be14392ea8463096c16f818b06c20d9c88f823098db1c2c6364cdf87e60f9c0e281cb0192033401a82ce999300ac0474c498392072c035801296b71bec01491170411221638192ea829b095403a40db910a03a411880db029a215a59bc6370c5a127a593c255099e1c6c99840b38006001c59b83e707e60b4c593865f0ca615241f68b5b192202cc02e805f05f22ae4a358cc91892147ca3c4cc98aa6343c660851f05be283a55ccab9187502ce00181c70166305461d8cdf1992147c50780d913b1332661d83f307da0be40358ab98aa6335a059cbed0006001c1f383f305a62ae405992c1289d2c9e59b83f307ce000c169805900c62fb45938b5b1986096c66c4c2780ca51ba593c003000e01945938c1528d62d6a593c65f0ca615245f68003000e309c5938cef28e60ae496092a51992343c6968ab919fe1c9c2d84cef984e337c28f82bb19464b049528c0309fe2cf2593c65f0ca615245f68003000e33d466f8cbb0a3e33bc5938ca32582300a67acbed01662ae44ef4cf1a89e0aec6514cef857609545934c278952133c26184b71a1a497c67b4b37966e309c65e4ceb8cee102c40e4cd19ffe113265ec3f307da000c03182fb1973071c0734caf99ba12f466b4b37984e52ac59b4c7d87da196441c4c798992134467d4b9d973a31a62aa85531a21318e03592e2987b3fcc4e54b9d8cbe1964329865d1886426c2a88c40966f309c32c83f307da0bfc59b922510752cde6138003173a2fb459b8c3d187633642aa8ce0987b096c61c8ccb0aaa330a617c60f029231e25cec0030cb2309c1f68b37173a305a613c7ab13e6000c60b8bed191209d464a4c1780ba30466448c9504ba321a601cc03197609d46634c0384b6098c66e4b5b838a26e400180070cbe0fcc1f3865305a615244ef89eb01623054613944f254a518a59bc1c7139e197c1f9865907da194c32e82ff13c2036461d8c43213651c42a8806b18812c86a548c22963f235ca3a830a9573000c003824f04b6099c13a8cad198e308c69692a500c601ac00b8c17188e347c68640b397da000c003865f0cb2194c32e80b3049e099c60192c1182232bc031806b290230dc91a87b311bb156c65940b393be02cc0018041000e1d543a88287050223743d98d2515722c7c6599141116a236c634830a963f30043ac8ca10dea450445a89730ee6470428a8489197d2ae66648c011a6923765f680b3050e37c43a887550006001c32f86530a92122446e8c27195e346c59b8cfe91bb1d5400180070ea2197c3298c2e81672fb400180070cbe194c6318b5b163e2ae446e806713be1d543a8827d185e37c400180410f7a02cc038818b18d502ce43988752126) (ReplayFast.packedGroup 6 0x30c4627838b22e52cf6087820a964f32cc65b8cb5164b1d6c3e7870522452c8606d89510066001c40981bd01662c8403a8079008e01140c18c5718de527c0c98cc49643036c4a88035006600dc40981bd016621e44b68b21164a011c5934b2590f225b443990570166325c65f8c7f18ae1d6c399926723a2333438b8705199e1f3c3724b21994e3284376935a92a3204c0de80db0166325c0e481cb18922c9428a853f12a2304c03a887310e2415c0748b3d21f232fc4b1801300ca2c82609c1c903960104009495181b6204c59281bd189202cc4a88c970a7e1454059887310f2415c4b690f926ca32fa592d13301b5254603a8047190d204e0de80db00da02cc64b81c50396005400e801b00322544624823f0a7e033c15582cb194249fc8898b2105b2309a11fcca718ba1c2439182cb044a0d0414a41bd81b601b464b823f037a005400e801b0032204c2b08b250a7e3232592c1c50396033c1658ca718aa1c1c48a848d0b6a140a409cc13192d06f60598c97038a072c40981bd019230440638be505560b2c4898b251d952f9628a8c03181106f640980b3037a21cca5341bd815202cc64b865f038a1964329865d0396415c8498be5191a43e428a80cf05560b2c85b81bd24692f962b0806d0166325c32f81c50cb2194c32e81cb0e0e14fc48a848d019e140c2d982ab059642dc91a8cb500921c64375807523fe4b72409c0b3000e00dc01a8c1d102614545f290571806320260ec035000e02cc1558be5212642dc6414be597ca21cc03a4be58396071c024804700863304a428c409027071406641bd8dda02cc0de80490e3201d44388879220225b424c8c2b102320444098858967b145429c853f19b243e466a4951838a072c4a84b2590ca42da46ec1c50396343c064423f81b602cc0e481c5038e08fc59e8b251a221c5446e92030dda259c4b6905710f211bc03a80790b1e0104022818318ea05dc1bf8ce90322467462f48dd8166325c0e481cb19ee00dc00988dd00824cc2592c0a90166325c0de81c50396012438c807510e621c443c9057212644044b68499183a2f946168c2b1a022c9429f90b7186f0aac0674c2b8d2a1c6437692dd185611b2616cbe50d2a1c6405480b3037a00dc01a8d0119661bb497e92dd185714249884c1d8166325c2a89203182600dc01a8c80982730248994c0d85963b2a604c5390a7e33e259ecc970392072c00a801d00362c9446e855b275a2c8246ec65f038a1964329865d039648d446e8cf6964b07140e58d0111ba32ca590c1c5039630fc46e8c3692a300544a8423f87e60fb417d823f19ae33842ad8cb91875254600e801b19aa328c46ec53f0596033a11fc23f01b6326402380b3192e07140e591931316300446286ed055621e403a8015019e14e429f8ca519f108fe06d80b3192e07140e58cc119964ccc65082cb006a033c29c8d2881b708fc65e8c970eb6000c11f806100c6036c020800701661ebc4a88b2111ba302416c8cd30166000c02080db047e018c03088dd164a308c6098c0d0e3215343e780e9185625949084b2580060104059801700ea21c40748003047e018c0208c950a9a321a590c003047e018c06d806d0166325c0e294410dca1c1c384878909fe32ac1488b21156a2c940588b3c92a3325c3d780b30e6225446868c1d198231d46848d13002e133ca34918092a302cc64b8c0d002e30a46458cc718f625446994c29897a4cd2606cc23181a304c61684bd12a1302665c823e91bb343460e8d09002e133c99a423f81b602cc64b823f11ba34346208c1d18124cac43c896d01661d1a604c4cf1a1212a42648c5319ed237646e8c97188e005c604855b0aa630a43d78c1e988f000c25e804101664cd2601c6ed08d9256e393895a91bb325c6358c46847f036c00180410166325c6f88cab00ea21cc849823f1a1a335c68390b7195108fe60180b3047e32b499988dc995b02cc64b87af266633b4765423f800601b4148823f00ce01040598df1192e036c655807510e24404439909319ba32b46118c4718f64ddc9b8855b22fe33f437c8d2f1a6649b46984cab8006001c6578cab19a712f4645cc8b096e3462655cd0d183a133c68487af2961322e25e84bb0962348ca4e8cfc91bb237461b4c4d8f5e325a06dc00300da02cc03580db052227ca625ccdd09923352607c2e51875036e001806500d601a4020806d0166325c601829501b61ebc6328c0f19c2335465d8c3b19ba305426492f0981f02cc6268c0f1896311c61c9263187d303e607887110f203a44b68c7f12c64c046974c7f998e332c9018cbe98cb134c6294c4d8166325c2548c532412313463284c918f232fc63994b712c631744628879237931966269209184631ec6638d2119fa02642638c64989b311c2648c3e81b701b4001806b18060a541f6806507e60be40348041000e31fc62680db188e133c62140db895201b40598c971916133c8cf84d118ee307c66193cf1a2a005c04c82df0b6a036c63088712379322e6118c7b198e348468c801701321334632c0db1a4621c4a5b91bd18c93136032806900d601040598c4d184631ec6238cc71a4233ea626c0b3008201ac03480651916071c626947113a6283424e8a13195630e46188c4b1812052400b91a69957303c2aa88712896332a645cc4318ee307c6618c0f002e))))) (q (q (q (ReplayFast.packedGroup 6 0x105c0ee4bf18132007c5f84c0d8d2e05240f64c0ba0621162604c85120bd2ff6302902297db10e49bf4be58d4a110c41b4bdb8a1219b43254b9d82be10ec1c64b5187de0f8c10782ce967b0bec17f809d27592cae20a939d069d2c9e33b81d2964b00ec2dd93ce96431e542304ad988821e9441a4ab38d3220dc41984230f3241f40f74a9b841e0a5a52ac44303ed284e1ee84251426112251fc425060a0a6c22483df14270d6c173453b806a0b2c112452d8a5a14ec33049ef8e0a528a1b9c01d0dda404c38c86ed22a200744b3896520ae4404237860918090dc61b983d906e11e6e3ac879a83d71a6483f81ea934f006c377901292c700cc0eb912b235d1536023854c92a31c24164822091bb415c849923e912300ec830481389e247ca38bc0290df611ba32cc05b01ea06740be43659c8e465c8e142d78292052c58040db8666082a059c0070945021e1b082d68007036c5f68c97153631a400183650166196432e805f00ba020403f805900b617e41f683f305f2071c4f089a3139e27bc0a4889118e1000e1b280b3192e0fcc32c83ed0cba2544001805f00ba016402d82f90bf21c5c40988dd19ba335c6388cdb010e174451f48dd81660d944a8800307da01741f9805905f2204c38b805f0cb2197402d85f9192e071c6908087112227a403e92aa912331bc16f8c30810f021c5ba88dd096a132c685481380be196432e805b0bf2071c50689e11426274c03e8c2f134d1c5e4a8800300be196432e836500b617e41f6805d07e6016417c80b3192e1eac38b947110260a244f0471780be1c5a409c00300be01641f6805d07e60be4a388813141a284c2488d0687131bec1c447fd8df600a44b143658ffa0d9402f8b9c87e3023404781af051d0d9606d8bed06ca0fc46478c910aa6411461943f186ca2a6c52a88910166325c1f983e707da0fc40e3805d00b20be45598ad91982342462091db05be230455c88db18160c2c3839183221224541558d070b6a0884112828506a12b6602c8c33112229541b28ab307da01741f9805905f2016c02081c7157202cc64b84af096a33e46618c770e0e442448a91db0b6a307c45f924d18c12ae680a8a0c9567016455c4365953622441b28c9707e60fb45ba8c110006017402c82f915b22acc6444ad980b230ca559c05d15b2321c16f8a0c94ab0d9464a438980520e224b1d26706664ad2448c0db17da325c44880b3000602044f949519122325a46ecbfd19b1224601588dc90270fcc1f389f713c20a2416647fd81b62fb239fc0290df6082238bccd719c201642ad8c3a8ca709f4391438988da413c10440db81b60d965ed8c96837b1bec1b241058df64b52075c0eb135204344df40eb8226043c4cf40db80da02cc64b83f3038a0fb406d81bd095224546258c95097a13248cf8c7919ee29540038015006600d41c48c5d194e340407582ff0dde30fc02182e31566194c03891a710e621c465f909311221cec86d90650416421c2e58359020a055463946538306061439f423f806a004a0dec1bd1929033e82b931f019d06f606d806d192e07140e581bd0e2e194c00a801d003600646248c09047e033c4b18c0c8ca71c5c0de80db192e194c3fe88131642325c62480370f5e33e2409c0db037a194c0598813189200dc0198035164d204e06d81bd0e2e194c3fe80b3192e07240e589512146258c7658d1d19b2330c377881292a332fc822804712a201d24b1c7072631254666a947112a11ff664b8c09000e44ca329c717037a036c0598c970ffa194c003804100ca304466c89631985194e3fe8717192e194c590c7af1986011c59080b3189a41144b1cc4328d2258a590cc17192d194e3fe86ed08c61c5c0de80db00da02cc1f983ed05f6194c65d8cd919c2011c52a8033006a3164148935d19b6136c0758c0f165529566088c968ca74114a388653008601d44a8c87110f203a44b6854d18fd194e61c86531027011c4c547fd81b606f4624803500661bb438b80b3192e2d443fe8c6124061ebc63347fd816606f462480db006600d43768b510e2e325c0e2895110e621c482b909301d222445f2846f12121ff46268ecb216e0aac06647fd80d6312401a86ed167a00cc03683f3038a0fb440982ff18c6419414b83bd06fe1ff46518cd919b6082c26d811314a91ff639d87fd00d6118c90194571a3a516426d85cb21b5204e069881292a3312401980350dda2d4439d806b00ea01e402181930ffa521c409d2030ca51ff60218c451885194e32f86590ca61974822909a8e2f06f406d80b3102625440038037006600d45908c89164a521c59386ed16a2480c8e88cb318ce1c5c1b28d3b19e60e0489d82d90ffa243c48988db10f621941868079041611140c1908e8ffb480c93389091a721ff4a2b4b51800e071c4b3896d20ae424c43c846f00ea01e40228183167a314483c949f16a12cf659e8fea964f071c6538c5d0dde340438a874312ce25b4849887921e601e48de8ce7030641e46394b25806e00d401980b3192e2c9c6538c5d187e1bbc021807510e621e4849896d04161d0c19987170e2a340c6828b251a012c9e01a80330166325c0e28c1321f2145406682ab183a21cc43c909312da42dc90191d118aa1c5c9338b26983b01d40218c329827071c489905710f6259c03a807923a2010c02281830e2e) (ReplayFast.packedGroup 6 0x4bc8c252ab87f6113a952c8a91997225c0cc494598c2105c0e28689251e25146518ccaa5370d4493d90f50fe9332e6998ccaa5271f6c0809410a4ff49ec9a9834ca4f70d343868350847b10ec11e4ce7862a339a936c34f0e1234f2933c28f052e0174126517f8d0e1e2c415422d825245fa115c22d04561b5a932c40d08ad498e0908350857b0a6c15e5261a032113a8d4c3152351493628d8c76a4831a042a152358d4605cc0ff4f8390124bda42ec85d00ed35f61368f829aef341c1fa4d6d9aee35b41368d7c8ef71e743bd51eda3da357476b82631dfd48ae3949402a05740ac2264c118af21a5c60852278ce2489a914c67107fa489e08681d082c7058c430521b97ca0344398814097ff105419c921a97f71a8c0b881fe8f2710543f7879310492fd6205901a97e72fec5ff8bf304e62fd2912c4af1b3d363e6bf8d8f04ba36ba90ec3150719342e02d8d0aa3b702a48ed521b85860fd2904c1fb00c24012903c2e11e8d4806015808aa3f700ac0464cdb8d0a336a8fcd1f904d6097c76051f99ab2094c6ab51eda3da098412f8d66a3db3b8413b8d5886770cec1fa51eb91ce22628edc86b164d475620a8217025e0d328e8c05b02f9116e21b845aa38f1cbc17d51bd80ba092a1bad3c706e946d62548744a35f0174900423d82de08f2663c789198d46b621f87a522ca34c2811c609204546a60b98390a32f051c1b740c5818a465a680c6851a01469e339851f1039468621283a308993fae35284431fd5467e1ff881a8eef202441d477587ea1a9481846cf8eee1b3c3ba43d587aa11223bdc77b25f146760549197841e0b428c2c211069945fe1088352a2cb11043d482fb22af1ce4681514f8f3a341a5cec237173911863c58460a2771e643ff8d02a0db110c352906ca267016403081b2a257069c0fd512382ca12742fe51178c9e196c2a551138546038a884c12d062e423287cc7a501a143de81e8b26a1df19349e850e38cc6405a86dc2a107e9432e0ae9240a13701640474d39818a34e2847c44301a649c2846c157277d2cae10787650fb62caa1eec8e7119e08a41d083dca10f06ec0da805b011d4216314858122c941fe33b881ca03b072418b901c919b19dc20588cd03a13d9e06f8f66a0f704bca1048cda07a403a15fc2bf119a227a83cc0d314a941b682f93a887bb0db41ee82e6a0c3085c89a505fa00a0274689504f8d4a257a822c86d215540c680280a31a2540b63fa8350823b0474097801295371d5454d50278d32438280ad02b089d33ee3aa8cfaa02311cc2a350099ffe07ba7f9c50f1a253fae83d806324e1253623a894c9f570fbc1f2834e9ecf03740094edd8426022414b4ea983f6409c0be4df186321f6269ec34f06a200e41104d3b8a96139c2a44cdd8d0211cc66e85be9197437c21788ca9a731a240f04d37814a02742a24d35825a341267ec80719f934ce08e80129a630bec69282fe9a5f3ca476582571db934b687f83f49a53018c8d94d2580c6092a691c20f0521348618c83f488f311e43f987109a3f1b7436c880c85ab0b541aa4d1d92e622d268dc3f505421b9268cc443200a40246894d1599a24382689c1fb200a01840724d119ffe1122687c03709193436008817c8fab1f543724d0b80b229524a6c505129a13ea122c05d0489342623985429a0f028c1544d0588e618d42e24d038d4a110c41d4d018266078267ec8030dc930e63428c3899f708dc044829499f30a8497c4cf7884a40b267ac86d089933b63d28cec99e718d4a044ced8eaa1f0a674c42903dd1e9e3d392f899cf10ec1fa4ce5919a0afa671c1430369318620b8c6099c3054c34b81ec99bb196c2a14cdb882a04cc06281e099af084c14b4cd3998a1f02667c3ad07a10b561f782d4999b0cec16a49618fba2582665c41708a12a6e0448a9a998f105410c829d059d33163cf87a30dc9330e1339370998300cc9b64cbf804a4d32621cc411885302e2198c0a86e712bc1b943658e4e0d9265ec25b234d08c6023823099770ffca1d4cb9880e50fa65bc047293132d625d9496996709a49b34caf80524ac2656c6fb257d32ae38c92dc995309f497345b1898216c2653c4c11d5132960239010994700248ab4bfd8d1e2ff206dc6f901b5328621e93f899331604a0d4c978aca4f6a64ac69723a9324600c91bc991f100c9d04c8b84c24d62644c4152771321e134932c9907014c9594c8184de4cca63fc021245531ee0139184838701348d040f3838603ca42fc1c310bd31e60c390ee987f101c61f4b2788162c9a63bc02925f931d602a937298e70164822421f8e1a087a638c66f27a931be26391ac98d7009c9334c698e664cfa633c19f27d93186342939898bf19f49e54c5d80764992163c035058d3166034932498af09748ed4c55886a457a4a2c1c5128924a60e3892898a310440ee453b8e1214ea448c70b1121313e01e92a490a7104c4294c4d8d16504a625c4f124c1311e03590da988b00f48a74c438d4a03445f2895f0e622032620c435284d30fe33a9448987719d490d9448987311440ef809d20d530ce09881e09863102c33b889b131e07449da900e985f19bc086840b03a130b611b914482ff1a740bf4c2b8cf615c43604c279f5606347564c1f8dca0c6480e4c1d9096433260bc1471fdd304e347866b0d61304686581ec981f)) (q (ReplayFast.packedGroup 6 0x98c76a5131863244c2a72c4c91f91339e0e38ce6a9c71e349955481a90226b2a70c11d08a1347668e8770a9bf0ff40e94fc39f863f3c2588fdca9bb12bc6d04fc3897a13247e14b898cce19945c454bda97a273a8f7c61723dd4b1e2c492c6a9b7199c3328a44a923059c90e4e2f856e0ad47174d7b9af627a24e8d49113a1464638291910f2d536637f8703069d535ea568a328ad315a452054d58e02122aa69c6690cca2f12a68cfff2555533e1fe94cd87f62b0216ac03d05a9532e5898605162d532620c942d1055529636e94a4a98f3db4a3249b793a226dca62cc3f13b115a62b48a46a987185c4da4bad8c162eb2586caf516321db4586438d862a10f41c65269862e49a2a60c70926e94b1e18b92c6a92b1b64a4a5395a12e4e52a44c34129114d369a680c8a97f1fcc1a74ae18cd219ac3338ae0a97b274418489d4a2631fac898548387d244c25e9d4830c1a185c5e953958b820d2c2df5205a40a26d22d7c5af272947de681844323ee07ea931c7eb24c5346e20a8d1a95cb19a4335866515c952ee5df94b996da30fc56a54b79faa3f8c25e8da6a96b3ccc38c8f18a83b1c1c2424d0f8e0e343a93bc3e907c20d52804c02d06a90e3e21e8803071d3db61fe83fb07fe2b0a7acc05f005e023a7a9c8a503d93646349941d03d935ce21490089adf0c5493b4d6d9ae636446b7825704de35b26c8cd7304ee09846b64d6f9ade098c7a94d739ae63644129826b1ad936467c482551b2135ce7b68f5904be35ca6bdc56913d535c6a5a8d7104ae09bc6bd4d719ae2098c7ab54b59eea36b412a8f9085ab105401b803b05a951e6a3c8aa10c0a2a72a50d4a113a952ce1f783e506a9521ea438bc68c5f058431785f8a9631c0c92c54ad941e28061828a00964719a43338bdc93c327845915489a12e0d0c2e24bc18cd2199c5e05443a886292aa3ac6a7250d2c8e505947529122c8a7c9c2e305be3e4a7dac2e51f691fd637086d90fe949861ff9261233d52ae5318613162552a64e989d5060e273aa53c98f27bd52864e8830513a5527e70482bb1ec1526e349842929331acc45281eea92f097463a5493951a184c5e15491a7be27721b6c42b06d9522618189e697af19a4333866517ad521e3028bc2a83f1a4c214941ea90b0eb41d189e4a9072a843058a90a05b0d443e7927b205951e6306861317bd2786a3c89f706122782613cc271b0952063098a3ca8ff0fec1ff8a06a8fb18345e34d0d801a3432a3cc305060e277aa3ac30313f951ce0078007027d0ba6181829b05d141fe34190dd104d2226205889b131e2c9c83f80a9111151c60a492a5181951be09381e0a32f10b48cb4c998d0a3262859d0b3070951b603b88b3041151ae34281de88b7104422d54698e120892a31c38707e9461620f9184a8b302fc09181d8870f0e1ca2c52b180124ac2a30c1a303f5517e004800701c5517635088388fab1f54330545981f6515e3eb8320a6bb0c44216935ca8931a240919448a74305649d0501987fe0e6c638844ba032112aa28c3bb012934e620d8d389f0f098c7c34c338d0a106c05f8c32a89f1a8c8c4544b8622412aa24c0c103b50dae1ff881c85b70b6c1b54ff38cae3fca8cbc8a911d2465a9f2c3c527c9511614d840110f9465e188839f232d238e27a91d8866f229c4718336a87f0024008813c9cfb104473e4b21883a2c82481d36d12060dc2688c39b1a21412e201904b26e140be8178795105a201467c90dc8f031e04414543b8022003c0725421886e4f1a90dc39f06dd1e063c0921a91131d9416843358216100c0df9421066a191c44454218806042c9b28c8ea83720248c5438f863a0e3aa09c4df01195026008800b0191500e3b287db103d4fe69b8903d18e14fb61d4902b191d4f6e0418296a7ab406c67a504b8226412a9e8c02b01914f2e21a93c7881e11729dcc149033148d604481b6a05312ec39390288eef0f949984459887a1dda1dcc43107721162616c43b2469239621a8c08911323944444bed97da0fbc61653b587724eb642580949997332c44e501b8816406a9d0c31b1859453e2c2858306410bc6178914ea0f30f640a1907905d54e7642590f8a6ff1c249bf53998e06088a9bfc02f044540462b79010a037226c4c7901b0662403a9b9c47f0e214dc62018671022607429b6c425089940ee20586771136263c81d4ce1885a33829b3c6d90fed40ee593903b10394d9644e88e506694d760a9869706de4f1c0f65359853223ca9a9c43308b1412e8258336a5a300d4968534f89be17e29a6c03500660d3299fc84321f11f9688a8c3e8fc310cc60446d18fca1b443f0533d87824f925cec3c317394cce1a88039069d0a36016828ca6630bfc17d8063225d4cb6006800701954cae20c87f10d0620aa992c481026a41a298fc6810a96196c2e35319882e49fa988c221005e0d3293fc12524fe4ea2894c40d225135fe1308d7ea6170a8c05d80a6a6031c0c37f8352a5fb1b8c36f880ca5ef189c2c092f388e641a2978c83d21f14bae10d8352a5cf1ce440652e380ce0bf296ec24110c2018417e4221869a49ec11052d584760bf295fc5810c4e1a0423985be82df05bc0b48012973b0c545ce52b58d024282959c40d23c1355e6b38d5904ae355a958c00701c9461634593e124361d6c068507b8d12105c83d412f882e) (q (ReplayFast.packedGroup 6 0x4a24004808d0306377c6eb8623088e0ec44208b6717764e4c56749218dd203343738c730d721aec490825d1bb6163602c91d90e3201543a1911112ca0b64880928901ce449c0048011014a172c84d808d07e243ec142863303f60fa41f088292536198411286dd0b1924860668dd28dcf016445186e7124237f42578dfa924324846ed871b04ba1ba4257896f14752aee15b820894771c6c12e8059292e0b640728009011a43ec0d78dcb2386383a490c921095e12e470c49219c2a131471148a3a12e00c42448487254e228c046870b0cf20a3c0d495130b851b9e71384af097238744518e32809f1e7c2b991dd0ae203346ea87b30f5e1ed40278921157600c42448a3b0dce389c6ff871916e128ee8ee8abb212e1ba451d8de924b62dc612e89fe9577376c2578dd894770adc50249ff92de315a490cdb71b7636fc25784b91b6a36e484b8c6d0d7636cc4118dbd056e308a027c571019a15cc2b0804f04d21bbc490871b10221d0c6dd8967056e424c55d49218dde09a46ff8dfd056e1c6484c8aba809f15c42b9804f1bfe36ec6fb8811212e1bb470e404f8dd2013c6fe8db710230134408404f9b621ba40278dd31023097416f91108f3f15cc8ee8571019a37543d787b50f3e28ec61089ff1ba21c64066856104d21bbc3a1896712ca25ac82b90932202204449f8abb056e30946dd804f0932155c2ac8921005211bc9878c769243017435389211c3a38cc0188487011a163c0c1862295772dc455d820704121cfc2848675080600949c4852493ff28ec7138def056e27fa610ca3b184212e42628e2b1c4e37bc70a82b700621224243870b0cf238a44118c23902e2dfa610ca3b1bb612bc4908e331c6e38640188489090e1c2c33c88231c6a205c5bf8a3d856e37ca51dc05d005e09ec0474921924200c46ec492180ba023431984871bb1228e018808d0c66121a3cfc05d26d60bdc07393a725bd07562b880cd1baa37042b880cd0f661ebc2b985610f3e28f4610871904ea012403680cd13fe28ec4e289e90a12101c1489097263a19d42928e1d12424c84451801903a930862b887b3183303346f04a3d897a37823cfc571019a1ecc2b9879f1bb61ccc8db849f001a001c34d90c31832308c6108e31098e28f470d4c218d76177a60cc4c909a2308435d8625090e30642ef4c218d3638646108a3d890e12242dd88538e16400a3cfcdc100da15c406687b30f5e1ed42b9856113fe28ec4e285091bda1db4521867d1052214c41183e107ca10645188a1b06120c144f48a0d05221e7c3d182f917d243749af8dc3022628f26f6c6750a4e24844518c3e9b8315c40668573231a376c2b880cd1baa15cc2b887b50f5e1ecc066918d1bea378425e8c8113d227fc51d8e0b04f237dc990876d003a00645218ded1b8219f492588229c1712f40368297212e45f45188e0b2642007470f84471c1d382e71f84471c2537d6127952d1c7a38e47058e2504ce09c46fa8e11212e087c70d8e3b0962205c93a8a42aa5b09d46ea552b8e5a1d5a928c68124a2171a888c71b22213b066ab826f04c63b02a94c4290d264362a93c901120a226c4c788fd2a4b40d4807546d8d3e10d40fd52d1803a1bcc23751058df64412106c0250df208327dec2b704ce51b24bfc34325a1172602d802d0b9122ce45992fa91db0d841d788ed12fe03a44ac497f91de23b44bf80e91f7917c62f893a48dab1b543f150fda1fa01c2a91c0590119547e00b951e829b006c0a65521808e547e12d8074a24f1c9c89354778a42008ca3b91c09f7b1f8c36a91c29daf3b2c7de8e8b86663a2a762cec51dae09546ae551da02a3fc2a8dc65b0ca216faa8cc6550d81545e34085bea20b44142385515839e249435755138caa1b12a08c41310494886332868f282248843575511828e10b46c850038cf21894801550f97ea44540f6550d887e1a9493981fb02ae3d9aa85c66b139554263c588431045541e209885108c154162208834aa071cb424f52f98efe4be2a80c7910fda20aaa7fc0d920f924be63887df125d53f620181d0a86f018c55e4cf38d0a33ca67dc3bd19f5269e13789a6996b006c65a4ca784ba329a651c1c519452dbe1fe8b6ea7430ef49d0422d878608b2846c11b21191e9e15287a681b7009406d4c69880650da51fc06918d10fce1f980030eca0f9c169409b80aa026a469c8d3147d429e02a90a683cb07040f2526b80c249aa98bc029262d2cc60a18b309877101c61d499380d2264aa7bc47b1dde004a7dac3fd29ed3e4e2f484a49ccb36642608dac9cbb29e43068b7a9caf3e4c72b8e6505c239727c9cf931f6a3e02a7dc409103553e620381d296df101c5b754f7a056074a963c119258d53d66c282551efd40f681e93dea9e710a46064ffb98622c9c1f78ffa8fb31fac3ec49fda7be27f2252c069094953c60068007018d52067a986b29a1f14fc68751efa3de52025a3d0750bed0a9e15387628c23184459f860516811846308860b168d0b5616a8486a9bb3f0c6cc94dd1b5953be03481f8a9db196c32885c2a9d7106441554e98022002c0654ddd8a42377207cc0f9027135e612882671af1418620a82cf20c20b4aa73c68b10552b76334866b15b9530e1f783151a612dbe2058b6e8443002c18b81210441340620b8d00a4d3530c5204eef8b0a49a276acd5b1dde) (ReplayFast.packedGroup 6 0x1a84419502188524a940f64bf59136263c5fa90211035552620c8826a9ff3ff486f53f7a9fe437a2d0c67f27ed044e33881130b412106261884085930b0c16483f480ff021403f8012aa8f096c8c95545803a130c023948caa870ae405b5541813a00cc805553f84ee4c6e263931aa1a31cc486849ef93de1d6c3f387969a831bec2cb8d40aa7b0614a8a553b80ca1282449cc57223e0d9a189c043002e01c2078c0f106ba0c4c4498154aa7319943584bf197ea2fc459345d98af21a3c2ec4f538d263d4c35754b19ade2032415c0371a1e1234385882a8ebb1d740508512a53312dc03c524d89864932917c2872961450e38d80470dde09ac00d922f046a450c03b839f25324d6a8a1c6ef228548be38d86ef04d648baa9bc4a30dbe144aa9ac4a309421b7c2f985ef0a5a1224a0e80090a2616a2a99d08b000e4b9291cc05f24711b5637586d5242154c601c92ae83cf079c9aa552faa5e35842568d5eaa5f131c25d8f06a61b11b4986846e925f19bc497552d8062121aa8ac01b008a01daa89c0f5033a00b446e54f580664c5a9b6c39b26d9525e3fc837d0b8140a60cb9028a3cf017414191e6921b1cbc14191bc908331fc4868840829b011c0a6549184fe3082a47c71926c551563798029056e5152a40c02d00b651de0ce808ca4b70ea492d54278b0218942df41cf821a073a3fbc2b70fed4fee1f783e506992c7e13482b5163d357674e8d5d030a39b2597ca6d165e0ea459d4b4b8c2618245a54ed58e12528a6acced51ab2359c12d8ee09ab309d412e8d58a7570e9c18483d0a74f10a46c85389876e4b3a9a4c5d71e314c1618988f29e5b3cb49828f16a41f483c4aa534587f20ea4226532f87fe456a98ec69d10654c3e876863a9f1310f441c4f7b8d424eda7a8c847219935f67a88d7d04ca09a41288f889afb3dec1298d7ca60b156c7274fad85760ad47d652df8de651da7cbc4b5099e36526bccecb1af253d249ac93520453dee7bd82571f2d3e467c88c689e1f184c7874389856e0e226f1c51d0a36378a795d091106d37767848ddd1e554b4e20382b903a5302621b8c08a53719ac87b525ba9e63ffca325225885a054c60851ff897a365a8fcc60d114a53ca8f2c83f233d476614e90998882426286ad0d50899463e2b286b2a21f229486f510b87ca115a882c78b27c143de357892518d1229645286aea0830e0c04a4cf5a1be142406c856520f9266620e878d104924c620e93aa8b434dc449885a087b341044cc83d919e9232e182829b01b2232a878c5991ce5430e428878d27f542663d282fea08f0efc04a503d883e07827e1c443284d3ef620c83509f6f12c46b3462f8d4618ba5a8cb5119113ea61ff91a09f4f15944a44f91924a1ad20d6c355035a0d3a762d1f91d893d7e3b68cb89e2325544c78c709e1f0434a8a4ee99b723a8a757c26904a23e426e3cdc71f4d38fe34d85f89c7b1a842fc4e39886a4d22702cfa91ebe0aec70244338866442a71bc4471dd538ce77b84471dd138c634f8e2b8cfe1b1255dc6f5157538a633e869b0d81389615b873e9c3f19342284e1d881e478270dc2b51c65384e7e184bb09a2131c7e24d1d8d421982639c6f300520adc68e8c729c2312b425c8d9a9c1f00a48824e0b898a368a700cf0b1e3212c46b24dff8d2610b4a404dfd8d7a19826fdc10d1ce537de26492249beb40f461f4df3876e5242618c43f03f50ece2068315076630c26f6c443109637a6206845c8a3f147c7874de18816226c4c791a7164d376e3ed81011199374e05490f719d5373e32d924088e3166c2384dcb8dea3ef26e3cfb70bae3aba1bbc37b06ed371602e91e49b87010c26780749b83011400d818b04d601da3fbc6f512e2424c3b88207102a0c8c3fb4dbf808e547c486879e9b7b3b3477682671ac936ee208939690431c144109148828b14740a2479f8de61e7a6d9cdb31e663c9c25a8f189b7336e474f85d31e4536e62e885cf1d4d16662cc8e6f0b2a39da2ccc5990b2e3c426dbc5c1278a170a6dac6f518e536ce6d98f2909723c5a6d9c4cb09663c6a6d8c6ef04d232aa652c727096e32926a0c02908dd31ce15b82650411312601e8c492689309624d85f6984726748fa48a384c61c6c4514c21835e024260cc3b120ae259c8874be780b62f9a5ddc2e10a992dc68c7904721e11e7e011879e96cf063c951465986b2172c32c4acf888e2cea51dc0490032064403b499d80724c124b0c06b291d1dbe4b889610edd25a61a5853a92431bb426491b091471d0c8ff95209083005c03a479f8a4211b2373c4c9265d188e37487408b1b17a49bd456d89c64b4a1d8c6f10b2a146c23441d5a64615b499d404f8f66013c2b88c18809f07542b880cd1a8215c40668dd50f661ebc3da85730d4e47743cf804f18e6016445186e70c4638fc7138dff1c3a015412e86ed22220b64073869f0b1a0ec2311c0cd0dce01644518c730dd2188c7158e011c3e1c6402a825d22221d0c16c896712ca039407390572202002434f808d108238dc2c6c6bb0b19210663d8e471b8a06746e746238dd20334373805911461a9c4908dd307630164066825d0e361d0c4b3896512d225ac82b899d11e224fc1d886231c2a388c63d8dc3005a06a40464623a2021c6c12e80592512002404681a31bbe391c6e343b184ba016406680951bb6)))) (q (q (ReplayFast.packedGroup 6 0x94438d84c90a9a03a447c41c3808e22c445c80e910f2464c62b93291e8e3d0426187b31e5d053604d8f2325da394c12893151bca0ad4367804d1801026e1288055013605340e18d69096e12c47978f13262a379415a87b318023d1a0e1c14d0952026c393805504a208d47898029095612b47978f3b22da3c0c0e188bf212649ba0e1c2330386470c16c8e531d4e016491690fa846b026c380814d095200c4245858f04a208d479784b31e7643ec8b6918323463a9c7818f4b1cf20094076818719fd08d604d805504a22d020a6c09b00aa09440a68d69061e3cbc11a8f1316832dd498a8f451bca450445880e923261b3e3d98f46846b026c0a68d69061e3cbc27b848f04a22d0411a8f030516068c049414d813601540a68f2f0d9e379466186f52b2e4cb67a292918f563d1a0a6c01b013609442a88f47029a21cc849959a8d9f006c04d82510d9e22c4937cabb117b1ee47a246cf8e4e0154074823303860b64729809d01ce4a24030919a813701547a086ef117a1b3c6b48cc301351b3e7a088bd0e4e0c3c7978b870d9d22f67a0872704a2080411384a9097a12d425784b91ad23cbc7898f3b0d9e00c41f888d700b222c472980e903851b3e7a08201044e379404d84a9097a12bc25c8d691e263cec015853707e2032499693410d0a106c2da845081373794377872700aa094464d8c9f0d9e35a400d88f901d2256c2a68e5305b2027407280611d4e22f404d807691f31bbc4b287428d9f1bbc128926f0ad703a496d8c571ca50c3e39382510aa6394c1878f410dde32ac5c3896525b63792187c2510aa6394c02c830f1bca00ac96d88b112164c5c78984f1122a4a447a2828b0dea2aec15b8f03004a081c73c832f24963d2a187c2510aa23d1c0a282b51e26312c28a959f116a25cc46d88f9061e15ac3d58f450d9e20fcad0c7b11e9d567e010959b957619663d58f44846b08d473c8105256e22c445c8f3b2202244489387170b96163c0d2863c846b1c9c02a9513117e245c11a8659224d47ce12891f31682016c87d808f011a3cec145819d2b363c0a5a0c2512b3e0a2c8b68f3b0bfa36e45a0559f9d4e089cacecf0307260d84513559ba56e39e2accc05f0402089c40984d91e82023c04686ef13160a3c0d180511d4d565e0a6911f284d48c638c8bf72462259473c910129cf2f9c7238ea6a91b39e4a89896698bf064c0c68e792a823a9a339c4ed09f23c4c6b4851b0de60074024948c8c9719cc284864a8b6f5004a9785b718bd17b60e286a10b0217b464c46ff883e539a37ec6ff0dfa208aacac489091614cc29495718b461982ab4c5b51a1d47f626391fcaa8f002c003817ca5c300bc9704c2388be0a146114b8784d22e1aa9ccc69124a553aa8fc4292689496e1fe90d69dbb1a8476e4fad87fa23fc4808ffd11363fbc0c481d09c0f3eb4703408780a2021a1eec42b07b934263408d088bb318142ec467187f2496a0e7c671039d11c601384709c2312ec7084df7898237da1d8c4bf0761506e023951e9dbb059ca0d46238e2a188a3a9c7531db9540633c9538a84f011caa351e7908655c2678c0a919e12f9e0168be6a3bb1104ab4502f8cf2509a6e2c4f923cd33e613f8dc48ebb1a1ca8043338dfe4522106c333041914c6298875c8f071e0c67c4ea989be477204dc2510135284e9048ea891a7241446943d387a6284a5d6c5cb17592c868178b20810f098404343dd860e0f72598c22716610b56a0e82d4a9c3105ca7054c387d2530a76ec3c31db9330e0108cc2837b09ac0de52638632498a8fbc6a523ed1e0620e8780854b1a8485f82a52aa1564e3509551106d43463508f51882610dc42390d11ea156460938d38ab1f19a45a65181a0be4fca86ad0d50d6141de010907704113cfe02891931e8e460479f4d1188523444670558d883e562e4218460aa3b0ff4a8e5589868a0f22ac3c5a32239069e0d383ccab0b068c0d785faab070ff433a81d0ab03102c41f83a10899304e3058c12aaff21245f2557d9112229a089c579022555ee34e9576a8171a74a055577909230aaabac62b0d913746aba95771ba132be15a8caea3cb19a48f25579860a1122815c3fd205648a2a84c6872a1130ee1828c3aaa731a6c31286c0aa5f211462653af8c2654e2930c66924c140f62f5863e9eeb1a2c81e4d098ade34226f5cdf91a8609546f54f579eae09747ba4dfb8c2637ea770c1491cd13806a978e009d8319ec9d74d579d82355c77082551d9d408634b814920414fb620193ecaaef0adc6ea50a9865a43cc0ca90a89ae735cc1e8557585760ae4761521b8622486aab9c39b26b955c63bc95711072193432b882907ca1d8aab8c3e107d620a43288762aadf33f485a556d900a4a92a25c39b28953b5621c829d05fe071420d83f506360c7476a956b817202fc00955698f4a20eaab3cf6724e533c6001876519e1559617f94a305f1558e2b289d89b2b38446ca55619ece0bfa064c00d000e0322668ccd103d9557e18a8860a5f309ec8de466f901e19bc46f42a5854a4be2aaec1490c1a3642aadc667085220fc3b693ccaab33ffc86f55578dfe4172aaac60d0d6143468688836987340149048c38aaa71a3ca9c5551900a2004372554f8c1a304a9e6c3ff279a113a76ac29d05f240cc76a82ccaa9b1a744268437106d552e7fe8feea54b) (ReplayFast.packedGroup 6 0x10c9948cb30d9e21cc43c8de51e8a424c4b687070a7e343c85b80db05563d2c4f7888b9e8e1c549b1446385be3b4404d8ee300aa3d041348e79004a118c7a28abb2126259c02a8f410bc61d0637787190e811b3e02a8f4105be3b441348e79004a2aec45c887901363b8c9948c91190213447538f2318b23cea231c2df1da2026c77180551e8239e4012846305c63d1c39a82d904d21bbc38389151bca026446b82b520ee22e428a88790912001c0188249049a35a414b8c9106fe3a9a231c09b1dc62c7c6f284630bc7463479144638e3209a437789151e8a514c55d42df81a601547a08e790e1e178c00f80191bca35a42318ee305be315c07489650d9e3c8c2a98f2f09d64912231c70f007a327423145e38e1e00f464e85e31ad2222c231c27b00ba312423192ac9117178c6b4870f01a601547a08ee305be315c45f80e910fe25943678f230aa63cbc2758b75212e49147a285151bca0264aa146cf80aa3d04771825d0e361c3c64e923900be13643998f4705fa1b3c44587410c461bac7a295351e95222e7818ee300aa3d0473c8ea70726061c1b08c7914fa3d2c8c181b48d9f0a147ac45e38e1e00f402a8f411cf2327413a8331032206140c98f031d4e3cec3678ee318ae231443c8dc32a423cbc25484bd2b2a3c8c2f1937a8d9f0dfc13c932700ce092c231cf230e6a118a198c275066212a499b433184ea224c7719097231a3c8c99085531e8a14d479740559cf201547298ef306623c8c26b88131ad200649818ee30136096c768803d213e4c8c034858f1d4e0614076823119223c0c43982871116487c9cc433180aa394c1988f2f0a731ecc231c55b1e8d0cc602a82058aa6394a02ace7900aa018402c806500c63a9c6b48f231dc60fc47688ef3003203b40c28041000e096c5f78f3b09da4c8c2c782051e060a1c97a93990e520c8c7a38115111a464a102c019194a1b3c79740559cf232741028ed126263b8c84f8f230a723cec27693230b663d2c7798055049e0a241438d691e06006423183310d9e3cbc94c8cbd10ee3d1c47893472b411b3e2318cbd0d9d01561028ed1007a14e479d84ed1de632749898ee3213e3c8c02a92c1055626a47a38c0104b2096c46049a98e524bd247cc5511e8d23066b487f798423c0a29cd09f1e463bcc1028ed10a7235a464e93131dc6096c73c81930032011c3018bef221a12ec75385cb00ee21c407494271e8e096c023807710e203a48d2835918ea0b648f481f503e61eac01e87f7050e06ec93547f781d231d416c92c127321054944905f200d14e601e828909e2426a102ce7907e23b8c77982051e5e4c5497684e91bca3c8c29c8f3b0fee35a4141803121351fde13381930976054445e4539856a00948e48d6904ce012497482811e06118c59642059cf20fc47718ef3004a1c0429c8f3b09da47246b4826725d20a047818463065a1fdc2d984850916145401b8de5056a081445a88b9110221e487e47f79cf23c0c1968d6904023d2c1a98cbf135201240d891751e4514e673c83f11dc63bcc29c87f71ad20a0c018808e8fef180c0368267099a064c4f489ad050206ea29cce791de6009425484f109ae35a47918193009215446e5932c88c7065c0c88f3b234639e21f8c09b1de509460ce8e78829b1364314953a8137118c789814d1ad2026c79182511ca6316c7a385391e5e204c7a0803109b2017c100822707e256642658f3a84a305346b4809b1e46118c78988131e82136412882df18ae2c7c4608de511b624541858727856e3d1229cc14d1ad2026c79184631e26204c7a0871b0dde094429c89ff1ca514e60a68d6901363c8c7548f4708c63c4c5ba8f450eb2204c01884d900be0944100822721360d5c14783f1011a48f437086d90352068c2ff84891d4e160479f91f50fee22fa231c4630a723cba231c4631ca605346b4809b1e4609443938f4726be12a427281451e82379438d928a8e4f118c729814d1ad2026c79182510e421c9c0a28de500564a2c7a084e523e51c9e04d8f23029a35a402f84a9098242247a0453988c6394c014814d1ad2026c791825125da3aa47a08f470a7242dc458909301d2259c79f92031d4e13142b68f3a8a730aac15b82b51e8a379429c917a88c705346b4802901363c8c02f84631e5e329c8e98f4088c705346b487271bca013416f80d308c6026c791805f04a2089c26f8ea923f63d1c17e9193141a22fc8498abb0e7e3d141558539141e03342328a11193248f2393c04d0df605346b4809b1e46094415a9377013222c483b80e90a3a464c79781c39d523d1a0a6c09b1e46006c0a68f130e4e3d0447c84c31e5e4bb40e18e5291f31c9c7a0814d1e261bec00d809b1e4609440e18e5325da3cbcacb95451e8e146c32c4727829a3c4c37d801b0992228a187c7af1e5d053600d804701363c8c128814d1e821bbc38d830f2326315c7a38e5326be12a4451430f803622fc074909311f2235c55d84a9046b379448a8f44829b006c023809b1e46094426b814d046a394c16f932910e621c484980e9157608cc7a286cd122a4b646f2423581363c8c9af95971e8d053611a8f3b099a0534797423581363c8c26b87010e5a006c1288c5d1f2639e47538c91030a21cc65e90932b363d1a0e1c2df04a2070c55d8f45046a3d043d587b91e8e3cbc2619596846b)) (q (ReplayFast.packedGroup 6 0x2d9c2c7933a8bff09d438c80db0952009427395691e5e3d144c492988bbf09d4012803b01ea004c2f98f3b0b6a06842ef933a8be73c8c38c806d01b612a439e80250c06065c28180790a6e21e444885ab92da48447a5437b84ea036c254837b1e76065ca3d90b889ab09e44ce437b81b6139c2a88f2e840f3bcc06d820709aa3cec39d84a904ea4cdc012803b032e06347818ea701ea319c1bf8013228e09347b39430840f081c11ac2751de5081e06d84d51e761cec2548025040e3c0c99b818d1d4e319c1bf8a3f228e4dac802420781b6135479d84a9032e4cda06dc0250076492c7a586eb01b608d41bd82071ad216ac768801b25f6424c4b385f3279e3d143118f470bfe4544791806b236d17fe26884bd099e3cec79189611e5d17ce2d58ed1046a00949258f4b01b6081c6b4801b25f6424c4b388b713020cbc2c785b50daa134479d45ab840e35a41bd802524963d2c11a80db0dd600ec99190970b1e16d48c68f3b1e4613440cb87192546404c5488ea7002e046c09680671bca004c05e8c44840f0dec012803b00ba081c768870f264609ec111812d0121081e2d58f3b06f608d406d802524963d2c37585f3004a492c7a5832f25f6081c0108de5122a1c9c77945f3a126259c4bd85e28b5700949258f4b046a036c375803b0b6a431c99193cf1de614547688f45056e0cbc10388b5212625cc4b3945b0ee50dee771802506f616d4991853f87e23b421bdcee3004a08d406d803b1e760dec26884b9099635a47918f2f00be2dd47548f451e8e188c4b280e91ed251dc753437b846a0e6439e802524963b8c38d8f4b01b61bac01d8c9d2422021c5a189651d4e03a407a837b1ad2016c0ce8013214e17fc7918ef3051e315c84b8e530a1e54ec2f985ba86f70e645a1806d052908d606d802524963d2c3758f03046a3b44991814d0b1e16d414282791e763bcc6b48ee309a2011c9ad898b12ca25ac4b68f4701d224fc43c8c572836394c6f2935f2a82317c6dc861e846b3c0c06d802524963d2c375803b06f614fc1f88ee304fe3bcc6b4801b046a16d486393cf0a2a3d1455d82b7116a424c4b989670ee61b4c3a1423586f609fc6b4801b1de614fc0128f3b0b563a9c022818d1966372c11a45ab807603d4633819f00ce0dfc0be80130d4617fc2d5918d0bed17fe01d90c70bbf328c875453f86f60d9413f85df1ad10dee1bd8d6907e23b8c29f85df897a178a29fc0db16850dee0128cf906cb0fc477140db804a093c06d8f03029a3b4413782571ad233e4771414d8e1e267206dc24f004a00ec13b826d04c235a47688ee325c21c3c991812d044500960128ef280ab4634771402580aa3d0406d8e53004a3b441bd814d1e460d942e585df1e7614fc2758f2f0d9e17fc771912111f117fe25c825d0bfd1cd622f8f028d9f12e4127827b1dc617fe8ca91268a7f14fc2efc0db1ca60dec0128ed1007a01547a085df1cf10d961bd80251da200f406d8e5300aa3d0473c83650bbf13bc8c18f4b21360a1413d90fb1e063b8c63c8ea68b5b093c13987f686cb0534791837b004a3b4401e80db1ca601547a08f3b097214fc2758f2f0bbe093c142827b1e063b8c1b287471d4e16b44b245df9e823c8c79d84b90e3239e42ef8ea71b72320c0c4891912da446c7a5845f1e0606d43af45df9e824a84781827313e516b613d808924d63b8a29fc14d1e4601547a08f3b08c712e4520414d86f60094768870f01b6394c02a8f411cf2327462d84d90bfe48e47a390970e763b8c12e84631e5e053479d84cb247a3cec2c785cb0b02308c7818195210642e20a6c70f24721cec77185ff09b21c4c02c803d029a54ec04885cb0bd20a1475389791e05118e38785ff09b2425c02c803d213614a4142808d247a05340da85f30b0216a48fa437b804a3b4406d8e5300aa3d0473c8c9d1ad200641bd84631e4614fc25484cf09a24c8c84b8f2f1e7616b429485df2a7514fe6b48ee3008e3d0413a933488c735a41bd8ee3008e01547a082751cf20064614437b80aa3d0473c801908c63d141bd93211e450dee02a8f410d9e3d1c38a84631e8a1ba413a80251da2036c7298e790e761d0429f87431e5e25b443c837a8d9f118c7a280551e8209d40128ed101b6394c73c91210e6a09e478181910d9e3c8c3a093368d9f09d425e8719131228ea29fc4d306ad118e0128ed101b6394c02a8f411cf2118c7a3912104f23c0c0c887af04ea3cbc267933688c701547a08275004a3b44231887912da14fc9a88f2e8a7f2364629446380aa3d0413a80251da200f473c837b1e5e3194629949d1e4612a479d804924150dee13a84cf0aa2324403c8f231d4e06449938f02804b036c72980551e8239e4012826908c622347a2870706f6259c84988d7216e379415580370a7e44f21bdcd691e8209a41bd86cf1e450dee04d8ee31e8209a4100873b0e82222c39d806322424dac3ad829706f6129c3d69592911b35a404d8ee31e8209a40128201157622e4849887912ce1b3c791873b0e824d8ca9e87151d4e3d1c89092bb26d51d0625483568d9f12f4a47446381363b8c7a0826908c6424c4b386cf0e823c8a367c0632579118e13488d7216e2aec6f282ab1e8a14fc8bd40db88c6036c6b484d909d63c8c16fc5531e5d036e23184a905be3b4404d8ee300aa3d041348e79004a) (q (ReplayFast.packedGroup 6 0x15cc8d88dcb1e7617f45a54087819e50dc63180871e45033e01280cf1ad2017401681a90115033e79780171e2600949838ed10df600a485d8ea70e5e327402284c303ea394c69282ed1de60ddc1338cc300ea2d6c6f288730556027401981d7019d07d600b8f131e5e130c85d8ea7008a3bcc1338b5b056e05367a28555252102d679780171e26130c4f44025802e3c4c78180251ad202d40a68f2f0986054616489e8829b053472980b50a72178a0a6c0b5004a35a478180171e26327403191212a623bcc7a382c91da2036c79792ed0f723c8c7a284b100921c7c71291030931036e8908f470aa2178a05ac0251ad23c0c64e84a9016a3c8c27084dd00d63ceca9882c91da2005c7898d69032e3cbc98d887310ee415c49f924d1e8a1edc7a786ab0c4102d60128d69009212a478180171e26327416480b500c64484a988ef31e8e3b4438f86fb0932330c48b8de520ae424ca7a40b59ca6021c0128d6909523c0c2b084f31e76065c02480171e26007464d8c9f0aae15647798271263647f443988711e96415c84991012686301476886cd1b961c5c9bb85912619021e16f8e52804b2f9c02e8abd0e5e46f421c8c9d25863b440168f03002e3c4c1c8831b0026009425484f709ca3cbc79185531ca602747798de504ca0512012c02d1eb5005e00b8d69016a3d0401291c91dc500967798087004a02d47a091a31e76005c6b484f101b617246dc85fd1d4e026c76893071e06096459840db816a3d0400b8d69016f0a2429f40b5810e3c8c00b8d6901b613ac79780b51da202dc48c896d1b623bca05bc0b7002e35a406d84ef1e7612a40438f230e32539c01240b7816a3b4400b8d6901b613ac79784ef1e7612a40438f230e32009405b89652202391c2a98ea71ca655047798b871bc902de12780b51da21bbc06d84a9010e454479140b581b6005c6b48025016a3d2c2de889117d20d2c9a188a1011204ea05ac0db0952021c7918719002e35a42778f3b016a3a9c723891912da446a05ac0171ad2009401d805b033a02d4771827b011502d600b8d6901b6009407a819d016a3d2c375805b0952021c79190a7049e09840a68f02816b16f445d4087802e35a440984d901b63d0200bc0871e82081c75380171e4601a484f4017804a021c7a081511da24c1c7818c9d0076081c7538ca91dc6097c02380f523463cec0cb81011936327c25d83311ca60184aa0900b1bca025c052801700f22174814910d10e621c42e585cd10fe03a48d2835906be0d6c0c0885f03ea16ec99d8515016a02dc203834185360f7a198c1511da2021c7a08c9d004a00ec1038ea719523b8c8d18f3b09764c1c781825f032e3bcc4ad936f1189081e01280871e82468c79d81511da24c1c781819700da050c0dc82071e4617f46dc89851dc609f453582c984e23bca103c025010e3d048d181511da24c1c036814303723cec78181970e0200ec26b909f26064b94925848b001e3b8c7a5858f04be23b41918c45114204da0a8c0871e820544791930306c905461378025010e3d048d18f3b0976012400d81511d4e063403b887310e2424c8808e470e3e3d1cacd8ef282a30fc47718025010e3d048d18f3b040e145400d803b01ea42ec0338f03002632d40a8809710e63d2c43f924b09d23cbc10295411de64c246f2420786ca00940438f4123463cec01d92e51e4622447a581511e061c0424484e91e5e12342c784a9050242ec75385fd1b72081c137c2671de5081e0c69515168a21dc49f85650c35054637c801b196a0cbc135934a810f009406d84a9010e3b8c1038f230e3205444488f4b0662139c79d82c91da209bc4d3897b032e06344b28f031d4e4404033837f0bce4292164c02502a2036c19884e71e76021c77182071e461c64254870f0592135499d80671e06163c5b38ea6866305440438ee3040e036c39e806d004a140c19885b526763b420a8c0871dc6081c79181511e5e0cc476882c900c60812198c0871dc6081c6408f2282a3036c254802509ce14dc29a8f3b1bca3d141988ed104de05440c1818d06f63a9a198c5330a6e036c273847508e6021c771806d004a00ec16484d5001e019c0dc89910271021e06d85ab08e60cc443880e90a9a0b64043802500760fc47688341188a3bcc4508c57027e51cc9198e528b570cc443c896d04c6036c254802511223d2c375935a86630cc429f437b81ea00ec23985370a6626448754331810e098c06d84a9004a1c3c1a08ef32836379419884731982060c03c4331804a021c1a0853b1e8a1ba406d84a91de620447298263267616d479d8c5f266d021e77980db09523c0c13b873d00da00940438de506623b8c14a871b2286506c7688879268616aa198c01701b612a41038f23009232cc76882c900c6019c7298ea703160cc2043c0db09520094043837b040f01ac10340878e7a01b47818ee3052a450c76893431e961bac04388110bbf3a9caa08e5286f73c8c781827706f60b240338ea7031617cc2ff8f3a86f73c8c781837b1e8e09dc06d873d00da0a5c8908e530aa617cc79784e71e750b267798275040e3c8c024871901b612a40128c9d0e1e1354781837b1e8e177c6f28017264201d47a28879294625b49088f4b11222fa43e987d10a5a20c416445df9e461c6403680db09521cf42ef8ea7031617fc79d85030a6e) (ReplayFast.packedGroup 6 0x3b8c0218f03002e3c4c98382871cf231ac7a5897f1bca506c7794043804a3b8c02380171e26007464d8c9f04be00cc7688073008622fc462905710f2246465b80771e76060c0c8818b1cf23a9c07a917526d23c8c7a591270dee1a5423691b10a1219b42c9893480e7005c789801d004a3b8c25884c709863c8c79d8f2f22ea4bb404b8ea680870094771825f008e005c789801d291600cc76880251dc6097c02380171e2600740218f2301323a9c8ba80691e76422c6378f2f1e9602d436686f3046601cc7a240b5802e3c4c2368c7b0a36147473c8f4512d2379204cc0431e460094771825f002e3c4c00e91c312b21c842368f470f563d1428d8f2f25da025e77982311ca5010e0128ee304be011c00b8f13003a010c48d887b00e9010e0128ee304be46941ad8c75129e00cc768912700863d143d58f47010f509c77940438d2a011c00b8f13003a326c64f86f325a211b42bc866d0a12010c47b887310ce32dc2ed4073804a3b8c3d592071de5010e28486951d4e005c7898c9b193e15e4233866d11ee219c2ed8c7b1cf2010c01c885b012e035c8058e52808715ec0798bda80670d94012c0171e260094127828304fa0a046b48ed11e06007401984b1098e130c7918f3b1e5e45d49768ea71ca6062c0a883668067010c73c80171e26009413e8ed10df60a0c6b4801d05023c0c779824f00663c8c0248cc31bca021c43990931b6a01cc7a28f2f0f5623e2043c0171e2600749948dc10bbd01ce00b8f13004a09f47688ef3050635a400e82811e0636d445e4033802e3c4c01282831ad200741408f031de609f4768807310e621d482b909311b636d47a287b70f563d3c7a3844703ae0094779827d1da2093c00b8f1326ee37940218e79050635a4797803305c60c32039c0431cf2005c7898025050635a400e82811e063bcc13e8ed1049e4ca46e08e531d4e4bb4aa08f2f028a3792021c0171e2600941418d69003a0a04781827d1da2093c0c88043117221e41b38e5300e63c8c9768f2f098606f2039c4b11475010e1358104804b02640438d69002e3c4c0128e79004e3bcc06d8e53008602d4489887b06ce01cc13384b1098e3b4479188851e7502d677980b5117a021c6b480db1ca6010c05a8099004a39e439780171e26327437993551e7613cc8bc8f4b08e231ac65f852109623b446f28f23006a01ac95740db816a02640438d69002e3c4c0128e79004e3274031912125da3d1c79184b10092036c7a28dcb25be3b446f28035255d036e3dc80b58132021c6b480251e5e02d47818ef304e203848908f4701b6154479189a309c206ea070cf2f010e02d47818d691de609c401280171e26130c04c8e5313d2268c0dd84e10aa63c8a05ac0871ad242ec7538045002e3c4c2618099004a39e4013872f00e621cc82b8c6b1e9645e405a8de512fe3b449268d411e8a3cec3d584e11e8e033e2a88f22816b005c789851d18fe1e7c2358ed11e8a163c1a1821f0f1a1fe204cc0871ad2009473c8191030a3c0c85d8ea6810f005c78980251cf2009c3978c9d25863b440438de5016a394c0678ef31ca6379479780171e26147404c86fb056a038483b888104ca243c7818c7f22da12fc79d40cf89ee1ee47a282bb002e3c4c290802701c2220c45c9179041a3d2a05ac0871bca005c7898c9d25863b4437d805d0e5e009473c91211de63d1c05a8f2f09ee1ee47a28521238225d4488917908e23d2a05ac5510299021e00b8f13193a4b0c76886fb00ba2af439791bd08720d640128e79005602d4043912105da2cf494b8f5b01163c8c25484f902b23cec7538053019d02d627b8cc8810f394c015805d1e5e02d4043814da3a63c8a043cea70096005c7898c9d25863b4437d872f237a0d6402e80251cf2123c25580cf1e7613e4a4880870121033e6dc90c8810f32749618ed1004a39e43978f03036a021c27c91791e9502d601580171e2632749618ed10e5e46f402e80251cf242ec78192371e4612ac06781a50169033e01580171e26024427c80b59de63cec13292b6810f005c78984ab0ffa09947794025804a172c0438d691b8a221c79d8be71b71021e0438f2f002e3c4c00e84c3016a3a9c02280cf1da24c1c9a18f031e96062c37b807310e6415c236851b0a3a3d143298de4819f09bc01280871e5e02d475380450b96033c72991211e8e154490a8f22819f005c78984c3003a01d44399057249a0532019c0171e26130c01993171ca502d601285cb0e5e019c05a84a71e4502d664e80672a623b4485d8f03059203d400b8f13010e3cbc261801d00da123c02488411bca00cc05a807509fa21cc0d088dc810f009400b8f13193a021c6b4801d019e12a427984dd1e763c8c6dc80492176019c78195310592065c768807702a321cc84981d6819f021c6b480250b961cbc00b8f13193a311c79184b122f23d2c0a88ea7019e3b44a9880630a72394a067c0171e2600740fa80cf1e0507d66e0826b116505460438d69002e3c4c01285cb188e3c8c25890bb02a23c0a043c0250b96371427b88871e7617246dc4025804a4c1c7688087019e35a427b8cf8819f033c489886503af005c78987b91de63d141338e24819f42ec7538045002e3c4c37d80290e5e1ee47a287b30f7a3d1c7798f4f0eb2099c15b8e25116a25cc3b888171e9645e425484f309ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd47a540238066000479784df1e4600947a080271dc61c6c7798043002e3c4c4b280530ad6008c6f2400180023d1477980271dc6026c768802f004a3d0438d8043002e3c4c2d88073194e37947918e53013a14ec165805f22f6452c2a094e0800300947a080271dc61c6c77980430066005c78986ed0e8620444b389651ca6415c02c879f1bca4b6c04e8f2309be3cbc93e800123764442013cef3008600cc0128f41002e3c4c64e805d004e1c4c38c8f2309be138c7978f3b012e00a47a2851b07123b4413d92ad0e1a3d2c83383b0805300947a08ef30066009c38c8f2309be3cbc2718f3b0e2a3d1c02180171e261bb464e874712ce415c8498c7b238a39e46f280771da200a463b873f04161c5c28a82ab0646163c4b182ef1e061eb40158f4f012a0224567407784f61c8a013c027008600cc00b8f13004a3d043768743209214540298f2f0a3616c47a28de500ee138c79185531ca64a2c8bd82cb1da101de00b8f13008600947a080270dda1d0c0298f2f0b623794824851712ce415c237866d2126145402e8ef30066327c79d84fb16e2164463d873b1e9639e405a8ed10e7e082ca89928b05660ab47538e53130e00ac04481a9139e3c0c19281e480571cfc155802b29d248fa029c0171e2600947a086ed12ce415c237858f12ca4404021803309ea137c79d8f2316e231ec7238f4b1cf23a9c0ce951301ea22ec7684027808600cc0128f41002e3c4c01180291bca3b4413d87231e8a009c28d8f2f09ea137c79d92311e45009e02180171e2600947a086ed004637940148ed104f61c8c7a2874312ce415c0138e7926863d2c01984690b2a1dbc79d875909c613d47a38f231e5e4484102404380a6010c6b44053804a08d47a04043804a3d0406780431e8a01dc771805d00a63d1c12780251e823274384802f29823bcc11192ad12a20b0c139873b1e063c8c5ff83770ab609141798e5280ef009403b8f4080a73bcc12780251e82327413a825d04d209cc6b48ee31da23c0c017895105dd010e12780251e82005c7898ef304ea097413482731ad23b8c7688f03008637943a492df1ca644847a3404388be3d2c02e8033004a3d0400b8f13193a0b1c1778f470e2a014c79184df09c6010c7974053804a3d0438a8033002e3c4c2a88f2f09ea480479d8183034616549518ea6806700947a080331ad208d405b8ef312da21e44b280e900a63c8c00b8f13006635a400e80251e824ca4729935f06ae3d1c39d8bbb1dc5014e00b8f13006635a40128f4106e62fdc79d896720ae24842c78052816f005c78980251e821bb48a887451e46021e0128f410e360152029c719009225944b6910110f2301437385cb030618f2019c033016e2d0a019cef3016e00947a080871e461c640198ee3002e3c4c13d827f1da23c0c0298bf7253a5232029c27b1da23a9c02980251e821c6400b8f1328aa00a43768c9b193e2fdc4b3896520ae424c8808c770e2e235c39f84990a2a14242bc8de505561a548bd8205261902de0128f41016e033e76882691de502de127808700663b8c02e80251e82005c0178ef304e616b47818f3b08be4b1467c8db90b8a16642fe8bd0813309a42d6802f1da1025e0128f41002e3c4c015802d005e379473c8ed10b2e32ba043c055006700947a0803300ef0974779404398323cea019c0331e8a00947a080171e261bb477980431e4646fc7a3830f00e700947a0871b002e3c4c3768cab12ca16c42b58de480873bcc03980431ca501ce00b8f13004a3d043768ca7009a3cbc4c581c28087017c1f88ed11de600bc0128f41002e3c4c376935f1e8e262c901805112ce3a9c82b856d1e7631ec128808c80670fc4768802f004a3d0438d80171e261bb43a1896712ca415c074879f1bca00cc7918f59050a3bcc7818c571ed2394c753954121f639e44848f3a8067005c78980251e821c6c376874312ce415c3cf8de512ca15ac7794025804a3b8c29f8087008635a4381802f252a3c8c0398f3b09f200cc0d780910eae016439480768067010c6b480731e760e5475384f900660094ace8ee280e7025c3948f47008635a404392951e4600bc04c8f2f09ee426c0394099812e1ca47a380431ad24a540674097808635a404392951e4600bc01980251dc6005c7898097260e117c73c8f4b18d6242c8809127254236e204bc097008635a427b8f031e5e180c0218d69010e4a5479180251dc63bcc12c85511e8e1ec47a780950d922ce204bc08725dd00ce0198087808635a401280b71dc500ce25480331da21c0c043952b1e45021e0218d6900663b4401784a9002e3c4c2558f2f0f66426c03bcf4700e7156c7294043804a3b8c00b8f1300863c0c03984b1098e3c8c79d8ef301363b443818cee80e700947718087002e3c4c0128ee300e6025c73c8077008e079c3798658812f010c78180251dc64c1c29f4077804a3b8c03b808784b63bca03bcf4700e6010c78180251dc6011c0198ed1260e39e4905887101d2021a039c0251dc614fc0398ea700863c0c0128ee3008e005c789801d260e0a1c73c81851de6096c03b887310e2415c0748c6b284e3d2c7a3897f0f5637946df8f4480e7010c7818f3b004a3b8c8ba8f2300e600cc7688703050e3bcc12d94271e8e1ca43d587570f663d143398f2e80e70094771853f118a21e445f9057004a) (ReplayFast.packedGroup 6 0x148623d85c48a3f22647fe851da1be2e4202ac0551bb913e621f81c70f1e105414e8cc72592348406184f88a371afc78545178cee323a27ec29d087e071c35291dd0f4a45941fa903f0fae0e1440644fb828610ac90d44f9998a4074ab043d59ece4c2a175c3d505d513de80e901f02f90db6188836c89eb11cc31f94ec89df3484a5844e58ac20512270c3a31a29136ea3c863b1dd9135e88a8c68813f027c1fa40f5887603d404e915e83874f5c0e142db914e22a443e88e905b513563b680728933184c87b432b864e0cac72c92d3103d11d68cb90e088e318ec79e446f908e4612236c84b1cf911a6334846888d70a7422087a515b240fc99887d70e724f5c8194469a7be41448c7446788520c14a6890de88bf0e64595444b8cee22644c692d319d50fc6421893086ef1cdc1bb42efaaa20bba1f3c89912a6263459391a70d650f4e35083d287b31a842c08683104620a43f683d387c20f9cac9943910710ec621e8f82872b1c2c24243918e9e1f221c4c78528210dee34190dd10450dde25390c106e7019452a436f87fa054c34b8cd086cf161c6f843658f3a479a176cd030b021a9452a82ed0bf50d7e40491dc83ff1a8ca1a81fe86b702ec0608012866329541028065014a3d9c0724325907e0ffc33483d923c905362b7814c85bf0e6c07d41338b021a1416f87f1265604cc68089150b8d0c3e42193e1189a1de486e830d8f4255b2179c5ed024e3dd2177c6a10b02110ca1a8d0303fe513c176c6010c4e4d7a171c6a31c7210d482194012a8207ea16fc68b0b021fc409986270b850b2e3488fa6859310dc4259062858f110c40491a885874f7c182844a857f106c0ec41f7887e3d9c0fb42b387a60dba156c669107e1ac2143c6831ea10a161cc93568507104421a8c3884ff107c345882b1eea00ec448848d0e0e1bfa13ec22906e109ee8cd90432802550493940f381e631b441142738a1a1b92138d27326be47da019c69b006509be095801309021702135c49f09421b64003848884d3122481742679092168212ec849093e4e9412e42658bf2098639b835684bf19f49e4425d8f424c7212dc8490cfe478c0e2869d2a5e4f8482187fb0e0a1de43d785310faa4c72128c6db0a25092633f81c510921a6ca9793e10e0a1de4aa8931d0f4250bca1690f50a62144ca1f8f74848b0c541db8ca0828b11cc0a287db19ba546c3b28dd321cd08fe495859c846b1a7c33f86c684671adc372423191ea1492111c3ff28c9087e40485fc841b143c0954207909a1b12102c6a3276d07d639b923883cf3abc7ab41e58fe61fac37241df9ece07fa0ebcfbf1b5e097c7ca41c3853a0f8c18d82cf047e40ca0dec68520d6171a0d5c94b165d06a618a8fbc832f1e3442193e082a3323c8f5921a829b11cc31a8681024e33cc05a92530b0a160ca2080bb00fe1d2c28241458d0223348078101132e476c92941378c2631c449789970c9223f49d740fb87fe33dc8cf40f781ee0e7c1d18b9a81ef2a041cd8a8c80eb38bc703405580aa01d207ac69f02de07ea079c5352839038680a81d281b7004c09b813d017251aa06bc0d32935033e20d81de80a301448d540b7825a18d405acd090cb64bca04dc5730d9102662d3863c812f19fc36140918cf218f2043c8431cf501e6aac90aa80ef0fe468840759bc63762039c0b1057e30fa02acddd1bc6147a029c6790ae618c436040498d3e502c68940438cd220fc9e640338b0218942fd402b989e00e42e24029a0aa2d1a013d3c3244620ca012c62b22d1008e14a802f051d007600982a3225a4b2c124401781da012c42b40019de600740128f41002e3c4c00084c91ad212bc791805f098a3cec2548098803b00947a080171e2600042578f230952021c376896f004a3d0400b8f13000213246b484c11e5e12bc791801d1da23bcc0178ea900be131479d84a9004617a47538f3f1dc61cec13d835725f2318c048938923b24a7a011c0251e82005c7898001099235a42578f23095248f200ec0231e06000425480171e2600947a084af1e46021c2628f3b099235a400e81a503563a9c73c90f3116203a48e18054803b000425480171e2600947a084af1e4613246b4805f23f6379477980251e82005c7898001099235a42608f2f095e3c8c7548f4709521bb400e4023804a3d0400b8f13000213246b484c11e5e12bc7918ea91e8e017c2628f3b09521bb40d791fb1de637949c28ed1003b4b6404d82b5116a3b8c46d873b289a0d5c72940019de6008c7718043000235a400b8f13003a009c4b688792652394c0318033004a00ac27f85050e7600a2015c0231dc6010c0008d69002e3c4c00e802712da21e49948e5300c600947a0896720ae300c28a9093193a00ac3cf8e251bca3b4404e912f006a039421f8f67226a032c176841b07ea03ec07b80459c3e07ea015c043000235a400b8f13004e25b443c896720ae00cc7a2802b1e46136c79d8c6f1e961c14013896720ae005c78980251e821bb463d8e79008600046b4801d12da21e49948e532126008c77180792a7e317c7818de509aa2fe4768402b803a012403a402980ea011425385e91d4d009e02180250e8e3d02011c0011ad2005c789801d004a3d0437688a28003010c01980251e82005c7898ef3004e3b8c04d8ed100023cbc27a84df1e763c8c011897b1916)) (q (ReplayFast.packedGroup 6 0x105493984430ede50ec9589135241244b4169430b86963c547078ed28223511c044938281d71a1ca6440d58f06554200bca3701d6217c3138a2107f218bc43f801712aa257444d886d1fe219cc0808a2d0e52276c5f5839928c9005e07580392a16217c510862f10fe1a443138581231e1acc2b0801714a610743418a47257e11cc3ae87950fce1adc3508b2110ed005e34886b1231e0fe42c784a90556172c43a89d908524fb430f8939127a236c00b85ab28ca113c45383a721be0c2a00bc4290d2223fc4808ffd11363fbc0f78ff101aa044400b462f8f0221fc510885f0b0200e4a8580eb1106254c4aa895d1246226c4368ff118d219cc42d810110ba034c97b862f091e22144408a48910b1a4428485650ab9220e348918f14a6220643a8a4690ff00e44e5478190be1a0c421878090bf00e451089cb10fe217c348950b231e1724523487f939621ee24e8a4a90f333141524877984a1b9243ad2bf1bb64bda075ca3701d6159c52048658ace275a40fc567138914c62b38a1a81d700e4a8580eb0d26526c35980d312a625747fe886d1fde050c51083f90ce651945168399074e03644f98bed142903ae4ed8a210072272c29880eb10ca160440f4865a8861ad442fc95511364dc452540eb87e203aa298d50b0d221acc4aa895d113614c44368c690b0219cc42d885d0c52099242ed42b1355216e6168a2c86bf1a841af484d91fa1f42420c6690cd62b5a418c66b0cca2b42415c5fb0bee05948db481f8c52099493943f18d060fc2408c3eb1a25030e24080c30a8d1f4e99182d084cb0584351826522cd1de62f5919a8e8f210c3bc47178276036ca1583c901ee39b2381ca4b0c834dc44e540eb8d4e190407546cd92aa257443685aa8cdb11ec28045319136263c38a89cd149a4dc4511449da7f2294a228c6930d6637fc4a9954b144907d60fa8451095e3eda228cf1b099235820facf071e1a12f46af4123806200ec0d940eb827647bc06d8e72817b1b3405e801281b703ac4e489b10216287a01cc1c508361a8401c80db0b021a1461995910c5232640938edd0cc21c0c0f080b902b6462c2fc81f5093a134c29881b70cda20441e340db80721a8420d80db08b220249238167048a1a440cb87ad0dd21144358860328861c8c2fd91230b12048c3a340db80723f0c20d80db1142536c0cb857b057e510c4ed80790dc70f0c54d4079946e294c50a89f3060e01e22ffd0df1415036e0cb86e901b501ee14e807a88a31c5c4aa4123883655ac896812303c1036e5168a37149628842ff8a5280731a8420d81c50d4e00e42c08685186619843e9857b1142318489c8451019e039c3bc80db01724ce428984590dc60a8407b83c906423c0472483f5105e155477d85750c4e12748e647d38fa600e2409c6fb057d20463aa87c9105a1f0a3a1c0e71e7a3944793882d0aaa3cda01cc1970dd21bec01c841b0af60afe51b89db03b328540bac0d9283d05b62b28a48817f294c5258a21026e26d201cd19b0d42106c0a18197017e228415f8459248e05d40b687ad2ad600e40ec42bf8df61ba43a193a713b505ae41d8f3708460b946c889d2817f106c0b580bf02e21dbc15f803985a60b4401c912c857f02fc15f47fd8d2652623fbc291078d1fb607b83c91df51d863b0879f814a144a3bcd2470f3e03de3bc80f68fa7106c3508443187103de07b8ba88fa31a44359477981ee1de23cfd24707923c123bcca8707522e5a3b9cbb907462a923b8d1210dd91dbe221877d0f125544ac9875f8f5a340a3a4c667148d1d1eab582d28e8b0e844d5474393aa1d065198a250e7f15946ff473d8aca291239ac565135d1c0e3818c988e5328dc4ed89b52a3e2882393c565148d19b620d8125258e19b2391c64f25991c667d48a2c8e2f263c5298715944231c452547139496294c3ef8a208e074f1484246ff8db21cac24685008df71bac52546f98eaa348a37bc3ef19991bb618a83968d9b1b3400946eb8c2626d2374c6690cca293213bc27703ad1b9e2a28b250a911b56a0c8df723fe3f0205fc0b9017d077e21f81de826f043c09b46d38ac21412367c47f2a2d1b3689680a6817f02fca1a46aba31a4d7c81f4677802216249c0413d801204f47ba467387f24db20adc16502b519b6ab581e08cb305942fc805f0365194e02f94128c93298c9a28afc8c471a8c21f900503f605ac7b3461b8cca199c58546018fbe2c2a2ffc39b0fbe03ea2bdc29d0d4211043d291dd100220142bd415b82b6004a2f9d12d07e917a603280128bcf2a846348ba28bc733f456c45dfa8f23c9a175d40527ba096a0f4c427028e0acc0f488ab1ffa1ffc46888ff05d620ca106d0111a1202d4a78820c8b9b51e423840e187fa03822e4c41d2b15055612190ac800b055444a80048b7b223c79e45b1821e066211ec1c7076a083c18a8d6f27f608f48ea829f1a6516b61e2917c8b570ffc80d9464870b0e143eb92e6808b055c08b80448b4315b4a86459d8806074a2cac0310375164e24085c48b2320f46dd457ba7ae4cc4819456d883651622b5c84b280d15663d28441053a4cc4964454d8cd21acc82893de8a8318d40a2453f881e115a29cc89b1ff509de13b8d7e85d71e6417542b388520e8c0a381e9115622a47fe88d111d223fc15945359766051c58b4533841e3fd2292ccfd17c9) (q (ReplayFast.packedGroup 6 0x25544c7874921c22eac9ef8b5e8f072a2c8708ba48ef3105444487790a711d1e5c28bbf002e199c34886b312a63ff486f8b04808f210c02387468f03437c57f40d5885e03523bcc20f07991d265458a8f0a9a29ca392c6670cca2a4a22cc42709321d22045c6670e49005e51b8459011620fc5ca8a37084e022c41f883d08b203445ee87990d22142400b8b7f05360c1484788d48117022c5c5808b08b228dc00b869117ba19a41ff8427140243623b7c3fb140d1d76182876d00851d2622683a316c91d0e1cc85388e7f0c1c6674499884e0c14955445984f61a4422c873f107a2f9454b8adf100a20043358177285e0f643888bd509322e7a39fc44310860d94ac987850e2f1c443a3445984f6022c41e8be5100a20040bb942f0e220f6438b408b8cce1a448c7895312461164939808b01a603443cc859a8e531a442a68b6c8df3255444d94ba88b31a8c22c8c2d0f321be2392c0b11e1d1c4620c87ef10490b0e1ff82c28df3034c2cd46f788f600fa045c7270cbe20f451b808b29ae199c348918f12ba21b442186f7060a153450b46f7940e26947d489fa811720f404586910e9243641fd8a048dd70b841b846cf85c2166a288c6910a990a9e28882a6842b0854388803105210fce1478295005e02321c9c6a108b220241c9431d80060c741f94539931e14e235bc62f13b5197e70e80168c5f036450a461fa1be2852013c6a1248e009a29cd3bb0a7117cea2b85f28bfb091c9e1872f0f81166e34893b08af710dcac945699052209434187fa865f0cbc745449b83ea2d0a219c43304823b521c9c2f707250c763b28cde83870c7412181c284b33b7c77682591df9087e0b3821e88f3184c5d844518d42116220ec0a528290fb62c0833d04ee023219ec031005a170213bc05b00be4eda131c6690cd62ba212bd20d0bf107fe8c693830725079e0f38f611f02095c7d840118022002ca1d81fe83af075c13b8d9304c63e2a18bd2ff0bed062e0c58d5080b3018c02c82948617229c7fe889b131e254ca9242cfa1e23ce42cd8f0a857f19a43338a98855719a43338b8c802f005c41e924705421e344cc819707b21f6c0238a37149628b44e5944b14410a8651b824d907e294a0f2cc61292505de1b295510dca1e84952416b89a213146cb41218a1203645594017802e28da06ac0d90ff9030e351816103bd02f62b0949a80731a84a0340178072005c20a857b00720a7400b84150c46085c3b782ce808f26641b2830d285900e605e80470c0600e4a85801702ee0afa05ec0470c06187a03cc77917c9011e00b80d5258e011c20a86a12b163f0c0618f3d00f2039c2c0812d0cb241a424080bc818703547e186a1008e1e3c00b92c701ce04842c0812d07da196406180bc8243035400b8fc3082a011cac580392a1601e415f40fb825a4bda03cc0e7002e035496380472886276c03c83c31fda022409481b902ca02f206ac0470f1e005c07d80392a161a840bb80e703ca16041f685ab0186035426e91890bee02f40a1816b02424bda0f2d50b102505de350878f082a346207dc51506460aac79e92690df61bac95f847306164bda045c425084e2822023c08b002e05dc023812d0b0203ec01c950b0d423f0c1228801100a196407381e527ae093472a84791dca55443ce8f490df20b940a189d3141e1cfc504417781f6022c79e8047002e510c3718fc313b601e43c983652aa103ee04580470072542c00b81770b0204b4876916703ca1b8c07d87230bfa06cc26c943281f71a440a1816701f507960738e550d4e15d455c85671e6105de0458f3d008e005ca2186e31f864a944ed879d0f4201e4a16899881f703ec03c956281f71acc228895d13ba274ca5490448117011c04580170dc63f0c421807913b5022e02380392a16005c0458581025a538c3508fc30cb203ec402882d09464edc0a18177042e083ca44808f201905de07386a70aea3cb440f816d10ca55f47f740fb848a1a840968581082a462c2fb882b20ca4bfc41d83e901f640341a6820f1eb103ee096858107320f0ca44958506aa355c3ed89e501f627d2045c6a70aea510c2b48f26808f005c31781771e7a49a402392470d9e0f3478294850e8a27ca023c1771e7a49a43178581002e00e43509247254a2f948c484dd008e1e848b990710d6e3cc40458e7b0e6a064c6b54177802e18bc2c08039082a10740f28809100220bc402882d27ae126c23c955105421d8c32f83f5062e0cf406481770df10cf620a82cd0dee0cf4a76447984321d3c23c46f99dde0a843b186510a2253dc5e680128d9f201440093d7082a083c3aa82cf08f20a84aa8449b8d4e49a42ba874283cb00e400b862f083a1a842c0950b231213742fb814302d6126c0f286cf062a11643ce87ad0f621be43ec86e48df3086423c46cf882a05dc8389073079a00440e4926324f64d349eb92a91a35079635086b7062a11641da8c890f3a079235bc20f082a41c48b99073226e0d543f593d682d7039c93491b7231a39440b58ede8c5f1bec30fc0392a16005c20e82be85ab121438582d487db1a843c786810b0210543de87b507da20ec06a82190fe64dca1f6c3eb07da409416940d5905a03522d5c7f30d9d13762c085f700d24622023c0010bee419477284a909be134c26e86f91ad63c547a183cd008e1c94782441d8d46) (ReplayFast.packedGroup 6 0x1f8a42fcc6913950f5e27785e710b1073e0df8579244e073c08683d690b3199c42bc68f0c1a1ac44aa889b11022e6a3f1c5e70f032b4c5cc947d0aca3e422f3c84b279513be24b84ef0cce1a3c30686b112aa226c2cfcaaf191e2bf2277c6670d1e18343588957112e224445a8b81021622c224bc81312aa226c24ac5e715cd124e39884ee87bf0a8c3c0434d8c1a4352117c315076a083c1a692931911015e347860d0d6225544c791e5101e257443688fd12a6109c855844d0322061c02b40af892a124c2be80ae80af1f8c4be885910de215c1ef8497045e0b7402b435187de0f941a84471a1da11c228cc60d0df21ac21ebc59f07ae146233bc10f0ced16f62de94008767199c35889551136219442f889313760ecc50341a98fe206a245ac60d277122ce0bd82d71d45190e4aa898f17c64f7c5bd44fb92aa190c27d48b1958a2b9c5578891885e55723cac8ff08964aaa00bc017148d063e1fe866b0d2610a40c786b121aa1e546c848778d0650f41ec40179122005a2d8c39f0b61005e2b280168e6b0e8c48140178e6a005c99f88770a23144452948a3874628b2449c9bb191e27e2447c95510251cd64478a63002e1a4c4478039107a210c32f8735112629e244aca79187e295a449c54d1549223e4478891907a00e400b47a38f464b52447c9db002e1a4c350865f0cce0d7c8ee8039145a1ffc421951108ea1bec5108c6110b922364fe8a388f0310e4892423984720bf20cac43905fa50c4120906a831f0ff40ca878128ca22640c7954a832b3fc41fe8781032a5192445c843007122066348ad4905f2c1c4a48af28fa3311414846a9965e0eac8ac464595da080c57b464392a625547fe889b21c2323c61f8b5889f7226c6478c3f15e10f9e6478c3f16b90ba6205866707cd0b8e350856a845310ac11482e8802f0b8c5c587d1002e20bc171883d059250845ca8ac51ebe2d5a171c82f107a005c27d86450cc6190c33386690d521a8486690d111021e6417193f7162113ee5238017105e1a8441e90cd0f3210dc41b88050ffe491c32f888710ee1a8414386fb21a21a2c32f83710d22159444186af12a6255449188e71136166c4db8c3f01a6267c4e089bf09f62952443ca051106276c23689cb1ebe294a441c69319e90b8e35182e29103198c44042e385c60a0c5eb482f905e291a440d0d115c121fe53c861316ed21de32f8a0490bf1ad44aa889b10bd21964fd8949145d217e61f894913992176502885b94a637d44e5482f90b61a8c00b8e3901a61a443b98c1d12a61e64417485b802e039c425884d8d6e3952417c9230b351fce218884b21c917de584861714c504d63f9813525d5095e12b85f6903f52bc4de48138d221dca3ecc9531246423c2cd47d19812005a3cac187241d08f620a823c86df10b41b74783907e4982325c80f0c95012622180488f0319ac7d647738cce463a2cdc5650b3505de421817686770d1c19d476b8c0a554a0d5c44503551d1e32f8a4e871321441c443bf877e1fe238bc3fb11a51b5e2148cd08d9f102ca9346778c1a4882324c4252b01142e13690a889af09b4285445f8d2e47e21e9c42708522be21d8c66907610dc6421836506e10ec61ff90d486e31064039942d0c9e20943c2942f2aa237c200bc017148d07a641f8bdc827b19ac1fe90d4802f159400b4133a7be29ca039c419285a209a023c565177d005e0238073026620fc5ca8047107a491c0998073002e29fc57c8b8b170610a433381471ea6184c5c7868307b20c3c4988765158a32e45ab4133970a01ce0238017026601cc41f8aa5163a20f492386a1107e2f745dc87730d26438445488e9115621a40a380d9024207a42cd87ff0dd501ce41e80730b021a0c1ec83650f0a0f4c0bb86e120fd01ce039813d248e1a84a6d83b10c262f545d890df01b204841d18147115622a40f487ff10d223a4367837087631a4c887413d8d422a5c1b290df0242229c40288012aa2226ca1783d927c21c4454e8a5726e22a02039ca63161e199c348813d29561a0c18783d912622abc3b2807315ed04f69238b0107461abc09e8b13061e43b455790f715f904f6213895512ba226c4369229155e065c57b83fb2af104ce02382a1177e011c41e86a1076210bc00b8a8d0cce117c0e2868b189a4f84382813306ca05dc187867721ea144c050813c826720f4923813329263d4c0a38ba888bf20f4923869308be524c5d48ad521da438426b8b9a88bf199c41e9247085e1a4c7a986af028e254c7fe87808763005c58240af964e33ac05780ad0ece1dac36b42ab88be2bb2023c7470c921a4c21480470e2e0aac359895312ba3ff443681ed028629fc60b8429268a2e54111839917060ec45c04717808e2c8c3a387830c91011e3ca8b8b0f2a19243a38843248e011c38b87990fa22ebc34990e1028e22ac6ff88690c8a4e7a3e8c8cb14e91e563a386490d26199c35989531ffa1f4460b87951086491c5c147d194fe1e563a386490cce1e0e06c949a8c93005c587801715f21d1c00b878314c6199c3248af70eba2c72324c4270c921cfc42689048c932c7457687d108bf0ffc4aa895d131e21b41b5881b0c92117c226475d884e1d723c1c6670e8e005c023842715ee0fec182869121b11c5e1b28843254a55b44009551285e1c5a3a4c69317821acc4a98ffd0f06)))) (q (q (ReplayFast.packedGroup 6 0x27cc1cc8a55028609f451642198c1a199c34785650d5e255444d8218841f0654306846d00ae20f45f280d10f421e74352880319fa083c143942f07121c44081c7db0205083e0ca860d0cce1a3c02b883d0aca1abc4a9892301a21e6487c8be50b36034c52a83830a7e221c50a40cf80ae20f433380170d4e083c527868f0c1a11ac023846f0d5e0f6ca03864d1262255444d80cf083e52e21edc17b07b63a8c987840e88df005c1078a4f0c1a1a3c33380470d5e254c7fe85ff13a911ae10782a100ad083e10780570b22276c2358017149e183433385651ea610bc50a446b802e293c0a489da841f4acc00b8a4f00ae3874306868f0cce276c0a485650d5e3d4c216820f09f62b2a22cc2c9081f03dc1e48e9c87b7052c0a48afe8767159488742ff86ca1e94a0385e30c9a1e1437e87c0857b0c0c15e42ab882615ac32680ce841f1834347883d041e1abc3d2895312aa3ff444d859f192a034c84c899b22150a169cb809507ca0e0417d423d907a4f1a107c60d0d1e1abc4a989551ffa226c2cf90df039f2e046478ac483372c5c28f84948207272c5258113144102fe34786670d5e02fc5718677158d02fe4aa892d1136254c64781cf174102b6347955480af015c056827b00ae02b405f8667002e293c347860d0d62254c4ae8ffd10da53cc081819a83530ed490e419b883e1a2c57b83fb09324684084caf9019e2c02081c057032e02b2067c3651086178c3c28828815b02b42b28510815b281400b8667017e015c0ca80ad019e106c27e8a14819f183434786b112ba21b4067871914a5033e21393450e7e27cc11e8a20815b065405f866700ae005c306868f0d62254c7fe94f30836071405680cf15f102b6306868f0d62254c7fe94f305562c7202bc103015a015c05f801715ce0424333868f0c1a1ac44ae886d1582126499f8ac482132b9c333868f0c1a1ac44a98ffd29e62aba081c0bf00ae02b400b81032a9e255444d895d10da066c9148667191e30fc0848843267e2d3c8768b548337560c0809229187e0ff43338427089a11641f38b77073206a2084c89b187e063c57b410387662dea056c85d00af005c02b884312621a0c1424057802e02fc5278057053a11043d282fb044e02b408184fd1a060fdc3ff919b02860e2c39a8a2e8207199c347860d0d62254c7fe94f3163902b602b84410f4a0a7417d82ff0cce005c05f8a4f0d1e18343588957112e25544c78953126611141b58765015a43e4681856520c21ffc8cd814307161774aa383c901ee1fb489a8ee71bae06640cd87bd003e4c8477f40ad8cce1a3c30686b112a63ff4a798aaf0cce1a3c30686b112aa254c7fe94f3113640ec647841515f9015e5298017017e293c1ed8057158a199c347860d0d6225542228889015a083c3bc40ad8c1a1a3c33386b112aa226c6478b8080af199c347860d0d6225544c7836b0eca47943ed83ff12ba21b4213873f268a11341cc8057158e2d4455b40578cce1a3c30686b112ba21b41ff8427268a25544c7836b0ece47943788fa9101e24b444d8953037e073c7f894df0a12042408180ad250215f402b43db8cce1a3c30686b112a63ff4a798b1d0cce1a3c30686b112a63ff4a798af905571a3c30686b112a63ff4a79895d10da109c39f82aa870b343452a42838d4a110c81840cf853a11043d2807b207e4cc41c280cf0c9a47720cac017149d04c6235807a817f02fc00b819502620f6c306828304f6199c1ed868f08dd0f6e5b583db15a60ece2078c3e8263005c0ca83b3092e04c2277cce116bd125ea3e86a708e3210c23843b3832a02fc3338017092e2c0c5b58bc90d2611a20cac1311bda04c405f8017032a0ecc353860d108e11c21d9c2c90cce183434786b112aa263c4a98ffd13a2159467083b2832b04c405f8195108e43b400b82858d4e17320cac667002e06546308b1728f21a4c32186b0832b3fdc348877312a625547fe889b131e06548708bb527be2d8a0cacaad187e2bd2098c0bf002e0a14164819507b609ec277411f820204c408f81990286077a277c667092f1a3c306846f8d6225544c7888c87b72dac13d8bc90d2211a20cac46f050a005c0ca8843083e1a2c413860d0d4e16f20cac46f017e0a14164868f0c1a159441787490a1218343478565105e0704333955d07b64a042bc86b112a63ff464a80d30e5213bc5e287a50d0a06548ef909888df0a141648017178d0a1605f8017050a199c00b8a4f0d1e183435889551136224c61f898f27be30244e642838cce1a3c28c40bf817e0a0c70e8667002e293c512860d2a2227540e384430d4a466c9048d0d09ee344a219c84313320d945f280d10e6250b21ebc3cd1d3903562b280d4850702fc33380171c3a0a0c20d8a4f0d1e18343588957112e289450c814b2a2216c44ea8a3508861a9461c4285949e270ca9c8a18850721643c0421990be288205fc0bf146d083e107841519ce0a7c21e8315038e436c10c821719fa05bc681877114a902fe7fb8667002e0a141eb8a370866293c069868f0c1a1ac44a98ffd192a276c352846f050602fa1ebc667002e0f5c42b8780881f226c44743d7850a0a7420787a51096115ca828c7d06f10a161eb8497146e10f4142449787ae125c42c8399087a40e224bc017092d0f5e1eb82c9146d13be582889117090f5e00b84ef07ae) (ReplayFast.packedGroup 6 0x1c667f992b48dc31b849b340438086288238bcfd31fd23de46568fe08e234ac4a91428f851e008ca3446fd86ee3d9468146ed92aa1daa371c84321d91abe3a7894c89eb196c27a4213842652fa021cded008513d634084f50b8d0e462b783908087010c51b455797862f2c6178ad48a734b0476244478aae1762222c60515c510f6334866518c22f12219c6811a1211cc808865b088e171a177c56f02890b1e240847f05dd05a60b48eee82e7110c6168451058e20240b986ed076a4482021c04314290c3696980ce80872884021843306190e8e8ce94de861b10641b280bf10860c32183d50b0746533486b40e1939630f40708a468087010c21e906d0cbe4814527868f082e1114150842714a626d433483ff00ae02b486b834d19b6255418389f3145a292c496822e887b11141508539251e4ea4054843c8d0f4ac489e4539a8fe1114150842714a628144da86690d220c1402b878321ae1f6c37d9269257e481221eca53140a10f4523422b94a628143ae8a468087294c22282a1084e010c3a3865f040a0c1c29c87470cbe1a3c20a9205055a0ec44aa83990d0d081634783ff2a161abc90290d68087010c1828a04822316043148161040a04448b3404394a611141508427008503be077822a80870ffc227890511fa240444d80430eca1e0ca8589cb2a3a537c3488101187a435c86c90350c06159c52580b5148114e620a8747139627cc1e186e30a7229044aa8c128d5f1a3c1ff950b0d4e113c3c190d721b224043ed860b13964a1c5208de11a6a291a343c539139519de41f8ae88c971a9c5e9863f1e79190e47e876a8b9b14e44aa45bd87f629ea1d1c66b24b503163c780c4869b1a3c21283ff107e19a41d1834c8a3f071c22180d117ca49cc28f919a8b63212c3d28c0a84e7201c401944104e507c621781f0871f10e43d2838f0b3f43fc17d426f8d0209ba2c8c2b110f915f642587a52a0a110404a91e107ca4f048d982fa8a334fac9be87c0843b3dac9be929f043a3ee47c38d8e84e7151c857847f04e50f8e0b5851881ff0f8c07f456b8016001c0c0454988420fd228fc2f128c505ae28f816b050d147e25f84cb099a366a28ece731cce06346a844b99b5252dc25c8d9e8a3339946d345118076122227dc4192b15073e42180730832034405f87a1039d13de22b873905f90dee3c583d886371e2c42183652b160dec1f087a1106a1cac3df411b8636046c9df445f8ff60f848778547230e20da1ecc84306ca2f94068873106f50dd642183d886e3210c22f436790860d940458370854b054c1ba8ce0820f151c2a484810a1e004a075c0eb0efe1e4443c95510fd20d9a075c68729d61e9c07587ef0f520a92002c10700090e5e8e5839686330fbc18c9564892f06c42f581ba88bf31343fd845786ca2b64a03864d028105de1b2884308be05dcac995510fce520a1b8c36510860dec86e878508ae50ba154c2a921bd0c360e3927308862f940688d07092502fe421830d06e101ce1b2884300e6458440380be81c319d40704495862a4c62237c7e521bd11ae08c81290025117e314858110ed11661de8bec88af33f48dc444782024e6a10bc21700250266a058098887b1db49ef8ce5132910c634a940e850b10c442587a5050a2b621eec85527950f6e1ee88ff084e0c1c1ed440f88162fd2206c43d02fe20e49ec8803100e1e7438e87c887cf22bc32543db87421122187ccfd02fd08d63f4942e845308a424f41dba83a42f43e44099909203445f28443038e1a7433f82351c6215cc82f919b24e6076c2f587610131092618782488713437c06c88ad0e2d0bfe42182fe870b0e6c1b7436b8cea537a143cfcb1fc6131c6d44229aa7608a213ed4dd1c263652114c733231a0bf20d5c1ab151908660768bf080f7071420d807a841f1d8450941e983d22efa0e7c21917c9066e475822882070eac0814195873e040e0ca8c8e819f19a41b5405780ae291a039c84306ca01cc045c6d9011502fe4018cfd285e1c42045c7a12add015e00b8057107a033c13e808b149e18349f08785189a46141b286a7017e4c3c1c4942c817f1594527860d0d1e46140cb866708be1abc57b8afd12ba0ea4436828715f20bfc0bd82d708b1022e13e80cf00ae005c1b2883d011603445f290f90f42293c347860d017e040c20c942d104a1e14a178cfd041d040e33381030aca1aba081c95512ba226c43683e7039e2b041c28ac6817f183406887a106ca1e344cc843306f6040a045c83d0d22066c05f83db21da1594333845f155e2bdc0458b1287b71a4433385650c1a117c557929b15f902fe30683650d4e24c44cc86830fb618ec05f942d0f260e263d0956f116502fe3068565017d066e348883d162e2b9c0cd8b7b187e22647fe90e10a3a0bfc5d9419b95ce1a9c41e89311332193434184db280e18eca3c8bdf088e066c77e83451bf50e161d4828684fb015c067801708d6159441e80d10f3220fc3338be30d1e183413e42a99ffe0a1e1fd84272af106560858cca819f033c0ca801700ae20f406887990cce51f4348856504fb1f643574219901a083e068879d21f22f9422181c70f9e1f5c4cc828707e9065610781950c1a1a3c23680570cce159435789531246239c13e8218850f0aa4683838484fb103441e8be50ffe03443cc90f9142a166c823845701a6)) (q (ReplayFast.packedGroup 6 0xd7c573443389f21a4c0e092b3064603142a7880f0cd2544435889531ffa24cc2198c6117520d7c5e18bc7029232542238430886713e4349854f0cd21ac44aa889b2a224acc19180c50d4e1544512835f15aa10cc5b64551902a155a2a7d2b309f62f2a299c66b15a910ce4c78409103a1d94a7d87db11364b4c219863f1dd914561fb958b1ed913e600a89da89b7105cac541758bee15bc0ba44bd950a29c49ef8a88887b297453293df14b50f9e6708a86871710a42168a82851b313ca594221888220b4400822084fb276c0a489b284eb313c2da835284b3537413e8e131c22382a11dc4b71fb9088687f8d30842700bc804418b87de0f940b7418787de0f94999416fa9b234f20b4c1870315005619180c525e20c8c06290f9002a015c4da4135912a2a5a011cebd0bae3f5200ac0230646031400a81690d4a4774403919b2ace0e2c1c18135071d005601186810646031427c80150b9610fc3538c6104261a940e791dd24e6466c4948a132a8e088406e900b0cb613d4848922b047605bc979808d07e60d0c148416f8fb61a3c2e586a70c0618fc2b78ced0eca05bc4aa898f1032294a110d1ad07ca0882109c323273a03120d4c3ef042643fa0b7d50b0d61008e19180c524e6037421f851504b208dc1da81a902de0a34a12802284b314547fb86a7002a172c26d8323018a49cc06f894528f218ec13a843d0d4a4774403919b20ea0e0c12c838f0d5e0f6a13ac5610ade1ef435a822901263ccc4aa8f191aca226c13a84bd07cd145635380150b96136c19180c524e6037ca3c863b0a2a10f43d286fd1e6e154478c451581be251431d84f905b215bc3dd87bd0f6a08a479a94b51e6e1a948ee919b0f36347caa389772296122c4b88ddf23823c2a241c3b517d908861e6822102f910f6353863b0bbd0f9e5338b35167e48a455a428d84220a349fd43db8d4e27c44f442c78b02071c3408d1d0a1a0b1a1d1c2f722ae34921a6c23b2001093e03486fc84170a8c05340158646031452780170c460054301830b0df5005619180c5002e188c351843f200a03740fd8929002a002c28a82d906461e948ee8805100217ac2fa94411e6a3cdc78c87a7069a1c7caa8879b0906086c4bb8f0b1d9a415c8498c77041612a4700824f01250d3637986f51e16428c766430b8b024c92126c3e703e108ce334866b14b1031695980c4845f172c5318aa50832562c03990ed152e536c54394790e9103164da801f142a010c02b80c5045e20f4230824c845f0314117834d0c1a10bc0a4805718c23034453898f11361a3c185842f107a11844208f530ac22b54205950f164e040405482330e662ef21a6c22f085e015c062883d08c20c2c5e1860d0292534c7a98c0d1152219c45381c10d1e15e42ec854f0cdd0c2e41e8461179508be02b8793018b015c299843d084e08bc4488c0d031e19a47fe88ff0e7e563c0628c611399031644883db018a2b92117c533087a109c30680570d1e08bc6308783015a25544ae889b10da1cfc2de878f069a0c2c557434d95de0e8c558422f8a6610f4213860d00ae1a3c3b980ad12aa257444d892d10da1cfc2de88a1045e2c541858aaa845f10549148ab1154e0d341178aa88b7b14cc3b8843d960a224421e88408a6713ec02b440f8d1e199430290d70e5216f21edc42f181a3ff44a988ff11221dac33494d309322de2119c69321be159c45241e98ace290a00fd2b3003d05d600b8603295608cc2fb401f949e007c00b8a1502ea28dc207883d107e07a42e680bf0cee09141fe8bb908de2dfc35080d90aca220c09087990ffe2014400945d07b64f5c1f585331699173600b83010541103e0ba8a15081e112e33380d4881f007c5234257a0ca095a0f4c0bf03d10b9e20586930f9636443588925043105d60218a15003e0b9c0ba430b827a0e642e642e786160b9a1c4c69121a90c2e32f8b0f0eba2bda173c0bf163905d60218b0481df102c185401f949e007c41e84610541007e50a8791003e02fc077824505ce1d1c1c481750c06103c2c08681025a03ec2e187db01b2437ca4d88a71ffa159c4c788ff233e12645b9440fa1be3db434988a71ffa226c4c788ff12a612645bf91e5158240d45bb43898382191c334866b159a0e2456142e7a51e03be05f874701de16043408c6104c605d486f8603114e3ff447f84991582063c2078a7a81df1ba40ba846710fd007e3c88a15017e007c63088410d021604055860321be229c5e5840f15a902ae21780d90f95007e05f874729a610bc34980d921be1f2c45388ab1ffa524c44d898f11a2254c122928f15aa2dbc0e881d31796403c81a8ba716d2263c8078ceb0de2203c00f842f03820a6c055844b10fa1da417387cd01dd1e4e41e8461160a20fc58e47918086276a3c1c6690cd62ac23c0c66b0cca2aaa3bfc05714c11de66718fee81e303c447947738cd2199458a477189322bda05ec0d30179173620a85cd0559053e21483ff0d260704334880f0c0a1dac8ad83b11b22254c4aa830902a6053c4c783af23ca033c47787dd05624c123a1c41508521a4c33486b1027a1d0c4aa4219809608640e8476788d606ea3a4c1530aca3d4a002c40729f202ac0e8801f00091cd6a8380568e6711cc808940324a1118620c846084671a042398581257e508c2d587eb288208ca394c669265d) (q (ReplayFast.packedGroup 6 0x49b438787c303ea158435a895d10da05d45a141738f4a11040b9818b0e9634c20b9c015024a04b457286030056110434886b112aa263c09491770f4a05cc7d5915d266227d459484091ba220720b9cae50c061ac44aa889b02021e949f187c30ade04d6a5d81339fe2272a088c015024a04b457281010f4a11041fb83e5068e0bec69887390e5e47748ae868d0d62255444d81d1156d030e00a81b1024a04b457281010f4a1104301802b062a4e240b191450d2211ac35881cb28622554859889b07ee07444e5402ba4e64cfc00a802b1a161a9421f946101ba11ac08881730186020c01781e6822300ac685801501ba11ac0c3803f0d4a10fca308111173a020c68f90cb1ece04d42c5905d101a0d448b241118056342c00a80dd08d6061c352843f28c2044468f937506a64fec3e781e48223413c00a403f834a466a015c0150222063c0158301082e4ea40ee8fc3024a061ca8681bb1a3e00d41e1905d046500ae99f9273002a088c1e181870222063c21f80dd01be34a4235803f22123d9c015821b0266160406686f704c9086e3528d1f06ee086c91592592122148210dca4f0cda086c6b8822f8c16290210dc66d0d4e0f6c4f4860b04b252dc240857480570d0c015403f81be005406e846b04460f0c0c38111031e08bc0618801100a086c01f9557046500fe1118015045e030c0c38801100a086c06f80dd08d60f0c6948111031e00fc2518239288635c211cc9e904b2201487c91ad04421c2ca59403f830e201487c8477019a00fc23e8220843710fc0e3833f0672086c696422fa1f2037c00a80dd08d6088c1e181870222063c68f905d045e49643de9429051a46b2117c187002a04440c78d1f20ba088c06f80dd08d60f0c1178233a96646b2117c187002a044411183770786313c116c2590a022902111c015022249cc06e80df0ecd063e18a815f076e058c52a81bb01ba11aa088c015209e4cfc0c386a5087e0054895818f0222543411687cf101a48ac1a641118222030c116905d2aae335a0c7c01524e6037c06e846b0d4a10fc895818f03cf4fec8d641e5a2ca20320c7c187002a49cc06f80dd08d61a9421f912b031e079c915909103c9079e00a927307461a9421f912b23da27ca0f2c3512359063e00a92730746061c21f80c31002201410d8cc50b3d061e35291dc82eb27145188a270c92290a061d2c7018504d688490cb002601f4a234133a21218a418580c2823b35b41ed40cf938a537c51840c58612281200ac0151369007675085d71e2d005600e8323018a005402b878f0ab1007619180c5003a20f456c87ff280e193432a87a5023a015c00b8015019e08e453191d71fee4bf468f87970f821f143959259212213a427985bf02ea08ca067c323018a007441e811d00ae005440a8073019e04cc3f0838b045d04ce00b8aa0819f015c531401d823a015c06786e303ca047402b80cf0dc60afc19180c50d221e9400a86b1026a254c4aa895d062a3fdc7fe889b131e21b421e818f0266088c8f28fef283e0e643ed814301a642645f692dd071a3bbc7d58187003904ce0998a8a831f1b8c630818e83cb005c3488e5d152e11a4552418f953229ec61f8a58826b1a44358895312aa3ff44c7843d097a33840f340cf823a005c02b8323018a1a443d28725002a51e43588955131e063c09a81e500e62a34a0f80d3282e079c13f8729019e29e43b6830914d109fe2148a9f14f629bc184840e83cf005c54a8aa3059629da0f2c015023a063c00b80570d221c94a3c86b112aa263c4a98ffd0d4e11c425e8ce1154104d609a8417023a005c02b8323018a51e4353863b03ca21449a9827f08ae313456c872b24320d0c39b81e70e2d04d608e801700ae1a4439294790269063e00b80570d221c94a3c86b112aa263c353863b14ba1dfc21e8a5f108615e42848d271a564a0209ac6b112aa226c09a411d823a0f9c0c78603023a10cc27d8c6108c22f4c2b78aa5028a295a230c433031e180c19180c50b0216ac3d286a1217e2004402955121fe1dea219c18f06460314a3c91ef0ade1e9435090bf10022014a2087a70f861d3caa8418f823a063c1f3c83d08c24acc11cca8d107e2a92119ca9d15424894543418f823a0c8c11c858f09f6063c9598c6104662a345528a5708520b9a0c7c11d031d0d1668f92588473047400a832309f608e453181e5151a2a745508aa5029e29e20f2c01503ca1a443588a6312a63ff47fb83e7154108e608e84fb03ca005419180c505c60d7c53181c10d260e2c3588d9112aa25744c7886d151a2a9453c8a87101e0ffc3948223019e0d742c841e58cd2199454f418f802a298a0bac83d007251e208ec11d107a1184150811d107a0c8c9f480c4823b00540c78c6103ca04743068323018a05d4a3c887f0d2610a41fd84e106be11e20c7c1e5023a533c00a860d064603140ba8693031e10a4270844682eb05d458b41e5823a4acc0f292b3023a1834309861715aa2f0c5e38bbd0dc621d45e5411d8646031427c86930866063c21483450cd20ec4a88941f2aba36441cc83ad01a6050c223928d26160474aaf8b330f4a08e21a2c4f90866063c19180c50a9e318494683450cca13ec5f04345831e153c20b9511283e034c985811d0d2610a46c88143145a0c544308399068a43548bf876e8a9f13ec57444479596) (ReplayFast.packedGroup 6 0xac557407f80fe0384002888b0231038603f8ae300fe03ac00284190cca0382075c005002a029c56a407f80fe19ac00284190f4a210ca8284570e721cac05e40e1a83e034c063c7a5108613dca82407f80fe0012053c419018d01fe335869308320054ac5888b206e521c3588955113630fc5df401988720062002c005140901862778b6a800b03b40028ae5002a0184574903715aa1a4c3588955131e102440e880f12a63ff40e0842922b6507c1d88fef06120ac40698143156e23cc241835d159501865728005080e1a4c35889551136263c529881d25a6456c07d404b802a0edc18a8d910f96050c06992cf21320f94816400581da272c5298ae5000a203c1918015080e1a4c0e08183009610a43ca8ffd03da07bc0a180d321320a64479821911362404955844d06120d745a484591761012e81b8a34800b0c8c00a81830c0a03ec34986cf01de203c20381c108521e547f792ab089a07bc025806101a6265c84c886b053223cc1ae800480c3203c203900f19d61f7415880f0803308dc6f9400b80321b8c00c8419002a031c01580150016006418080eb13b61a4c20c8061145a10b44f99443140a542ca3a92c700fe0a8c4e58a3706120e847da8d7301c202a406980a681d70054005801908320184015950b13b61a4c358895312aa3ff444d8129149e272c5028c3f01d6291a094cce1145904662228ae6822b04545bd40c78782031a030c315076e018200cc01901f504563028b7681f728dc81b801480c3019c988401980323184015801900c2276c214869328fe002c00a8a05288627cc37483092a52113c47f8ffd03de034ca3a92c700fe4c2c523955b02d9018600c80ed18c251fc374915b018a27ca00cc00b002a006430180ed085201849638115025a160408c830b01f6023c3508658823310a4070811913720c244dd4119818a27d44ef8df513d5045621486932a163db44e58a052886216c03f8a4713e60c2422788ff12023ff444d81ef29be034c054820a80c3293c4f98a53018a081200ccf6d2a1603b4349915b0d62255444d898f018a27d44dc830d13bd002e00a800b078228dc0768693002a0064180800b073210a408a8603140a0fec030844c822b10a4349813d13760c1c18489b88033005400583b707820e6401580190c0604540929017251e06cc331814313b61d04349947f0dad04560768019002a002c1e08399146e1a4c3018f6d298e018636b89010286226c0d981010265006600c801500160edc0158115025a18a42c081b302ca110435087a523ba00a44028060822b03b400a800b07820e6409440ed8056276a00cc01500160edc1e083990056293c08c84190602006430189db01da04b499587f10d0606cc2e285c3189e1c1c2c2835503020fa4899831881db1814222948706de2ec200cc01506020f0452783b7073204d400c80ed144a10b40a985331b2103b63478429027a2b2c3478153299e1b5a00cc7f1025a163c40a83c1076e060c19194bd1de23bb47358d5b034e006474d80ed022a218c4c186d0826b1a3c4f98155026a20c435889531ffa33845d441358d1e10a40a7813507a204f4482864315910556a5e87810d62257443683d113a9046600a800b07820edc1cc802b149e276c08c8a36829f10a434781531b221b5c33283fb140504d618489fa82531ba451b8693085251fc86a41198d1e28b4a3f811182a61b5a05ec2fd017a1f1a030c0611a61031e428935280c3444c17e40559d9601d4594400b80aa002c0304067862a058c061846a8017106400a81bb0252046480681b900561e9403980bf108613eca82800b1e7a115c86086ff0c21018689480608017060400580670a710186063801500aa06ec0dc802b0f4a0464220806108d6060415186a11a620bec39c91dc80c3018497140c780aa0c8c00a81bb062a058c23581cb08820a8c19d8245149e403401581830d4e031c9438dbc818f27d45768b491676053c59440c383960f7a02ac015018e030c0d081550f4a110401580550ad6044431a816f0b1a04d498092c10eae4fec8e341358016126a088c02b018e030c00a81a102aa01542b584410f4a04d48bb86030d4e18e4088874b25824fec69841558d42125c8ee411195ca050c348800b0d62254c7fe8110826b105c9d4927f07de4cc2005d15d23da019c0c0824b00164b2a02ac015018e030c0d084410c0600ac24a80550c6a05bc09a930124b205543ab4135862a110400a824513261a448bb814303ea2b7435889531ffa04d48ae91ed17e6090c83a91dd2262195432685c706921c34696416f8b6609d209acaeb1fde2cd202ac02b002a091434880c7018612548bb81a102861e9430186a70c722b94358895312aa3ff444d8111026a4c0427984ed0e960e3c83a91dd216a193432b87b70a86033402a8a46826b005424a824522ee050c015915d23da313c90a84ff0ade276c7f794ba82232cec7f78aec818f10644218ad908ae1ce439581d713e5030e00a81b1024a04b45728129020245dc3d284410c06030c08887db06961fd469882a3018e04d48bc915d07b605bc35a41358f4a1f6c57286030d221ac44aa889b02de4574276955723ba541432686570f6e152c09a416f92aa263c4fa94fb165104463018111002a049409691770f4a1a9c0b986390d4200e48ee9163100a530c11081ad02de))))) (q (q (q (ReplayFast.packedGroup 6 0x4e7402cc04b0d4a110c04f8059015649ca04fd3f30176417a031c75f17c90166221804b038e0014075842101da158402c806301e22954a1d92b1024a452c1394063800a012c07580ed00b21584210868108861a9487c806301f6295406e80df025604541be88211b9e525a031c005009603ac0768059149e180c939863501ba037c095919b0a621a3c0af80ef019624dc43686730ace28c202cc0ed0ac200140758421149e012c34084430d4a2f9468181870f421e743d687b1018a127c1178059013e29546e3943b256227848a581070a8e342c03187d0813f1a040e3815f02ba055c0708107229e027a02cc5610d02110c352803f24e644aca1d92b12296041c2a3806300b2311408e40f18886071c002811681db03c4076800501d6046621081192335049697e94571aed046622181c7022f0e1c3ba40f181da001407584210096110c07880fb2335045634085c30b8a161407fc48103bd03ee0e3815f02ba0e1c68f83f522920a8c0958593219503c60028a4f01d603b4a85868f0096180c93986ad01ba037c4a9812b1266466c077c7ff0d02050c0af90cb0bb6347c24085772292171a076d50b149e1a3c02586810d4a071c5f28d0301da1e843ce87ad0f6a272c06281bf045e127c68b86ad1faa3f944aa85d511be141c33092410b0611fc37240ed9a061e645f2950b0096180c93986ad01a6061c4a992b10f5a1ed4491914b215e141c2af40eb86f6012a070c6810cc2143c13740ab815618a42c086a302c217e4340826500ca0394239856f1a6d02ae31485810d4605842fc843f21d2099403280dd0155032e2b38a26818b18d410640ab82564bca03fcebf1fca17447ed404b819602ac7e180c50096413c07080eb171e2f54a3a846d00fd03ae13d8be081c3032c055827b018a012c8cd8143209e2f845ea8a2b08da03844c688e7030e1ffc4a08a3481c34f7c5bb40cb8096001450f407f80fe032c1cd82c316ed032e1658b6080ff0b2c5b4404b815603148278fc30196293c8cd814324e6034c13d846d0c0a1a3c021866500fe03840258a49145252b480c40e1942e27dc1658a0e8197466c0a18fc3149e061c3ff8bfd10ce255c3b540c5a336055c22186a524123f0c0e3868901763fcc1ad824f0cc249549f881a1033a2f9468187b50f62140c37340bba89202ec0ab83d5219502ee21f81f703f6045c022865501fd02ae52580bb0156310451b40ab939602ac02193711136240405ec0bd142902ae4e580bb24e6058405a93711136240433980cb07a228b406280ab13e5032e1cc8393145902ae40480aa8177293c3b58955113600144e59371144102d60028a2081570ef4a0640a787362b2a03fc68f009628ca030d0530d59012e30285650a121ab44a989231266157c89d8bfc803f080c15e4019958a0c14560400ba1fe1d8a002c06100fe02ac00580610646001400f868f008628543c1804b163a2abc2048df5161e029c5828427060a006486b404b8646012c005c0ab016a098c00540b580c201fe607801480170c8c002801f00fe182c30180ab142a0054030812d001501fe00a8061181e01fa005c183140a272c217858f0d1e101c5298a41001620746fa8765016a291a03fc0ab04c601fa055c6e300c30c8c002801f0d1e172c0218a1500c202aca65877301761ac205ec499140902ae191801500c202ac002801f250a01fa055d0e315c901fe00280aa80c30c8c002804300fe018400a8301155d01fe0308005142a005403f8301017a19944188467157d02f61918005003e172c030801506020464055c0ab142902ee4ae886d15ee126458280a7a2ee005203fd33d0029018619180050086276c1918005142a007c33585cb0d4e4a1c055404b800a010c57b4005800a03b200cc6030c162c741778b08801726344cb8ffd10d607b47fe821903dd00160258015000a04b400583c30176006403f8a4f014e018405e866914a502f621486930d62182c5028a53017a07b4453898f23ca4f7c3ed8a471a0a290205ec603028648d45d64061814e10a405d8015000a04b4005841707861a4c4a98ffd03de034c3d180612131029e05d8015000a314451b407f800a02ec680801500160f0c3148c9900fe00dc065913d014d02ee0058005009603ec05d8ffd085228145298795139502ee00a842907861a4c0968fef03de050c0698eef0362020c03e8013014f0a8c84c406183521fac1a8404b8dc60012015c60b15b50016015800513b500661e18417062a4e840618163025e004a002c0050032536c26d86e880330054002928f003251d40308a05003200145278015014e02ec2148693024a1ac402589551452529c51740bb8852054ca3a8d90803300643328a4a8033002c00a83c3140a1a4c00280190c0601fc445944314a6291c3aa87530112153405d848d0da5006600a800b0032281405383fb08521a4c358941f1b224354069888b145a254c21481c106ba294c84c880f26b102ee10893da80ff4b1c092841720f61a240f080bb06b6056c03f40a780163fe451b407f80fa06da030c01506020016015807f15ee018403f800511160452030c07f000a2b0400a80a70d26106433586b112a63ff43d28843111601cc22b8ad90e561ce405e806080ff01fc070802b00fe1e0400280eb0056222ca6540eb80561064ac586910d62255444d94c481c3) (ReplayFast.packedGroup 6 0x203c214869303820fe4a4d95290d660b744aa895d10fa263c436919f06525192033c3b700cd035e214844881ab1a649fb40cf8482070a065d58d0491031e0c18734818b1e1c1c840bd8c0605aa055c84308ad022e36f808a80af060c02b409f88560b6a030c4e701e500662db825a8023281405e80110156294c6fa8a46802302f404f80110032541c31a856f028a294a008ca41002202f43358693003203142b38061078a1acc50a85b112a60b8c11b8ffd0252293a062c84b000a28844f9820300c2285417187a50452293c28c84911ee502f600c809f18a2272a051c0751d95004600c8011000a212c9c7857d15fa2bb432280a315f102d62b08540813f02d45bb8019016a027c164800516ba2dfc9fc8ac0816b292c05a82c9003102d60558005016a2884638899710d6190205aca23093a2732055c019000a02ac510904310a2104ca00937927c21d9405481011b764f9450a89f3058228b2055c0192a0e21440668c3d1bcd029e053949f057228f2053cf771c363eca051c3030439027e60480188097212ca284019946e281404f80cb0cce028c00c80051442012c48288fd1025012e1fd9465275619cc1cc8a2d02ce029c39380d68033028c00c80110096049c06580ab017a473c05480b50d2603145f140b596322c3405a93de817b02ac065866707f6028c002868f017a288402a80c7045e294c1158a2d2ab6285467d830913e5031621493df018a265c30188fd055902f600880cb015600640258127239e02a405e8b1c8197028c52340ab80324f74025c0a300962f5c0559475018f10a434983fb283e456c6c886b121aa034c184814312ba0e6443680a68097012c33380ab018e51d40ec40c78032107c0028370809702ac0518bd9014610a434983fb018e012c065844f21ae23fca7f8b888197028ca6b404b818e536ca0f80d30095031e3028bd48157004458b80050022006405194cb0c361a3c358895512ba263c43680ab163a0044002868b083e2bf43398499021103169ef876d131a32ec7fe83990ef102f69ef876d016b265447d8c9681574f7c8f2860115f5028e51b8a0500321a2400280bd024e028c35082f30bda421497b86290b0232640f0837d07c220ac41d40a3817a027c3498019149e02d40558a4f01461ad42b0831b029a07a205ec09f0032001405a80bd2b1a1ba45298a2114961c543ef898d05be3ff4516835f0c3d02f6a3a86930d62563437440b588521a4c1fd895312ba3ff44368fef03de5194227814301a60e6418480a68157028c15640a7800a28844f98673145a2fb405e40a3829a08ba01fcf110ed500d61f08776803328dc05180d30032027c349842903de229c44d8a05187e291c04f8011003219ac34980a301a610a40f78ffd11fe519c453889b1fe2537c1fe844f283e180ca4d81bf000a0c2496982af056a0e6405481010ac2517c01f832710fa00d4a348c84807f278c7f68530806b151c6228cb08057056408d40198032028c01a869301a610a40f78ffd12a6204c56f40198146034c00280350d2610a40f78ffd11fe1454a32844f003223fc4a982d9158e19cc053803f088e0ab401583a719f62ada051c0a30156011c34889c30cd61be435940ab814602ac05a8813148d02d63358955113630f4a6f40ab806a1a4ca8589bb138e035423489bd00962732051ca371396027c05a80a30d2619ac0558a530d9a1acc2b085670177150452040ab908605dc1b3804b1caa293c06c83851411028e43d88431caa03640258a14813f00444ed4061885e03642b387fc80b30d7c5dc405587360442025d09907ca031a01fcacb158a0bfc574403580222aba009c13f03924532008c0050022310482792730026010c958884b17ca310c68f87cf044a212c8cd93ad033e3d32009d39d0023110c352804b00264604009803508861a9402581c7000a00fc93981611dba16042fc801125620bb4032833128ae039468e80a30d06152201fc0590e4e016404f800508420334009927328764ac482784430d4a071c7f5812517ca340c03187b50f421ec417883f506421b741128d2f007e51843fb403fa4ce0152009c0590e4e3f0c35291dd24e6037c02580dd02564cfc0028035007e018406f86fd01ba04ac0dd80ab2852140c23d87552196004c08d83c6815743e435291dd0f7a19b48658013211a046c18f83ef03c90186827950d1a3e00c48a485c4807f1a9c02c8575149e00d41178f26806b01640259273006a1a1c9f980590e4e01640258635013e00d43148a4f007e49cc0308005023101863018ae10d1e1ab44a989230d4e15d406986a5038e2f9468187990f624d7c3b0806121621b52030c59b179d00d604f804b0c52293c34786a5088644ac31a9273007e180c02c81c7000a061c06e80df0ffe02ac9f9868512be466ca868453006a347c0a180370a2645243ea81bd24561ce42bb82931ada176c6bd958f00c102ae02c872700b2027c570804b0c52293c34786030d5a255444d89531266016404f8ae10096061c3ff8629149e1a3c31a86032336050c2ee8491180e033a04fd27300b21a9402581c70d060d9442183d901a22f943c287310ec21f5202cc0592336055c35284432412012c0e3809f01c2160c4258c42813f01648cd804b0d02110c35281c70342027c7f9905f0cc216bc2c185a324a2310c3dd9116813f)) (q (ReplayFast.packedGroup 6 0x4400f803e8023007c00880730b9200aa008c0170022293c00f8a4b0e06226c376403f80e60fc40154039ab1a00aa00bc02b032e0312008c01f002e197c008402b805600fc529801f026e00e402c8077030e0d7c525801f00ae01dc03183a90d4a19a40e281830d4e160495a850f008a189c81e8a5501be01543ed82df145901de00f8137038a292c22186a50e32015a02cc0390d4a007c0158a53026e1014334803f00ae1a9c527868f0c1a02b44a9895512ae24cc4c78897103a206c3b287db00c60ea40778a15030e1ffc5258689038a060c08f84f50cc215dc2c285db0286077c08a80c11a7618fa01cc02b14a6101402c806307521a8401c8669003e0f4c2268901131e206c3ed838900ae060c30b8a41257e1bea02cc02b00c6007c527867113b501562c082c7037901160e386a1256a0b1ca8d807720d100fe02a86a1005600fc02283a9003e04dc02b8059038e110c8cd8a4b0d02160495a850f1fe60b1c0c385eb0b82545c03bc1010fb60c9202cc05500561a8401f804500b200e61af91dd0ffe00e202cc669003e0f4c9f689ca80ab00ac00f8a4f2a72272a022c01f026e015c01a8ad5178654e45e38875177a185c2b38f90807f00ac00f80c704c62ba4a9c93ed17c6109c2128059172900ae4da80c514a6101400f865f149e00fc022802b015e106c2d0807b08821a3c52589db00ee015405c8a2d0f4a033a057c41b0b420a74220801f006a197c527803f178601dc3d293308057011401580c5053a294c32f8a4f0d1e19a4407801f148e272c17481bf1246426406988130a1222144aa88e11136263c2bf80ae8057018c022801f14a6031432f8a4f007e101433489cb149602ec4ed86a5016a2554070889b131e1094a7e81d3103a206c516810101521d943ed815f005603fc98f40b58d1e19a400f86b10d6602d411740bb803e00fc525868f0cd21b3407280bb0d650116062832301ba1a94221804500c603c4529801f148e272c50a842701c2204a078c06314a6031432f8a4f003e00fc347866913962854525842701c21ac4359860309ca08ba06ec01f14a6031432f8a4f007e03748378a4a81bb018c52980c50cbe293c06e80eb803e276c523844b1429037600f803f13b6272c50a8a4b01ba039405dc5610175018e01a8a36808b257c20d80450506417c03182d2819f033c81f40c7806a2f2a062c01f00e700444da4035859200d201cc691145a11d44ed40359812212c01a8039139643e402181bf080601cc5278747248e26d4634886b145a0c4450a8a53140a10ac407834080e7007ca9c89b48073007c9e58010806b01cc00f884b0f4a38740088039086e478414280951dea192c7a483e5006a490c25482fb1bce1d5413c8f43190e3b4a05fd1150a2d01ce425801f01ce213200fc073003e276a04fc1c1049901ce41e80bf0072293c56c87ff018a027c27d90ed00e651d4516842d02a6031c608873c818f28b40a9842d107a027c87694db1ea502fe0628a15013e13ec05f883d21da51d406340c5818a0a82063c69101e2291a062c0c5002a027a00fc01f107a43e402140c5a2ee027e00f8a20808b071c20d92090ada01142f940778d0a51ba00fc83d003e01dc04f93cb1409027e41e801f21f2285403b846d1396542c068879d0f322f943ff829b013e3fac51683110856031c4f9938f136a015c1cf80fb02a20cd45278143040215ec52a8751018a1c4414840c78336044204fc83d003e43e450a807708da272ca8580d10f3a1e645f28731209e1fcc2928803136a4814527805718d21a3ca2088992536233c2b0809f13e61d443e4409f82160a6c20183ab0606080c0819079020d007e04f801f13b620f403b938b018e1f8450a40c780ee541c191811301d6031a089c0772a0e20f49fa87991106291a063c9cb2a16437c453889b187a167204fc077003e031c35387f306ce0aac073809f28f2268431d8e50813f01dc00f8413107a4de200fc077013e0a144ed81c100ee027c3f98a4f0d2220f450a80e70c5e10bc0f788a71152226c4648897022626d402b8c691396104434483b913e60eac45a810103c234e40548a050802007a089c8a7131e226c03b883d0776116c29f89cb2a16281420194fd14a6203c1959444813f01dc41e8a2d13b6044c56c80390ffe293c9ae809f0732089c2d8411393b60704516831100ee1a4421b8a15085618bc0f788a7047a2814a22880f14a502ae1e58094813f0c4421682a480ef28dc150883d00ee43e45f280d1230a1cc43cc8a15139602ac516924706ce49cc5278a4b01a64dc404f88990fb6248ca84859b148d02ae1b28311073602ac3ed90dd2096292a055c4272a1226645238c3b140901de1508365107a276c03b8a2d248e022c1b38a4f28ea292c0898a15280e178c055864d0f0a107c41189cb0fb6027a089c693107a437c07888a7148e226c882864080ef0e6c4ed883d00ee293c3a38039140a0aa450a407793b620f4ab987ff15b2039c50a862f186a01da088c39d06d904260048486820f4d94a7e40fb8cd6183407d409f8c0a044a03bcce102a607041fc807707360c4404f40fb82960652079c7a10f8d03c633383b281df0ea421383b081db54e4557867115a903ae21b88510826430c3c689990c9a15a479540e5885219ac3058c130d9a0b9a070c40312aa4f544ae40dd8cd2) (q (ReplayFast.packedGroup 6 0x2bc0154117832a006c2c785cb1f3e3aac66a8f7d0dea063408b8255136a001464c893b212645041048c371c05045e2c09517256a45e43e7850d021501d60a19532803f0da400f403981c601d40c381dd03be076200fc01f0072036408b801683bf1cb43d88d8d0aaa0d5c6a741ddaa06038a03ac0e32a063b0c07480e303ba01d416881d9109200aa0ecc1d90022540434d9279217907762e58cd903b21c0401b853d2606122c2448d791efe163c29792ff0b72309c7568faf000a0144463894281d3038c3b280030f721edca8180e903b307640c381591b0107666c281951f3103a6008950102521a6c296941c81c703a43dc8eeb02f203a40b48d81262a3b0c6c582d102f205a46c093151a860aec3d98d8d00564c546a187010f7a15c42448c3d0012001c2ad8e3101c6353a074c0e91b0a05e47d240e982de061c6c1404d862621cc438909301d245040268fba83af24fc00241d18db247c20e5c007091506f67988f15031205940de8f4281ff15cc07f41c9831e291a0e2c71301b61fe473b41c38cfe00549d98a4e8383294c52389cb14964e4c50240ff8c5603fa0ded5031e49022e0458f89216a43bc4019440836f02c43b68526835306a458941b18e464eca0d4c599059d068e2498838812306c478d8f3302d23c3202ac0350022068c0d781a9247a06b43648a4f0ae2015434e80470cf254b40d8809124b21ecc7c48d1e836306c423181911e0d06c678c816b1e1506b64248010835300d400881a3035e068402341a7a76606863278723270638fa023c69d008d067e7288e4d02d2392a01ac011109200d20cdc031090e065e33c8db68147028c053816f026d049632881248123024475240878952021a0cac4c71481064e2648a4083231314520418f8ac629020c5c4c3148106262608a40830f133452041858c1e29020c0c607148105e625d8a4082eb12dc5204173896a29020b7c4b3148105b62588a4082d712bc5204169895a29020b2c4ab1481058e2688a4082bf133c52040c58c5a0312069c69901a5027e34c809e82a313b40a840b9a68202e208ac1830d51032e17580ca809b013408a409d8e02027205ec0bd00210576424931c82b748f4a81804282b312fc520410f86220e7c0a3810f066e07c20abd1890b020c5a0aac6151481015602a8ee882a326d431990bc820f1a6c083406b80221c3c01e806b231a134c39d84a7004b1b2c012414f946e0ea4510414d80b647448b8817881bf06cc06f414b9b6629020a2ce011481010e02185051481050e29492b4827f1244520411d887e420408e822906ae2fea09ec62b002104de70281371bde0adc7134137856a0ae47b84135a8160042072c5710021038607280e10e8a2a32072c0e514d9040e08189b480df01bc52040ef8a0603bc520413383ea290206ec4ff01ba2902098c259148104be2328a40825702942f4409990921a74206401d803a0262094c64f2a31049e7cd8e57014e2d4c7d940df81be26d205acd5d02d202d205bc9cf13da278c05b89e6824b195c36240d58a12035208fc48910a6121a032c0a900c903fe4278e2881f7215401a40f18c5a06ca05fc0bf21bd03be07780fb01e203fc6d0411da102128a08dc13b0b4e4e4208cd3ad08aa478208bc439072d044e0898268822b1c849094113a05e00ec80141118162280a085c74d0e39041e91d86c48207228c51b409b8b2e026a07fc0fb096a36b207dc0ef01e2132c2598da281e3133c266823a81df12e4a5b84d109763f5a076c4e3247903ae32792b881cb521459d4025a2d6009424540dd81ba1b546fb8f9681c30eb41d28ba881bf147406f818503263a8a06fcd650312355206ec6d501ba130c2558da281bb366c25b8fc481a7036483e81f0819f194492e40c78ca2493a062c7230d85030e218823e81831a7410340bd8cfa552205dc03724bd02ae6f480aa817350743e940b78c120ea40879020816b35746aa81911ccd02be6788c14815b1c0438387c8813b13c4883409b898a413448440919e66174478d4005800a1872043c0050c4101ee28184ff0c624cea03bc69d0d9202443634073813a4f42033c849248d01961f092a880c751cc0d940599092147a02bc0651ec901566dc93490001011e42486c4808b14dc9a0404387c602f4021828709863f3a021c4cf29c900fe0088015149e18b41334039800a2eda01ac63701350056008940b002900ae0028b7c803f001458d4015802250145108015002200768cd927304ce01240d0809d1ec500564ed80110cfe005440a83230b96478c13385730c66039c12e87f9149618bc52087df0922398a00cd38d146d005e0028b92802b294c00883230031004652880058022007c00b8005082a197c00a84fd0085005600f8017000a00d400a87470d1e197c20a803908821e9480e8559198e0a7481f802b0f1a1e3c3be933127824f4c18e9215183e42740c080d302621ce419d87bb23ba19340f08ae11b72000435889531ffa0074ab18ce9008d00e64ed801f002e001407588a109f6018c529801f002e00143c780150cbe1d1c4e5874328ea02dc117402b882a0edc0618067062a495c0b18216802f2884008c01100ae00ac01c837b0056004400b8039006a015c01f8a4f0f160dd201fc01f01d900e60088183002e00ac191801f0276292c0878086802f004401c80568023) (ReplayFast.packedGroup 6 0x3d4008420d84be0042105c25d00210126024801080a7014c0084209a6c20042103cec100210816abf8010840755ec0084201aa0200420ffd54d002107f68178010809f013c00841f7a8da00420eac1d5002107d662a801082ff05fc00841f1966e00420f7d153002107b68f1801083d74ef400841e9a7ce00420f3c927002107968b5801083c707f400841e1a2aa00420efd0cf0021074e34d8010839b1ae400841c18c4a00420d9c633002106ae3188010831f19e4008418d8c6e00420c0c845002105ce34f801082d71b2400841678d8e00420a9c6c50021050e360801082631afc008412b8d760042091c67f0021048633e8010822b19ec008410f821e3c5c0b48f08821f05bc0ac8f0681f703ec7cd81931b0d03ee0b181911b0103ce34e801081631cb48c6835705f901965238a0500ca0c2405889c281b304540d540c18ff205ec389827d1d6d01de03b8010815735f49bf91ec812f10dc05540718e9a03ca031c07100c501fe0ce807e80270044923809702ce1a6c31686bd01b203040ff8beb276e38fc01682450cb600fc00940d9a48e025c35e862d02ce06e40d983b70f7a00fc76e947301b218b40d9869b1c7e04c432d8123002503668db845081a73f447ef816b1fcd025e04b80c58c5a004204bc21f02ce025c0ff80c1877a015204bc167012e031400840979016128c0088167012e1b0c8b581b302e651ca02bc04d136a004442a8a47145a1a74867843728161e6450a850900ae19e4029818f01a6276c62a80c1041d015e008940b142a10dc42a840b039a015c6f48a2080af292c00881c10fbe043c1ee89da809b291c02681cd0022433c70e804f01622812026c01122fa0f042d680fb00aa2154364862d0c661c4c3fc81db009a015caa640d7a08251b206aca33025e28d2065c2d11409030633c8625018102fe9de8c3c815306140aa8a4f0d36249c71589c880cb277c05889b8803304d4008884900ca070c4da8011003210a40958a15002215c452380d9115223a445588690032060c0088065271a1a7442480bd0ac2035409081430f321ffc5278f890196040c0548a2f028e1bac15940a99ffa23fc45488e907fe035c17093ef14590066008801900cb00442b88849017a158405f80a9136a01942ff8a0b1466270c0ef88a711564ef444d88691796050c6178a4f124e28d2095cc0d204e437c5278067141102a605f81e30022039c34e8571109202f42b081810f3220e41f083eb148e04ac9de8a1500ca17fc4e18bcb114e22ac34c80d90a1219d4205889b10d2074c0a1855d0152293c24782cd0c5a425c0cf4065942a004434e884903021e647c48a2d00221a74424883310720f842b88a47025602f42b08153149e55b440093d721be229c44d89cb00ca0daa0a1c69701b214240a1412b817e00442b888490ac2077c0c689bd103e27dc33a850929be04ac44f8a1711f619f49d141df8bfe4454a5d418d939611bc502415382a604fc06c818c82830d940a04181942a00442b0857101aa291a05fc0110ae221242b090cf0f321ecc3d780bf22fa38742d683bb009e17f402a8d5903be27aa05fc561002215c48678799136a10dc4a388491bd2060405f80d5142902fe50e8a0f017e29220efc0d5103d06064e380d51379030e2bc81810185077633c8633008d034e0a380d2834746340d141d9853a1aac17c41a3a12e04c20c6c50903d500769f3801c824f18dc4da4063824e05d40c58d6480af3dbc9d28011219e015c62a869d128e4e348cc87cf0e6e014c389818d0c6e1b2425390c109be018a0c6ca4f136a05ec09d80db05ae39a20bcc18d1e1101c6038819502f23c1a0b6c3630001049e0938fc91b2e05e47e04127824e06540b68fd4824f367c0b48da6802f005c0938e08831b358c0b68f1682eb357c0ba8f06831303a435f809082bf14442dd86d9034600342514051831a01446af81891acd01460af8f0d031601420ebc4fb0636562ca84878b06ca117a0dbcc93191a065403a404d809a3f646d5816d1f9901360268fc702ea3672026c18b0099068e36d847f0a2506860d18836831b01446b140759ace01d46b241879e2a3cc40b28f2482e700443168167076e06840dc40e981d205cc78681651e3505ce0c481731e0d050e09f855c825719d461f9387036d045e12783730df903a678b8f0902d63ca2071c0a702f204da05ec573002101fe471934e804701fc01185d30b9e3ae2057c32d1d3102860aa812f1b3101d60c88d5e80e335840b48d5e802b0054527402b814200aa028cf2903263c22026cda502ca36aa020c235017900e6187879d1f1100ce01b85372269007e33c8581276e04ac330401b812200ec2ca401781c6540c071803901d23b0c00d801f0e5a128c00394d51b0246349768d751a9e1ecc6c682fd05ca005c5c78571025e2e2a00fc72d0946001ca6a918d25fe4bb40ca8eab031a007a015c52b0a25007e7be82551cb61ecc17e8fa1009a0b94701801714fe15c401f80c88037038c39684a30082463497f803925da03a46ad819500ea513c019801b262a3aac72d8f7d003e3e8a00dc0330b1e172c16880af00563b0c00d82bb1f0a3d147588255031a01c488f8050815f37ac6fc8e0d1b9201440c681d7118501d607180e90072356c39684a3000e00348c692ff1d8617c408b93152a660b443de8c2b00ea)))) (q (q (ReplayFast.packedGroup 6 0x874843802f1d9600fc25287f506a6004c510403f8032043a01dd3fd00be043a012c063008606e403490d28047000400c8a4f004a00ec0058023007e06e2005c019018e05ac00b800b24be1edc857403fa6f603ba011c2352902008c17a814a804b06ec01890868033000400b80150366292c01281ad139600640f481ef009a076c01f8a36804b06b4000804b146e06cc5258a4f0032005c012803f264602b409f80d70eb6086201fc0e3035e033c0c3821b01da38ca012c04b146e06cc5258019002e060c3e3808b148e054409780e3035e38cc0c340198002540c01f401783d2000400a8017004a00640c18151019a387402781af034a01cc52a8a37035a04d40de86b71c6603540b28e4e809f0064012818302a2005c0714025804a006401fc00101660142012c0e9015e07b200cc0170296006400b82031896043a00cc0170406018c05d80ee802f000400a801729e2128200bc001002a01f49249503250500060e980c5041e00fc000400d814e2812000c1ad03ce000401a9097018a54b485e8395218e4d04a0e821f017230f4006801724ee1c4a00bc0b928ba013c012400d9a9a38d40b18e3a8003000401a800d018a00a2000c00d018a00d4000848f01210036117800d006a03140e987bd002e4a540d3820d020e05840ce9557003206a200bc0c5006a05140628035045e1ef40e187b30f720394006918d25da422c97f80b1019206c407881b9245e51cc1e083c305a2278400b400d818a089c096818f0b0216fc01a81d3001a055c0bb8332801b031401a81d301fa083400640fd844e3deca40822c801b0314113812d031e16042df86e1006a074c8f884a3036e010c00684dd01ca452412885b881c7038c0bc40d5831a06cc77c8f071c6e0352076c12f148d0106020822080a303b4028401380263b5a07dc01913b5020e07d81c1010606cc0d58093041604ca07dc0f3038206ac0c781ad03da1ecc0ae8f890689020e0d681b30356024c0e08a4f010626d407d826b027e3582041c0e5010503ee03789f281c705d40c581651ac1035e16881371409023e0718a04801304ac0e68661011e561c36e8484800f09ac0e980d7023e002400384a32a6e1b6424285a90225035e0af90c6816703140d981f109421b640e540af831e04549a0409d9c5a38640b28e22813738840b48e16811f063c0e69570811306942f080fd0299021e8c681d880eb074c0c790a0805301d4014819302c63c2a042c65d0b4a485a041c1b30356080403b407f8b0a18f203ec0c9094100a6014807480bb03ec7ce8fb1032a362202dc0750052058c0c9821080533ccc0ca8f0c804b42f4242952d090e1b6405980ee8043074c0c783ec803704542a385450f6e195c0a1400ba9aa027401d81ba8003074c062820f001600040448083018a122424381d101ad002e000808900164e0c044807d236e0572005c00b000202240628090801708bc00081d3018a1d44144828b041a1ee43d987bd252a079c083905d1e0e3c7c7758ec91df23c747928f210eb2205c63940058dca33140054001818a0014000822a80270cbc0574005818a074c02d805f1c7a193c0d681528003008402a80c5030600a4042802d036a00040028e891d0e3a3494a81911d1d00162e580051dee026c77e4005800a17d477c40059dfe4a543de81068003031402a8029005a06d40428013005e00842e58183003641542fa9295004a017403f80011afa041445b893f1e66165c0024001865a026c13690f3116e23c476f8225000101fe02e8f0d1e16142c0b68ed880bb39d473981911cdd00960128e7f1d06064474040259d8e3b3c04d8ecc803700bc764802d1ce203140108025010a004c00d890d1e0e3b6c78c82530b2e27b200dc055010a031400d4029817a023a012c1d3018a063c0f2858104ee0cf410e807f011d00860e980c50042079413b92a6804300c4010870f03aa0092010c2351d92008411a80551df1008604e82351e36008404e81d3018a08d401880550b96060c377826d00ba421c5f581b509d6021c075891f005225b411b871b2369017613680c5046a067471e80eb09d64a9c009805d1d3e4b5c76d4021813a031411a803103063f7411c8e95033a38f475d80eb09d64a9c022890700ba388c7ef80211f1908e60628235013a3f74136803100aa040487990872126259c46c42379f1e3a147aa90f3212a021a11ac03100be13640474233846605a40c88e9684673a4c2318e90845f0314115c1ad02d508a6382905c844f160410e406b852a01ac14b402180420d8426b422586c60eba0cbc7b702d5043e0878f0b1e3205947934189831205aa06bcf7b0b0206740cb401181ae004205fc0bf002102a6054801083bb077400842239bfa004200ec01d0021088682c8010843f49d4008405980b20042033c067002103c60788010831306240084127824e00420e1c1c30021069e0d38010836306c400840398072004207fc0ff0021011e0238010832f065c008419b8336004210ecf5d0021007e00f801082a30544008414d829a004210dd05b00210496092801084330c3c0084107820e00420aec15d0021026604c8010825304a4008411f823e0042089c1130021046e08d8010804b00940084217aaea0042067c0cf002103ae0758010818f031c008407b80f60042108c51b0021083eabb801081eb) (ReplayFast.packedGroup 6 0x242009c0fb0f661ef4068400581f605cc0e380e5017a000409580210cc2008c00981f901121634004911d010600943d987b90009009605e81328027004c3d780fb02620342009c017025603ec0b980bd038e00843308027004a0004011801302621f040168c3119a63d9c17b85e5010a0852016c0bd0262005c01080250f824d7c000812b01f605cc0e3866101ca1c44958802d0b4604ca016c4870265009e00080bd0046004c07d8173136a024c0134025800202f409580fb02e6071c3308023002626d43d987b9004a0014013c0830c7a4474a158c31079a4ac409c80b4800b000401181730e9a1d44002810b0ec60a9c40840238b0e008a002c173038e0004002402582e6071c00080930e221d343a88005986200142f280238b0618f2010c0fb24e60294024401781f605cc07280bd023202540fa843508ba0f940108017014a1e7c3b08d13282a1b6c36f93ff0f820a043ab4021948e10d408c845d07ca37a42f380cd11ca07d404a8173038e00044da8153024a193c0c7811b01b6008c958811d0042024c0cd828b077e1c4c11980d28043354c69f81550041008e52389b52a46121c6a98d3f0142008608880a8802f03ec21a81f702e6071c05e80010256179431e8a13276a020a00acd4b1a92118c0c88d47000e3512009c58900fd0046a96800b83820082001c0bd00020054008800b00460f241e780130eca03cc0d6800300721e1404c8017026a0b1401a40138002002c00880bd035a004c10b802307920f3c3aa801501e600e409a80e7002e0e0438482910c3226d41c187050f0a026452780530e26281401286b71cbd0096a5082b502923732011c0230eaa004c0058011002a06b409a80bd00021f1c0738025051e0a5404c8081009e26d40bd8f650086293a012c135035a03cc05e8025027a019c0948256804b008c3aa81ad017a01c43e380130016004400a80f300a604d45279215004a499c8d7853b00f6075c01e4025802604d40d6800b002200540798053000200e43c28705136a053c07380248047002c00a8135035a03cc05e80230f421eac01680ab004e485488c824701ba1c1c01c402d802604d4000800b002206b40798053005a03fc52780b7136900b6073800101b21fe4012c6b70075008e0d680f310720f847c4815d0002002c00880d90026014c05e87c70e96013c01180c1149d008e0d681210281004e00a801d0016004400987850f12108402c4013835a03cc102919b000203443ce80392aa2004a005c015035a03cc02980bd0002002c09e802301a2081422181cf022e1eac114802500721c1c38480dd005a0d4c1c1916e805b110c00e8001005a43ac8b74025804a06b400a8023040a03443ce800b027a02f468f8050804b06b40798023001604f422181c7082a068414f8048804707a4005813d026a008c05e8001136a009404c817b01ce1adc0268e40804b0004005813d149e04d401187550c0600540d680f300a601040129191292a00fc0bf820924ce108c93b8399020226d4a3889da807f00540118041004a52540d680f300a64644a528001136a002c09e8a4f026a00443ff880d076a0c541a78417148e276c01f804a808702f4000810305ae010a020c00b027a00540d680bd0e120154038804080ab06b40798039294a525489f880d02b9008e05e800b005e04f45278135002200540d680f3000207a409380230f1200e40bd80e1079a0b5c74e402393c20334011405183d207bc3cb404d85ae14d2025ca35148e281450a8a4d09aa2722008c1ad01e6014c00a81ff181208a4164843703be02f4000816b042e07a49e393ad1bd2049c527913f0276347c1c180110e26036c77089da802b012c0d680f30e9e00e402680d1040a1e74aa88014809b06b4079804b0e9e00e43aa8053026a00040278a4f02f601341cc80e1181207fc4da92652aae039c16b86b70e263912026c1ad01e6012c3a780390002013c0bd8755009a0f5c0d680f300961d3c01c80010eaa025a027c1ad017a085a026c1ad017a085c527804b035a03cc3a7803900020b5c4da404b835a02f43e440439d6a3acc2a98e42807f15e40a48697204624dc45794f31796027c505403d800203dc060403b8e26398201ac3b506f21084017c12303d9009607981e0802b00048cd80139a1a0122005c0bd0455000601a8001001615840728015002606cc098812b149e291c4e58a4b037e19d434a85090af204bc01281eb00c202fc0668c1b046100965238a4b025e15e42848695139619d40df8a53101e10c40618231123a1c4c61e852305aa205c78a4023987a3752009c001149e002c00980e500461ee484b93150002540c09f80d6801b0b440064023826a000400580132a061ecc3de80d101ce1adc0cf40138002002c00980e5003709ac91e80288027002c072801303ba0066a9680908027002c072822d002601240ee8108802f06b40bf401381f6002e0058019002e05ac009801b00c603bc3db8207212e008a00dc0550516052a009c0010415002e009801b00160004a81923d00d5002e00c814b0036009401e800a804b006400b80230032065a011c0a30195006e00980010032005c0ad818900c60a2400d809d013605bc0ac8e148037006400b81890036000400a8c3d032e0b42009c013039200641014013800200640b580eb0302008c012803b036a)) (q (ReplayFast.packedGroup 4 0x3ec0b9820d001e00040e3800b02a6049408d818f0389002e07d80bd000203944da800500de01b408c87bd001a002c4f9400d879e00341e4400f803a03ea006c00b02e610eca1581fb26f60dfc11690970521001607d801d0009002e14b81a30529001600280e5017a004c005801b017a000407289b50016293c0c28013000a03ec0b98011031e054c3dd800d001e00c4048400f82e6548c04681f9001e0532006c0fb02e6039405e8001045a425c00680332812032401b80f502fa07e2008c9b5030a00646b2400b8026001407d81c70002039405e8011231a001c010801700160f841f281e305f6005200bc0fb02e6071c05e800114aa30c486282610e224ac400f85fb01f2037a005c011004202f407d81c701ca001c009800502e6083400085ef02e2128c36f800b0f3e07cc11187c1292a021c00ac7110051002e00880bd01f605c425186df0bde071c07280072856004c0028173041a005c000927107d6008c0c7800b044e079c03a81fd00ba1eec01586e12b1200541699395052e0192011c0fb24e20fa405e84a3038e0394003918d002600140b9820d002e00043fa80290126194c1f982130791008607d8173017a4d7ca7791b6802303ec0098005038e039405e8001004200440118025831e011a011c0b9268230f400a4021817a) (q (ReplayFast.packedGroup 3 0x28dc2128001136a0d640818005000e00bc4e5400783ca292c51b902b021a48a441e889d02d6225c3018079000e0662001c0050002000a004c0f3000a04840c08166800f28b40a389da8007000c0d68076800b03ec22180fb01ca49c4005841d000e03ec00980bd02e607ec2c680e5000a01b40e380088017004c05e800701f605cc0fd858d24e204c4072800500da071c3e08761001300240994007817a039407d8005001601b4009800d0f76001c1169097004a011416a808e800f02f407280fb000a002c009800d00da071c003805a801b05cc0368153001a09c4116400d831e071c84b8007015e0b54a0e808e8017) (ReplayFast.packedGroup 1 0x8a2d00ce000a000c0f3000a000408c8167022a048c1ac800914a6015c4e540018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34127 : (runProg 6 (evenMask 217) (s34127,get4 s34127 0) p34127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s34127 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3037 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R (R Z4804 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1505 29),Z6014,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2241,Z6970,Z2241,Z2241⟩⟩,⟨⟨Z177,Z3375,Z177,Z177⟩,⟨Z1024,(R (R Z4988 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1756,Z6282,Z1756,Z1756⟩,⟨(R u109 Z2360 109),Z7208,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z459,Z3615,Z459,Z459⟩,⟨(R Z1199 u88 88),(R (R Z5255 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1868,Z6554,Z1868,Z1868⟩,⟨(R u113 Z2551 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z564,Z3847,Z564,Z564⟩,⟨Z1395,(R (R Z5518 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2110 109),(R Z6819 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2769,(R Z7571 u88 88),Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3195,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z932 u81 81),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1552,Z6074,Z1552,Z1552⟩,⟨(R Z2267 u60 60),Z7001,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3456,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6350,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7299 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z495,Z3679,Z495,Z495⟩,⟨(R Z1304 u81 81),Z5315,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1943,Z6626,Z1943,Z1943⟩,⟨(R u49 Z2588 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z595,(R (R Z4734 u8 8) u72 72),Z595,Z595⟩,⟨Z1418,(R (R Z5635 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2159,Z6849,Z2159,Z2159⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7648 u88 88),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3290 u56 56) u60 60),Z88,Z88⟩,⟨Z979,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z979,Z979⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6134,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2294 u124 124),(R (R Z7053 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z291,Z3501,Z291,Z291⟩,⟨Z1121,(R (R Z5099 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1830,Z6414,Z1830,Z1830⟩,⟨Z2482,(R (R Z7398 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z511,Z3730,Z511,Z511⟩,⟨Z1347,Z5376,Z1347,Z1347⟩,⟨Z1970,(R (R Z6716 u16 16) u80 80),Z1970,Z1970⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7477 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4756 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,Z5723,Z1451,Z1451⟩,⟨Z2184,Z6903,Z2184,Z2184⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7733,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3325,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,Z4931,Z998,Z998⟩,⟨(R (R Z1658 u80 80) u88 88),Z6202,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7125,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z347 u72 72),Z3555,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1155,Z5163,Z1155,Z1155⟩,⟨Z1852,(R Z6478 u88 88),Z1852,Z1852⟩,⟨(R u113 Z2512 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z545,Z3767,Z545,Z545⟩,⟨Z1368,Z5447,Z1368,Z1368⟩,⟨Z2030,(R (R Z6784 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u113 Z2719 113),(R Z7505 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z722,(R (R Z4785 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1484 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2219,(R (R Z6940 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z2969 u60 60),Z7781,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3044 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u17 17),(R (R Z4814 u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1509 29),Z6030,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2246,(R Z6975 u88 88),Z2246,Z2246⟩⟩,⟨⟨Z187,Z3410,Z187,Z187⟩,⟨Z1031,Z5000,Z1031,Z1031⟩,⟨(R Z1761 u97 97),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u109 Z2364 109),Z7239,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z470,Z3620,Z470,Z470⟩,⟨Z1212,(R (R Z5274 u60 60) u124 124),Z1212,Z1212⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6570,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2555 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,⟨Z1404,Z5552,Z1404,Z1404⟩,⟨(R u109 Z2122 109),(R Z6823 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2773 120),Z7582,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3208 u125 125),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,(R (R Z4840 u8 8) u72 72),Z941,Z941⟩,⟨(R u29 Z1556 29),Z6086,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2272,Z7006,Z2272,Z2272⟩⟩,⟨⟨Z247,Z3463,Z247,Z247⟩,⟨(R Z1091 u81 81),Z5061,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1818,Z6366,Z1818,Z1818⟩,⟨Z2449,(R Z7308 u88 88),Z2449,Z2449⟩⟩,⟨⟨Z499,Z3691,Z499,Z499⟩,⟨Z1311,(R (R Z5324 u60 60) u124 124),Z1311,Z1311⟩,⟨Z1951,Z6650,Z1951,Z1951⟩,⟨(R u113 Z2602 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z605,(R (R Z4738 u8 8) u72 72),Z605,Z605⟩,⟨Z1425,(R (R Z5660 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2170,Z6857,Z2170,Z2170⟩,⟨(R u127 Z2831 127),(R Z7655 u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 (R u120 Z3298 120) 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z985 u81 81),(R (R Z4874 u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1627 u16 16),Z6150,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2302 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3528,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1139,Z5131,Z1139,Z1139⟩,⟨Z1834,Z6430,Z1834,Z1834⟩,⟨(R Z2486 u80 80),(R (R Z7402 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z519,Z3737,Z519,Z519⟩,⟨Z1351,(R (R Z5400 u60 60) u124 124),Z1351,Z1351⟩,⟨Z1974,Z6724,Z1974,Z1974⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7485 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4761 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u124 124),Z5741,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2188,(R Z6920 u88 88),Z2188,Z2188⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7741,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3335,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1002,Z4943,Z1002,Z1002⟩,⟨(R Z1733 u33 33),Z6230,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u45 Z2332 45),Z7185,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3575,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1170,(R (R Z5190 u60 60) u124 124),Z1170,Z1170⟩,⟨Z1856,Z6498,Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z550,Z3795,Z550,Z550⟩,⟨Z1380,Z5457,Z1380,Z1380⟩,⟨Z2041,(R (R Z6791 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2743,(R Z7510 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4789 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),Z5958,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2224,Z6946,Z2224,Z2224⟩,⟨Z2979,Z7822,Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3124 29) 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,(R (R Z4819 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1529 93),Z6046,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2253,Z6986,Z2253,Z2253⟩⟩,⟨⟨Z191,Z3422,Z191,Z191⟩,⟨(R Z1038 u88 88),(R (R Z5018 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u39 Z1770 39),(R (R Z6318 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7248,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z476,Z3639,Z476,Z476⟩,⟨(R u29 Z1255 29),Z5283,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1917 109),Z6586,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2574,(R (R Z7450 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z579,Z3875,Z579,Z579⟩,⟨Z1409,(R (R Z5574 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2138,Z6833,Z2138,Z2138⟩,⟨Z2777,Z7612,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3257 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z957 u17 17),(R (R Z4849 u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1580 93),Z6106,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2279,Z7016,Z2279,Z2279⟩⟩,⟨⟨Z267,Z3488,Z267,Z267⟩,⟨Z1099,Z5071,Z1099,Z1099⟩,⟨Z1822,Z6383,Z1822,Z1822⟩,⟨(R Z2458 u16 16),(R Z7338 u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z503,Z3715,Z503,Z503⟩,⟨Z1323,Z5357,Z1323,Z1323⟩,⟨Z1960,Z6662,Z1960,Z1960⟩,⟨(R u113 Z2612 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4744 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1439 u60 60),(R (R Z5690 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2175,(R (R Z6886 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u120 Z2871 120),(R Z7667 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u120 Z3305 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z990,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z990,Z990⟩,⟨(R Z1631 u16 16),Z6170,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u109 Z2315 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3540,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1144 u88 88),Z5141,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1838,Z6446,Z1838,Z1838⟩,⟨(R u49 Z2492 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,⟨Z1356,Z5421,Z1356,Z1356⟩,⟨(R u39 Z1983 39),(R (R Z6749 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2667 120),(R Z7489 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4769 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),Z5768,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2198,(R (R Z6932 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u113 Z2927 113),Z7751,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3351,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1006,Z4954,Z1006,Z1006⟩,⟨(R Z1737 u33 33),(R Z6246 u88 88),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u45 Z2336 45),(R (R Z7193 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z420 1),Z3585,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1190,Z5209,Z1190,Z1190⟩,⟨Z1860,Z6514,Z1860,Z1860⟩,⟨(R u49 Z2527 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z556,Z3811,Z556,Z556⟩,⟨Z1384,Z5464,Z1384,Z1384⟩,⟨(R u120 Z2070 120),Z6799,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2756 u56 56),Z7534,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z750,(R (R Z4794 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1494 93),Z5978,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2232,Z6951,Z2232,Z2232⟩,Z2991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3179,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R (R Z4827 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1533 93),Z6062,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2263 u60 60),Z6994,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3451,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z5027,Z1042,Z1042⟩,⟨(R Z1789 u33 33),(R (R Z6334 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7269,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z488,Z3649,Z488,Z488⟩,⟨(R u93 Z1287 93),Z5301,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1931,Z6606,Z1931,Z1931⟩,⟨(R u49 Z2578 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3879,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,Z5602,Z1413,Z1413⟩,⟨Z2152,Z6841,Z2152,Z2152⟩,⟨Z2787,(R Z7644 u88 88),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R Z3261 u125 125) 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z968,(R (R Z4857 u8 8) u72 72),Z968,Z968⟩,⟨(R u93 Z1590 93),Z6118,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2289 u124 124),Z7022,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z281,Z3495,Z281,Z281⟩,⟨Z1111,Z5089,Z1111,Z1111⟩,⟨Z1826,Z6398,Z1826,Z1826⟩,⟨Z2466,Z7362,Z2466,Z2466⟩⟩,⟨⟨Z507,Z3725,Z507,Z507⟩,⟨Z1335,Z5368,Z1335,Z1335⟩,⟨Z1966,Z6690,Z1966,Z1966⟩,⟨(R u113 Z2616 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4752 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1444,(R (R Z5705 u60 60) u124 124),Z1444,Z1444⟩,⟨Z2179,Z6894,Z2179,Z2179⟩,⟨(R u120 Z2878 120),(R Z7677 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,Z4919,Z994,Z994⟩,⟨(R Z1654 u88 88),(R Z6186 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2321 109),(R Z7107 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3546,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1148,Z5148,Z1148,Z1148⟩,⟨Z1848,(R Z6462 u88 88),Z1848,Z1848⟩,⟨(R u113 Z2506 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z541,Z3762,Z541,Z541⟩,⟨Z1360,Z5431,Z1360,Z1360⟩,⟨(R u39 Z1995 39),(R (R Z6780 u16 16) u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u49 Z2682 49),Z7495,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4775 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2211,(R (R Z6936 u16 16) u80 80),Z2211,Z2211⟩,⟨(R Z2942 u125 125),Z7773,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3357,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1017,(R (R Z4963 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1752,Z6266,Z1752,Z1752⟩,⟨(R u109 Z2356 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3594,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1195 u88 88),(R (R Z5232 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1864,Z6538,Z1864,Z1864⟩,⟨(R u49 Z2531 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z560,Z3823,Z560,Z560⟩,⟨Z1390,Z5492,Z1390,Z1390⟩,⟨(R u45 Z2084 45),Z6810,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2762 120),Z7551,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4800 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1501 29),Z5994,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2237,(R Z6959 u88 88),Z2237,Z2237⟩,(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3038 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,(R (R Z4806 u8 8) u72 72),Z894,Z894⟩,⟨(R u29 Z1506 29),Z6018,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2242,(R Z6972 u88 88),Z2242,Z2242⟩⟩,⟨⟨Z181,Z3378,Z181,Z181⟩,⟨Z1025,Z4991,Z1025,Z1025⟩,⟨Z1757,(R (R Z6294 u16 16) u80 80),Z1757,Z1757⟩,⟨(R u109 Z2361 109),Z7209,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z460,Z3616,Z460,Z460⟩,⟨Z1202,Z5262,Z1202,Z1202⟩,⟨Z1869,Z6558,Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z565,Z3848,Z565,Z565⟩,⟨Z1396,(R (R Z5529 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2115 109),(R Z6820 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2770,(R Z7572 u88 88),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3205 u125 125),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z933 u81 81),(R (R Z4836 u8 8) u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1553,Z6078,Z1553,Z1553⟩,⟨(R Z2268 u60 60),Z7002,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3458,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z5045,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6354 u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u109 Z2421 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z496,Z3680,Z496,Z496⟩,⟨Z1307,Z5316,Z1307,Z1307⟩,⟨Z1945,Z6630,Z1945,Z1945⟩,⟨(R u49 Z2589 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z599,(R (R Z4735 u8 8) u72 72),Z599,Z599⟩,⟨Z1419,(R (R Z5640 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2164,Z6850,Z2164,Z2164⟩,⟨(R u120 Z2820 120),(R Z7650 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R u120 Z3292 120) 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,(R (R Z4866 u8 8) u72 72),Z980,Z980⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6138,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2297 45),Z7057,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z292,Z3503,Z292,Z292⟩,⟨Z1128,Z5100,Z1128,Z1128⟩,⟨Z1831,Z6418,Z1831,Z1831⟩,⟨(R Z2483 u80 80),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z512,Z3732,Z512,Z512⟩,⟨Z1348,(R (R Z5379 u60 60) u124 124),Z1348,Z1348⟩,⟨Z1971,(R Z6719 u88 88),Z1971,Z1971⟩,⟨(R Z2651 u56 56),(R (R Z7478 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4757 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1453,(R (R Z5735 u60 60) u124 124),Z1453,Z1453⟩,⟨Z2185,Z6908,Z2185,Z2185⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7734,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,(R (R Z4934 u60 60) u124 124),Z999,Z999⟩,⟨Z1712,Z6206,Z1712,Z1712⟩,⟨Z2329,Z7142,Z2329,Z2329⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3564,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1158,(R (R Z5175 u60 60) u124 124),Z1158,Z1158⟩,⟨Z1853,(R Z6482 u88 88),Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z546,Z3773,Z546,Z546⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨(R u39 Z2031 39),(R (R Z6785 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2731 u125 125),(R Z7506 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z724,(R (R Z4786 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1485 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2220,(R (R Z6941 u16 16) u80 80),Z2220,Z2220⟩,⟨(R Z2970 u60 60),Z7797,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3045,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z907 u17 17),(R (R Z4815 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1510 29),Z6034,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2247,(R Z6976 u88 88),Z2247,Z2247⟩⟩,⟨⟨(R Z188 u72 72),Z3413,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1035,Z5003,Z1035,Z1035⟩,⟨(R Z1762 u97 97),(R (R Z6306 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u109 Z2365 109),Z7240,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z471,Z3632,Z471,Z471⟩,⟨(R (R Z1224 u8 8) u56 56),Z5278,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6574,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2556 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z573,Z3868,Z573,Z573⟩,⟨Z1406,(R (R Z5556 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2128 109),(R Z6824 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2774 120),Z7587,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3209 u125 125),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z953,(R (R Z4842 u8 8) u72 72),Z953,Z953⟩,⟨(R u29 Z1564 29),Z6090,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2273,Z7008,Z2273,Z2273⟩⟩,⟨⟨Z255,Z3464,Z255,Z255⟩,⟨Z1095,Z5066,Z1095,Z1095⟩,⟨Z1819,Z6374,Z1819,Z1819⟩,⟨Z2452,(R Z7333 u88 88),Z2452,Z2452⟩⟩,⟨⟨Z500,Z3707,Z500,Z500⟩,⟨Z1317,Z5330,Z1317,Z1317⟩,⟨Z1954,Z6651,Z1954,Z1954⟩,⟨(R u113 Z2603 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z606,(R (R Z4739 u8 8) u72 72),Z606,Z606⟩,⟨Z1427,Z5661,Z1427,Z1427⟩,⟨Z2171,Z6860,Z2171,Z2171⟩,⟨(R u120 Z2867 120),(R Z7660 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u127 (R u120 Z3299 120) 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z986 u81 81),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1628,Z6154,Z1628,Z1628⟩,⟨(R u45 Z2312 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3530,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1140,(R (R Z5135 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1835,Z6434,Z1835,Z1835⟩,⟨(R Z2487 u80 80),(R (R Z7403 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z522,Z3738,Z522,Z522⟩,⟨Z1353,Z5403,Z1353,Z1353⟩,⟨Z1975,Z6725,Z1975,Z1975⟩,⟨(R u120 Z2660 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1463 u124 124),(R (R Z5750 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2189,Z6922,Z2189,Z2189⟩,⟨Z2893,Z7742,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3337,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,Z4946,Z1003,Z1003⟩,⟨(R Z1734 u33 33),(R (R Z6234 u16 16) u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u45 Z2333 45),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3577,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1172,Z5198,Z1172,Z1172⟩,⟨Z1857,Z6502,Z1857,Z1857⟩,⟨(R u49 Z2524 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z551,Z3797,Z551,Z551⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z6792 u16 16) u80 80),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2751,(R Z7511 u88 88),Z2751,Z2751⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4790 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),Z5962,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2225,(R Z6947 u88 88),Z2225,Z2225⟩,Z2982⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u45 (R u29 Z3125 29) 45),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z924,(R (R Z4820 u8 8) u72 72),Z924,Z924⟩,⟨(R u93 Z1530 93),Z6050,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2255,Z6987,Z2255,Z2255⟩⟩,⟨⟨(R Z192 u72 72),Z3424,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1039,Z5022,Z1039,Z1039⟩,⟨(R u39 Z1782 39),(R (R Z6322 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u45 Z2386 45),Z7251,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨(R Z1278 u17 17),(R (R Z5295 u60 60) u124 124),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6594,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2575,(R (R Z7451 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z580,Z3876,Z580,Z580⟩,⟨Z1410,(R (R Z5578 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2144,Z6838,Z2144,Z2144⟩,⟨Z2778,Z7614,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 (R Z3258 u125 125) 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u17 17),(R (R Z4850 u8 8) u72 72),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1581 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2281,Z7017,Z2281,Z2281⟩⟩,⟨⟨(R Z268 u8 8),Z3489,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1106,Z5074,Z1106,Z1106⟩,⟨Z1823,Z6386,Z1823,Z1823⟩,⟨(R Z2459 u16 16),Z7344,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z504,Z3716,Z504,Z504⟩,⟨Z1327,(R (R Z5360 u60 60) u124 124),Z1327,Z1327⟩,⟨Z1961,Z6666,Z1961,Z1961⟩,⟨(R u113 Z2613 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4745 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1440,(R (R Z5695 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2176,Z6887,Z2176,Z2176⟩,⟨(R u120 Z2872 120),(R Z7668 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3306,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z991,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z991,Z991⟩,⟨(R Z1632 u16 16),(R (R Z6174 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u109 Z2317 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z300,Z3542,Z300,Z300⟩,⟨(R Z1145 u88 88),Z5142,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1845,(R Z6450 u88 88),Z1845,Z1845⟩,⟨(R u49 Z2495 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z531,Z3758,Z531,Z531⟩,⟨Z1357,Z5422,Z1357,Z1357⟩,⟨(R u39 Z1984 39),Z6757,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2670,Z7490,Z2670,Z2670⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4770 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2199,(R (R Z6933 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z7753,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3352,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1007,Z4955,Z1007,Z1007⟩,⟨Z1749,Z6254,Z1749,Z1749⟩,⟨(R u45 Z2337 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z429,Z3589,Z429,Z429⟩,⟨Z1191,Z5211,Z1191,Z1191⟩,⟨Z1861,Z6518,Z1861,Z1861⟩,⟨(R u49 Z2528 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z557,Z3813,Z557,Z557⟩,⟨Z1385,Z5471,Z1385,Z1385⟩,⟨(R u120 Z2073 120),Z6800,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2757 u56 56),Z7538,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z767,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),Z767,Z767⟩,⟨(R u93 Z1496 93),(R Z5982 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2233,Z6952,Z2233,Z2233⟩,Z2992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3181,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,(R (R Z4828 u8 8) u72 72),Z929,Z929⟩,⟨(R u93 Z1534 93),Z6063,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2264,Z6995,Z2264,Z2264⟩⟩,⟨⟨Z218,Z3452,Z218,Z218⟩,⟨(R u29 Z1044 29),Z5036,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,(R (R Z6341 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u109 Z2409 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z489,Z3651,Z489,Z489⟩,⟨(R u93 Z1292 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1936,Z6610,Z1936,Z1936⟩,⟨(R u49 Z2579 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3881,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1414,(R (R Z5605 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2156,Z6842,Z2156,Z2156⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7645 u88 88),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R Z3263 u125 125) 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R (R Z4859 u8 8) u72 72),Z969,Z969⟩,⟨(R u93 Z1591 93),(R Z6122 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2291 u124 124),Z7024,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z282,Z3496,Z282,Z282⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨Z1827,(R Z6402 u88 88),Z1827,Z1827⟩,⟨Z2472,Z7363,Z2472,Z2472⟩⟩,⟨⟨Z508,Z3726,Z508,Z508⟩,⟨Z1341,(R (R Z5370 u60 60) u124 124),Z1341,Z1341⟩,⟨Z1967,Z6694,Z1967,Z1967⟩,⟨(R u113 Z2617 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4753 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1445,Z5708,Z1445,Z1445⟩,⟨Z2180,Z6896,Z2180,Z2180⟩,⟨(R u120 Z2880 120),(R Z7678 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,Z4922,Z995,Z995⟩,⟨(R Z1655 u80 80),Z6190,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2322 109),(R Z7108 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3547,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1149,(R (R Z5154 u60 60) u124 124),Z1149,Z1149⟩,⟨Z1849,(R Z6466 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2507 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z542,Z3763,Z542,Z542⟩,⟨Z1362,Z5434,Z1362,Z1362⟩,⟨(R u39 Z1996 39),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2708 113),(R Z7501 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1476 29),(R (R Z5808 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2212,(R (R Z6937 u16 16) u80 80),Z2212,Z2212⟩,⟨Z2946,Z7774,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3359,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1018,Z4964,Z1018,Z1018⟩,⟨Z1753,Z6270,Z1753,Z1753⟩,⟨(R u109 Z2357 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3595,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1196 u88 88),Z5238,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1865,Z6542,Z1865,Z1865⟩,⟨(R u49 Z2532 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z561,Z3830,Z561,Z561⟩,⟨Z1391,(R (R Z5496 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u45 Z2090 45),Z6811,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2763 120),(R Z7567 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4801 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),Z5998,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2238,Z6961,Z2238,Z2238⟩,(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u127 Z3042 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z904 u17 17),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1507 29),Z6022,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2243,(R Z6973 u88 88),Z2243,Z2243⟩⟩,⟨⟨Z182,Z3382,Z182,Z182⟩,⟨Z1029,Z4993,Z1029,Z1029⟩,⟨(R Z1759 u97 97),(R (R Z6295 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u109 Z2362 109),Z7218,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z465,Z3618,Z465,Z465⟩,⟨Z1203,(R (R Z5265 u60 60) u124 124),Z1203,Z1203⟩,⟨Z1870,Z6562,Z1870,Z1870⟩,⟨(R u113 Z2553 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,⟨Z1401,(R (R Z5539 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2116 109),(R Z6821 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2771 120),(R Z7573 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3206 u125 125),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z934 u81 81),(R (R Z4838 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1554 29),Z6081,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2269,Z7003,Z2269,Z2269⟩⟩,⟨⟨(R u65 Z233 65),Z3460,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R (R Z5054 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1815 u97 97),Z6358,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7301 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z497,Z3684,Z497,Z497⟩,⟨Z1309,Z5317,Z1309,Z1309⟩,⟨Z1946,Z6638,Z1946,Z1946⟩,⟨(R u49 Z2590 49),(R (R Z7460 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z600,(R (R Z4736 u8 8) u72 72),Z600,Z600⟩,⟨Z1421,Z5654,Z1421,Z1421⟩,⟨Z2165,Z6853,Z2165,Z2165⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7652 u88 88),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3293 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z983 u81 81),(R (R Z4869 u8 8) u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1606,Z6142,Z1606,Z1606⟩,⟨(R u45 Z2299 45),Z7065,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z293,Z3505,Z293,Z293⟩,⟨Z1131,(R (R Z5112 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1832,Z6422,Z1832,Z1832⟩,⟨(R Z2484 u80 80),(R (R Z7400 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z513,Z3733,Z513,Z513⟩,⟨Z1349,Z5384,Z1349,Z1349⟩,⟨Z1972,Z6721,Z1972,Z1972⟩,⟨(R Z2652 u60 60),(R (R Z7481 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4758 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1456,Z5736,Z1456,Z1456⟩,⟨Z2186,Z6916,Z2186,Z2186⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7735,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,Z4935,Z1000,Z1000⟩,⟨Z1723,Z6210,Z1723,Z1723⟩,⟨(R u45 Z2330 45),Z7154,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3566,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1167,Z5176,Z1167,Z1167⟩,⟨Z1854,(R Z6486 u88 88),Z1854,Z1854⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7422 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z547,Z3793,Z547,Z547⟩,⟨Z1374,(R (R Z5451 u60 60) u124 124),Z1374,Z1374⟩,⟨(R u39 Z2032 39),(R (R Z6786 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2734,(R Z7508 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z741,(R (R Z4787 u8 8) u72 72),Z741,Z741⟩,⟨(R u93 Z1486 93),Z5939,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2222,(R (R Z6944 u16 16) u80 80),Z2222,Z2222⟩,⟨(R Z2972 u60 60),Z7801,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3049 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z908 u17 17),(R (R Z4816 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1527 93),Z6038,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2249,(R Z6980 u88 88),Z2249,Z2249⟩⟩,⟨⟨(R Z189 u72 72),Z3417,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1036 u88 88),(R (R Z5009 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1763 u97 97),(R (R Z6310 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2382,Z7241,Z2382,Z2382⟩⟩,⟨⟨Z472,Z3633,Z472,Z472⟩,⟨(R (R Z1226 u8 8) u56 56),Z5279,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 Z1905 109),Z6578,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2557 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z574,Z3873,Z574,Z574⟩,⟨Z1407,Z5557,Z1407,Z1407⟩,⟨(R Z2133 u97 97),(R Z6825 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u120 Z2775 120),Z7598,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3242 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z954,Z954⟩,⟨(R u29 Z1565 29),Z6094,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2275,Z7009,Z2275,Z2275⟩⟩,⟨⟨Z256,Z3465,Z256,Z256⟩,⟨Z1096,Z5067,Z1096,Z1096⟩,⟨Z1820,Z6378,Z1820,Z1820⟩,⟨Z2456,(R Z7335 u88 88),Z2456,Z2456⟩⟩,⟨⟨Z501,Z3708,Z501,Z501⟩,⟨Z1321,Z5331,Z1321,Z1321⟩,⟨Z1956,Z6654,Z1956,Z1956⟩,⟨(R u113 Z2604 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z607,(R (R Z4741 u8 8) u72 72),Z607,Z607⟩,⟨Z1430,(R (R Z5669 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2173,Z6863,Z2173,Z2173⟩,⟨(R u120 Z2868 120),(R Z7662 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3300 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u81 81),(R (R Z4887 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1629 u16 16),Z6158,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2313 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3531,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1142 u88 88),Z5136,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1836,Z6438,Z1836,Z1836⟩,⟨(R u49 Z2490 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z524,Z3739,Z524,Z524⟩,⟨Z1354,(R (R Z5415 u60 60) u124 124),Z1354,Z1354⟩,⟨Z1976,Z6728,Z1976,Z1976⟩,⟨(R u120 Z2661 120),(R (R Z7487 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z671,(R (R Z4766 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1464 u124 124),Z5754,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2191,Z6929,Z2191,Z2191⟩,⟨(R u49 Z2902 49),Z7745,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z141,Z3339,Z141,Z141⟩,⟨Z1004,(R (R Z4949 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1735 u33 33),Z6238,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u45 Z2334 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3581,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1186,(R (R Z5205 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1858,Z6506,Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z554,Z3799,Z554,Z554⟩,⟨Z1382,(R (R Z5461 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2067,Z6793,Z2067,Z2067⟩,⟨Z2754,Z7516,Z2754,Z2754⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4792 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2229,Z6949,Z2229,Z2229⟩,Z2989⟩⟩⟩,⟨⟨⟨⟨Z35,Z3158,Z35,Z35⟩,⟨Z925,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z925,Z925⟩,⟨(R u93 Z1531 93),(R Z6054 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2257,Z6992,Z2257,Z2257⟩⟩,⟨⟨(R Z193 u72 72),Z3427,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1040 u88 88),Z5023,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u39 Z1783 39),(R (R Z6326 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7258,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z483,Z3642,Z483,Z483⟩,⟨(R u93 Z1281 93),Z5296,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1924,Z6602,Z1924,Z1924⟩,⟨(R u49 Z2576 49),(R (R Z7452 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z581,Z3877,Z581,Z581⟩,⟨Z1411,(R (R Z5584 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2150,Z6839,Z2150,Z2150⟩,⟨Z2780,Z7622,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R Z3259 u125 125) 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u17 17),(R (R Z4852 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1582 93),(R (R Z6111 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2283,Z7019,Z2283,Z2283⟩⟩,⟨⟨(R Z269 u8 8),Z3491,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1107,Z5078,Z1107,Z1107⟩,⟨Z1824,Z6390,Z1824,Z1824⟩,⟨(R Z2460 u16 16),Z7345,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z505,Z3719,Z505,Z505⟩,⟨Z1328,Z5363,Z1328,Z1328⟩,⟨Z1962,Z6674,Z1962,Z1962⟩,⟨(R u113 Z2614 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1441,Z5696,Z1441,Z1441⟩,⟨Z2177,Z6891,Z2177,Z2177⟩,⟨(R u120 Z2874 120),(R Z7669 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u120 Z3310 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z4911,Z992,Z992⟩,⟨Z1645,Z6178,Z1645,Z1645⟩,⟨(R u109 Z2318 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u39 Z315 39),Z3543,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1146,(R (R Z5145 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1846,(R Z6454 u88 88),Z1846,Z1846⟩,⟨(R u49 Z2496 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z536,Z3759,Z536,Z536⟩,⟨Z1358,Z5424,Z1358,Z1358⟩,⟨(R u39 Z1987 39),(R (R Z6764 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2673 120),Z7492,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z696,(R (R Z4773 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1470 29),(R (R Z5799 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2203,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2203,Z2203⟩,⟨(R u113 Z2933 113),Z7769,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3353,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1008,Z4957,Z1008,Z1008⟩,⟨Z1750,Z6258,Z1750,Z1750⟩,⟨(R u45 Z2338 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3591,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,Z5216,Z1192,Z1192⟩,⟨Z1862,Z6530,Z1862,Z1862⟩,⟨(R u49 Z2529 49),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z558,Z3816,Z558,Z558⟩,⟨Z1386,(R (R Z5478 u60 60) u124 124),Z1386,Z1386⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6806 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2758 u56 56),Z7546,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z768,(R (R Z4797 u8 8) u72 72),Z768,Z768⟩,⟨(R (R u93 Z1499 93) u125 125),Z5986,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2235,Z6953,Z2235,Z2235⟩,(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3182,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z930 u81 81),(R (R Z4829 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1535 93),Z6066,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2265 u60 60),Z6996,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3454,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,(R (R Z6342 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7296 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z491,Z3671,Z491,Z491⟩,⟨(R u93 Z1293 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1937,Z6614,Z1937,Z1937⟩,⟨(R u49 Z2586 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z593,Z3889,Z593,Z593⟩,⟨Z1415,Z5608,Z1415,Z1415⟩,⟨Z2157,Z6845,Z2157,Z2157⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7646 u88 88),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3264,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R (R Z4861 u8 8) u72 72),Z970,Z970⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6126,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2292 u124 124),Z7026,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z283,Z3498,Z283,Z283⟩,⟨Z1116,Z5093,Z1116,Z1116⟩,⟨Z1828,Z6406,Z1828,Z1828⟩,⟨Z2475,Z7370,Z2475,Z2475⟩⟩,⟨⟨Z509,Z3727,Z509,Z509⟩,⟨Z1342,Z5373,Z1342,Z1342⟩,⟨Z1968,Z6698,Z1968,Z1968⟩,⟨Z2628,(R (R Z7473 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z618,(R (R Z4754 u8 8) u72 72),Z618,Z618⟩,⟨Z1447,(R (R Z5714 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2182,Z6898,Z2182,Z2182⟩,⟨(R u120 Z2883 120),Z7709,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,Z4928,Z996,Z996⟩,⟨(R (R Z1656 u80 80) u88 88),Z6194,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2324 109),(R Z7111 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z340,Z3550,Z340,Z340⟩,⟨Z1151,Z5155,Z1151,Z1151⟩,⟨Z1850,(R Z6470 u88 88),Z1850,Z1850⟩,⟨(R u113 Z2508 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z543,Z3764,Z543,Z543⟩,⟨Z1363,(R (R Z5440 u60 60) u124 124),Z1363,Z1363⟩,⟨(R u39 Z1999 39),(R (R Z6782 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2713 113),(R Z7502 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4782 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5814 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2214,(R (R Z6938 u16 16) u80 80),Z2214,Z2214⟩,⟨Z2952,Z7776,Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z175,Z3366,Z175,Z175⟩,⟨Z1019,Z4967,Z1019,Z1019⟩,⟨Z1754,Z6274,Z1754,Z1754⟩,⟨(R u109 Z2358 109),(R Z7203 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3613,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1197 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1866,Z6546,Z1866,Z1866⟩,⟨(R u113 Z2549 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z562,Z3842,Z562,Z562⟩,⟨Z1393,(R (R Z5500 u60 60) u124 124),Z1393,Z1393⟩,⟨(R u45 Z2095 45),Z6812,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2764 120),(R Z7568 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4802 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1503 29),Z6002,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2239,Z6962,Z2239,Z2239⟩,(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3043 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z905 u17 17),(R (R Z4811 u8 8) u72 72),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1508 29),Z6026,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2244,(R Z6974 u88 88),Z2244,Z2244⟩⟩,⟨⟨Z183,Z3408,Z183,Z183⟩,⟨Z1030,(R (R Z4999 u60 60) u124 124),Z1030,Z1030⟩,⟨(R Z1760 u97 97),(R (R Z6298 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u109 Z2363 109),Z7238,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z466,Z3619,Z466,Z466⟩,⟨Z1206,Z5266,Z1206,Z1206⟩,⟨Z1871,Z6566,Z1871,Z1871⟩,⟨(R u113 Z2554 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z568,Z3861,Z568,Z568⟩,⟨Z1402,Z5542,Z1402,Z1402⟩,⟨(R u109 Z2121 109),(R Z6822 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2772 120),(R Z7577 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3207 u125 125),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,(R (R Z4839 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1555 29),Z6082,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2270,Z7004,Z2270,Z2270⟩⟩,⟨⟨Z244,Z3462,Z244,Z244⟩,⟨(R u93 Z1088 93),Z5057,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6362,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2435,(R (R Z7305 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z498,Z3688,Z498,Z498⟩,⟨Z1310,Z5318,Z1310,Z1310⟩,⟨Z1948,Z6649,Z1948,Z1948⟩,⟨(R u49 Z2591 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z601,(R (R Z4737 u8 8) u72 72),Z601,Z601⟩,⟨Z1424,Z5656,Z1424,Z1424⟩,⟨Z2166,Z6856,Z2166,Z2166⟩,⟨(R u127 Z2828 127),(R Z7653 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3294 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u81 81),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1624,Z6146,Z1624,Z1624⟩,⟨(R u45 Z2300 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3506,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1138,(R (R Z5124 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1833,Z6426,Z1833,Z1833⟩,⟨(R Z2485 u80 80),(R (R Z7401 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z518,Z3735,Z518,Z518⟩,⟨Z1350,Z5397,Z1350,Z1350⟩,⟨Z1973,Z6722,Z1973,Z1973⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7484 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4759 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1461 u124 124),(R (R Z5740 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2187,(R (R Z6917 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7738,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3333,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,Z4942,Z1001,Z1001⟩,⟨Z1729,Z6218,Z1729,Z1729⟩,⟨(R u45 Z2331 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3572,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1169,(R (R Z5180 u60 60) u124 124),Z1169,Z1169⟩,⟨Z1855,Z6494,Z1855,Z1855⟩,⟨Z2522,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z548,Z3794,Z548,Z548⟩,⟨Z1377,Z5454,Z1377,Z1377⟩,⟨(R u39 Z2035 39),(R (R Z6787 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2742,(R Z7509 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z742,(R (R Z4788 u8 8) u72 72),Z742,Z742⟩,⟨(R u93 Z1487 93),Z5954,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2223,(R (R Z6945 u16 16) u80 80),Z2223,Z2223⟩,⟨Z2978,Z7820,Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3115 29) 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,(R (R Z4817 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1528 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2251,Z6982,Z2251,Z2251⟩⟩,⟨⟨(R Z190 u72 72),Z3418,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1037 u88 88),Z5010,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1765,(R (R Z6314 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u45 Z2383 45),Z7242,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z475,Z3635,Z475,Z475⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5282 u60 60) u124 124),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 Z1906 109),Z6582,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2558 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z575,Z3874,Z575,Z575⟩,⟨Z1408,(R (R Z5569 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2136,(R Z6828 u88 88),Z2136,Z2136⟩,⟨(R u120 Z2776 120),Z7599,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3244 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z955,(R (R Z4847 u8 8) u72 72),Z955,Z955⟩,⟨(R u29 Z1567 29),Z6098,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2277,Z7011,Z2277,Z2277⟩⟩,⟨⟨Z265,Z3467,Z265,Z265⟩,⟨Z1098,(R (R Z5070 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1821,Z6382,Z1821,Z1821⟩,⟨(R Z2457 u16 16),(R Z7336 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z502,Z3710,Z502,Z502⟩,⟨Z1322,(R (R Z5349 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1957,Z6658,Z1957,Z1957⟩,⟨(R u113 Z2605 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z611,(R (R Z4742 u8 8) u72 72),Z611,Z611⟩,⟨(R Z1437 u60 60),(R (R Z5677 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2174,Z6873,Z2174,Z2174⟩,⟨(R u120 Z2869 120),(R Z7665 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u120 Z3304 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z989,Z989⟩,⟨(R Z1630 u16 16),Z6162,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u109 Z2314 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z298,Z3536,Z298,Z298⟩,⟨(R Z1143 u88 88),Z5138,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1837,Z6442,Z1837,Z1837⟩,⟨(R u49 Z2491 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z525,Z3741,Z525,Z525⟩,⟨Z1355,Z5418,Z1355,Z1355⟩,⟨(R u39 Z1978 39),(R Z6736 u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2666 120),(R (R Z7488 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4768 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z5758 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2197,Z6931,Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z7748,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z161,Z3340,Z161,Z161⟩,⟨Z1005,Z4950,Z1005,Z1005⟩,⟨(R Z1736 u33 33),Z6242,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u45 Z2335 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3582,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1187,Z5206,Z1187,Z1187⟩,⟨Z1859,Z6510,Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z555,Z3800,Z555,Z555⟩,⟨Z1383,Z5462,Z1383,Z1383⟩,⟨(R u120 Z2068 120),Z6795,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2755 u56 56),Z7533,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4793 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),Z5974,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2230,Z6950,Z2230,Z2230⟩,Z2990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3169,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R Z4824 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1532 93),Z6058,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2260,Z6993,Z2260,Z2260⟩⟩,⟨⟨Z194,Z3434,Z194,Z194⟩,⟨(R Z1041 u88 88),(R (R Z5026 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1785,(R (R Z6330 u16 16) u80 80),Z1785,Z1785⟩,⟨(R u45 Z2395 45),Z7259,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z486,Z3644,Z486,Z486⟩,⟨(R u93 Z1286 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1925,Z6603,Z1925,Z1925⟩,⟨(R u49 Z2577 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z585,Z3878,Z585,Z585⟩,⟨Z1412,(R (R Z5595 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2151,Z6840,Z2151,Z2151⟩,⟨Z2785,(R Z7637 u88 88),Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R Z3260 u125 125) 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z967,Z967⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6114,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2286,Z7021,Z2286,Z2286⟩⟩,⟨⟨(R Z270 u8 8),Z3493,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1108,(R (R Z5085 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1825,Z6394,Z1825,Z1825⟩,⟨(R Z2461 u16 16),Z7350,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z506,Z3724,Z506,Z506⟩,⟨Z1330,Z5364,Z1330,Z1330⟩,⟨Z1963,Z6686,Z1963,Z1963⟩,⟨(R u113 Z2615 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z615,(R (R Z4751 u8 8) u72 72),Z615,Z615⟩,⟨Z1442,(R (R Z5699 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2178,Z6892,Z2178,Z2178⟩,⟨(R u120 Z2877 120),(R Z7671 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨Z113,Z3317,Z113,Z113⟩,⟨Z993,(R (R Z4918 u60 60) u124 124),Z993,Z993⟩,⟨(R (R Z1653 u80 80) u88 88),Z6182,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2319 109),Z7100,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u39 Z316 39),Z3545,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R Z1147 u88 88),Z5146,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1847,(R Z6458 u88 88),Z1847,Z1847⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7412 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z539,Z3760,Z539,Z539⟩,⟨Z1359,(R (R Z5428 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u39 Z1990 39),(R (R Z6779 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2678 u124 124),Z7494,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z714,(R (R Z4774 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1472 29),Z5800,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2209,(R (R Z6935 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z7770,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z165,Z3355,Z165,Z165⟩,⟨Z1009,Z4960,Z1009,Z1009⟩,⟨Z1751,Z6262,Z1751,Z1751⟩,⟨(R u45 Z2339 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3593,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,(R (R Z5219 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1863,Z6534,Z1863,Z1863⟩,⟨(R u49 Z2530 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z559,Z3820,Z559,Z559⟩,⟨Z1388,(R (R Z5491 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2083,Z6807,Z2083,Z2083⟩,⟨(R Z2760 u56 56),Z7547,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4799 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,Z5990,Z1500,Z1500⟩,⟨Z2236,Z6954,Z2236,Z2236⟩,(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3183,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z931 u81 81),(R (R Z4831 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1536 93),Z6070,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2266 u60 60),Z7000,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3455,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z5040,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6343 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u109 Z2412 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z492,Z3675,Z492,Z492⟩,⟨(R u93 Z1299 93),Z5313,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1940,Z6618,Z1940,Z1940⟩,⟨(R u49 Z2587 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z594,(R (R Z4733 u8 8) u72 72),Z594,Z594⟩,⟨Z1416,(R (R Z5622 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2158,Z6848,Z2158,Z2158⟩,⟨(R u120 Z2817 120),(R Z7647 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨Z87,Z3280,Z87,Z87⟩,⟨Z972,(R (R Z4862 u8 8) u72 72),Z972,Z972⟩,⟨(R u93 Z1593 93),Z6130,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2293 u124 124),Z7030,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z290,Z3500,Z290,Z290⟩,⟨Z1119,Z5095,Z1119,Z1119⟩,⟨Z1829,Z6410,Z1829,Z1829⟩,⟨Z2478,Z7375,Z2478,Z2478⟩⟩,⟨⟨Z510,Z3729,Z510,Z510⟩,⟨Z1344,Z5375,Z1344,Z1344⟩,⟨Z1969,Z6714,Z1969,Z1969⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7475 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4755 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,(R (R Z5722 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2183,Z6900,Z2183,Z2183⟩,⟨(R u120 Z2887 120),Z7722,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3323,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,Z4930,Z997,Z997⟩,⟨(R (R Z1657 u80 80) u88 88),Z6198,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2326 109),(R Z7115 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z343,Z3553,Z343,Z343⟩,⟨Z1154,(R (R Z5162 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1851,(R Z6474 u88 88),Z1851,Z1851⟩,⟨(R u113 Z2511 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z544,Z3765,Z544,Z544⟩,⟨Z1365,Z5443,Z1365,Z1365⟩,⟨(R u39 Z2001 39),(R (R Z6783 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2714 113),(R Z7503 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4784 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2217,(R (R Z6939 u16 16) u80 80),Z2217,Z2217⟩,⟨Z2965,Z7779,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z176,Z3373,Z176,Z176⟩,⟨Z1023,(R (R Z4976 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1755,Z6278,Z1755,Z1755⟩,⟨(R u109 Z2359 109),Z7205,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z455,Z3614,Z455,Z455⟩,⟨(R Z1198 u88 88),Z5247,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1867,Z6550,Z1867,Z1867⟩,⟨(R u113 Z2550 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z563,Z3843,Z563,Z563⟩,⟨Z1394,(R (R Z5506 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u45 Z2096 45),Z6817,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2768,(R Z7570 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z776,(R (R Z4803 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1504 29),Z6006,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2240,Z6966,Z2240,Z2240⟩,Z2999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34127 ok34127)
