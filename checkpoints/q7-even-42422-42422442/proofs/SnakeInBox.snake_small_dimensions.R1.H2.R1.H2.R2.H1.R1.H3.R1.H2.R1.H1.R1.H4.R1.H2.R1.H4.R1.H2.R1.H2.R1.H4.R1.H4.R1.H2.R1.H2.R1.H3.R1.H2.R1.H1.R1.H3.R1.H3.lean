import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s25744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112159850332176) (lf 57349) (lf 57349)) (node (lf 1080969475363504272) (lf 7527172397661583638574) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1745097) (lf 140754334679156) (lf 1745097) (lf 1745097)) (lf 136905641205941)) (node (node (lf 9887797105876965343236) (lf 139648580960286) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564843) (lf 8855355999663247949896) (lf 1564843) (lf 1564843)) (node (lf 876645) (lf 140753863868424) (lf 876645) (lf 876645)) (lf 1153058410315284712)) (node (node (lf 10551960982613777399822) (lf 131954281152576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026932878649892996) (lf 140746883817484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751456828358694338600) (lf 1098992666072973334) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457297)) (node (node (lf 11342766245) (lf 7527046293573482151976) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 107762541953080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567834670) (lf 9002902928456405270596) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 9150341744470226436112) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573477) (lf 7379562419573154644020) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 114354578178056) (lf 1810635) (lf 1810635)) (lf 69827109511255)) (node (node (lf 96217938911371) (lf 98967589650476) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107757) (lf 138552693194836) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 882783596853772302) (lf 7315693637) (lf 7315693637)) (lf 2089087)) (node (node (lf 10773348923201055662084) (lf 1736788) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 40136939708425) (lf 16844783636) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855486620552901755048) (lf 7674737337554715590692) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309861)) (node (node (lf 33538124849165) (lf 9297978760649094119464) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579089) (lf 1130517868833275972) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 1153035867104346182) (lf 1974385) (lf 1974385)) (lf 3342691))) (node (node (node (lf 1543626759) (lf 9371765723749927010320) (lf 1543626759) (lf 1543626759)) (node (lf 135801968418983) (lf 9150449851752004452406) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 108856349229064) (lf 8389402717) (lf 8389402717)) (lf 136905775308983)) (node (node (lf 9731956877) (lf 116559910174766) (lf 9731956877) (lf 9731956877)) (node (lf 8523341855) (lf 137999849668616) (lf 8523341855) (lf 8523341855)) (node (lf 7449944167) (lf 891820483057057812) (lf 7449944167) (lf 7449944167)) (lf 141304224751857)) (node (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012101) (lf 138001997414422) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 1153030367398641702) (lf 68727060930637) (lf 68727060930637)) (lf 3178809)) (node (node (lf 11142112669538808283150) (lf 7822338313941447966760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 1130537660177088582) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177961) (lf 1153056758496673872) (lf 16175177961) (lf 16175177961)) (lf 3457393))) (node (node (node (lf 79791760605864921497911300) (lf 9298113855443775946768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279119913) (lf 9150485886046581620800) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587351) (lf 1107994367903711240) (lf 17114587351) (lf 17114587351)) (lf 66528440295481)) (node (node (lf 47830836371475) (lf 139650057355316) (lf 47830836371475) (lf 47830836371475)) (node (lf 175926223011896) (lf 17181138952) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911015) (lf 1098969576328445974) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 1035927981531660455) (lf 8855256897381701435422) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 100344827939109294114897932) (lf 140748495478820) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091565) (lf 1107994367903711288) (lf 139104396091565) (lf 139104396091565)) (lf 3227973)) (node (node (lf 11745468561) (lf 7084360466799689891884) (lf 11745468561) (lf 11745468561)) (node (lf 16577650887) (lf 1130538761970434152) (lf 16577650887) (lf 16577650887)) (lf 16309182643) (lf 3473789)))) (node (node (node (node (lf 1161938600137375748) (lf 131951059927056) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12282405043) (lf 131953073193006) (lf 12282405043) (lf 12282405043)) (node (lf 2040009) (lf 140746883694600) (lf 2040009) (lf 2040009)) (lf 139104664330421)) (node (node (lf 774698310208405636) (lf 100066832859176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466523) (lf 116561923440716) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 140746883760140) (lf 1925349) (lf 1925349)) (lf 2089211)) (node (node (lf 1302673) (lf 112163608428616) (lf 1302673) (lf 1302673)) (node (lf 56630687899719) (lf 85221681070094) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404873) (lf 1108015258624950294) (lf 132506789404873) (lf 132506789404873)) (lf 3326229)) (node (node (lf 127554691580068) (lf 6715425583125804515368) (lf 127554691580068) (lf 127554691580068)) (node (lf 62127843418185) (lf 138002668585016) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 9002947964452679057476) (lf 132507192090799) (lf 132507192090799)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 9150359758868735950864) (lf 4630683653) (lf 4630683653)) (node (lf 134153036538034) (lf 9298023803242437673012) (lf 134153036538034) (lf 134153036538034)) (node (lf 1827019) (lf 90163711868936) (lf 1827019) (lf 1827019)) (lf 69826975260727)) (node (node (lf 783705509597364358) (lf 1409068) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16980091061) (lf 9372026971011221946454) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 7674584203072756809742) (lf 6778560549) (lf 6778560549)) (lf 9445881521099734106334)) (node (node (lf 99517145063557) (lf 2031736) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 138004279394324) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 8781587017975575740452) (lf 7449976939) (lf 7449976939)) (lf 3227943)) (node (node (lf 11068532857727317475340) (lf 9150449844055423057960) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1080987069898621072) (lf 1130533261996294212) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129722695761) (lf 1153051260267364422) (lf 62129722695761) (lf 62129722695761)) (lf 3260777))) (node (node (node (lf 4764917767) (lf 109960827043856) (lf 4764917767) (lf 4764917767)) (node (lf 135252682399922) (lf 9150485880549023481910) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832804045) (lf 135247849521160) (lf 14832804045) (lf 14832804045)) (lf 140204310323383)) (node (node (lf 1187981) (lf 138550143057966) (lf 1187981) (lf 1187981)) (node (lf 12819292335) (lf 138001863180296) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 140751447654420) (lf 7986864231) (lf 7986864231)) (lf 9482770506747171700960)) (node (node (lf 10847144912192706764806) (lf 139654620758136) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1486246156249423882) (lf 138004682096662) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 68726792233005) (lf 9002947947960004640806) (lf 68726792233005) (lf 68726792233005)) (lf 3359035)) (node (node (lf 16040452267) (lf 9298077839840896450600) (lf 16040452267) (lf 16040452267)) (node (lf 14295916741) (lf 1130531063778312272) (lf 14295916741) (lf 14295916741)) (node (lf 141303419314385) (lf 1153056760107286632) (lf 141303419314385) (lf 141303419314385)) (lf 3162487))) (node (node (node (lf 1006739467) (lf 95668115193886) (lf 1006739467) (lf 1006739467)) (node (lf 11511308769138242404392) (lf 9298077853035035983936) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843297) (lf 1071971067906097160) (lf 1843297) (lf 1843297)) (lf 1693419988264484920)) (node (node (lf 10256777031044682629126) (lf 1490998) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 46734412161093) (lf 85221546852364) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 17180327958) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3482023)) (node (node (lf 1384489) (lf 117658348077086) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 1071971067906097208) (lf 139104127393965) (lf 139104127393965)) (lf 3162439)) (node (node (lf 16174669993) (lf 9150404810258172526636) (lf 16174669993) (lf 16174669993)) (node (lf 16711868629) (lf 1130534364192292972) (lf 16711868629) (lf 16711868629)) (lf 68727597867093) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 6641539514444890226704) (lf 1138823) (lf 1138823)) (node (lf 16308953267) (lf 9371900848231422787630) (lf 16308953267) (lf 16308953267)) (node (lf 761931) (lf 1062927584632881160) (lf 761931) (lf 761931)) (lf 9298276040563618382004)) (node (node (lf 918828891648401540) (lf 1376296) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2056347) (lf 139651667968076) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1153012773467504652) (lf 1990891) (lf 1990891)) (lf 14020088513050675216444)) (node (node (lf 1843345) (lf 138551887888456) (lf 1843345) (lf 1843345)) (node (lf 126458200129735) (lf 1130531059349127182) (lf 126458200129735) (lf 126458200129735)) (node (lf 128108608430249) (lf 8560036937906308562980) (lf 128108608430249) (lf 128108608430249)) (lf 3293463)) (node (node (lf 11745468587) (lf 9297969753449839362088) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192777) (lf 138004547862584) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 9076843027138708570180) (lf 140203773485231) (lf 140203773485231)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 9150485879449511854132) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 140748494503944) (lf 2056403) (lf 2056403)) (lf 113039213249465437307715638)) (node (node (lf 1187857) (lf 136350985551916) (lf 1187857) (lf 1187857)) (node (lf 4362592303) (lf 137998104625160) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 1044913185855307790) (lf 15638241445) (lf 15638241445)) (lf 9408965512754617893054)) (node (node (lf 125906229502117) (lf 131955623329876) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 138005084798996) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 8707908128071660404772) (lf 16040943787) (lf 16040943787)) (lf 3457321)) (node (node (lf 12684992677) (lf 7822320299542938452008) (lf 12684992677) (lf 12684992677)) (node (lf 14430150867) (lf 140750642962500) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 9076843033735778336848) (lf 141303419363561) (lf 141303419363561)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 112159850332176) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558581) (lf 136351656640566) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338135) (lf 1044942872669356040) (lf 6510338135) (lf 6510338135)) (lf 9372063017957968363702)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 127553751547912) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 936838887815544854) (lf 7986798631) (lf 7986798631)) (lf 9482770504547611443392)) (node (node (lf 127005338443943) (lf 8855193846986918133790) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 747687708499165220) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623227781164) (lf 1153049059096592422) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3408193)) (node (node (lf 12819226767) (lf 136350717116456) (lf 12819226767) (lf 12819226767)) (node (lf 1761367) (lf 1130537660848177232) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014928) (lf 1153056760375722092) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3424633))) (node (node (node (lf 13624270987) (lf 109961766567966) (lf 13624270987) (lf 13624270987)) (node (lf 417835) (lf 139650862661696) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 1062977062656868360) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16712130805)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 11953940561512800755716) (lf 936833944040112140) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731139051561) (lf 936857579513495574) (lf 57731139051561) (lf 57731139051561)) (lf 3211529)) (node (node (lf 31338833174537) (lf 139648580960286) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323533) (lf 1130531060959739942) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368015970476) (lf 1062977062656868408) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3293511)) (node (node (lf 11611218065) (lf 9298059827641410191404) (lf 11611218065) (lf 11611218065)) (node (lf 1843415) (lf 1108015258960576620) (lf 1843415) (lf 1843415)) (lf 112434528969722038816768052) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 7379454313390888255504) (lf 1089541) (lf 1089541)) (node (lf 64325255864357) (lf 7822239241346715402292) (lf 64325255864357) (lf 64325255864357)) (node (lf 680011) (lf 114354578161672) (lf 680011) (lf 680011)) (lf 2023543)) (node (node (lf 25840603766799) (lf 136350717116456) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362575917) (lf 9150666036628746534988) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 1153030365653811212) (lf 7852597349) (lf 7852597349)) (lf 9445872513900345131196)) (node (node (lf 29140078370853) (lf 131955086458956) (lf 29140078370853) (lf 29140078370853)) (node (lf 126458200121478) (lf 140754333843470) (lf 126458200121478) (lf 126458200121478)) (node (lf 132506789159081) (lf 1044925280483213348) (lf 132506789159081) (lf 132506789159081)) (lf 3490079)) (node (node (lf 15772016811) (lf 7896026211044618059816) (lf 15772016811) (lf 15772016811)) (node (lf 12396716465226405969936) (lf 17181139000) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1080995317913796782) (lf 8707800060372300988486) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3162467))) (node (node (node (lf 1006706695) (lf 7379517363785671557136) (lf 1006706695) (lf 1006706695)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 1044926379994693640) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204444672215)) (node (node (lf 44531361882121) (lf 100067235512366) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228309023) (lf 16844505096) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 1153035863346249742) (lf 16443547845) (lf 16443547845)) (lf 141304358969585)) (node (node (lf 1026915284316102788) (lf 131955757547606) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107132035271) (lf 91269867290646) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930667) (lf 1044926379994841126) (lf 68727060930667) (lf 68727060930667)) (lf 3408175)) (node (node (lf 130303739076749) (lf 9150485872852442087464) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1130531063107223622) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 1153051260938453072) (lf 17248952559) (lf 17248952559)) (lf 3285391))) (node (node (node (lf 40133315338245) (lf 131951059927056) (lf 40133315338245) (lf 40133315338245)) (node (lf 66524816023607) (lf 9150666024534118629430) (lf 66524816023607) (lf 66524816023607)) (node (lf 6376054815) (lf 140750642249736) (lf 6376054815) (lf 6376054815)) (lf 9372058511608756486326)) (node (node (lf 1243022085866012676) (lf 117659824472116) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1441187619047702584) (lf 130852286480392) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 936839987327189014) (lf 15638257863) (lf 15638257863)) (lf 3219847)) (node (node (lf 100617059360903) (lf 9297933719155262193694) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162573) (lf 1044925283906158628) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 936856480001851448) (lf 139104127639725) (lf 139104127639725)) (lf 3522881)) (node (node (lf 131403384938639) (lf 9371900844932887904296) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672326) (lf 1130533264412213352) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16443662547) (lf 3219847))) (node (node (node (lf 24740152582149) (lf 117658348077086) (lf 24740152582149) (lf 24740152582149)) (node (lf 1548459) (lf 9371909865326282195008) (lf 1548459) (lf 1548459)) (node (lf 17248821457) (lf 1099008059235991560) (lf 17248821457) (lf 17248821457)) (lf 141303956283625)) (node (node (lf 1269899) (lf 112163071557696) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 1062934733606715404) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500509225) (lf 1098987168514752534) (lf 66527500509225) (lf 66527500509225)) (lf 3195149)) (node (node (lf 57728185999397) (lf 9372026940224896368670) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132676) (lf 1130537658029604902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574827) (lf 140753863868472) (lf 69826572574827) (lf 69826572574827)) (lf 3391821)) (node (node (lf 16174817449) (lf 7379517380278345973806) (lf 16174817449) (lf 16174817449)) (node (lf 15101239497) (lf 1130537662861443182) (lf 15101239497) (lf 15101239497)) (lf 139104664576181) (lf 98965710602256))))) (node (node (node (node (node (lf 90117) (lf 1179664) (lf 90117) (lf 90117)) (node (lf 1080969475229286544) (lf 9150485876150976970798) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 2040021) (lf 140754334695542) (lf 2040021) (lf 2040021)) (lf 136905641074869)) (node (node (lf 81000834017446539126980612) (lf 94569274638376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564827) (lf 131954818023496) (lf 1564827) (lf 1564827)) (node (lf 942181) (lf 140753998102536) (lf 942181) (lf 942181)) (lf 1024123)) (node (node (lf 12819095695) (lf 136352327729216) (lf 12819095695) (lf 12819095695)) (node (lf 1026937276696404100) (lf 140747891376140) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108807751488355205487591464) (lf 1107999865461932054) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522833)) (node (node (lf 128104447402149) (lf 7379481348182792060968) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898083468) (lf 138001863180344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 1153030369411907652) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 9371702673355143708688) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460773) (lf 105565196386356) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056413) (lf 127550328324104) (lf 2056413) (lf 2056413)) (lf 69827109511223)) (node (node (lf 96217938911367) (lf 100067101294636) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953559221) (lf 139652339056726) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 891790796242731022) (lf 7315693605) (lf 7315693605)) (lf 14093884496544902398014)) (node (node (lf 10773348927599102173188) (lf 1753174) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 57729796874311) (lf 138001863180308) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150634525732254580904) (lf 1153030367264423972) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326245)) (node (node (lf 59926403915789) (lf 9371765736944066543656) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229187940496) (lf 1044942876092203076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129856946281) (lf 9076843028238220197958) (lf 62129856946281) (lf 62129856946281)) (lf 3178857))) (node (node (node (lf 2617368583) (lf 105562780467216) (lf 2617368583) (lf 2617368583)) (node (lf 135802505322663) (lf 9371810780636921724982) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369941) (lf 114354578456584) (lf 8389369941) (lf 8389369941)) (lf 140204310421719)) (node (node (lf 9731956877) (lf 117659421818926) (lf 9731956877) (lf 9731956877)) (node (lf 12953575607) (lf 10402332680) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 936856480001851412) (lf 7986815079) (lf 7986815079)) (lf 141304224751809)) (node (node (lf 10846928735012546469894) (lf 138554572243056) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 15638077641) (lf 138004279394326) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930605) (lf 8560226090190170095654) (lf 68727060930605) (lf 68727060930605)) (lf 3211577)) (node (node (lf 11142328850567594852366) (lf 7896125290236420390952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262509879364) (lf 1130538759688732742) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419347153) (lf 9076861061328427384936) (lf 141303419347153) (lf 141303419347153)) (lf 3482023))) (node (node (node (lf 9740205152082650513412) (lf 9372062961325334003728) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524816023593) (lf 9298059838636526469184) (lf 66524816023593) (lf 66524816023593)) (node (lf 14967038111) (lf 140750776483848) (lf 14967038111) (lf 14967038111)) (lf 66528306077753)) (node (node (lf 47830836371463) (lf 105565330604086) (lf 47830836371463) (lf 47830836371463)) (node (lf 1581247) (lf 17181925384) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 1107976775717404694) (lf 16577781959) (lf 16577781959)) (lf 3416479)) (node (node (lf 1035923583082487942) (lf 105563719991326) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082885) (lf 140754334023716) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 140750776483896) (lf 132507057627309) (lf 132507057627309)) (lf 3260741)) (node (node (lf 16174669997) (lf 98967589650476) (lf 16174669997) (lf 16174669997)) (node (lf 1108007568553951430) (lf 140753058881640) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9224480056519836713138) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (node (lf 12148170899) (lf 136351119769646) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867253227720) (lf 738668406630367240) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 134705544077493)) (node (node (lf 918813498284261508) (lf 105564391079976) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2056371) (lf 131955086458956) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 140746883776524) (lf 1990885) (lf 1990885)) (lf 2056435)) (node (node (lf 1581215) (lf 1638472) (lf 1581215) (lf 1581215)) (node (lf 1468220762355195910) (lf 1130511268139532302) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 132506789404841) (lf 140753863868438) (lf 132506789404841) (lf 132506789404841)) (lf 3162391)) (node (node (lf 1400875) (lf 7379508369780556333096) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 127553751547960) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 9076734940747651481668) (lf 140203907735783) (lf 140203907735783)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 95667175669776) (lf 4630814725) (lf 4630814725)) (node (lf 134152566751396) (lf 109963242962996) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056415) (lf 936838887815544840) (lf 2056415) (lf 2056415)) (lf 69826975162455)) (node (node (lf 783713206245908618) (lf 116559775957036) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091053) (lf 9372063014101892137072) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 8560027918612425900046) (lf 15906709733) (lf 15906709733)) (lf 9445881521099734106302)) (node (node (lf 125906229469349) (lf 2064508) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 129752774836244) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 9002947946860493013028) (lf 16040960235) (lf 16040960235)) (lf 3260711)) (node (node (lf 11068532865973856059404) (lf 9298023796645367906344) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8855446076609772716176) (lf 1130534361507938372) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1657386792662171728) (lf 1153052359779008582) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3309929))) (node (node (node (lf 4765048839) (lf 8855337954478412857360) (lf 4765048839) (lf 4765048839)) (node (lf 135252212596902) (lf 9298059833138968330294) (lf 135252212596902) (lf 135252212596902)) (node (lf 16980353237) (lf 17180327944) (lf 16980353237) (lf 16980353237)) (lf 140204310192311)) (node (node (lf 14026940557) (lf 139649654702126) (lf 14026940557) (lf 14026940557)) (node (lf 12819292319) (lf 138001997414408) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 1108015258624950292) (lf 7449927751) (lf 7449927751)) (lf 9482770506747171700928)) (node (node (lf 10847144912193109417990) (lf 139654889193596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15772262603) (lf 138005084798998) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630988) (lf 9076734924254977064998) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391803)) (node (node (lf 12819226791) (lf 9371864816135868874792) (lf 12819226791) (lf 12819226791)) (node (lf 14832804037) (lf 1062963871671484496) (lf 14832804037) (lf 14832804037)) (node (lf 17248952553) (lf 9076870070726705397868) (lf 17248952553) (lf 17248952553)) (lf 3252619))) (node (node (node (lf 5033287691) (lf 98966650126366) (lf 5033287691) (lf 5033287691)) (node (lf 11511308769138242388008) (lf 116561118134336) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1585320401457348688) (lf 1098992666072973320) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1693419988130267192)) (node (node (lf 10256777044239291965458) (lf 116560447045686) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 46734143692805) (lf 137998104985612) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 891820483057057814) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 31338833174565) (lf 131951999451166) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301381) (lf 1130512369261789222) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368016167116) (lf 1098992666072973368) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3211591)) (node (node (lf 16174817455) (lf 7379562415175108132908) (lf 16174817455) (lf 16174817455)) (node (lf 1761493) (lf 1130537662727225452) (lf 1761493) (lf 1761493)) (lf 68727597867061) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 86871082516496) (lf 1204359) (lf 1204359)) (node (lf 1089971177462849682) (lf 9372062977818008420398) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1007709) (lf 140747017928712) (lf 1007709) (lf 1007709)) (lf 9150688575524852891828)) (node (node (lf 1171471) (lf 116559507521576) (lf 1171471) (lf 1171471)) (node (lf 9224227824150015983770) (lf 8855392030659290234956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 133056612319460) (lf 936825693676175372) (lf 133056612319460) (lf 133056612319460)) (lf 14020088513050138345532)) (node (node (lf 1843393) (lf 139651399532616) (lf 1843393) (lf 1843393)) (node (lf 117661167575174) (lf 1062934733740933134) (lf 117661167575174) (lf 117661167575174)) (node (lf 132506789388457) (lf 8707610890496253411364) (lf 132506789388457) (lf 132506789388457)) (lf 3326231)) (node (node (lf 11611234443) (lf 7379517376979811090472) (lf 11611234443) (lf 11611234443)) (node (lf 53331750363153) (lf 138004682096696) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 1153049061109858372) (lf 140203773452463) (lf 140203773452463)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 7822230214356251344912) (lf 13221798021) (lf 13221798021)) (node (lf 31339772698647) (lf 9298059832039456702516) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 91263223513096) (lf 1728667) (lf 1728667)) (lf 140204444672243)) (node (node (lf 9346855575561) (lf 138550008840236) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362592287) (lf 85221680726024) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 140747018272782) (lf 16443613413) (lf 16443613413)) (lf 141304359002361)) (node (node (lf 125906229436549) (lf 136353669906516) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 138005219033108) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 1153049058962374692) (lf 15772246187) (lf 15772246187)) (lf 3391789)) (node (node (lf 11611185293) (lf 7896107275837910876200) (lf 11611185293) (lf 11611185293)) (node (lf 16309199059) (lf 140754334285892) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 1153049061915164752) (lf 132507192074449) (lf 132507192074449)) (lf 3244397))) (node (node (node (lf 22541129293831) (lf 8855355968876922372112) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339772813353) (lf 138550679928886) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523620447) (lf 1062957271447273480) (lf 8523620447) (lf 8523620447)) (lf 9372063017957968232630)) (node (node (lf 115460667555987) (lf 112162266251316) (lf 115460667555987) (lf 115460667555987)) (node (lf 17114325151) (lf 138004279394312) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 91263223513110) (lf 6912794663) (lf 6912794663)) (lf 9482761497348356702400)) (node (node (lf 100616656707719) (lf 9150341752166807830558) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710733) (lf 1130494776941264932) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 9076861025044543668262) (lf 139104396091627) (lf 139104396091627)) (lf 3440961)) (node (node (lf 16040452239) (lf 139649252048936) (lf 16040452239) (lf 16040452239)) (node (lf 65426781003799) (lf 1130538760359821392) (lf 65426781003799) (lf 65426781003799)) (node (lf 1990771) (lf 1153056760912593012) (lf 1990771) (lf 1990771)) (lf 3449251))) (node (node (node (lf 7453250302387237781643) (lf 112160789856286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558540946620442) (lf 9150539929242110165056) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 193520556818512) (lf 1108013059601661960) (lf 193520556818512) (lf 193520556818512)) (lf 141303956300009)) (node (node (lf 253979) (lf 138550679928886) (lf 253979) (lf 253979)) (node (lf 11953940565910847266820) (lf 1130517865075179532) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 66528037642313) (lf 1044943972181000214) (lf 66528037642313) (lf 66528037642313)) (lf 3260681)) (node (node (lf 57728185999399) (lf 9298113863140357341214) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629957) (lf 1062940781927301158) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 140753058463800) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342663)) (node (node (lf 16174653609) (lf 9150666019036560490540) (lf 16174653609) (lf 16174653609)) (node (lf 16711868617) (lf 1130538762238869612) (lf 16711868617) (lf 16711868617)) (lf 139104933028083) (lf 92368640737296)))) (node (node (node (node (lf 872488965) (lf 7527028265980833103888) (lf 872488965) (lf 872488965)) (node (lf 64325255864341) (lf 7896026217641687826484) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608356753915930) (lf 91262015422472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 69827109511283)) (node (node (lf 25840603750411) (lf 138549740404776) (lf 25840603750411) (lf 25840603750411)) (node (lf 8389140541) (lf 9372062994310682837068) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 1153035863212032012) (lf 7047258181) (lf 7047258181)) (lf 9445872513900345000124)) (node (node (lf 29140078338053) (lf 136353133035596) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 16844505108) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 1062939679261130788) (lf 136904835670185) (lf 136904835670185)) (lf 3178789)) (node (node (lf 1053937981860438154) (lf 8264961092519480180776) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 123709085556937) (lf 17181925432) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374702) (lf 8781587036667273412678) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3195235))) (node (node (node (lf 1543577607) (lf 7527091316375616405520) (lf 1543577607) (lf 1543577607)) (node (lf 93694038668630720082395158) (lf 7379562420672666271798) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 1062940778772611080) (lf 1810525) (lf 1810525)) (lf 140204444672183)) (node (node (lf 1225023080250851340) (lf 109962840309806) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8523341879) (lf 90170355646472) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 9076861011850404134926) (lf 16443547813) (lf 16443547813)) (lf 141304358969537)) (node (node (lf 1026919682362613892) (lf 136353804124246) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638012103) (lf 137999849668630) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478797) (lf 140748628885542) (lf 68726792478797) (lf 68726792478797)) (lf 3391797)) (node (node (lf 8707709974640019669132) (lf 9298059825442386935848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 1062958374113345606) (lf 16309182611) (lf 16309182611)) (node (lf 16175194321) (lf 9076870055333542608976) (lf 16175194321) (lf 16175194321)) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524279136297) (lf 9372026953419035902006) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523603999) (lf 936857579513495560) (lf 8523603999) (lf 8523603999)) (lf 2039929)) (node (node (lf 1243039678052057092) (lf 131953475846196) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1441187619047702584) (lf 138004682096648) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 1044926379994693654) (lf 15638257831) (lf 15638257831)) (lf 3227907)) (node (node (lf 127005875364007) (lf 98966650126366) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 1130531060825522212) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 1044942872669356088) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 8781505959233624260750) (lf 9150548923247225389096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 1071984265065775208) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443662515) (lf 3391869))) (node (node (node (lf 42334217707533) (lf 131951999451166) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548443) (lf 9298276011418640646208) (lf 1548443) (lf 1548443)) (node (lf 1843409) (lf 1108015258624950280) (lf 1843409) (lf 1843409)) (lf 17249018101)) (node (node (lf 1302559) (lf 1572928) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 1130533258238197772) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807751488355205487820872) (lf 1107994367903711254) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162383)) (node (node (lf 57727112224777) (lf 6641602578033813061672) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 1130538757541249062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574823) (lf 140753998102584) (lf 69826572574823) (lf 69826572574823)) (lf 3244369)) (node (node (lf 1080969475363537064) (lf 100067235512366) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 16711950549) (lf 1130538762373087342) (lf 16711950549) (lf 16711950549)) (lf 139104933028069) (lf 100065222246416))))) (node (node (node (node (node (lf 155653) (lf 116557896908816) (lf 155653) (lf 155653)) (node (lf 1466419) (lf 112161863598126) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 76969572139016) (lf 1843401) (lf 1843401)) (lf 139104664461525)) (node (node (lf 112711552835723) (lf 95668786282536) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056383) (lf 136352864600136) (lf 2056383) (lf 2056383)) (node (lf 1594336947366314084) (lf 639588116658765836) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1040507)) (node (node (lf 14966579343) (lf 138551351017536) (lf 14966579343) (lf 14966579343)) (node (lf 1026937276964839556) (lf 140746884603916) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108807751488355205353373736) (lf 140751447654422) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195157)) (node (node (lf 15637749927) (lf 95668786282536) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 138001997414456) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182190) (lf 8560226106682844512324) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 6715389541134645952528) (lf 4630618117) (lf 4630618117)) (node (lf 103366241173668) (lf 7822284277342989189172) (lf 103366241173668) (lf 103366241173668)) (node (lf 1810587) (lf 129749620015112) (lf 1810587) (lf 1810587)) (lf 66528440148023)) (node (node (lf 6420178585566483398790) (lf 105564659515436) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16980123837) (lf 139654620758136) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 936826793187524622) (lf 7852564549) (lf 7852564549)) (lf 14093884496544365527102)) (node (node (lf 99517413531813) (lf 1835104) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 138001997414420) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052579047833768) (lf 8560226089090658467876) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162407)) (node (node (lf 11068316684945203691532) (lf 7379562412976084877352) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1080978823225868432) (lf 1130531062973005892) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856946257) (lf 1153049061244076102) (lf 62129856946257) (lf 62129856946257)) (lf 3211625))) (node (node (node (lf 4764852231) (lf 7822284257551779889168) (lf 4764852231) (lf 4764852231)) (node (lf 104465887019174) (lf 7896107283534492270646) (lf 104465887019174) (lf 104465887019174)) (node (lf 8389369933) (lf 127550328602632) (lf 8389369933) (lf 8389369933)) (lf 140204310421687)) (node (node (lf 1187983) (lf 131953073193006) (lf 1187983) (lf 1187983)) (node (lf 12953575599) (lf 16844783624) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 936857579513495572) (lf 7047274567) (lf 7047274567)) (lf 141304224686305)) (node (node (lf 10847144912193109426215) (lf 139654083887216) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1044949476249747652) (lf 129752774836246) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129722466349) (lf 8707800042780114944038) (lf 62129722466349) (lf 62129722466349)) (lf 3277113)) (node (node (lf 11745452199) (lf 8855355982071061905448) (lf 11745452199) (lf 11745452199)) (node (lf 12544200348022960848916) (lf 140754334302278) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17248952557) (lf 1153052362060709992) (lf 17248952557) (lf 17248952557)) (lf 3178869))) (node (node (node (lf 9740205152083120300038) (lf 92369580261406) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11511056563710617616424) (lf 9371846814931498893376) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 17114587295) (lf 1044949469739221000) (lf 17114587295) (lf 17114587295)) (lf 1693419988264583272)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105537) (lf 698136016963354636) (lf 2105537) (lf 2105537)) (node (lf 16577781927) (lf 108856349229078) (lf 16577781927) (lf 16577781927)) (lf 3449251)) (node (node (lf 1035927981128999046) (lf 8855301933377975222302) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130306155323595) (lf 91269867438118) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 1044949469739221048) (lf 139104127590605) (lf 139104127590605)) (lf 3293509)) (node (node (lf 12953444521) (lf 9297969755648862617644) (lf 12953444521) (lf 12953444521)) (node (lf 15101255893) (lf 140754334580840) (lf 15101255893) (lf 15101255893)) (lf 2007157) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 138548129792016) (lf 1138821) (lf 1138821)) (node (lf 16308936883) (lf 139649654702126) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 78069083783176) (lf 778333) (lf 778333)) (lf 9298276040563618513108)) (node (node (lf 7527046280383705464964) (lf 109962437656616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400987) (lf 136353133035596) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 7674584201973245181964) (lf 1925351) (lf 1925351)) (lf 2056427)) (node (node (lf 1843359) (lf 131954818023496) (lf 1843359) (lf 1843359)) (node (lf 1468229558448218118) (lf 936833944174329870) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 136904835915977) (lf 747687701855387684) (lf 136904835915977) (lf 136904835915977)) (lf 3211543)) (node (node (lf 3154485291) (lf 7527082322370501181480) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192781) (lf 138004279394360) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 1153035866970128452) (lf 132507192058031) (lf 132507192058031)) (lf 3408225))) (node (node (node (lf 78582687194285503361908741) (lf 6715425569931664982032) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1098981675319574692) (lf 7896107282434980642868) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826971) (lf 1044925280483049480) (lf 1826971) (lf 1826971)) (lf 69826975031351)) (node (node (lf 783713206245908614) (lf 117659287601196) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1135012671898681516) (lf 129752774959212) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16443580645) (lf 1153012773601722382) (lf 16443580645) (lf 16443580645)) (lf 9445881521099733975230)) (node (node (lf 125905424130181) (lf 2080894) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259970569) (lf 138004547862548) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 9076734923155465437220) (lf 15906726091) (lf 15906726091)) (lf 3309863)) (node (node (lf 11068532865973856010252) (lf 7527172394363048755240) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839167571) (lf 1130537660042870852) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921232) (lf 1153056757825585222) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 9150485859658302554128) (lf 11208351879) (lf 11208351879)) (node (lf 135252682399910) (lf 9371846809433940754486) (lf 135252682399910) (lf 135252682399910)) (node (lf 16980353229) (lf 891820483057057800) (lf 16980353229) (lf 16980353229)) (lf 135805189939383)) (node (node (lf 1712273) (lf 100067638165556) (lf 1712273) (lf 1712273)) (node (lf 17114325175) (lf 114359611817992) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 140753863868436) (lf 7449927719) (lf 7449927719)) (lf 9482770506747171569856)) (node (node (lf 100617059377319) (lf 7379454321087469649950) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 138005219033110) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 1153035864956862502) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3350935)) (node (node (lf 11745419407) (lf 117659019165736) (lf 11745419407) (lf 11745419407)) (node (lf 16443416773) (lf 1130533262801600592) (lf 16443416773) (lf 16443416773)) (node (lf 16175145169) (lf 9076897092324469669996) (lf 16175145169) (lf 16175145169)) (lf 3277175))) (node (node (node (lf 9597722763) (lf 100066161770526) (lf 9597722763) (lf 9597722763)) (node (lf 516157) (lf 136352327729216) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 1107999865461932040) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303956300021)) (node (node (lf 10256777044238822162438) (lf 117659958689846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 46734412128261) (lf 1130511268005314572) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129454227529) (lf 936856480001851414) (lf 62129454227529) (lf 62129454227529)) (lf 3383707)) (node (node (lf 22542605918217) (lf 136350046027806) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 1130517866820010022) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167084) (lf 1107999865461932088) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227975)) (node (node (lf 16174669969) (lf 105564659515436) (lf 16174669969) (lf 16174669969)) (node (lf 15101255881) (lf 1108015258624950299) (lf 15101255881) (lf 15101255881)) (lf 66528305913909) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 9371657637358869921808) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 9372080992216517935150) (lf 1482805) (lf 1482805)) (node (lf 1007711) (lf 107756703088648) (lf 1007711) (lf 1007711)) (lf 9298262528114529304756)) (node (node (lf 17043571204107) (lf 117659019165736) (lf 17043571204107) (lf 17043571204107)) (node (lf 1548349) (lf 9371900864724097204300) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 140746884055052) (lf 1876069) (lf 1876069)) (lf 141304224719085)) (node (node (lf 123158188507280) (lf 1671244) (lf 123158188507280) (lf 123158188507280)) (node (lf 126457260597382) (lf 1130533258372415502) (lf 126457260597382) (lf 126457260597382)) (node (lf 136904835899561) (lf 1153012775078117412) (lf 136904835899561) (lf 136904835899561)) (lf 3359007)) (node (node (lf 15772000427) (lf 100066832859176) (lf 15772000427) (lf 15772000427)) (node (lf 62127843385361) (lf 138005084799032) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374758) (lf 9076861041537218084932) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3514795))) (node (node (node (lf 107763146522757) (lf 9150395787665754980368) (lf 107763146522757) (lf 107763146522757)) (node (lf 65424767508519) (lf 9371846808334429126708) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 891803990382395400) (lf 2056395) (lf 2056395)) (lf 136905775538359)) (node (node (lf 44531361898509) (lf 139649520484396) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523358271) (lf 137998238859272) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 8707800029585975410702) (lf 15906676933) (lf 15906676933)) (lf 141304359002353)) (node (node (lf 810742502202318980) (lf 138552693194836) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128106595147973) (lf 17181138964) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 9076861023945032040484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457325)) (node (node (lf 15906218149) (lf 8265042157312772997160) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 1130517868967493702) (lf 14295916691) (lf 14295916691)) (node (lf 16175194345) (lf 9003074071839315427408) (lf 16175194345) (lf 16175194345)) (lf 3162479))) (node (node (node (lf 40133315338247) (lf 9150503874056812068880) (lf 40133315338247) (lf 40133315338247)) (node (lf 66524279136309) (lf 8855401025763917086774) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338079) (lf 1098986069003108360) (lf 6510338079) (lf 6510338079)) (lf 9150697582724241866934)) (node (node (lf 46732801122323) (lf 1474612) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581121) (lf 129752774836232) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 882796790993436694) (lf 16040927463) (lf 16040927463)) (lf 3187075)) (node (node (lf 127005875314855) (lf 9371702681051725103134) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162629) (lf 90170355810340) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 1153052357631524902) (lf 132507057873101) (lf 132507057873101)) (lf 3473729)) (node (node (lf 96218744414351) (lf 8855392010868080934952) (lf 96218744414351) (lf 96218744414351)) (node (lf 65427317907479) (lf 140754334384208) (lf 65427317907479) (lf 65427317907479)) (lf 7986913395) (lf 3539321))) (node (node (node (lf 1155085) (lf 1294366) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 9298113881832055013440) (lf 1564861) (lf 1564861)) (node (lf 193520556802128) (lf 140753058463752) (lf 193520556802128) (lf 193520556802128)) (lf 17249018103)) (node (node (lf 1302683) (lf 139650191573046) (lf 1302683) (lf 1302683)) (node (lf 11953940565911115702276) (lf 1044920335097200652) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 66528037642281) (lf 1062958370958917654) (lf 66528037642281) (lf 66528037642281)) (lf 3293449)) (node (node (lf 57727112241161) (lf 9371909846634584522782) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 1130533259983028262) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 1108015258624950328) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244363)) (node (node (lf 16174817453) (lf 9372026947921477763116) (lf 16174817453) (lf 16174817453)) (node (lf 1761481) (lf 140753327317100) (lf 1761481) (lf 1761481)) (lf 136905641320629) (lf 94567664025616)))) (node (node (node (node (lf 1409359877) (lf 92368640737296) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 9150404814656219037748) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 107756703105032) (lf 1827037) (lf 1827037)) (lf 66528440377431)) (node (node (lf 9961376916589078724614) (lf 139649252048936) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4094074925) (lf 131955623329876) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 9076861010750892507148) (lf 7047258149) (lf 7047258149)) (lf 9445872513899808129212)) (node (node (lf 55528894341157) (lf 138552156323916) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 137999715434516) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052579048063176) (lf 140748494667812) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195173)) (node (node (lf 1417261) (lf 8855256902879259574312) (lf 1417261) (lf 1417261)) (node (lf 132505178579145) (lf 1130512371275055172) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341934) (lf 9002947965552190685254) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3228003))) (node (node (node (lf 2617319431) (lf 9150404794865009737744) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 140748628738056) (lf 6510321749) (lf 6510321749)) (lf 136905775440087)) (node (node (lf 1225023080250851336) (lf 112161863598126) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4228243487) (lf 137999715434504) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 936838887815544852) (lf 15369543845) (lf 15369543845)) (lf 141304358904033)) (node (node (lf 1026919682631049348) (lf 139652339056726) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027399365) (lf 16844783638) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478765) (lf 7674728331454972461094) (lf 68726792478765) (lf 68726792478765)) (lf 3424567)) (node (node (lf 1433647) (lf 9371846801737359360040) (lf 1433647) (lf 1433647)) (node (lf 1089988771796639890) (lf 1130533262130511942) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419347177) (lf 1153052360450097232) (lf 141303419347177) (lf 141303419347177)) (lf 3342703))) (node (node (node (lf 9740061023700435124228) (lf 138548129792016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953542185) (lf 7527172407557188288576) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321431) (lf 1044943972181000200) (lf 15101321431) (lf 15101321431)) (lf 66528440393833)) (node (node (lf 10182981059645083369476) (lf 136351522422836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 175926223028284) (lf 138005084798984) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 1062940778772611094) (lf 16577847527) (lf 16577847527)) (lf 3285391)) (node (node (lf 127005875298439) (lf 8855247890182446678046) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344237589254090412032012) (lf 1062939682415673380) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 936857579513495608) (lf 132507057823949) (lf 132507057823949)) (lf 3178821)) (node (node (lf 11745468585) (lf 9150666016837537234984) (lf 11745468585) (lf 11745468585)) (node (lf 14430134471) (lf 1130534363923857512) (lf 14430134471) (lf 14430134471)) (lf 16577880275) (lf 3416479))) (node (node (node (lf 42334217674757) (lf 136350046027806) (lf 42334217674757) (lf 42334217674757)) (node (lf 2056381) (lf 9372062987713613070400) (lf 2056381) (lf 2056381)) (node (lf 2105569) (lf 140753326931976) (lf 2105569) (lf 2105569)) (lf 16712114409)) (node (node (lf 10551816850382935736334) (lf 116561118134336) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026937276964864197) (lf 1130534357749841932) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 108807751488355205487820840) (lf 140750776483862) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211535)) (node (node (lf 57728185999369) (lf 7084324435803647606824) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707800064226900869260) (lf 140748629696550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574767) (lf 7674737355146901635140) (lf 69826572574767) (lf 69826572574767)) (lf 3391829)) (node (node (lf 1080959579624636560) (lf 9371765740242601426990) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1843413) (lf 140754334629998) (lf 1843413) (lf 1843413)) (lf 139104933028053) (lf 105562780467216))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (node (lf 3691421747) (lf 8855355985369596788782) (lf 3691421747) (lf 3691421747)) (node (lf 2040033) (lf 1062926485121237000) (lf 2040033) (lf 2040033)) (lf 139104664461493)) (node (node (lf 112711552835717) (lf 98967321215016) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466539) (lf 138551887888456) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 882782497342128140) (lf 1892581) (lf 1892581)) (lf 2072827)) (node (node (lf 999903581552459918) (lf 139650862661696) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 140754333827084) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 140753058463766) (lf 136905372803303) (lf 136905372803303)) (lf 3277077)) (node (node (lf 15637749925) (lf 9150368779262130241576) (lf 15637749925) (lf 15637749925)) (node (lf 53331750395977) (lf 114359611818040) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 8707800059272789360708) (lf 140203907735787) (lf 140203907735787)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 7084324422609508073488) (lf 2483200005) (lf 2483200005)) (node (lf 1098981675319574692) (lf 9150449850652492824628) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827027) (lf 747687700647411720) (lf 1827027) (lf 1827027)) (lf 69826975260759)) (node (node (lf 711647915559436422) (lf 109962706092076) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12685058221) (lf 9150666042126304673878) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 738668407972724750) (lf 7852564517) (lf 7852564517)) (lf 141304358953199)) (node (node (lf 125905692598437) (lf 1966192) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 138002668584980) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 8707800041680603316260) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211559)) (node (node (lf 11068532865973856059428) (lf 7822284270745919422504) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1080987069898653840) (lf 1062957274601717828) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856913489) (lf 9076861042636729712710) (lf 62129856913489) (lf 62129856913489)) (lf 3228009))) (node (node (node (lf 2617434119) (lf 7527172381168909221904) (lf 2617434119) (lf 2617434119)) (node (lf 1107989974220161190) (lf 8855337975369133785142) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 129749620293640) (lf 15101305037) (lf 15101305037)) (lf 140204310323415)) (node (node (lf 14026940559) (lf 136351119769646) (lf 14026940559) (lf 14026940559)) (node (lf 17114341567) (lf 107762541953032) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 1098992666072973332) (lf 7047274535) (lf 7047274535)) (lf 141304224686273)) (node (node (lf 10847144907794660253702) (lf 138555109113976) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5167996939) (lf 138004547862550) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429613) (lf 8781587019075087368230) (lf 68726792429613) (lf 68726792429613)) (lf 3309881)) (node (node (lf 11745452175) (lf 9150503887250951602216) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262509879316) (lf 1044949473161969744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16175177937) (lf 1153055660595642472) (lf 16175177937) (lf 16175177937)) (lf 3342709))) (node (node (node (lf 9740205152083120300036) (lf 94568603549726) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11511308765289750364200) (lf 112163071557696) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1144037465621446814) (lf 1062963868517138440) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1693419988264583224)) (node (node (lf 10256632915856606773254) (lf 112162400469046) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 137998104690700) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 114354578456598) (lf 15503777959) (lf 15503777959)) (lf 3457285)) (node (node (lf 1035927981531652230) (lf 116558836432926) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 137999849816102) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1062963868517138488) (lf 139104127590573) (lf 139104127590573)) (lf 3342661)) (node (node (lf 11745435793) (lf 8855256905078282829868) (lf 11745435793) (lf 11745435793)) (node (lf 14430150857) (lf 1071986464089030764) (lf 14430150857) (lf 14430150857)) (lf 68727329415221) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 139647641436176) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 9150539919346505515054) (lf 12282388627) (lf 12282388627)) (node (lf 761939) (lf 1044913185854963720) (lf 761939) (lf 761939)) (lf 9298276040563618513076)) (node (node (lf 918828891648401546) (lf 112161460944936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 2056363) (lf 138552156323916) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 1153011673955860492) (lf 1990887) (lf 1990887)) (lf 2072701)) (node (node (lf 1581201) (lf 136352864600136) (lf 1581201) (lf 1581201)) (node (lf 12027736550504451858438) (lf 1044920335231418382) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136904835915945) (lf 7674593222366639472676) (lf 136904835915945) (lf 136904835915945)) (lf 3277079)) (node (node (lf 3020251147) (lf 7822230227550390878248) (lf 3020251147) (lf 3020251147)) (node (lf 53331750395921) (lf 129752774836280) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735727) (lf 8707908145663846449220) (lf 140203907735727) (lf 140203907735727)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 7084360451406527102992) (lf 11074117765) (lf 11074117765)) (node (lf 134153036538020) (lf 8265042163909842763828) (lf 134153036538020) (lf 134153036538020)) (node (lf 1728715) (lf 1062939679260966920) (lf 1728715) (lf 1728715)) (lf 113038991888536552793096246)) (node (node (lf 783713206178758790) (lf 131952938975276) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362592311) (lf 85221546491912) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 936826793187803150) (lf 15638241477) (lf 15638241477)) (lf 9445881521099197104318)) (node (node (lf 99517413499013) (lf 117661971955796) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 138004682096660) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 1153035864822644772) (lf 16040943819) (lf 16040943819)) (lf 3326247)) (node (node (lf 11611234469) (lf 109962437656616) (lf 11611234469) (lf 11611234469)) (node (lf 5704933395) (lf 1130538759554515012) (lf 5704933395) (lf 5704933395)) (node (lf 16175194349) (lf 8781695128555888640080) (lf 16175194349) (lf 16175194349)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 9371846788543219826704) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220161190) (lf 131953610063926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1135030266232471756) (lf 936856480001851400) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9372063017957968363734)) (node (node (lf 1204243) (lf 105565196386356) (lf 1204243) (lf 1204243)) (node (lf 12819226783) (lf 138002668584968) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 891802890870751254) (lf 7986798663) (lf 7986798663)) (lf 9482770506746634698944)) (node (node (lf 96218610196615) (lf 92369580261406) (lf 96218610196615) (lf 96218610196615)) (node (lf 128656552321162) (lf 17181925398) (lf 128656552321162) (lf 128656552321162)) (node (lf 110016824881924623630434348) (lf 8707908129171172032550) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3375425)) (node (node (lf 16040452263) (lf 131952670539816) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 1130534362313244752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248952529) (lf 1153055660864077932) (lf 17248952529) (lf 17248952529)) (lf 3342711))) (node (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (node (lf 499755) (lf 138551351017536) (lf 499755) (lf 499755)) (node (lf 193520556818524) (lf 140751447654408) (lf 193520556818524) (lf 193520556818524)) (lf 136905775554793)) (node (node (lf 10256777044239291965446) (lf 131953610063926) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11953868503918762827780) (lf 1130512367516958732) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 66527500738633) (lf 1044942872669356054) (lf 66527500738633) (lf 66527500738633)) (lf 3178761)) (node (node (lf 57727112241189) (lf 138549069316126) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 1044926383417786406) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 140751447654456) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3260743)) (node (node (lf 12953428137) (lf 8855337969871575646252) (lf 12953428137) (lf 12953428137)) (node (lf 16711950551) (lf 1108015261108060268) (lf 16711950551) (lf 16711950551)) (lf 68727329169461) (lf 3539327)))) (node (node (node (node (lf 80273610948740) (lf 6715371526736136437776) (lf 80273610948740) (lf 80273610948740)) (node (lf 31339638464533) (lf 7379517383576880857140) (lf 31339638464533) (lf 31339638464533)) (node (lf 778267) (lf 108856348934152) (lf 778267) (lf 778267)) (lf 9298276040562678857908)) (node (node (lf 17043571204103) (lf 131952670539816) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362575925) (lf 8855401037858544992332) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 1153029266142167052) (lf 7315726437) (lf 7315726437)) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789254) (lf 140747891392526) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108474212521) (lf 936838887815708708) (lf 128108474212521) (lf 128108474212521)) (lf 3440927)) (node (node (lf 11745452171) (lf 7822239234749645635624) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 138005219033144) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017710) (lf 8560226107782356140102) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539297))) (node (node (node (lf 1105927) (lf 9297969740255699828752) (lf 1105927) (lf 1105927)) (node (lf 65424767508503) (lf 131953475846196) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 936839987327189000) (lf 1663131) (lf 1663131)) (lf 140204444672231)) (node (node (lf 44531361898505) (lf 98967723868206) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228309039) (lf 16844488712) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 8781587005880947834894) (lf 15906676901) (lf 15906676901)) (lf 141304359002305)) (node (node (lf 1026919682631073957) (lf 139652204838996) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027399367) (lf 17181925396) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 936839987327336486) (lf 1941613) (lf 1941613)) (lf 3359023)) (node (node (lf 15906218125) (lf 8855337967672552390696) (lf 15906218125) (lf 15906218125)) (node (lf 16309215443) (lf 1044943975603830854) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363537) (lf 9076861048134287851600) (lf 141303419363537) (lf 141303419363537)) (lf 3211631))) (node (node (node (lf 22541129293829) (lf 9371864802941729341456) (lf 22541129293829) (lf 22541129293829)) (node (lf 35737953558569) (lf 9298122883533751631926) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523604055) (lf 1107993268392067080) (lf 8523604055) (lf 8523604055)) (lf 9372063017957162926262)) (node (node (lf 46732801122309) (lf 116560312827956) (lf 46732801122309) (lf 46732801122309)) (node (lf 1441187619047702584) (lf 138004547862536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 891803990382395414) (lf 16577798375) (lf 16577798375)) (lf 3195139)) (node (node (lf 127004935774343) (lf 7822194193255813709854) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535388872717) (lf 137999715598372) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 891820483057057848) (lf 139104127639757) (lf 139104127639757)) (lf 3506497)) (node (node (lf 131403384971407) (lf 9298113868637915480104) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426780905495) (lf 1062977065811017832) (lf 65426780905495) (lf 65426780905495)) (lf 16577896691) (lf 3187075))) (node (node (node (lf 24740152582155) (lf 116558836432926) (lf 24740152582155) (lf 24740152582155)) (node (lf 1548467) (lf 9150548936441364922432) (lf 1548467) (lf 1548467)) (node (lf 15101305041) (lf 1071986461069115400) (lf 15101305041) (lf 15101305041)) (lf 16712130793)) (node (node (lf 1269907) (lf 109964048269376) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 1130531059214909452) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 1071965570347876374) (lf 62129453998121) (lf 62129453998121)) (lf 3326217)) (node (node (lf 31338833158153) (lf 9150666011339979096094) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886822541) (lf 1130534359494672422) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 140753461166136) (lf 1957999) (lf 1957999)) (lf 3293515)) (node (node (lf 16174653585) (lf 9150395804158429397038) (lf 16174653585) (lf 16174653585)) (node (lf 2040023) (lf 140754334613612) (lf 2040023) (lf 2040023)) (lf 139104664576213) (lf 95667175669776)))) (node (node (node (node (lf 2483101701) (lf 8855193839290336739344) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 9371765743541136310324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810643) (lf 108856348950536) (lf 1810643) (lf 1810643)) (lf 69827109511271)) (node (node (lf 9961448974183116652550) (lf 95669054717996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8389107765) (lf 136353669906516) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 747675606019391502) (lf 7852630117) (lf 7852630117)) (lf 9335178535360133824700)) (node (node (lf 10773132750418941878276) (lf 139651667968076) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 57729259987013) (lf 137999849668628) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 7674728330355460833316) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260709)) (node (node (lf 24741897609229) (lf 9150404808059149271080) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 936856485035114564) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144045712696983726) (lf 9076734941847163109446) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 9297978747454954586128) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 7896071254737473241142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 107756703383560) (lf 6510321741) (lf 6510321741)) (lf 136905775440055)) (node (node (lf 1225023080250834952) (lf 1425454) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8523341871) (lf 91269867290632) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 114354578456596) (lf 1892455) (lf 1892455)) (lf 141304358904001)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 138001863180310) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722662957) (lf 7674737338654227218470) (lf 62129722662957) (lf 62129722662957)) (lf 3522871)) (node (node (lf 61026049777679) (lf 112161460944936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1130534361642156102) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1153055658985029712) (lf 132507057856721) (lf 132507057856721)) (lf 3375473))) (node (node (node (lf 9740205138888510980100) (lf 139647641436176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524816023605) (lf 7822320312737077985344) (lf 66524816023605) (lf 66524816023605)) (node (lf 17114603743) (lf 1098987168514752520) (lf 17114603743) (lf 17114603743)) (lf 66528440393785)) (node (node (lf 30238650327059) (lf 138550545711156) (lf 30238650327059) (lf 30238650327059)) (node (lf 175926223028280) (lf 138005219033096) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911047) (lf 1071947978161569814) (lf 16040911047) (lf 16040911047)) (lf 3293443)) (node (node (lf 819750800968704134) (lf 9371756724247253647390) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 100344827885064449117683724) (lf 1130537657895387172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091597) (lf 1044943972181000248) (lf 139104396091597) (lf 139104396091597)) (lf 3195205)) (node (node (lf 12953444525) (lf 9372080988917983051816) (lf 12953444525) (lf 12953444525)) (node (lf 14967038151) (lf 1130537662458789992) (lf 14967038151) (lf 14967038151)) (lf 16577880243) (lf 3441021))) (node (node (node (lf 9887652990688889487364) (lf 138549069316126) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564851) (lf 112163608428616) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 140753461166088) (lf 843877) (lf 843877)) (lf 17249018089)) (node (node (lf 10551960982613777399830) (lf 117660629778496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 954875284611965060) (lf 1130537656284774412) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 108807456308923179341512744) (lf 1044949469739221014) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244303)) (node (node (lf 10920940896786378424328) (lf 7379472340983537303592) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8707854109071898132620) (lf 140754334040102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584177088541573222) (lf 8560181070686570725444) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3359063)) (node (node (lf 1080969475363537040) (lf 105564793733166) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 16711852233) (lf 1130538762775740532) (lf 16711852233) (lf 16711852233)) (lf 139104933028021) (lf 109960827043856))))))
set_option maxRecDepth 524288 in
private def p25744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85c24e802702451d0613387250fae1d0267cc6090d3533de23181068123119416986ae811f023c006809099cb33942374b398d12118432586ac8c0b0ac459c45f78c0a17dc2494cf5854215243494cf3853611042288ceb88e2339616e84118f261e543ab43618a56334a1afc35f08220d82671c2c70d5d33861ed8cdb8f021c5a34ec44d0d39334e343869b0d3a175c25984928db31bc436bc0090db21b5a667c6890c661ab421385e2994711c43528c9f9baa1e2a3a2c2d10749074625782fc82bf12c40c18520815b12740904055817200ec01e803f007200dc0568cf11946335c0e68cdf19e6015467b8e3d19ca057c33081d082bf00ec056803f006e00f466b80391946073466f8cf300aa33dc2708163017233c471e815f0986074667d86a719f9015601d80ad007e02e4678805501620744672874519fa11ec72247458cb600ec01f8037007a335c01c8ca3039a337c679866319f233f423d833d05ca173c3698ceb0d1e1a5467a835b0a52168c70141d1807602b401f8037007a335c01c8ca3039a337c67984c1017233c4058815f03a233f236ec2cd0d55074617285cf0401057e01d80ad007e00dc01e8cd70072328c0e68cdf19e602e4678815f00a6015405880010302333c672849d0a021e943d486d90dba1c743a2812104d206740d182d503fe171c67a40ad817200ec01e8037015a3364081c4e706320fd418a40ad807a38ec01d80370072327c0588e3f03a202b40818cd283a338fc01e8e3b007600e464f81d119a7196c01e803b006e384c66d8cd31c82198c3308ce119c60f842718e289c7f00f471d803b006e00e464f80b11c8602b40818e3e9c8b173c1d44e43807a38ec01d8039193e074471fce3f1c8300dc12684e307c20c6271fc03702be015419b831307ee292271ec5bb0b3538ee01b8e3989ce0cdc18a4e358b9a0ce42924e3387c20c5a715c4690229337e26d818502c5120e31784830a0133761e483cb08713356224837e994308241234b3985360b723a1ce2d0e851e6610d8d2a8dab06740ff46b1923601ec45843a58d121ac21cdc7b90e89057e11880b900a6015401d803d007e00e401b800107360e946788ca319d6335c0e6816702be121c24684bf09ca136c0c08cfb19e6333c672849d0cc214043d286d90e3a04840ce81a31c6633d21d2c231007600f401c8037074a33647158e14874b08c4058803b007a00e401b879919aa2ce464f8b3b06620c4c23b8315090e137c2718cdf19c60e9466e86d5015a02a4082800d00e238d236ac03d007600dc7098cdb00a601540de86d50cc2334a3ccc03b007200dc2738e150f32328271bc033002d38d618183b1876210e2719c36d0b8e15ba23bc47706d60e8a718c4b506e60bf21d2c36d0b8e0e92717c7d90e091ed63eb87b49bf70a8c08a479986620c523b2c4bd00660c0236ac4c9092e168c29485010f461b543cc87b5090a18a42c046e18f121d921cdc39b046202e401d803d007e00dc3708cf11c2a3362370c39b0462014c02a803b007a00fc01b8dfb19ae059c0af84e509c2136c0c08cfb19ee33cc66786e119c937ee118839b00a60154058803b007a00e401b8e15193e384c0558cdb021a0cdc6698313062a0e8c1f084bf06a2338c3308dfa9c5b1f6438e46e18cc21b82714c5d70ca9384e19c872389b20c52370c4c109360004709850100f61eb409086e10e4501ce07c8072888f072c0e2829287370e6c05c803b007a00e4715439b8736014c02a80b1007600f401f8039006e38a422383a5062a171c0f484e719ba0d6c4d64e299946073466b439b817200ec01e8039073638a4715cca5039a3362714c10d00a601540588447075207a44464447807600f401f80391c5a073419b8ca2873738a417380b900aa02c403a803b007200dc715844707360dec1a680a719490e6e1cd890a9c5b0cdc66b4e2b8162045270ec2210976176c30a47159c3a1c52700ce010e2938a60298e268ddb1c54376878b0819389e0f288909c4b14ac2ca4e23839a0622650c1cd19413886344816709c213943584e1f89ce0c5270ec7e90f15386e232868901ea1abc0e981069c3337fc2384e1789ce0c6270ac4e702cd384e2608dfa8e0f1c1c06e4e1181ba383e3b18e0d8f721c1a701c00109420bc4701854a8f671f2c3d94e0b8bae1832704c6870d39381e3ec875e9c0b139c0b24e038f661f2c3b0477f8fd21dfa399c7dd0e653806376878b08e137fe6ee878c8f071e543c147818dca1e0206dc7630dba1c1c06d4dfd8a6e16b2355c6890d5537ee000849b05e214046fcc75f0fb21e926fbc0f501f2029a6fac5eb053e1a423dfc7bf0b5537ce26b851c8a4f121c32845258a4a121c29347e7890e12242ca47c189ba19423dfc7e70fd21efa374c6e90f8137c6127828703b537be34382ab0ad21a7a39dc7dd0e7537b61d683c69bd70eb41ed4087810e04bc0dd4de98412379e0c882a7052537966ee8750847f081c11f4de389720c0a3f7c71b0b3b1f5c392459b8b3612342ce40ab8156004405647598fde0b64375c6eb0eb1378636a879909091cde3f487369bbf04a40c44ddd8fba1f6a6edc74f1bb31fa438a4dd78fda1c663ca87189bab1fa43f3447585ba0b863f387e90e9d0b7e22a896c84db0b8413682de88e703cc22a82b301fd103623a840d08e50a3629a828d0871) (q (ReplayFast.packedGroup 6 0x14e76780529ddf170410147698ed21f5c377803f1dd93b6e1198cd09cf73aac73d45d38fb21c1406c40538ba63b7c2e9805302d2161419d8e568b0b3aec69484db02d2058c0de8d211db63b9c26585851a4d3bae01d8cd09d7b136475e4ec981661eec65445d38ba63b2469047bb839a337a2e9ceab0ba600fc3dd80629d8b08e47468ed11d533aa43b847bb807e3b1469645858ee214a43c487bb0b0a160c35085a11a5e0b9423e86d09dab00fc03145d39dde135c2e984ab0486343c01e8ed51d5600f40314ed58dee1d343b98e5486ef0ddc18045d38ba63bba1bac37506d210e2763c4af1d8d3af60108ed48ba73aac7758d0f007a349c03186f50ba61e241188ebc9dd73bac777cd211c67135c19d8e329dd700fc7758eed9d56018a775c03f0dee3ba63a687731dcf3aec765cd290ebf132c18646ff9a4a1d7c7678ecb1dbe3b2c0b4849509b6148c68b833b0dfd3b7631984929d973b247654243830a170428f42418482090c14943f98d2a183c1fc821505aa0992765cd2108fe3b2a3afcd251dba1d7a772c74d0f9d3b8e3ec879b09090fe634a83f90c193b6e25581691db51f263eb87c89dc3136419a84af0a45392e725805e9dbb3b2476e4edf9a1e05c468b4edd8dfe345a72bce570a493b3603680c30151395e2e58d2e8dff348401f816902e2343c26d81631d7607340de8d291952132c18687690eda1f5c3e586ef0dfe027c001805e8ebf3494764875e80cf00f4032c4d11cad0006032800100cd3b1e19a851c9d3f0084179475f8ebe3a7c6874ec38a56166275ec72d1da13a7e68b8d2109a600fc75f8cd08ebf34947678d171a4a136c761875f04623af23afcd21007e3aac03086f50f121d1c37b874d0ee61bc43ec875f1d3e3b1c75584ab04ce08547668d2b043632f2766c5d71d993a7e6908e9f1a2d3b6e76d851e9d3f00fc75580610dee1d343b98e9f1caa343a74fc03f1d56018437887d90ebe136c755865b09563b6c71d8d1f05e60bc41df83511dba34b432f8d2b1a5e1a5474f856a9dbb136c76d8eab0956196c71d8d1f05e60efc6978edd1a560f0465e4edd8bae1a543064edb8b7a34ba761cd251d923b0a75cc4d11d7234b276cc149028613340de8d290b621a9c2cd4ed783320a4a76acd1f066a0c52725ce4b0ebd3b4e268823902913b2626c833b06293b0e6938d211a4a00fc75580610dea1e243968ec904623b4468784db1d86196c37b874d0ee633447468d2d1d96132c6948d2f0d4e16c42cd814d0fce147a766c613077e0f347664ed189a60522764cec30cb600fc75580610dee1d343b98cd11d1a34b476485d31a1d3b3e33f8d2e9d9b0bcc68f4ec39d8634b401f8eab00c23b1637b874d0ee63b12761cec31a1e00fc75580610dea1e243a386771d9208c468b826905aa3b2c2658d291a5e11f435385b10da13b2e7558e469d93136c75e4ec3807e3aac03086f70e9a1dcc7618ec79a5a3b167468cd09d87134c01f867700ca1bd42e9878904621cb40a44ebf8466052476187248ba7135c26986f10dee1bd475f87d90e9a1e242da879b0ee61cb46948ec50a52174c2424ec589a60524187823107a2195275fc4d30de21bdc37a87d90e9a1e243cd87730e5a0c3c0a383d1037a3afc32a4ec38fae1bbc0324ec18ee23aa40a34ebf8922174c2cc84850a5234a275ec18502c93aee0e78cde9d7319cc6974eb7842a099a75ac17d1a2d3a46748872e9d6708cc331821b0e8239e2758c00b09723abe1e683029d5b1bbc0314eab803a32f2754c7890e593a8e3b88ea309f53a9e21483789d4b125c2804ea38f121eaa750ce290f453a7e248860c9d3b086c06e4e9b8ca216442494e99898605f431782670ba63a5e10a86129c3f014470f4e958bae12e4249476f9d1a1dbc0764005807603b400280629d2708e473c4e918e9a1eb427e4e8f86360ccc280849b1a3d1dbe73a876e9d1b133c1eb830e9d1739ac01f8e898f56018c126c7890de9092e125827f04993a1e256867d0a453a16306820d0ae93a0e11a8173029239242814e818e5239fe3e586fe9cfb05c40a38e7b90c2018a73cc4c7008e052273bc0d104660524076872b1ceb1ee43874e73809e0c52117c129045708bc13b822a9c0b01447024e7187c20c424f2c33f095e14724f0c9e514520a844f049e585360a5c14c89e49cdf108c20e82cd0d5939b631d86dc8c2f00bc09a46118566115467245758c2e122c30845718aea12242b847e18d06111403d8cf50a9206ac3f087358f861cd253ac5eb0bda29d2735c4c50a0139a63b48e549ccf06340e14e65897a04f2731c06d011139862eb860e9cbf0b2412247d38e9a1eb2046c06d0119195e34486870d99194e329848f0cad1cf63e9873c9cbb01b40454e5b8766178a72cc06d014d391e01f8e469caf08d40a44e5589a60c32729c04b061d394610482929c9f138424948618b3a1bba419c861106e17a441948618bd617b44304e4d80c21c7638e8e4b8fb21bc2724c59d0f45391e18680611c8b1da43eb86ee9c870cbc1918aca9c830e5c40e4e3f972a085c5984e3d89261a2c2ee84389c770d0428e47db89aa147a1fcc3f90da51b8e3ed86e30f1a11ba3efc7df0fa3199c372c6e50fa1321e011802b190d38a63eb87689c27135428e45d98d161762701c32d103133f624d832905e117662ec843899f7) (ReplayFast.packedGroup 6 0xd22139c74b04e500b6373802c80131b6c00446df8dbe0022692c4df06211d7e022875e9a43012c7684d1f8d16396a643c04b1ca9009e0138c8699ef03d467b469d8d0e1a7267dc17919f5338e3448ce282bf136c0af40d381ee034a2f1c68b0bc51aa634486a88d5b1a2435646af8d121aba29ac68d0a691a6e343869a8d331a1c34c46978d0e1a5a083c0f5020d1a7e343869e8f7701343dd4b39859a2ce2048c6890121345e0288e149a1f11346f74cd186de0c0265ec6d10bfa1b3a384c4c70e120522654c5a309f5328e1e883129857137c18a499b859237a2397c74d0e5d1f3e0b98ca28ed3392427f474789ba14ac249471382e63aca388c1730cc20194384ce490a010f5675084fe80a7014c6158eb518563bac1ea43f989c639c21eacd17185632f400e83f90636014c1968d1f064e34843b48cd101a20f541e883e11a5a130c11b870901da1c4c388874d0f121f3c3a3862f0baa34ac25c8d2f0cf63a621eac3f90636014c61583271a42345c65e832d1a3e334465484eb062e12fc27184e71a5a092c6878189046e1c9473b8d2507a60f5420384031336265c21e846d13b70f0c3d6c78d0efb1f743be476980a6198c3308d2b1a5a3ac41f084e3062d120e010806287f330ac029876907f20f441f08d2d19a2345c33082371cae130c24146f5837e051a1fcc3f91dd630aa1fccd1707f23bb461543f998563bac37a87890e5a1bdc3a687ad0ed2014c66883f91946343c02884e713b60c5c69684c31d1d328e263858493b7328c3b443f98dea1e243a3872d0dee1d343d680530cb6198c3308d2b1a5a34bc27185d71d563b1c1188d291cf213046878051062e0ccc68f849b09fe16842d18d2709660fe24d9c75f037e3b023b4cd211a2e1da46878cd1185600fc02984c5191a1cbc3a6877306191da6615803f00a613143b48cd11d3a345c0298eb71a5a19841eb89db081226ca75bcd17185600fc75b874d0dee3bb275bc4e500a613143b987ad1d6e1d7c6948ec71d4a140c69385a11d853b1e029865b0cc634ac69785d70d4e193a74ecc2b007e014c2628e9d0ed30f443b4830e9d7302cc0304e9d985600fc74e8eec9d6f073c7654eab80a6196c33186550bae34aa74ecc2b1a2e334402984eb031200fc37b86f50e9a1e243b987ad0e8e3a3469684e51d3a39ac24a8499093634ac68f86710bae0f3432a861304623ada74ec05309d60624615803f19a21bdc3a687731d1a34b42728d170cb6198c6958d2f0bae193c3538d29185600fc37b874d0ee61d7a734c0c50155120e3d687cf0905395e3a686f70e26001270bc01d00c5328e2718ca29a4b345c0298cd119520c5c27184e71a5a092c3308237133d32a602980511d62343c7598d2a9947014418c47d780a2385a3e9cdf91cd51f1e37b87d309fd1ef63e986f68f37218402e45838b0612143db87d90f351ec60238e7680a73494767805281b30c6c18a40538f62343c68b8c2b007a34943de84ad1a56014c69687251979014e0298d2501b2136418d8e708f7b345c61580d90f8e33443d88d0f0466013c6548171007a349426c8053063614742d085b50b8234a469384cd037e14a40a4872f0e9a1ef42c1476d82e200f4268865f0ed91f1e06c805306361c8c69247b19a4a036426c805306361e6602883148e83114c65147258436197c38247078fb21ec206cc0d91d9e3492382c171046a1d0403246fb8fae1bea06ccc2b1a421c946878cd11a4a014c1908d1f1a2e05c475584d30096323439387d90e0a1c1c65e8e7701a20f441eb8d2d09ae39a43cc80d88e931cbc2f8874d0f8d1c9669284db00a60c6c0c28523095e347c1908c2a8e1f1fa43a482728e1308dc1e687071a561c242ea865f0e9a1f3c3174707877e0f3465e8d2b01a23a72029cd2500a61c1c0288d0f1856334401b8d171cae3ae4119817109b20524392872b0fae1ee4377870f00c6001401083d11a3e0cd41884e579a1e345c0b88cd10466395c26884cd1a5a34a42da8e7b1a3e008403186f50f121cb476c8d2e9cf713647634e5782e208cc73d81488e0f014c3838d24945b123428f476f8bae193a37fc6ff0ebd1d8e10d83c101b91c1e6158d2119a228b468b80371d560d0420483f50802347c72b8eab1a2e00dc26d8cbd01a21c1c69683d7046e1dba383ccbd1a2e3b2473487631a561ee410d83c10e0d3b2665e8e691a563af625283c105e539a625685d70c26183432a820905520892516ccd1185634847348d17006e3aac5168e579a1e05c40318861191928b668b84db1d0e34ac65e822b0436395c33b83f71a5a0f5c5164e6982d233446158d17006e3aac03186f50f121cb464681851a1d32361198ed080a7014c615476d80ca1754385c62f1dca1cba37fc09f1cfe1db21bbc4890b31090e3eb870a80a7349437f8d171d9e0ddc0298c8d02e2090a646ccd100a60ddc75e803b00c61bd43c4872d191a090e68784d9092a06141218ee11db5323623f8585846605221bbc5851a42014c24a8eab0cfa34ac68b849f094a349c68f834106ee32347648d0f02e239a21bbc03106ed3b6e7738d268b0b3b6c2c28ede9dcf128468f45859a423b6c01f85849db7348476d8d169cd300fc03186f70dde1d343eb87731dce39a46874edb9d5600fc029847f00c63b6c37b8ee91a1d3b6e01f80630dea1e243968edb0291))) (q (q (ReplayFast.packedGroup 6 0x14d2065c4b1027204dc00580cb1aa6136c0b1816503961c8e1048248819712c409c80331b9613346ca8003193a1c7c0418c7b01961bbc2ce8147037a06fc65d87231b6e0df405c8e3586ae031440d47238b9a057e06381fc819731ec00d806300ba0c6c19080b31b4e1c8c65d400398f63c140018019003e3bd469a400380063c142e680cb0e3e020c6e58c7b02be354c2668e350dde018c18d8edb1b4e13647398521197612c40df8d351df6051a71acdcb099a35d40418f0e82bf35d40018f050b9a1c7c0418dcb18f6136c3dd8cbb1e12018c37786f31c520e6c3af8da7067238d4702815f0a42196c1188d35095a099c10c8dcc9e13136c18d8edb0a4a057c2908da70cb634d424a84ad1c0a3734118821902461d0e3a182668e3f31ec01e80391aa61eec65d40dd8e3e0372782cdcb030a354c2668c7b007a061c69a8d750006173406580831e123bee63d801f0e5a093477cc0630636383276dcc7b1db60c840188d949c1b11ec1d440038106372c63d8db70006061c0c28d351aea354c00f84cd1df20c6c1958d95006212bc1818ccb077e342406882170b0a0374706872a9df3372c0018e7f830a354c2668c7b007a061c69a801f1aea020c78846d58daa047a394c1bd0f85000e6db8c7b0006354c3dd8cbb016e1ca463d87bb197600e426d80831b9639fc6ca802100c21bbc714875f1b4e0cec4cd4e7f806212bc1a083030806148a394cc7b06360cac1928d951b4e00c425783031dc2014477c40038106372c63d803d099a3bec65d80b7037e051c394872d1cfe093404f800300b93bee6e584cd18f600f46ba80831df63c0c7828da7066a36540108f1180c61bbc787c59d1e1316146844f05810634b46844d29837a34a2391c04f0e453c0e09f8d751a12092c77fc23313253bee63d831b06560c946ca8da7006212bc1818eff009e3be61f487dc9def12bc6ca4e5b899a00f405b8861837e018443081469337396c6e8408398f6020c4cd8dc31df23bdc64e802f1df53be6005800f001a31ec7818d9506563be42e68db69e0731ec71b8efa9df30c6c0b48c7b0642369c26c85211aea12c40bb8d349def266c6e18019001631ec7818c7b0f76337c65d81bd007201a4059805f0dde1bec04f499b9e1231ea041cdcb18f63bdc64e80831e163be469a831b02d231ec5f98bef1aea05c46a9899b02be01442e68da7064a36da77ccef918f53bfe63d8ee11c6a36541958db6810731ec00d8eff1b4e3c1465d80390166017c37886ef0df21bec7858c7b016601a401c80831a6a05b46a9805119be06f404f408389b231ec00d8169096204e40ce808306a23c346ca83571b6e0ce42e685209e1b0cd41804f0598f63c347828dc29e1b013c0b48c7b02ea354c0e68f0789ce058a77fcc7b1dfe32ec7838f0b9b863c260be8d749e0f31ec782c7bb1e07354c780c1711ae93bfe00d8efd8166391277bcc7b1dee3bee69a8ef982ee35d276dcc7b06360c941908eda9c8b00e47224ef79aea05a463d817d1b863bd60d98ee49c8b1d7c722805e87ab0f541864ef385e237e427f4ef18052085c0914585808e1612776c4bb02753bae33f8dd09dd3082416482489dcf121c18a4ee5896204e276fc49b1b2909ae10b8cfb0e8609aa76dcdb71b2a12bc668499b89b612c40b281630276266c09c4ed9897a04ea768c4bd02713b3e0d981389d970b946e84ec98b723742763c7b11a111c7e706871e9d8b0dbc1d54ec183a63b3275fc31b06660cdc6ca8db70b4e37a21c1c4c702ea051a1bec37d08420e0a3e9c49b0fa634aa0b3c1d909c2059a3f4c1d90fd1384e7098d2a9d6f0b2c12443bb8776177c06940e781a2039a75ac2e502293ace2f9849281b7036c17746e788de1b9c3c64eab84120892754c62f0ef61ea268fc2111a3d3a8e0cc84929d3b3a8c1864e9b86aa33f2282ccfd0a0a0e6274cc5b50fb53a3e1728d329d17125c2d484fa9d07137c18c4e81808e1f3a73ec0e10dad39e624c86630a0134ae0128d2a8013002404f4e5b8cfe396a696c2331a5939de26b866f0edd002673f80089ce310bc1bd45058eee1d82281c50508fe140a3e5c6610f95396e2e585249caf195432782cb1cab11940834e49869a01ca6f8c2c91be138ee1ab82f09c2b19f41e74e139bf237a26facde9093600a43d28e0705e537be262830c9bd3126c27f4d2f89be0c5a696cc871d523482695c35719f934a67608c869a4f145433b867d19f3178c2494cf58fce384a646c09f1d02051a4d9c1cf0fd313840b147e189ce0c5a3eec4d9062d1f6604d86d68f9b137474d47cb898e3a0a3e1c03d1cf91ee61938e8a8f4305c475f4711898e1c423cfc4cb13651c1601e87048f3b0a843f0428d8d1a0a323b6c2350ed91c9601e87248f2b012c7624793809632323c4c68319e91e1e3438cf88f0b12bc71d40fd81e603f2080c0f3020103fe07980fe8d471a14351475b8d0637d2348c6830d211a4e34186928d4b1a14352473f8eb61cfa381c75b0e051d363ca87928def1d3437b46db8f121b6a36fc7890dbd1dc63c48770805b1f0c01647318f861cc2380c7c30e011b9e3ee86e684e71f7413947798fba1de220dc7e908351dee3dc87cc86931f2c1a447778f961dea37cc7d90df112163d084848eeb1e7c242474b8f3a121220dc78508351b9e3c3841a86931dd41a446db8eee) (ReplayFast.packedGroup 6 0x354c0b8801d19762fbc37886ef1c5a167410081bd105d2fbe63d80391df120be0b18d5318f605c465d8039105d21862dd80028fbb332c63d8d7502c6354c0b8801d197600e400180b700ba09343d587dd0b4216d46e184c7065e13fa3eec7dd1b8631ec665801d02c6354c6ba8171197600e405b805d0dde16743788e2d040206f4417c14304663422100c20103fe061c0ce81211a691f7663d8ccb003a058c6a98d7502e232ec01c80b700ba09343d586ef0b3a1bc471684c719f60cbc1c181491a6a14040de820103fe095412c8125105d1e6619e8ec487bf12f41ef430b8b6636da182c0cb1ba107ee25e8033060906c62d88dd082c7000c63d81fb02c616d478541af8a62066a0b1c003039e13841bb8003039e13840b48163001605840b48c7b00062fcc5f78d7502ee34d409c813b036206bc1048293059a166a04ec30b1cfa02720fdc003039e138465d87991b863aec0c285b5001601440b08da70f8e1f7437886ef0de638b4714839b10c21f6c32d859b059a35d41188c7b00720924134820905aa04ec0fd8d35033a007c090847f0619218600185b506ed1f1e63d831b06423bdc29047998006138465d8c7b0f8e1f7418d83270f32369a3eecc7b0072030464e87dd1a6a007c03147dd98f606040d9802f027212f42418d948f8f000c0e784e118f632ec01c86ef1c521f1c69a818102c601446d383271bdd1f1e3788e2d06df35d40afccfb1995037624884890c25000e0018d08818f07340af40c1803600e475c4083818a0b94100405580aa0002001c36f18f6030464e801b010600ec03180dd1a6a31ec01d836f018232746e580031b86130404186f1049a381c3d580c71b6e3bec23b8d2b1b4e125424c8d951b9a00cc75f8eae818f09343d580dd1a6a1f1c2d080c68f8f0dbc6e580031b86130404184ff1bd2125424c8d951b9a0cf438fc3cd07bf00cc18140c78dde38a42ce8c7b00760dbc0608c9d0106372c0638cbb0ebe21846d38d5307be38e2063c6f11c0e031c23d80031b860ea438f833d1dbd1c7e1b78c7b0182327400d87dc81bb31ec01d836f0182327400d8dcb0006370c2608083093a11dc6db80dd1b4e1c7c27f85a11ba21f1c37886ef1c0e38a43af8cbb018e11e43eec3a707520d4419e82f11b291f1e041836f18f6030464e803b0036018a38fc03b00363a2223bc01b098202e42d387c700c103760018dc3093a0dbc63d80c1193a006c6e584c101060cdc23b80b101ba365423d83a9074616841a88ef288ef0cdc0018dc3093a31ec01d836f0182327400d8dcb0982020c03086ef049a16743d583df09fe16846e8847906de030464e80831b9631ec18a83a909ce031c6a9886119750dbe0018dc31a120dbc69a849d08ed0dbe63d8d090076030464e831b0006370c1978db7064e369c1968d9501ba006c0418bf317de1d941b1836b06de017418986ef0b3a0f7a23bc0c1193a0c6c0018dc318f60cbc6db83271b4e0cb46ca80dd0036020c01d805d18f6000c6e1832d1b2a0c9c6d3832f1b6e0c6c0608c9d0036020c5f98bef0de21bbc716859d02460f7c23b871f06de0d8c18a8487091a0c04006834e8e3f0dac1e582fd0972332c10e8dcc87bf000c6e18dcb18f6014402783de88ef31ec0018dc3064e369c18d831287bf354c77a8cba86df0f7c1ee843881bb31ec5f98bef016202cc65d804f08f60c4c23b83a307be0f741b184388183000c6e1808318f6030418d832f064e0cb46db8da71b2a00c41b7871f0eca0bfc24a84b91a6a0efc6e6801f1996342410e80d101ba048a060cc7b018200e465d803d1aa600dc067c1cd1d9903060018dc3018234d424e8e3b010631ec03186f11c5a048c6ba82171995030671d808318f6030465d803900c6030473f8cba818300bc71d87dd1b4e000c6e1808318f601b40278017019e030472c80fb1e06018c377859d04863b1c1e880e91a113c0e63d803b1a113b1e0278c7b01520c640de84e71d8d39fe63d8039005e000c6e18dcb0dde09342ce87ab1cfe354c77ac1bf07051c7e198871e9d8f0e0c6a94e7f9b96000c6e184c1010606cc0c08139092a12ec6ba85010cc6373271dccd118f51f7663d87dd19a3007466543d58982169c1ea47dd8006370c63d803f1b96130404180630dde38a4186479b98f6327400d805c8e3f00c4668467990363652253c219094d032e25686790a39000e0418dcb18f61c7c0018c9d0036032c0c28d751aa6133471d87dd197602cc0df879b028d1f7618d8e7f1b4e013c3ee83d11d8e332a73fc31b18f60c946db85cd018e383271dcdcb1cfe032a4cdc4a905e12186266801b01662182253c4a70245032e065899a867f17340668e0c8197032c69a833f063631ec0018c9d00361c7c0418dcb017201843788e0710363c446ca481b895238ea065cc7b000632740418ef5019612fc26c8da71df636dc1a1899a819712c40658db70b9a1484065833f868636da065c33f1b2a3bd406584b118f6000c64e801b0e3e020c1c280b906ae0df4030881b0de207dc703851f05e212946e886791b990cfe77a80cb0962000c64e80831b9631ec781833f1b6e02e47828f11866a369c784c4cb1df53c1629081f710310cfe2e6833f0a413c0e77a8003193a020c63d84bf09b2136c6d38d531df636dc19f8f029df7006c05c8e469deb0c6c4cd41cb8696)) (q (ReplayFast.packedGroup 6 0x147274bc35b065a0bc273fcac700662aea6c2c4551b0939f61f082488f0f112c15487868abb15542ae84928e7b1cf43a94e598ab6154c2494e3b8bf2181c2494e3988a606c464f846e9bdf123c243861283630aec0d84de5881a02ec381c7030f2d365e02d80be9b0b04040d6c71508dd06a60d6826f035131966c28c650642365a6e8c32b065231d26e6cd8d18b20cbc6c94d13985e34c40ba8d129b9712ec09e4dc38c7236de23086ac8f1310fc70c87889b4f05341254d958d7a29262c78d749463192c1244a17949228c412c8a169493097c1288a489aeb0b443574d5385c21a8a0b0c4e502c134d6220875a8f3b06343ce4d2d8232098427a8d189a130a947044cd78afa3346160845b0d49332e15089108b670e342d94cbb896e04e264ec4b7026d31ee31d86ac84e309c410f4c35887a11aa60fc137097612dc34f41b188a606c260dc4450f112fce35c858f1cd92fc62ff869a97df056472f46df8dbe1dd23c1c4570f052fb615a86a2954f0a7c2f7869093cb090c1254861824a0892417c57d0d491fae10482288fd310a41bf47dd896a0c0a3eccde50d251f3e39e87168f8f13840b047bf89ba334a3cdcdd50d49083e10783b5876a034a3ccc6eb0fa91e0e31086a28e8713d42d647398afa16ca38ec5611c1119e63a6846a8b671efc352451b85821a8c6eb81008707138c188436f8c4618b45534339888617a4348430b8cce1b943f543058c5a1a8a100c2bb0363188c351419f8f061fb20b1c4bb026d057e30c824881b312c409b4083810603640258049183503660418c35008e307a041c03b007a00fc66b407f894e08643a140019de21c7400040039aea01fc0418e3b0006057c78180d909aa080463d80630de238b42538dcd0f320c1203fc0831c76000c03f815f08fe369c78180d909aa080463d8edb06420c946ca8db70b66279433e8d751b9a129c390824d02c61e6a041c00300fe057c23f8da701b2135463d808306420c946ca8db70b663bac4f2408381b2020c69a8d75000601fc0af847f1b4e060c6a98e3b1e0608040cf86ef0b3a06c20afc0d90682057a15bc4d3028d06c63c98d0882bf036404185190a36145c18d800309aa080403f8c7b1b2a00840e981871aea34d425485990922057c3788e071c5a0bcc2538123077e3a5c6e6415f9e06067a06cc08318f6057c69a80d9007a0ada06cc15f1a6a06c46d38dc30006137c03f804f01b231ec665801d033e1bbc2ce8083030235d46a987cf1a1106c663d8cd103610ade0c08d5282cf01340b341b198f6370c193819f0dde06867148dee833f08040318c7a82bf370c100807f0126000c2bb8c7b17da2fc400f81a11b4e00fc193815f009a354c03180ad893a007c37886ef1c5a1674056812307060a740c6819e82bf370c0d08da70362327463d8201064e007c6ba80550de238b40af41b180fe3b0400141a180fe000c02787d90006137c03f804f01b231ec00f820103421c84126805483430dbc6e1405580aa018a0cfc4c7007a0e0c15b81488107080403f8093000615dc63d8bed17e2090c6a9803d036234d400f830b0f8e013c04180610de21bbc716859d0fba3b3464e83391b86131c24e80ad0706052409181a1033e0ade10382b70e710ce6001807f0f8e1f740278ecd193a0c2c63d82431aa600f410081b11a6a007c04180610de2381c23f8339066a19e46db47dd8006074c03f4083800601fc0e9800300fe1f1c3ee8db710c202c402784df063202ac2cd846305a6020c35647dd80fe013c0018c7b01721f667608c9c8f8f0c2c63d81b11a6a007c001807f0486354c01e82011d5a369c001807f0486354c26982011e1e35d239cc2730e72070a36ac45f0d590c2e03f800318f60c6c23f8da7064e0c2c6e1447f809e30aa185c00309aa31ec192830b0f8d06c60018c7b036211fc18d8c2b1b4e0c9c1928dc31b6e135425885b30a4111fe0d8800308fe369c26f8c2b07ea0c620d8c07f009e369c63d81b11b860c9c23fc00300fe090c6a98d09040234b46ba41b1800601fc1218d53009e369c684800b040212c409d82151aea1e4c119872b0736099c32d81b10fb5080603f800302d2090c1008d52848701343f442019e0231ea0b1c0b11c1901fe0b18d5318f632ec01c8ccb003a35d40b8807f016201740738d08823f00bc09c40e78dde090c2ce86f1046603440a187d901cd01fe7658ccb18f635d40b18d5302e2007465d8039040211fc36a8db7016e017437886ef1c5a16740a381bd0f3207fc0ce807f023e34d23cccec9000501fe63d8ccb003a058c6a98d7502e232ec01c80b700ba1bc437c819d03663274034807e8dab080423f8ccb18f635d40b18d5302e2007465d803910c21b5403187c30de206f437c8e2d03fe067408f8bf31a691c7e3a782dc823f085c08f46d599962184100849518f635d40b18d5302e2007465d800306361c7c6e184d517de148437886ef030e38b42ce8d35105e085c0de86d48e3f0c6c24a849b093a12646ca8d350e3e3732100cccb18f635d40b18d5302e2007465d80390fba36dc43082011b86372c02e806301660cb464e8d9508f61e626e5c1631aa608046e187dd1b6e332c4308c7b1aea007465d80390de21bbc37c8e2d0b3a33ec1c18d35037a07fc0ce8bf38366327403480b300fd08063ee8db71996218463d8d7502c6) (ReplayFast.packedGroup 6 0x9c613881a48d470b043514ac3829a397a182c45706092afe229846e88e7115407283db08e6103c0d64abb8d7e338a559c58f0d720242557cce101fd2ab612b826c93cb119416983a513ca0dca516c46f137f327c351498588ca0b4c356494f8596091240dc5ff0d311fbe14d83388f7715a434e47a185a2163c355479f8c6e3b723b4c2d308ca0244356858b1db90dce1698e54837300bc0dc813c86cf0d9c1b984388eab014419983e10fc11bf62598ebe8df7007c24e87b88df3125c654457189ca0592063c4d7018d14ae295850589be1652254c69508ef11e436444338986197428043d580960f521f4c769028d0db61198708866b17f434d428d8492345a13dc04b0f3d03c62548ef081cf126c17840c98662032206cce190d2503261b68764818f19dc29140c5805e0312057c033013500e601c8000813f0134064403982d210dc13d84250512031c07384b7013606d40178033026e0dec114809f01b202bc01c409f8b82027c33e8a2c81b30cd45688abf02e62b0a01cc437018e10940738169013600cc017837b0032002c08b89b301b203c401c8b8702fa2f1a01cc039161e05f45844039886e10941bd8039051a2bd45d1835712290a36559817d15d22e041ab849b1c9503c65598019159a39fc5578ad906ae2b442d38ac70a0903660da84b70b8203642b840e782d2039c0788ac3051a2b4425585c109b62e7c28f40f182d2039c07884330956170426d851f0cfe2e62078c16901ce05dc07884ab0b82136c28f867f16c1039e37c8abb157e05ac56140c7819a031c07a847b022a0b9457040c78b8e05a407384b7013606d4017800b026e05a40fe81bd040609ec144822908ee0cd406389b307d20b945cc43e982fa2bd45878bdb08f602cc034803907520c6c19b86ff176d0cd619a83e888ef0d0c33e852481cf05a423b834301ce1be637c817702e22d4237ccb6502da2d5223bc0f108672e2c0bd8b5481e305f407843e9971605d45b2433582fa05c45b7428d82f205f455d40f195a205dc5ac40e78b82136c29040c981f203d40e680a4818b12dc0dc8138813f1704255856e813b13742cc409b836a32ea000c001179603d4066847b022a0b945fa408186420c32000cb8f0002020457c8031013603245b98ad501e203145898039016e027c5ae801f168a2cac073805c81372e3c56a8bbb064a031458980b7013e2d7400f80f502ee391c26284cb09a62f5c5f38b73030a073c4a7898501360272064c0f701f2014400b4001813e2d745d384a9019202c456a832b01e22cac0008b8e81e3027c0788b5c81930e145d380c51626027c5ae808115f203040ce8ad5016e0cac01c80c901e305dc5c740c9895200ac7268120818b027c5ae808115f20e1407c80f5018603040ce80c9009e03140528ba7037a074c0e6802b09522f9c5b984cd15aa05b401e87ef024103260408af90186027c5ae8df715aa01345b9816d1776134c025808115f2030c56a832501ea34a405540c581022be401880f701f2013c00b40c1886e109407c808f011200c41bc409f81022be401780f903660324044408181022c4c04f80c1015e2dca04fc09f15aa0e1421b842500ea0dfc18d832b0eca2e9a060cad51a5e027c56a80b901022c4c1c28437084a01d41bf80f701f203045eb80c51c6e061c71a8ba6818b00f409f804f0f41030656a80b9003600f403086f11c0e027c1c28437084a01d41bf8d2b174e1d94056c40103f5027e56a801b0172020455680f116ba027c5eb832f02f612740608b73007a11dc05680608183020458980af839a02ba04fcb5d013e2e9c06084af15aa0e1421b842500ea0dfc216828908660c6c19283e9060207445dd828d0016136471983cd19f1030656a80b901022c4c1a080c50ffd027e56a801b01720204589832b10361d9c3dd86f716e600f40b6806081032b54646801b007202d40348385086e109403a837f171e03045f386fb013e1be437e875502fa2f5c19a8ba706ae020219ac76506360cd47228bba8eab0e1421b842500ea0dfc07b80f9137e0d5c5d387651c6e0c6c0288f0917751bf65ae817711211bee0c0818516ba1d545eb40c1971e323400d80b500d201d41f4809d02d206040c280c116ba2f5c3788e2d19f62caa04ec1cf00722b945dd8b4500be1bc43778e290df6027204fc76b0dfa00e404f81bd15ca2eec192875e991b2dcc6468d2f82e22e3a646cb73007202d40348075191a2f9c77583e9870a10dc212837f06360c94197832b17762f5c5d384af1e1a07440058d2f0b6a0fa473d4eeb80d200e45a2801b01821bc436b80d1165532360df84cd19193b7e20283f10621392e1958e4b05e12c3622d810095e3125c0ba84fe815f03e407a804d015d2b960288f068eab0cbc24e817b08ed1cd639a875495672acc57280b3016a2b32572caaf016e2bc2559cab315ca02e45864edb864a3c223d0cb73168a2eec5c78bcb09a60c943d0452189561482766c4d30f61190632082489d971acc34d4ec98be6178a06cc27b0512136c0c1851f01b217fc11447ef8fde051a763c4d50b292e7e33f8ae0958f2b1c196832f173d2b1e5668329158d3b16378805c9d8312442b940558036015275fc52b1c9d3aee29586ae867b12d419e836d06013ae60bb8062940b06fc5024989846a2622757c03f0172017a756c4ad0cfa)))) (q (q (ReplayFast.packedGroup 6 0x110421f8a6897972f2c1494f4d891e121c30647e585361f9473d4f4b89f219aa79ccddd183533e615e8d8492b30ac43028ef912b128061c9838f140126ae11485d7083233e24d4c74d08190f6622883d892fb26ac150897c934f26a44d3833913551d6615a87590f053cc62258f308073109479c80389e9305b462547d183b2092a3a9c26d0fa21d4a307c4bb0c1d3d1e25b813c9e5f35bc10b8cc89a73003479740a7801a002c0534cb188c21aba5c0cb81087132ae69c816d18892c5e58b817d1955329e6538cb102f62c5a7a2c5670bf61a6275fc2c7054a3afc25684ab0d313cee2ef8212866b180c11441ab82c6327434c418f854a0cd203bc18f00ee06aa71ec4e31c7909ce0c6829d04e51eee0498f3a8e7b0aac3dd423d840e0abc16b873d0479178615585f30d3501c60388449070217841bf4f43896e15aa333c6250ccd0056038834e8027005400980a88bc30bdc1d44369889210e41b483ce81df17841dc821281d70a5c7a1400781de001c07545fd8bfa343a3d3c7a70a990cd622583349e870ad47a0c25f05b53cfe2af86969e7b1e7c79bc44d1e6d3cee30c85771be13ce629b8d089e6f159479ac5fb0d2d154616685509d67113434e869b0aae1594759415582aa092a799c4d909253cc62fe86969cff1acc73f4f2f801602a2796c2cb19ed3cae35c8e7e83af074c0ff406f83ae01ba4f2c63b13c93ca601784b1027532ae0bb8caa9e4f16d40484b0f85722c3a792c1d306e53c8e0bd8d729db300cc76c4f21895a183a70dc2cf1c353c7e0e981069e3b01d41be4f1b88520dea78cc5ff1e213c5e35a8e129927324c62180b3195d3c5614c81a696bb16445ae4f1389c21652788c2a90451116e22d82c101fd3c3e154860908961a7a586c2c116193c362248381085e0f3a785c17318790b5e15782d69e133afc5e3c4b1178d3c1e248848d0ca91f56259856c8e7f1cfc3ea4f059aea1aac2308f0389ca1952778c5071de11f3e23083a484771f3c11d4f01896e15b276bc68d1dad2e7e3458b9e9d9700bc11543b1855217fc76541af88920ec2037c06f035d1efe226869d0aae1efa77dc5d70a4e183277cc29905b9176611484190bb21832320c2cb0c81047e20c811f0449057e6ea815e98f70b3463d4419844a12ec114435d8ef21df41ae841907852cae1048b2a9def11342af869e9deb0ad416e41a5831a0692779c355056d30e6224837887b718941d680e507b530ce1048a308db31b640314b7396e60a4a613cc33184e05e461c45558b0e1552606c0b91819302e26a8c0a9de313943404eeb8c4a3b761d68aaf88b22aba3d9c59b09d11e9e3d987a68f7f26143df80909da3136c28f427f84fe08a262dc31f18b5303e3ed851f1817135c1d24b17981630340bc8c0e96072c5c57080b316053b3e5cd8be502fa2b8a75fc51f0fb6135c3554ebd89ae194275dc3bd087138ce22c82c1060a03947194b8f857a2e3a75bc2bf0f05345669d8c3d02ee3452746c2090489375e3e381610d552e3e2be8b8f1bae334273fc63b130908b6102822c99c311941698ce09cf70a6c34845518c960e922a7c5610d82206a240c5510902153a2aac55503953936568822a9c8b0aa42ff86b310361a6c20e844d1aea163c72685ff05521acc34d841d1aea164420f881b0ace3912732c6b30c7639bc34d4e55859a18ec1244e4d845608a425b827f1d7615ba725c5ff05521acc34d841d083e206c2ad85531c8b1e7c35486810bc6365e26a849282571804095822a8ed302442c3876887170e2c6cb494f859203d44a7829303aa0dca71bc4e516c905360a6894e827f04fc04981c09c6b157c34e435f85d20d7a719cdd701fd057e0af86a29c43082c1da4e138b1e02423f4c41d0fd106563468195052504c615381310c02089a5c7c45b171d2f6e0988bda9bef16e44c24ddb85ae376c07f417f80b613e40bf4de7857a040207bc0f70416379a6f5c1071953028c6544d2f825e08aa694cd4d1a0a08cc6b74b5581320af45aa4d17809a02a267cc60d04511c7e6ec871e99c33884026837286ef121c1bb41458b3a05120a7c14f031132a60508016991b028c0a781da97eb0a1c13c82288bc708342f14be7841a17d46674b458d261f965a287e497b718041154bd78cea2d925e5c20b002d2f1e256822a96b3180434044378c922d62060c425086e03041bf4bbb9d460a4a5dbc02f1dc92e9e0178e62974701340b24b9f841a0a4a5c7c099020103f607280fc9717122c2438654970f0a4c0ca8492970317742494b7380de066a5b7c985013a02425b2c46505a60e925aec59309252d66322849296ab11640804b518b22072a5a2c6eb05b92cae1658292962700bc7674b0f81ca116407f4ac384122b0a584c4930c7e056c123463f8c6a18fc249458d84123ada2c4c5890b1a124a39cc2bf0e711d063428740895319ec25443d586460f52578c4c715e12be621e83c68dff011437f47d386461f4a57ac3291c2520be15f882e95d311446f546f989821be2219c4990865020601f808094630b34518451b88b6146a4cdc03d1de91a8e22d86a2860b0aec182481b8552206a067c04d019d0ade015899a8097012c15b4aa788862a9a56cc0291d792b560248e8c837312dc0dc4ad180663b423f0c0510fc12b360198e648e8f0b1c67187470d592b1e21f838d08e1) (q (ReplayFast.packedGroup 6 0x16743d184c70d1a1a2c3448faf1592126c27e85a1092612dc56b85a30b2a2b6a002c18705160a1412281690d161a24002863d003a2b7a31ec68b0d1218f45bd801d89c6007231ec03d06da138c5f08b4d1d021cb41268483175e18f418d83df079a1d22241c32d09050db601e868d0d161a247d78493092a12ec3848771003a2d345ff866306d91dc634586890ee11c2634586890e121dc600e8be08e131a2c344832d175e00761f08658800b061c1458285048a05a43458689003a3ebc0028b1b14ae3eac32c8fad07a22934134c327065a2e72002c0830d161a243b8800515a62b0456f8ac90466194424d865b0e1100163b8800504d11dc6345868916862d345a08b3f1f5a196432883d10cb60c3c7508e6a800b08cc00287931d022ee2002c68b0d121cac3968e75049a001403183d1004219645d742698d161a245b88b6b16f62da4328849b0042196c3dc401d8106061c1458285048a05a434484bf04d22dc45608b6b16f60c9c00e86ef049a38a43d5830f1cf20f445bc86710ca500761938063003a2c7a134c083030e05a413484dd17c22b7c5a68bc3064e3a04396824d0c7b018c00e8b3284d312fc041818705160a1412281690d1213a4134823315722d0c5a083270c7a194c4fc81a183421e8a31ecb41064e121c25f868b0d0e0f4431e830f0ed61dc470387ab1cf22d2c30683cd077e2cfc24d8e9e84d312fc0c3816902921cb43b8826907a23ecc5a087b116493ece0b4830f149a0c9c5a187b1165129360b48ab90f622ada134c169097e05242ce87a30e560e6c24381870d1a1a1c34486530cb63ecc13481bd03ba07a42b68a4d1f762b4c56d8ad7149f125c2d184fc949b12fc0b48a4d15a63a9456b4a4d890e12fc3e18a4d04cd09a634486530cb605a425f81490b3a1e8c396824d0e560e6c73a8487030e27e413485a103e6293c7dd8ad31cd60c8c27e8ac9159e125c019833d15ad3eee0b4832704ce3eac10a8acc949f05a42818ad304ce018c526c215003204f24fccab916860c9c73c8b4f0cda2d2a134c6890ca6102434486530cb61a1c4fc8a4f15b62f74193800504d2292c6a98a4c949f1a243298a4f1f762932527c57d149d27e6344865313f23eee33a8be5064e2b8a7dccbc51f6f2ecc1908ae296372b7c5e18321175d295e5608b6b06422da23cacb67167a2e143ca8b9694371a2c34484d70cee19423a4cb330e262ffa2f3cfad0bce2cec5b58b1f16f208dc1eb821b1435179e33082350bce2d2c58d8b410932086c2ea87491a41179e3308e810e561dec2f383d717821c4c59245e7846a1a1c3d88a57143618bc2f38b309f6b2e6c3308c029f6719d45e24fb18cea2f927d7c68d0d1612f42494fad898a131c5b54fab97722e941908ad29f53126c24c8bac9f4f0e342a080d89cd7126c18f8e6a9f4b131c2804fa38b4a14a40d1854c9ce3112473883ce87d3131c1f44f93856a11047c94abf887a2afa3a0c57d0e813e86150854301b130b61648c2c85af096416b4e89804205f42628e891bd13e7e1188d209a2b34540b8816b18613e760d98bb69ca7134c7294f9b843236226a9c2b508ae354c7ae4f998fc2091264fc16b186d214e22a8471193e1a8a425cf9910960e1c4294f9987260e3c54049bf88a626fa423c391072e211a7cbc0531b7e08646b74f95854a1a627c9c29b157e28b43c687971bba1bac73d865f05b51f7e3ef8e7a8fb30a6c2a187d91df13e462ff8f669f1f16ac7c6c6e90f213cf62af8f7c9e631acc79889850aae3cf27c5c2a50d8e38d20c7c6c3031d3e2616886aa9f0f04640294f8584be35ba7c1c25f1ec13e0626c83109eff327c2064f7d8d823cc23acc29704be1d627bdc55703953d061608782994f0a5c7a04c8d8d6e2ce258bcb17194d116615f8a2c87b711641ed45c3859e3232254c5c309511bee0bd86fa9e8b0aac7a240fd857203f25a8c19916a13de600f805284e30a741384d278a1e349a239c62508e5036622080d88f37114c3cd846e93fb0ad415882af13f93dde4798e3912953dd6150869092ab114c22a89549ee708241148f7184ea09227b7cc1b11493d7e2578f5e92eb114c22a845112e93db61e6822899f3026467c481588a6115440a4de78132379a7b5c0110016022207fc0ff08e13da62738492988330fc18f8c409abf356c1908d5e9ecf0aa434f46798cf21fb24dfc9bf08e11e6e3cd878a9ecb114c5f64f6388a60ad46754f61881a3d66208826c90af1104488484f871e0e4c484484d909a21547ac8856909b21344278e3910712cae07a8b2a9ebf00c41814f5d85363bd2742c4b70ae5215e42b8387109d0ee625c8e8481a70ee40694f5b8eca0bf425c822a9eb30e1c71c883a9eaf12b4258822690ab21544264f55895e0c0a53bc6230c5a29da7a9c29911613d4621f843d122d23b631188ec9e9f0aa471d869e945b114c51645d98bb23aee1058eba9d83122c7604ebb8516083475d4855870e2152688c12900692476220843f12390296006800b01492e1e1538b86934f110421e893492fb25f44d34d0d896a0bf238ac299053622ca07fc71501fd06b622a81ad01fd32ae03d8872985b10dc1d24c2988a211ba613cc2d195630a40b7817b184d32ae616817d02e6309a614cc2902ea3432616cc2d195605ac0bb8c26985b346468881711859034e10580d294d3) (ReplayFast.packedGroup 6 0x3a4c5a347138e262ddc29485a30f4e293a093c0051742049c5d6874916d2381402887e1046230ac1e883e117562ebc260872f0baa3aa23a4c4c7007a1ee45d5872f0f4616740a48231003a2cfc11c8bae8e5f293c278c13d1751049e18380050d1a10d4148842b050a108c14584bb0eda38f4093824717062da411a899f0cf62eca1eac24f060e0c6c344849707aa2e84277cfa9175212a45d943d587be0f341ea44ed849e068418d800515a62b245688ed90eca0f7c39784f1092e126427684ef15ae2b742b1860313b91cbe1278ac9097a3ebc26f8adb0856108c3468435052238f456f81a115a60c6c1ef83bf1f5e12fc0028ed9042a0f3456e865d0baa17c43e28de10a5202bc56b424f8e0a0cb4397876d06522b04345868d0926137c56d842b084610d41488e3d15be2b3c002828505162ae412782390e92265c4cec1731589265e4ce87cb8b9e2b8a397c70506520cb418d8acf090b12ec25b848709360a141458e731dce00dc0288ab915822b5c56e8ab5098e1ee456d8529037e052c56f82450039052e2ea8239090a1cbc0a5470583421c1456941a1896206823e0c5cf17c91ee6346868909be16ec2ca470586360e6e5c680050d160a14343868905162d0c3d98b71048a05c411989a3003a2f84268839b0e0a196c32f862117be266425d83eb0c191c160b88687000a26844cf8705080608544cb8eed0bde2f7a00ec68b0d1200723d9ce051cfa1f823d4c5b717891e5601d84828ee3008474d476d8d1a1a2c7b447098b2a16dc57140058302001231ec68b0d121394327460f89c60f8432745e789360cb474f43d5892e12645f58bd101922f0219ecdf91f490cc62d7870884cf285c51d8a2104aa29820d0c68d0d163cca061c02f03660236061808c827b171c38441278d1a10d4148842b08462ebc71e8b9c824b1984748806680ab3ebc2d0870900aa2dac5de803d092e168c5df84dd17861c4418d83df079a2c943928bc080ab3ebc25e868d086a0a4421584231c7a137c02a8bfb0b46000a02acfaf09be01545f48b77092e00f4388831b07be0f34597872517f1015617385a30b4e1c4c5e6833107be0f34596872517d500ce34386890cb611da002c169050a0a2c1228187000a2b145b38b8d007a131c02a8b97027a00cc5c1812509361a2c3448de90a02168432d87090f82049c5c841258f5609342414033958a061c5c6813d007a1a3421a82910856108c25e8e3d170a06847d784dd172610ac211868d086a0a4425e8e3d170a00cc5628187171a04f426381690d161a1c19e8b9504ce04940da860f1722196c752433d898e12641ea84ff1712168c19e8b9084cf2b3413e8687051619c41e689aa827b0cb41938b83170a138c7d74055800a2b145b3803d167a061c5c6816904fa0a2c749872d049a015409e831b065a2e0c56682659eda0f7a09ece17164101560c38005171a2d9c0b48b3d1d2616743d187271c0e131c56281f3036a06cc5c88aeb00aa2e0c09e831b064e0f7c5c283cd0a0a2e545c9865d149d04f624b8b67167a3a4c2ce87a30c32131c3ca84ff0a0a049e2d18b9280ab006c24b8e96800f0d6c1784005830e05a4346868b000a186431e826716e22d0c01e823509a2019c395872d1cea093402a8ba50042018c18d8fab06562f241328215073604f40938007092504f66e5813d17be121c3b683d106210e6e0058b2919461ec2132c0670e560e6c11a86870d121c14132865b05aa2f942e786ca80ab05a40c38b7100ce1cb4126872b1cea08d430c868b0d0e12f47d78007159a0854382865b0cbe2f7c1e6860c800f061c5b8803d02d21a240f981b303ba07c457b801b00aa017418d80b316221ecc055804f01f60c4c1e8800684cf001431e828b050a091433085e704ce1c243b88b3b16ea08dc24b85a30f72296418d832d16d2100c1ef477184ce1c2433084c30c7a05a401e80670e5a167412687a3149e1c1410a877109062ea23b8c70902d22b340d981f115f6015418d832f1c1a2f32133c661098618f40b485a103e6099c28184fd065e0cb419384970e261dc45d085cf17651dc64fc8acc8e272db45b48b6b01922dd2133c6610f461ea43d5859d073609340338b3b007608dc1338483042a2b345b445e7800a18f41458285048a05a438981f30bce16e65bb85b916fd179e3b88661098600f403387cb0b3a0c6c19683270f4613f424a85e713f3085438245e78d1a1a2c2f38acd0926137c5d547138ee21c244fc8497168e1c4c5ba49f98cc2130c27e87a30b3a1ee403389f916ed1ee633087b9148f00f438847b9967608dc52c8409148d1dc633084c30b421c243b88b7516762ddc24b89f90a021e8c7148ad50f7127e619387b98a0a2daa3b8c5a10e121984261803d00ca16743d1871316922d1c75283270a0a2d02384c68d0d0e1c22389c03d00ca16743d1872d049a19842618705042a1c4c388806300aa3a9424a8019027a06d40d98afa8e2719843828215007a0194396824d09060c6c19385e70a0a2eac1ef83cd165e1c4c5fc45058d1a1a2428245e78c3210ac21883e3173a0f7c1df83cd0bcd18f60c38ad315822ae426386610c7a1dc43a48adb09be2b2c1eb8a4c8ee305a4749859d0f46011c33084c70f9613f418d849b09322b2456e83cd07bd1d2634686870b42168c56b8709836a3c0231ec1691d26))) (q (q (ReplayFast.packedGroup 6 0xcc4589813a866302040198335060e03240028bc906aa0d144d6413b8942131427f87a51c0e3a6c0038af2810300fc019833501921a34345868701022f3425b856b0b4204ec5e484c51bea0efc1e08bd10c1a19ec5ea4081807e00cc19a80c9000a0f9c1ff83310a0213b41e089b10a9a02045ec454d800a1a343458687018a12dc57b84930a1215aa280c00506ae223a198c033066a0f9c1ff803f000a1314280835715ea27042d383c117f20cc45f54501807e00cc1f383ff09d60c1c064800509da0f041a289b087ff1a2c34384bb0c1a196c33d867d17ca1f4c5fb8005018a2c1a1f3c03f00660cd4064842308620f3c25d8501000a03241f3854d13a20ffc4d743e787ce26ba2a6c0050a9a2734344862113a515ce4e586211385153625d868d0d0e15340dac1b50ae515363448bd91cee000a280c3bf0d1a1a1c34484c51bea16842b58bf70cf60b9436544ef898a16a46f444ed800a2fac0628afe899f142436444798d1a1a1c09d856a861f27244e084930bd214344e342658d0e26c44dd85e9137219fc5ea4007804a001a09dc5bd17a903362de8b06810312c4002804996262bea01fc03f00662c9c0668335019200142118431079e12ec040804916510336002835506ae2cb40628ae6810319f434489ad138e272c1f389c31cee188459940498d1a1a1c262804915ce2bd42d085a90ad62cb2024c005162500fe0198335164e00fc34586870092183433d8b36809300cc593830701920014346868b04fa1a1c1458b310452133c09d802f09262adc1a28ae71db61354597403f800a09f42118687051610c425b84bb08322cb459883cf06aa27044e485ef131900ce024803f019200cc0668ae31736131473c87a31c520202066c033019a3b3a040c081176500ce024803308f20c3c32d8675175e099456f8e6b0f4638a4040430f8d0e1a242e786c884cb2e5c0be8ade809300cc0668be11f6200cc0668be1174a00fc34582850d120a2c1328487096e193c3288bd907a22d0c1228ad300922f7402fc5bb0be101260108049094a0324265830f0ed61dcc70386f705e2017c1a8835b01622bdc0d9808e84cb00cc0668be1007e2e345d285e5000a1a34345827d08460a2c2188229079e2ca410d83c1131e124c56984e502e22dc201fc033019a00fc5c68bdf17c209942768b7102e22b4a276c68709761a2c38244a98b9e13b2132c03f019a2f7c25d826517b200145d2843508462c4c57b838106b6223a132c68909522f9201fc689007e126c24b84ee807f09943d287a30f56381c714824d007e2eb456e8081898a020201fc03301921cbc2808b23159200fc70b45018976032434586870a0218341df82f30bce00a455b45018cf619c46014265898a032434586870a9a12ec39784ff0a02168432d82650c1a0efc5d98b3700520bcc3b386f715c600fc241472f8976131401980c90d161a1c3898b9717062c8433880290c1a0efc179875d1c521cbc31e8b3d07a20124187472f96ce05d4562471382fa05cc56084bb0d161a1c56f87058ce218341f5863c8a9b03245ca854d02fa2b722a6c4ff0a02168432d82651801133e4dd89b10bde262a019c4cf019a1f0401944cf8a9a00cc267870502fa1f2a382c5cf1735133e2d084cf019237a43d18e2915aa2cf406485a10b9e2b8c01f8e888a9b2ecc2e780338a9a00ca307c40904c9011658a8ba9008a126c74e45f18d1a1a2478944f18936125c2784033806603345f28bfd176604f45fb86890fce0324002860f16262c1c1ad80e70be21d72307c0050032009409c85bf83662c1a019c5bf0a9a00cc2d1813d17ed00ce06685bf0a9a001430780331d9e2772307c65b0b7e153426780c91766126c27d87a30be338a456a8b4e8b932e440be8ad68b7f03345f2854d8d121a1c1bc44ed8cf60992019c61900663ed225ec28b045111de09e8bd886f311e4134c2e50d9d0996343868908ed03361a180cc80cf05c403340cd819a17341bc847b0755093e286849281930c6c06482650eca093c25e82691f6d12f625e832506422e8225ecacf063a2b22127c31b04ca1d9412780c915962e741958bb506ff2f14134c47904d10de619a8005086a108c09e8f9d07010996064824f063609941ef833508f63ee4134c6870d1209a219ac005086a108c1bd80c506f109a633f85c90d910996064831b000a09f414582690a4a09947948f6d0192001418d82690a4a0994062824f086a108c1bc85c91f710996002843508460994568837b0b7e0e02134c0c9000a108c21882691db23852134c27d05160cd2132c4350846158c2e6837e81930324127831b000a09f41458fab04ca3b62064c24f063600141348ed907be0324134c26915960c7c56443d59c862b3c1938bb4849f13b4382824f06360cbc1ea812700aa05f40ba84bd1c3e2da225ec4bd0eda2d9a093c0af07be001476c80c984fa0a2c7b640af8cb61a2c34480af0c1e2eba057c6611705015618380050d1a10d4148842b0846049c56884bd1db23ebc3b283df033a1db471e8215097e137c1a883bf0e2601545fd83cd17f217542f887c50b3a3a4c5a440559f5e12fc25e876d060e001406484fd149e02bc02a8b9081931d941a8800515a206743d287a30e0e167406485290b461532064c005019202bc5e640c98856108c3468435052212f471e80c90006) (ReplayFast.packedGroup 6 0x940248bbf008a00945c2817d177e1ea45e280c9000a183c4db40458042011424b802501921a3434485a100be2dac7d6803d170a1c445e184dd0e52165a02ac175007a0fa2024c0070066011424b87b9066e13ac0648005050a0a2c5c9817d00921ecc1228b4916ee264c11b836c8093139c2718b77148e2fea003c033011a130402285a3092e03240028687009203147038337010205f44dd89b70b9e0154010800701ce15242df897e80ab049c02a4081808a125c064800504fa0a2c5c1800701022baa062c4c10b46125c06487a509fe2bc40be8b67066e387a024c045092e032456280490f4a13fc27d86630cc21c4c56e40499592011424b80c9000a381c0038ab100922c4a046c045004a2e7456584c10b46125c064800504fa0a2c5c2817d1bd21e94703800715de02060d9811f0c2d012619b8484808b0094022813d177901160d084770d1a1a2c344804509be124c2ca84b70b6e2fda022c0c9000a0a14145813d09e22fa4022833700922fac040800307c23e6400e40818d1226f426084330baa1e8c6f08bf70af2173c4db4049827a12a45fb4045827a172201fc795168d00ce19a8033036a2f32019c033174200945da81a11792126c064804517a200fc0248bcf01021be2024cb89004a2ed40d08bc9008a2f4401f80331742126c064868d0d12137c024808d0b42165c0d981cf15e62db419e8006811b00945da81a117922e24024804517a200fc5d080c90a061e947038ad9164d02063d28e07000e0232022c025176a06845e48ba10d1a10d434582910856108c25d876d1c7a124c25f84df179e168c5e98b6d09362e240b98125159d00ce5d08025176a06845e4849b066a0324002868700662bcc0628bcd06b6001c70387a5008a2f4425d80810eda27244c08b6d0a862bc456740459742126c0038e070f4a0d6c01f8b890df22f3c26f826500920112132c68700922722062c68d0d0e3a12022c68b0d122f540228bd307c219d432740458866175426187a3008a260429d8de0808b14f46f0403f8cc62e22019c005005e04e430b827d05161062012c033007e00940228081179102360d98af281032e24024c17d159d01160198025066a12c423c84b1004a0204019833501920014346868b179a01145e784cb0a52124c26b84db17a62db40248f9d15e50126250868906b6001c3ae8e291bc2394c2ea861d0c4e2f4433e8a9a808b009401980450b622f52022c68d09aa1a242ca40258d1a1a24012804509aa16d42ca4045804a02040248355007e00cc19a868d0d1206d40228bd916ea05d456b404980660cd40648307011901160e784e10b3d00960128045007e01242e58bfc80932b6c5ee817d17250096022803301020cd40248bdd096204ec5f484a1019200145898afd004a001c3b386f71d5e2b6a024c081008a00cc19a813b17d20d5418380c909d616a41a28a80808b00cc19a8081060e012402280c9018a04ec5ec85a7068a2a0a09dc68d0d0e3d0a022c0450066033619a81b4808b00cc19a8081060e01240648005008a121c589813b010200cc19a830701920332022c08100660cd418380c9008a03361aa808c808b02040198335060e03245ec80cd09762fac022813b95f60d5c046c34514fd01162d084cb00660cd4064802f03660234022866317210336346868b09250126346868b0962124c25880c9000a1a34345868709b601242b580c516ea321c3b58e0716262bec012835705de29fc178850d077e12943068bea818b0d542d28a8a809312c406480050d1a1a2c2d0813b06aa0d5c0248005018a0332040c033066a1a343438081174a12c41328ba90ad616f45d9426581022e940198ba10d1a1a2413285a10b4a3b1c5d5426581022e94258803317420cd406480050d1a1a2c132813b951604ec53f424f86b202d41cc41b58d1a1a1c0da4081807e2e0c0be8ac8807f00cc01f83350d1a1a1c0408ba9036b12dc0da4081806600fc5d08335019200143438081137626b42a4835912fe06cc5764081810200cc1838344810300fc06480050d1a1a2c25889af01022ebc26b8492810312c4019803f17420014346868b0102093c2d28d97175502060028033007e12c45d08335010209961ac8b1315d9093e09d824f13b904ee28484928103196c346868b0d0e1a242b9849307da133c5d9403f80660cd406480050d1a1a2c3438689007e00a404084a1027612c41328355135a27244e582f109261d7425f850d09aa135c28489c7138a169429c8bfb0c363782132c13b09620204250803f005200cc19a80c9000a099418783bf05e61d9c37b8ed5159d0c3e34586870cfa1832132c68d0d16108c3438431079e2f4413283c1061e275c2a084930a12275209dc081007e00a40198335019200142118687086204ec25d83cf066213141f38bd10782275c4e085411be90f9e74d8df909dd0cc65e48bdf06aa0f044e0413b8102128401f802900660cd406480050d1a1a2c3438689066204ec5e483551392272c17889c50a72124c3ae85a5097e16745ee8de11c9e13745b88be10c52348209dc331010200cc19a800502760d542d489c48277131404084a1007e00a4019833501920014346868b0d0e1a24589813b15e6168c1ad8007179e27244e5875d1c0e14e424987a51bc21374735861b17a50cc6040803f005200cc06480050b42)) (q (ReplayFast.packedGroup 6 0x19c5bf84db1a4e05920abcb9b0a920144032800504fa0a2c2a08227143a08dc5a740659736196c032853b1806197c2a08c0080cb196c5cd80050d1609f4343868905162f943318fb518021944243853880a315340288bc50fc20a141458e7c80a31534346868b00a22f9426d8493030a055a028cb9b000a2d8c5718177003e0c9c24e8b4f008a1bc4716850d02450136142828b00ca09140328b9b000a2d8c5718177003e1a34345842b050a01340a9805102ba056458c8107178a124c0ab8be5064e13144c1894d0132391a0abcb9b000a2d8c571817704fa0a2c25684af1eae30047db8219131501965cd800516c62b8c0bb868d0d1610ac218806500a22f145a7828f18060f8c11b83d7133229140ab8fb7064e124c2578be4851f01445e28ae3000a2d8c345868909ca194433b865b0df62f92032c06518060a3c00ec01d17890a3e5bf8b9b000a2d8c571817709a60a3c396856a851f2dfc269806518062e6c0028b6315c605dc00f86e1051e3004253871b0b3a15ae2c28b4e851f1a1c34486711df63ac429d83bf1766179c5f24065973600145b18ae302ee007c5bf803700ca1c9c71684a718021cb41268235051e0a145a7804500ba15ac5e2804f163202dc5ea87b917fa076c0df89fa8ad73ac47db454d850a0a2c1224541800a1a2c13e8687051615022a4c00516c61a2c34382150432300433e8f208a830894790453b8d161a2475e4539844a3982286c00516c6085c59b4505872e33aa281c2c70f9d14061438279044913fe03486fe89f71a1c344867f0d9513c612586a70cea1b42277c26304d913b621e846e899f1cf433d8d0e89970ad467244c38c422fb2260c3971ec112f615a8453060f110418344bb872e1032254c29b0c21128622f86a8892f1b0c39e448585861c8a23cc453105d11de1cb8435857e1d02219c453015d108e33c81b087ff1adc67143ed8d86206a1f4c4411ee90f9e0be817918610e6e16386aa87330c846d0437f86460cbc626431f98b20c7c631436d8dc61a4a1adc2b31df10d5e1ab835b1b92197c6b9435b8cba198c6bd43579af2374c3308dc6863f0c7c63a43558782332219ecf8f08190cd6160879a866337446e6430f85522fc2183c29b19c90bde5eb809085eb212c1c6884685e70c9c62742f188220b6a177c2b105b90a4612c826c84cb0b4c6e1424f9bb22c3a118c5cd075106d62f68dec83430aac2b08698827b0aac38e40ff81fe357c622413b8702171c1bd41278d8e1e1a081c2091ca903fe6208327065a355a066c2bf0f35032615a8a2c818b16ec04840c38f1a377455340af871e11c2056c4cd0b0902364d487e28103115415c80fe80c30cb462d405f84120a9c430405587820bd2024c487091a15ba022c03b003e3ae201fc06901661bfa019c3c115b2086c70840258c121faa003c2a10a8611043494005806610240038033004a001476c8435052209f421584230d0e00fc17b85d8807f001c056803384fa001c1ef83cd000a12f476c4025800e0fd41f583de800f009400380510205001e01f8025034200cc00380c9008a2e945b8802109420d5401e82f10ece1bdc024806102e22e32024c025034200cc0038385066a02dc05c8b1101862bda022c03f0066001c1c283350192001434686890b52125c0228b69098e05d401e8af100aa1e8c0de859d029201241ac8aed1626030c2438b0b1336167c5d54049846200940038385066a03240028689135a272c00e80af175e271c31683f313850116003803f0b5200cc06487711c0e1e94578804502fa2d9a022c0c9006600fc00385a90ee2381c3d28af106aa0e1419a8005138a37a426085b8807f00940d08033000e0e1419a80c90d1a1a2c01f808d17522f64010835715f601145f484df092612ec5f5804916ea05d401e80c3162a02dc03086f11c0e2b645964049811a00940228be9000a017a022c08d1752001c012804516ea01440028e0509ce2b9401f835715f600bc0d9813506320f847744045811a001c01f8ba906ae2bec01281a117b200cc0108385066a03240ba8e5b01862c5201fc007070a0cd404080250342001c1c28335009200cc010800719fa1d9c37b808d008a00fc01940458066001c1c2833502fa06d45c84025800e0e1419a8025008a06d45de4045804a2e740228bb9000e0e140198345066a03240028355135a05f45c24045804a2e740038045177a0d54019802101921284178875d0b3a12c4346868b0926135c26d8bc316d6019c5c24045804a06840038385066a04ec2de8bc4806700cc0128044806700945658007070a0cd401981b515ad02360038385019902060da8ba8809306d45ec40338066001c06480050d1a1a2c5698adb1592137c24984bb15ba01240408e8b0f4a381c56c8ab681032b4c2638ac100bf01444d940498cc62b12019c007019200142d28ad3159213040198ab115ea34ac3b0877700922ad44ce8ac1039a2b92024c5a5049d00ce0038ac906aa15dc1c283350192001414782851626030c24384bb156a2b7453f80330632014456081db140900ce1f083f315be19745464007804a001c0198ad3008b06845654033800e00cc0128045177200941bf4045800e00cc0d083370735001e0198025000e01145ce8bab0a0a16dc5d94045800e00cc022802515961a343448adb09be1c22022c0070066) (ReplayFast.packedGroup 6 0x98413847a98da6386a3d3c9e50c76369a3bac6bf14911b6e36d87748f4b24ec476893c8f47115443c479989ea0984335479582fa3c2a3bbc4551c020a3a3b6c76d06051dce0ca81070026084a3b8c29f1f4d0f1e14d83c68edb003c1de476b856a11d441747698e7a32f46874765867237fc2764761888218423aac25905e11d260f581148e8b1ad409e404f89c6013a3a0c2ab0e7a0bf468684b90d311ce62ff86e28d2f141c72c4319889617dc34b404f8632013c1b942118c7631ec21382111cde39b42c585871cb23cd4249421184223b22397c2a50d6e1a6a396c3b70bc509e62c38278809b1a9c02642698b1609a2394c2d30c961c8a1d2c3a50da51c861698cf68a1b1104286875a8e3f1794687471d8696124a389c6091a1d1c460188de28e0b1af418883830e091c2617f82fd00163b9a382c58b09411bfe31282b901ca2aba37dc2a31ca11be615485ff1cc91bc6504809912d51bbe7968e568d2735cc63a81711aa111162228d9306423692222c32d064e360a221c693088a110c54a460f8c1e21aa371c2091e211b860ec806d1a2d1b761588cea886710fc21946cb85323d8a2cfc2c7054a11342cf46af8d760e6a339c4d70ce614720aec65f02b91a360238ed284e30464138468b889a3cfa33cc2971ec518e631c8b648cd3172c79346639a26198c6a7816d18e1198e0bd816f18750a0e141842d0d5d0cc66e683311b660cb463746579a2a34ec7a48d1c878f11541e345eb856217ac3f24651872e3e8231ac4411c322a9a22fc2d108bd18be36182a51d6518a6226869e8c3b17041be4009808201a4004461589c20764761436b8c6a0844124436386020c0c1b58363079210e2307c87f154e21da2f8c25f05e108f614b823c803f1a2c00f44fb857213ea261c4530985015601480548bcf05f43ca40618652018213cc6b504f10e9616883a48bb30b0c6504025855200922e4c2c9161108f6128823c8b7f0b4478245bd8d12253a144c2891d750e2e03d838a8b731ae43b445b788c21d140cc830c8b5311842d3c2a5058e167a2d2c393072e26da2cfc6b706da0ffa2cbc6b51c6916561cb89ce8b1f0b1c35d8dc28ae7110444d42f185e211ba2b5c2d10525153622987388a930a5c282454383ae0dca2a0cb3516c2085c5cc445f88be1aba16dc4f305b50a36220828c8a773c945b245398ce208aa29ac45f1b2914366ff8c2889fb110473d44fb81ca3baa263cddd1a690b6e16d87990cd1131615085430722036224dc25104d91086210849b198a0cac660449b86420c946614421982e305418e8c1885031b4470442798aa60a04357841d0852382413c8534850309d41408e09084214d224cc4370db909a63238268874b163c1d24483909210c61c9839110b110ae07287fa87ab0e5c4b5408b871e2452008c0110016022a11fc0e504aa189415c823e878f0acc38f8de6833306647bd4379895a382a05ec70301790db602686ac86c31144276430d8c8e190c249428f88aa379a146c29b16890a2e229843d0dc62a9a142c3ad08da1eb41e3426988c21aa2126c5eb04be1f7a113c4d70bbe124a0aec4a70baa1c6c3e4862e82b31a6c20e879f0d5900f624d803d02ea120c3de8fa4824b1234104848f090e2c2202ec2ab0bc23d1470480518ab2124a026c4dd06c23822022c04f0625007e145868704fa00141128614803b007400f867502b9007e022801f003a0934343868900ca01345b6832f158101360ae867b00a2196c02e86870d12131c0ac85a109fa1e8c2ce804d172e3a045a6404d80ba3a4c59e86890d0e05642d084c700a20014145827d044e017427581250312013456e82191579093600f804500ba13ac00e80050d0e1a240c489bb137a09344da84bd05ca2692126c47d0039091e220845306d909166f28818808b0014145827d044a091400e86870d12091c0228a33146a11f41728a2f097a2882123c67b02b9091600e801f1c3e1a1c344806507a9057623e82e50cad056623e826882af07940f486ce80bb00140ab805d16ad055e002817902e62d4a02ec17902de2d9a026cadf000a2af4562828505162b04123816b1311007e00f801d0b960b9427d4045800a01145ab8b5f04362c72022ce3f04320874590401f800a2d6c5c6801d050a0a2c5698177008a06245b8805d009a007c5f08247046a265200fcb71000a2d6c00f8b8d02ee1a2c14286890516138c5a182450466194432d866d00fe2f7a02ec01d008a2dc40028189171a2d6c5698177050a0a2c5a182451dfd01160028b5b15a6007c5c681770d1a1a2c3438689168600ec02e80450de21bbc7038e2d1c5201942538bc917be055c3b68493177212fc1864157800a2d6c25c84b3174a3bcc5ec405d95a61a1c344804d00ba2e94195815880bb1db45c68b43007600145ad801f02ee0a1414584b917be129c390824d00ba055c5e480b716221d540e6828c809b1a1c3448065009905660328bc882af1a1c34480658b9e0de2028c005093a12645af404d87aa2f24569832517710076571805100ca01345f28157003a001437d8b6282af00145b1804d17ca01440328ae302ae387c37d8bc482af01346018be5173600145b18ae316fe019c3938e2d19f62cda026c051009a286c601404d80a201345cd800516c62b8c0bb801f0d1a0a2c21881570cfa3004253871b0b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x337c2bd831b0f8635320dbc0b3197236cc6de81b70b461bc20b9c3e718e9058627883f7004e11a40f781f50b360e9c3ef82c71672058432684891d3235346d98d6f02e62242326c59b013a36da30ace090d32112c6f74613883a3a9a302c4610aa1149e24585268bd30e4c4d745e78ae6179c27989ae8bcf261c3bb89528bb725c404c8a0c8ad70e5c493417580a605d4621816d1a6d05d60bb8c9e82df1a4c3ca8c4b02ea34ea0b5c05302de05e40b58d4282df35940b78d368ac70884149454d85e6223229dc45308aa2202278c2e5004d134e04c857d12e113061cb838f140d120604c896c886b0a7c4824027804e23ea1ccc33118de363428e84d9073110861c6843487e7118c38142ff9a5e1c0a065c0cb12c509962308a48810f0a9c043424390020ba43ff421790720e1c41d402790060fac01341c392ce25bc3f7896c83830abc15889fa82cf0e5c2a6402788d204540e083f702ce1e5c375878d1bba009c07a892112521fbc495826d0d0e343c30385f904b223a410482cb0c9a09220e0c469022a0fd40b383f712521e5c375802708d20e8c0e0826d04c607cc44841c1922a248448582e9071e24a42348927098209647ad88e91b1a1ca4368416782ce06ee21e8920831711347a741678316059c013840d072e24840dd8abf125906ee1538929124e078c2cb88bf12560ac40cec5e90fc9062e045840c82cf0fcc077840c827f2d742db402787ea009c401412188822412075c43d11f9009e23480270229032e04c89fe804f0fac07788fb07ee032c01384690242078c20687970dd609b409f843d02ce24cc07588d6827f10343c5873702ce032433c813e82cf25240a4c25f11c1048615586b50c2a165c59c874107461f1c6b740cb87ee009c2d080fb033a0f4423489a70aea10343c68ddd019617bc47b81210d9a36fc68583a306a2158c6668c811b9e034401d80e90e1a1c1c2408691053e233a090c3d10e4218540908149039a33820a4c149018b173c06241499a0231ac6638d9d1ad6352402d8ecc8197009c0f183f7004e269c206878d1bba1e5c375814912fe3cb404984d3081a1e5c375878d1bba269c0f980cb017a1f3c02d860513bd052609081e3103224d446f8297128e0b5c47941218c96212a077c39312150376360873c819719e425e88de80a31ae4132402787d611a41d4843107ee009c07788f700a21b443a08d8d18de0cc41908da11c3e0f8426c8ead0e49014623483a908620fdc01380ef01961cf459c8050819711a421883f7004e0ea430a872111ee03bc1558463019601442a884f10dc2090a065cd0f1bde037406582f31d2a378c29d8d3880a311a421883f7004e0ea423182d30c2a1c8447b80ef055603d40c58121032201442b54121886211a41d48d3905fe0bcc2108c0b0a3a12c40298217144503be36985750bde36fa013c469075210c41fb80fb07a2059c01386d10e8234146c68d6f199231bc0688029007603a43868e751c5e1bcc3b185e71b7e36cc6f78eac804f0fdc0b38469075210c430a80270e822ce46d08c6f1b1a0c84090402788d20ea421883f702ce1c8430a82ab08c603d40138d0f1bde032c077856b0292176c090888f0c2503be06e8def086210343cb86eb08d20ea469c85991bc61544179826e804f11a41d4843107ee059c39086150556118c07a8027032215ac0a4812100a303bc1f186430c8e3cec028800f05fe397417981bb096214720c5cd5d18860c9c1908d6503a23562090c267024105262a881d909e10486260890c804f11a41d4843107ee059c3908615081a1e5c375878b0e6e024c16982ab08c6067469c82ff1cba090c670826f01060bcc21085251816147425584b102d2125402981bb004e062c1368121042e1c6c46e88b70b3a096415881c3038213340a4461587c2211a137c26704d9090e2a88a3109e20a1c30a8243030206ea0b3c43108d20ea436985751b7e059c6b78cc9043609ba269c9a71301059e1d486d31a0a0f443908b39012224ec0b38da11a9a134c6b78cc918de1ec413346238d660992218c431072e2a0a137c8e111be3e4c46e413f8c320ad445b88dd0c463d8c466826f1e5a04fc1254981922619e4468497f93fa206449a88df194e251a3d8c05b0f6124d614d860506722a9c4fb4819926a39ec3028819141d253e2b08f7c929b0e3c3bb423d828208f22d1c5a31b7124ee048847f0e4123b63fc85ed1015223e25c82f28e4b36fc6b78d4d1b8233243928c6e90c321641c688508ad71a240c8856a909737dc5b2484796ca11fc1b9452f8a5e005240cc75b053617a416b8a188bdf20645138a7b0bde29ca40cca75145217a451247958f2a1a4a3f1c5ff1a1d1936104864d170d02f605e840c8fbf0e5c1c78a8a8fa719ec11442f398ca01841798d7c8f9f284c50887ef14291f2e1c78a908e070b3c6f54445881a1c0c05f431f888a0c7a059cc6f197202cc64d47c98afa2a2a3e3cc6f1b1a368419082668f8b186406447c184c63d623dec38f14cd140e1fa83a282c31f1c0b0850286cb0d941d347b98bda19aa3cfcf450f3d1ece3cf8f888dbf0a6467246379e5e014a08ec53f023a06a22f0c11b023a1b7a2b3c6b31e8a01742f08b5d0c6e3e22028c56700a11eb653c8a77147d1eae554836f14a9177e12085df1e0502be1478dd90f16115421f80ae84e3) (q (ReplayFast.packedGroup 6 0x22a47d0892a8153054c054430d8542023419c8930835f1a240d78643061a0d3434a860b1d96022204ec09d0a62168a36fc7bd0f5916e6312884080a301442d9c10b11f515f631088f089e31884316883c840324a410088e88983202440680070fe911de15f84790f062502028c10900a10c2e229857d0a8a16ca165c2a905950a0622685690501064e0c98e48859718243c38ef70da1014645f88d500a2200a146c45310bd017e3108a2c80a311dc252828d00a20b2c494856b1ec2098c12c889100be23a2165c2b1059624a4260808b0e3e0c2a260cf61081a098c3c58dd50f0607cc44e430b925a07cc1858263112111de14682b100a211dc49485b91ea213c42a782691246114426045b9804a022c7b0859784b223a22c1c43f123511de14682a908ee13c42cb854f9152134c3ab874d0976249a278c1bb0562127c260cce5053222a224fc453125911de15482d50c123bdc0ff4307887a24ca146c2b1051a12942288306851b0ac4028892b088224a40ce892105621c5416e87570e9a24ac2208c29033f0fac49141678c5a0c140cf8ae880a3200c14684a500a2059c45b854f0fc604c423b84c109e227f445c849f1195059e2c188d505aa11dc0b3458391aa0ac4252854f0fc604c423b894512321f7c477843f093d0a3616a828d0b4207fa0b3c16712590a361468802893f18b44df428d80a20a3445b88c5113e392c38e8409119613c450086ca851b014446a82a905620a3472586230d660ec445789230f7e10ec14c84510fbe33aa146c3f712460a3421d830f0d82249a146c45105620a3436f88ae851b114415887390e3a1024427847119d61e2c14c8dd5116a0c14451405180a20a3424f84a50ff222dc1cb82b119e6237a24fc051051a22dc15888df08821f644f1428d851a04c44958803053611042528451072e141436e8582851b168416a81fe80a31cd445b805102620a342dc88c4851b27f4464828d11950146462849f00a2100c795892308a21cfc2c1c2af1171127e46488cb056a0a3622984410fca0a347ae849f0e9e37543528f650a5213242ea85828e6b1cd43cf84a48b732f6c2dc479f88a20ac4183c30712551cd640188d50e6a249c15880510806248c228873f8e2a269c6724735925a1cfc49184530e2a0bbc3a78dd5060a3d9430c858d0e6a1104479473585621cd239fc3eb0e2a114c15889a70e6b33ac396c3930812242a23bc2d302b1059e2d0846908ee059c21d853705011c8e14c876a8e3b1b04322c44d061d08fe32486450aba1a5211dc23f0e7e199a0a0c20702822c3c072823a8d2b0df466a82f90e3917662d785c5012105e62ec869502ee05e46384695988e05ec6b845d99a3634c40be8c2e86db1094216836d05050c662af86b504f2165c18c82750b161aac26b85d08b6f1ad413c89850122137418c456584123d5c28f8ed109ae1762140c2a91f220a02026c2091e220aa4026443788ca155c2b2859b185a26145ae86951a3d04fe21b85570aca04fc18685f90e5910de2268f6716a2062c30385930b6d01367748607089a01340cc84368c970b443598f370c963acc13b872316ba066424947238d6617cc667464b891a164c3d9459b8aae159421b44358aca062a1edc18d09a61cd478a40fd87b6336c07e430b8c420c2c75b438984f21e84524841d19a509a635a82690b35068613c86b5034239bc3248434825f1acc097435f87120d7a2b3c6d71d8909fe15581590bfe09fa097c2d10ace10746ba86ad0b22192a00bc12f002d1aa61748c9685b3098c16c45598232323a24cc05318d205ec6d741a18d6a09e42a88487034110d632284371cb210d20d0c58b093104f613c813d03423d14325841d0be61aa42c58492813b02742cc84e10bb1056615386b30bfe206c7a2855902b10b2e35a81a104f2261404884dd1c7506560cb879e8263082416580f5054e0654098463f8d821e1a098c1310c7e1c8a3deca770c422902170c45115450b5e17082d68f631b0c18744b5896a12e47ca4789871e1e223cfc2c91ca101f63fd807b1145002603e800884cb1ad413247958532219a3bac6e90e851d8e1c685450e851d0623087748e530e344b546fb870e0e3c42446e18dc22472046c397011a001a379c2a10ec91b860c78f508d2701ec433469188a625c233cc97b18362642337c7f700f6227a2edc7bd1085120e2ed885e850b00a43b1414b88a20a12023c047029510c621884828c9b1f7c430464b8d661e7a2d1c2c30df50d661ac85a2894b004449142118d6a08421bcc66f06f10496164812480ab129402a41598d660562142c43d0509179e1598dda829713440a54033805200ca135c17904d5168e2518fa285c30b840d8459b8d6a09e415485511c76107c34c855b1cb20c342f1407380e6005a2bdc7cb10bd15461548e3b0d3513c621f88bc89a70ac477c44819ede241221ac2a90c0e1a62211c4530845108642c882b0afa217a0dbc43f137d06ce38a843513c100f6196803c82c311842a8864b0fa100460088802819b10fc21040278afa0332008c02703be0fd401381f5086211a41d483f702c2149427880110e7a36cc0858e6919721bc42f384f509ee1204501416183de009a008c0270216058427883f705c632c40fa87df08d20e9c0f780ab016632e46378dbd1ade06dc0d980110de2176c26985251ef2) (ReplayFast.packedGroup 6 0x248c00c82a9059e11a477b84350596157c2f285f90b1206640c5816b070a05e4490829105ce102c2848256852310f41b083ad13b5095e309834506fa041c2738ba7184d05e6228834909da224a0b5c0190abe0aa477b85f9086a16240cc818b097e11a408582cb06a202f432989230b421a3c16781bd08160f4c18d839d0a1205ac08387e90c262c4c1998053093205e458b84a30a52152c3d78e290f6a37843af85810c4e367a110c6fb109e200205ec3eb0a223d441fa80bd02e303bc42640bd821614441fa855d01a60fcc04783eb1eb600d409980190a063d441678cf7081a1e5c37585630442172405e828d0ffa09b41488257056a23d205ec40d0f2e1bac05e81708b93031c29184db0b961c920b8cd59197e310c1368d6b0782016c52f40bd8126073405e817102fa350a2b1c2a90d0e0b3c07a81c7052515762dd83d28a0711a428145118552006477b82cf01ea1a1c67b81c7052608840e687350b960fd40b58c270b7505ae1548ef70e6a1a1c08582cf01ea10341a481cd038e158c0b543d3881a0d263cb86eb01f722244458883113a0aec77c4019821611a43688019124603a407d81c98ca611a432683a71b820cdc3eb86be81f70aa4226869b0bf210d434e8557092605443298687059e03d423480fb066e10c42888ddf0312088414981970392071c04484e9020e0ccc78d43378ca637046a68d6f046a0d2207dc5f9086a155c249815105521a1c16780f5075214440c4822105260cdc0e484e881d3042c1014019821611a436880fb042a0f4423180d30e0600641fa83a9086233246828c6f01a200ec07485d30e190d262be88f483971e6c51687bb1b0904962c48209024a17242ae8ea3039501ae079846f0f163764160879b145a2c3422d85290992189c1e9874b0dce01ac1a4481f872e217240ece33120d206649b8e3311d51dd63ba87908f4711443d1481785a22d740e48b9e902727d44f38e3913e51f964bc89611c7225da21ac487091210d22dfc1cf0b7d026e04d8139090e3d3a1d9c44905f61f641e783b30ab90b8622982e08fb30bec7658f0c8b0f18042c347d18d66206a2c3c58716ba02423e7c5f504461f3a01fcc4b1966358c01f8c948cdb37246d283d71a0d00fe01f8d768b2b39042ca881e8b0f18042fa866d0b0d1f3e70e8bba8b17162c3c6479d934a26ec4dc87ef13611cb60b78ee50cad1ca66e086bf9a0a0f5c6d045118a22145c24946ab86c22482349c817060a208a2f4c2cf01ea3b5c71d82288b7717a440e458b9bba162c7ba88a3116238e445a458b9eee251a2c3cb5d16c907660ec8e3717450c3644d8899061a220a210c0b3084113fe0a88dde890b07340b744219b4232e464d84ff1b790b7e4a2839710bd09a624584870cb108061638be70d5e161c2c585b516b2124a0cec6b70f0d027616386890546113435b836d1a1202742cd839a8183248c0ce80c10402043c02888bf05be09a2185ce39107d09a6087801108420fdc134843f110221f422c8e390c3212144364201917e030421f8201129a0c2c0ce45af9bba1302185c10f100508060ce80c1117e0144087801106160804210c7f110ce1e7443f430b90ce220443d82bf0615080600886b706a2023c2348729074e326c34987f08183067408780c0835f247c48d8e3911cd030621088bf0d5606740608915035e100c22a88031bce1c643f6892d0d46080430c8484835f3e2c4d381af10061cb43bb41af9f1600443e740c1858e163c2308abb0d7e09a42c3858b0b7616bc356891508c2004406081af0f9f269c22a8cf9090720343e788048843067408786ab117e108424183eb1ea1120e42887df0eed10860ce86ab00a222fc24183eb03761082241c483117d1f3e3fa86f31015167e40687a11285120e230859f07d6269c401856b0eed040615e84550202361438c843d0fda24dc66b893088430af467c8d850906108419a47c782de2192046c87b011a1fc22cbc02710f50b7e21f894d1005067635588fb117e165c0ce82df087e1f1a0cec19d12291f2e41386f3108906760ce89228e7f0e4c3bb419d87ee23ec0ce8597117e1f2c16f83eb057a115439f47cb88d209a416581bb19f2200c0fb87c788aa11bc3cb86eb09a622a23dfc2990c211a465368a6f14d61bcc4f6419d80a225a42cb8051117e0fdc0ce42df83ee12920cec87907d606720e1c44110fd0676348886f038607dc158873f0f5a0ac44b3896f033a0b7a0e1c01112b21d446ee81c28d23258c2af8f0f0f6609a43df869103ee0ac43ca47bf8562004444084530f2b1e5467247b3887a21da2cbc59712451eb6220843d12e5165e1fb85968f430e5c3bb45978b2e248a3c4c4a91255165e35588fb0b2e249a36dc43d1261165e45f84551252165c1f589208b2f10f427680270f2e24b43758c330b2e09b2355c05110e91666436887304b20e347b0429188e233ac3cb82990dd620a4148882487ab0f54409453d888211543c482c101e61a0c1d68247145a361437385470a7a189c31580950db50b3616685990d551e7e21e88c08f0710441ad408181ca02023b9c299087a184239ac2a91c6912a622084a88e3f11343d846958c4218b450e416b8b9e172c0b5460b81ea1dcc5b745a391be228432888da8a630e5c51b43b990620e4c515434d845600d41e683b88673013c7418b6482a7))) (q (q (ReplayFast.packedGroup 6 0x248c00c801f123a11a4204840308de0e8c7ad878b1baa02240458dbf1b1a33241e0815081170064234815680e7042c02a822f01a6248c00f801908d21b34039406f803e0064085808b07ee248c17086030bca247423484090cf619f423783a31eb61e2c3c683311baa0224037408b8032042c23486cd00aa007c0478065124601ce0f481c880cb0fac1fa80d31eb6344202ac065003e01541fb82e10216248c2018019123a11a4204846f07463d6c5fa878b0f2e0d246ea86eb01120b2c04580730cfe36fc1aa8d8c81170b3c1898e050622137c05181da811315ec4278305042d01ce179808880cb007c02a83f705c2042c20180190c02179448e8469081219ec33e846f07460bf4198878d0f2e0d246ee86eb11ee13f45568a4a80ab015400c810b08d21b3400f891d0456080c04583a300e6019409980d2811724741fa840112460b840cc846f04ae06a2039c469074615740b88d6f18de17240be8db280ab006408584690d9a007c167805500ca33dc1f58f4d00e6022a032c9230ca606bc0b5405588d20e141d1840d07a60fd420082571245007e00f8065045e02f41a8801908d21024201812b0606055c0f48431075236fc6b78cc91a0a363406880551c1e0a12032c0bd003e0fdc07d822b027209a47728b5919762b4400c810b059e01940678613174e041a07dc0bd0806007c1fb80190216002c765822b15a20b844d3846f069211a420480cf01f6080c118861c81f71a042b8816e819f11a436780650b8a0df2044c8e5060a2ab4532406f9bba01bc27e88f680df252c4f886cb14c5007e05e801f07ee248c00c80cf07ee11a4204867d003a02240a7806e8113180c16780f5044638741498ed7032e07a40e3808907521f543f48106819f0fdc491800b00df11a4204867b0ce20c4c0f4843107521ca200fc10b003202f430189a707ee248c170801f0c0204e433d867d0ce211bc1a4872d1c0a19b41f38d7b19d20f5c6b1401f817a1804301801f00160fdc170810b124600644d382cf01ea102433d867d0ce211bc189866d019e0c7c07d8035044638743e78293027601bc0ea84e882770b3c09d810681f71e5c375802f01f623dc1f3826c827710a420e813b0405033e568834907ce312c0bd8d1c817b02f400c810b08d21b34067822f01a6248c32982e103061004115818706ae062c0b281e9086211c20c1c65308d21b3449189a705c211bc3c58dd502f20d5c115840b0a320d0c0c1833705be15ac18584c30f95034e06983f2831711044a341658f1603be6ea8178819f03bc00c80bd019e042c49185e5031610342c5878b1baa1104090894b0986251a077c019017a033c17085e5134e162c23740cf859e118c67b80d307d60fcc77d8f4d02520fd473983e3083e10bc1db860d096612e45e38381019e062205ec0ef02ca0e1405e8019021608ac568828d1c42112473883cf1d96109c381428d95a20b84329892308d21b344d3846f0f1637540bc8357176e3bbc1be40ef82ca00641f583f501de0a342414165817a006408584690d9a05941f5892307d6194c2248e211c9a03a40b583cf084e1c0c2e387d882cb02f400c810b08d21b344d3816512460b84238878b1baa05e43298469081605ac1a1835682f3252418288f082cb006405e810b059e33dc06983f3014611a436683f5081a08ac5688133069205940b782310b92080a0b2ce0502ca136c2728357063e243a05ec0bd02f2062e20080ef100505e605e85e50032042c23486cd134e3d34199892305c211bc0bc878b0f1e1e5c6ea86e50dd6062a199c2cf19ee01ce5d183f500e616ea05ec0bd021600642f28e2107d60ccc4918653089211a43668401079a10340b5833d00163dac381842902750cf623486cd0626173418f88570b150cce49184690d9a03a20d4c573069211c2074c65308d210041d4816a817b006408584690d9a3bec07480bd124611a40b5839d081505ae19b8dc11c0a1afa05ec0191e9a042c23486cd059e33dc045cba307ea0f4c039ce8702dd006615480190412397c0ad85e88033006404580bd011e07a42ff822f1e32082c381841d1f220124712807282a311447a884710f1637544758305126d01ce2ff822f1e3204ac143820b0ade170c654852d00e502f600c85ff05523bdc05e8409086102f600c8403055200642ff86290aae10d42268ef70c8a022c117846908120ea43ee840d0f1a1ccc29b822f059e19fc3e9822b050e08341058117092632a438181510852076c1bd85770a5601d419e82f3035227ba045c0190806042c1fb8923017a3d44045816b0af6176c15a8409145a18b410b416b88063d44491845108e21e2c6ea86930bfe080c360881b1e32154c2ad820d0926141c778816e811702f4045816a859711447a884710f161e5c6ea86eb11d60c144ec8aad120d05ae05e80190bfe196c23480e90c7e1b04187881b1e3210242a98e310ab608341d184931b1a141c7788db31a9a00f463740bd821600642ff82a91dee080a00cc01903d205ac05e81af8116200a0ccc92308a23d442378199071e06ba05ec16b017a042c4918019081a0d2412b87870b8a3c3a12bc7970dd61e2c6ea8f5104ae0c1447184ef0d9627a212bc94909de241a0ccc78b1baa1ff44078305098620f20c5c18b129213bc471825b0ccd062e18288e3098623c20b5c10b017a) (ReplayFast.packedGroup 6 0x7b44d3809f018e033c15081eb0c221ff2067c80d021e1efc48240c7934e115423787970dd61e346ee809f018e1304087835b1209031e4d3845508de1e346ee809f0542001c260810f0c22240205ec10f03ca001204fc8a9010611544d3846f0f2e1bac1ad809f03d623ea04fc08308aa026e2b58153124d020e00c887480e7103423783970db501be019826304b6238a031c4411165017e22a8482807f114458780e50e2e179c3c084731ea500e615c80e50dfe103c0d6402f889a0122014c02902e6312a014c0291e463472014c17707ce34ca002c02f003211a40028eb50f0d00162348019022a00bc002806f037a00a401f80390a4a2f1c1a1833b06360fd476887db05ca195c3968bb712ea029c210892105be0f542b5843d09da0b04403878b00be03ba01cc06f08d2006408a802900720b9405e403987ea0c6c0378005005e11a400c8115005200fc1548687037a119c172803902de12142238e05039e018c04783a70c9a1082031c20b041a0ef41548687089a1a74144836706ca0d1201fc2c505521adc0638f0902dd00a600280190052255444984ed0f16375444c888903622272014c46900320454162802f0552001403786b7018e3c242ca802907ea04fc1d58f5b066234a44c94029805e11a400c8115007e102c4498029112900fe35b82c507361ab42c98591083a1542014c31b00de00bc35b8595058a3c24154836d000a031c30c8b8b1e0e205c1ff841d0e5e334c68485e5097e138c024808306a20a4401482e706e20d12014c40d0f161dfc00c81bd075a052c14883d9005200fc053809b00e61d743b3859d0dee051c0318c3c80e70adc0738d32807f00fc03987c3192232b477e8d5480e731fc61e827b182500be002806f08d201cc364802f07d6248c20083eb086203a2017c469003201bc03986c9013e00bc1fa8525017b0ea42188db318de05f46b7402f803201bc0028073013e269c23486c90ca6102c4ba846f0f1a02f45e3851f06860d04768848d1e9a1cb432b856d0e4a00bc1be87df0b5d02f63298923013e11a4364816f1c0a19b44d3897508de1e346ee878b1baa3764329892308d21b240bc835709ea179440987e51eea2c3c529409f934e2554237878d1bba0c343f9407380e60b1423480191bf60014037809f1e1202f4063c1cf038a16fc1418b9e813f11a400c8eb4800b01bc00c8469041200141548eab023e2b4410482a90d0e1b8c2fc8419059204547748e5f0aca13945dd8425085a027c2d382e50ede2c0c5708bb117c600e41fa8e02800b00642348209059237ec7748e5f0fd63aac20c89ab0bae139400283eb177604543b7842d16ba0b94671407581f20652039c46900320452037c01908d21d2200fca690bb611bc179878d14c627ac79c8a5c8033042400c801f06e501962fa8586803f006400f81d305ed007e00c8373003e08240e68e5e803f11a40858019003e015423282cf06e601940378073045e175c32a8c0b09fd01ce02a8b8b06e632a41dd8b5d012207a4369406f87d6034c094822f06f2388a032c4690216006400f805506e6028c0498465059e0764037822b0bae019419c8b8b0caa382c5ae8c0b1c420f3420080910406309c65480350b9e16ec03a82f3048901961b981d908d201541fa83eb0c8e0f847438e0b184e12e403280c5075101be234810b0032007c02a8465059e01cc5c5806f0cd2303a037c10b00e600641b980a306722b445d38469003e031c70980cf0802173c2e2837d01161e5c375806f12061c5416e82af11e101be03785bb0a99033e20580c50689031e234810b0032007c1b981d90da602f60b7889080e72b4400c84690216007c02a83f501a60fac321864707c204cc5ae84931d46148c04886d30b9e1554032808b0f2e1bac0378903155a23c2037c07300dd022e110840c80e703fc17982630bb501be3cb86eb09de23da032c5bb081a0bcc3c68ddd0f39015623283a51309007e00c8689021603d41548f17003e01bc02a822504561404106860716ba2d942ef8f070406089c0c4405580320dcc344806500a901be10485bc80cb0aa405180a1059e03d409481c71795015608580191e2e080a019c88904b2222a00fcf17027e023c03282028033006400f8209029a015420189a71cbe19043eb82e1059e0dac2c686190216102433885390cee19d423787eb15a21e3414a831f1bba00cc03784b7039e17441c288f712261b2c453406f934e11a40928589074623dc2e880c90a6e110c4a540558032042c23486cd003e082472f815b0b1a18640a680f5037a01543f5822b04fa2b4403782e10fae193c24584910272003476580730a3e031c18d84010686269c237878b1baa17041be844f069e2e0408285b5084215ec7b285da80e7007c00c810b08d21b3402a8209029a08ac72f815b0b1a2b44037864f091604e4765800d0bba1fac13e82cf011601cc1d983cf08020e8c760841d1e3e1742039c7d708d21b3418f864f0922122c170861901ea06f44d3840b08de0d143c5878d073a37546ee844f069e2e0408280bd039e00fc03982630d2102f64d3897d01922272045c01f02160824044c14d040501ce4a48f65120501be1048e5f059e073467b403388d210c41d48d6f1b1a34146648dbf01a200ca02ac2091cbe056c2c685d7039a1bba00fc06f00e6015411780d305c2)) (q (ReplayFast.packedGroup 6 0x15ac7b080cf82c201aa064c25f1eb1030606085b2818f0abc28240c192460d843cb86eb0f1a377404180c100a22a9c14b849b04da0bbc45c825f119239fc46340c192460d843cb86eb013a126c041826d04be24a43d388e8813b001446a40839242042c47d8005087a235414b849f099624b2035c25104be23c2031c81f128500e6316857c804b018c61a401981ca059a004c545071a1dd42354005842a001402880190012009421d80390762100c3d64039804a10f421d80090032085400280c108a2014445f81c30f620c3c360803910de2204391887a8073100c4ab4025842a009401c8009000a03042288051013900960878215000a00640128051058e01ac35d8039001221fc04681f90402040c6eb86770f8d01ae35d82c717ce0ec472587d1083a07f40958746804b085400280c108a211bc3c68ddd0f16375401280390012014445f888108b20c1430c887f07d221b42f28f72804b002410a8019000a014445f88810b2e009422c40398012085401c40258c32034a004c0090032009420189a6804b01ac01288a9042a001445f82bd0032030422881ad08de03943cb81030dd6031a035c215004a00640878005117e030467c8103000d00964548009042a001445f80c1004a1144237878d0f2e377437584d3120a241c24086830542091c2a3806a804b001401282c30412085445f80c108a233e4237878b02be043c4074025842a001445f82bd018233e40d680e5021e1fea004c019042a00140608451117e0024041843b087a0c3c1d886c10192033c01280eb126e1c8c36d40cf8032085400280c108062062064c8ab116a009471988a28107002400c8215000a22fc15e80c107a2020c31f8e4b01a61ce430c88191dba032407288e2810722a40048019042a00140608083117d027e549882f1529020e15e8451035a11bc07287970dd6134c48088e3004e1be44834009821e006438f86e10bfe0aa410a8005117e03043f58008803308540028051003221d2031cf8d0b5900e6002805110cd006601c8441003224aa01cc215000a0304228846f0f2e1bac45f8083003200e4026c441125500e60878215000a0304228846f0f1a377445f8cf90546006400487eb0bca1fd47ba885c8033018c10a8019009a3c3c29b80250c120aa400288bf057a03cc06083d10826027c01c818d09a60a641ed874f0e1e045c1164039914600e44584063842a00640268025000a22fc15e80c108a211bc0d6879701ca1bac03180c789a6238a031c019004a228a026c10f042a00640ce8127000a22fc060880316aa376438c878b0fda103423b83971289006610a800500a203042288019009a21dc43e88670de621fa026c019134e013410a8005117e0064060845108de1e343cb8ddd0dd6018c4a384a91205018e03188b311561fbc452404d821e00644d3804c813b22fc23787970dd6134c4374019842a001402888750376085400280c1003222fc228846f0f2e1bac041c8a900c7134c47d4019821e085400280c1117e00640268f5110063e2c04e80990201013600288bf007f33e440140198012103c21e83070dfe23aa004c2bd035a33e42154007857a10ac0d6400581060024201800503da00240268007056600fc01287151dd2100430c80190882062c2b988571286098c16d4019801200fc003804d003200943df8063116222b444184ef082230a201fc007056600640048401007e3be43a787570efe1d3420680bd11de24e42398940817b0e44485403f9162228c4568259007d001e00c8009000a043c05e80250242001c61488fe800f0024002810f017a0094452878d1bba29bc0038900817b0064002810f013f240c471803911fd01360f380058012100c002401987d60022002c01908d20012024c64d08190026454809f003200243d98049003207ac437804d10fa392c06987c51101013600c81eb10de0a6402680c7110101360f5886f04ca06843d1886d055e1d52024c01900121ecc04f804910de006443d80c71102391443e804d10f230a422887970f2a1bac15784ef10da2b0c432404d986604fc2cc40498012027c00c887b021e1fc41cb840d0f221ba405e8e450091002604f8009009a033c1fb87390e3a392c0698f510c32032622a846f01921e2c49e824f11e9033e004804d05660a6404f80df1266033c49b82d711d608241648ac302be224c3a782d8819f09940d080ce81bf00243b9804d813e07ac02683f70e72392c47f881d11c501360f588fd01d601344818265034223fc27d88e281a70aa436085ff0d36107c34c86810bc61a5a004c0090ee62482004c9210012027c0698927087a037c08788fa81bf115400c846910060e5c23887910dd20454024c5ff05520fb4361871f0a6e01242d6822909d60824106868107ee1962069c43d001202f4026c90712060b045168e390c323ba4471400988aa027c722800905661dcc49889331df21d5c3a68ac7122e04fc02680cf925e00e44754009813e391405e88fd013e391400c8469001202c4002c00503ca0452004c09f087a391422a846f0f221ba4067810f1202240c00488ff09f6238c0268ac311f21d8c4454009821e115421e846f0f1a1de40de8c33027e238c47c82b91b0a06b406f800907ea23da004c54500120d7a067c00503ca1ff204fc8a90032027c43a40c788a60ad43ca409f818e) (ReplayFast.packedGroup 6 0x150401e85fb0be619c400e869d07560bd40178052803b1f8400e84690dfa1abc026831f1a1a1db42338366809b244c3ff890d10e22e3c45d403d88d21a6c01e844d05e900f634d8f97089a0eaa017cdb3199209ac6b740298d8611a4287867d0c5e0eac17a8f968037007c36182a503ca196c009800508d22b340c0818700361a741d582f518de36346a6803d1b65006e0028acd08d23d1c0dc80a508620ea419880b31091006600f86c3054a0034074800508d206ac0fe80190d3a0eac17a86368033007c15286c307ee006433e8521005e1a6a00cc537003e0a9436180e9000a06ac006801308d200a400c864b07563434198888c80330a7421e897508de22543c5878d0f2237646ea87330dd21fcc44b8865113a169403b85ab161e0b0422d86a30c56189c2bc88890396038c1eb80e10fc21784691400d81d200341fb800512461144007c5a30ff1003621e801f0d8603a4009800508d203ac0b481e5117e00341d582f5011e21ac6828c6f1936332415e87771b0a00ec00d806901a2159a006c0e901d6007c36182a5089a18bc34d867102aa007c36182a5089a1a6c33880e901d618bc287848d091e0b8c0f283f70cb600740098005001a062427086af08620062006cacd0302372c006800f0336084c1498be315c22ec401e8b7c803325d4235878b1baa006402640eb803e1b0c152800508d206ac07583ab05ea014c6378d6f02ee221a075c44d0d3619f4014888681d3043c00f40e5831a1e2c3c6841b0e66069c1a981a48033238446b88d90032233206fc2e906b902fe2f683af01aa2be205dc38f00f611bc3c887010f1a1ccc2a28009017e02ec03b80970db1036e234840a819f17b412a823a8107114c04140c588a217c2061c64d1f0503061b08a888147098410f40a184c205fa049c0c306c1020e15a82f0809b25744af8479117d00d64798aa711d5007e0098469022a23ec0098035003e100c002887511aa0a5c48a843f014100d601a801f000a0e8404983190366020c1d08319000a100c46a804d01430acc22a82f104be24a2041c3a10632004c002840310d621fc43e850d0105024e0358035003e024c002892d125223543ac819e81273cf400281b30ec224aa044c0df125900d601a88fa81070fac43c406f887e246201ac01f00d6249c4548783081a100405e401f91f6007c01a806b802621d2027c00510d500d60dd8021852e184200fc013000a235c450877310d5004e0858012802b1ac4405401381ea01ac067868908ca004c1b984010212020c69c80150442007a00ac3cb07920c0421c84890029007e084801300d6100420180cf0042020c02883eb124611441b9803500de013c00f406f88d20e8c232868901ea26145b285b108fe14bc0378cdd05e5020e2348021019e01ac20180550c3210040098109000a2474041884f0bb60ee442a824d10b9020e0098021123a001415680cf06e6028403581090802100c232803508d201541f5892308a20e8c34480f508d61e346ee8083159a0f2c1e48439069e3c1c29981e9048205d444d88990a1a19e44c640838026008408480cf00d60fac491845106e611a42018055009e100401a801f923a11ac3cb86eb0f1a377423483a3000a19a4179801f11a22444136825f018100d623480828043033c1b9801308ca1a2403580f50896008413c86b50b6e02444c2855b09ba14bc5c04021804204240ff402180d60424067801306e6100c23283eb00423c5c050844b0d1203d401a83c9079a10e41a78f070a5a1a7c13b8088806b01ac1f58403019e0dcc051833900260424326808f08d210041d18005081a1e5c3758093041e32a401a80c5025a080a062c00501ca23dc13688d104be243a049cb8b01ca09bc47b40219e2e075c5b24013821601ac1f58109124601ac00280e90042004c1c9840108060ee4037ca870a1a2a12009c06f000a00841568109019e01ac0ff884b018a004a037c00500420ab408480cf00d61124232868901ea11a41b9840108060154041840d0f2e1bac0498acd05f60be41e483631cc632a421c823f076a0d2c14385df044e0624613888b113201bc1364093819e01ac084802108d2100c1b980e9081a1e4438080830126036c2ec8f1d0175036e067806b02120084234840306e60314041c6d303ae0242010c0e9019e01ac073856b00d6033c073810903fe033c075804f00d6039c798835108ca1a2408483bf01ea11a420083a90106008421b864916a20df461c85f7085e0da2010c005171603941338ce7197e310c6ac80d10042036a075c06b0212033c5b280e70a85004e169868901ea0dcc20180131a7203ac731823e81d73c1c79d8b7281d3042440140e78abe16da041c0f505f60f241b383cd0e06020c31440e5873219cc17940cf80d6067c085800511aa24b447d8759019e24a206fc7591251034e2988830819f100c03540c19236306c458408384ee0ed2035c921021623ec06080cf00a20fdc041806b1151020e21e88bf125217ac495406b819e0144084808301821c8404980d307ee01ac45f8b390d6a153a035c06b04da1d443ab874d117e070447484ed040e105420b827281a7014400287f50fee0ac4269874f0e6e399c2bb863916ca1814476880b0c3201ac3a940cf8212020c06087211006027406983f7019e09b43a88ddd154e24aa069cf170c46)))) (q (q (ReplayFast.packedGroup 6 0x7c0028f8b00260e4c004888711a6016c03d84448013004c1c980070896007c15286c70d3617947c58005035601ac00a840d03d61e2c3c78dd90dca0a3c0048884802b023c44c80150ab1004e00f86c7000a0a940d587f9101600943f9400f81d201ac22a80130052004c220868f01d201ac22a8007000a1314013800e8027242c00f801301d201ac003800d125200644068063081a1e2c6ec828f03ca232200cc01910120e4c206878b1bb20a3c0f288c48033112c1c884f3081a1e4437480190d6e37f46844019872210343c58dd508aa006441781e5117d00661c8840d0f163764407828f03ca232a009c0e900d6115400c80130053243432887fe804f20241c984710f1a100c26389408033007c003800500262344446890d1222063c152844b0a4a243c60f8d2c802703a400f8007000a0274006852500260064448811909f2098468c40199282226427b81191d1d004e2348acd193a04d430b813702c6002c2438f0d07d60c5c17a83ab05e500362018007800e22a2004c2611e95001e490800707ea00240748923001a006400f8013004e00a40498451009900a621e803d10fd009e2288005005e024c406401981d2002400c8455001a00b4013829d087a007c01d80631286167c4a38471119217b43c786e50f3200a201dc6510eca2502017c8370de620d2013c005001d006600480e90026009a004c009000e03a400c802d08aa00bc00f8f8b087a11bc67c878d0e661cec204803b0bda07ac45e866f04e207e4442403b803e07ac463401981d2001c004802f003e3e2c04786c7063610f4009801919562c0458280410bda0fd4439887908a20eb41488c89192a322c60486e705da0354130803b068e1b62020c013081221f2017c01f087a004c002804f0ff233e402b4009924e0014009801f000e00340168009063610f41cb806b08aa1e84238878b0f1a1e3c399877d0dca00bc2f680bf0f32010402c8e2700be0fd4461405f8d6e0e5c22a843d08e21e343be80bf0f420a7415280cf036a22e406b80bb117a113434e872f0aae166c6f782cc80b3016446540419baa37641cb8853066a108c22d8b0d1e82186c30f857900820254076870d0dae3b8c03c811c80b301a400f402f801a24a2004c8db087a21ac46e80090f4222fa004c00903ca221a004c39708aa11c43c886e9054a00243a188d30a6e0b9434e402d81d2200a00cc0e900261fc2006c409000f001c009800d0032243c665887108aa1d9448840198032001c006843d003e0e4c016806b08aa1cfc0268635005d013600288df0de62372016c43d072603a400f8013000a009c22a873f0b4618d423589471192250c3c784f30dca1ee4130802983ca226a013c08d10fd0066006800701d2004c02f87f0801b001c21e80e9003e004c00c87ff001a3e2c438801b83d600a2006c005002623443ff801f054a10f4234890f10e224342f68455001a0e5c235878d0efa02fc00d89130d6e07940d583a91f0e223200dc39708aa11ac3c6873b0f1637546ec800d058a0a7458686a319a2108c04a80970992186c2bc88e50bc2057c0f282050146223200cc01f000e10f4074801308d200643638f8b011e009c026839300ee1cfc045801b0746326c205807b0e8222f200dc393087a1154235878d0efa1e2c6ec8791000e03a400f8013000a006c06d83d100fa2c3422d8095012e02fc21180ed0e1a1b5c08d80d705d60164016408b811e0054354891a80fb252448f85ed00f6037a03bccab0d5221ca00dc01b00af07ac45f404d803e3e2c3638469048620041c383a31b19009e7c586c7096a0bf2012c11904c2347200cc00701d2007c0028469009a0e4c01286b7081632342d4844d0756023c64d801500f6006446982551add009621e8393000e007c0098005004e115439f846b0f161e343c88dd90efa235406d83d100ee2c3422d8095012e00944a088c5017e108c076870d03ca1b5c44b811b01ae015c175802d80f200b2012c393087a1154235878b1baa334435184c91bb22c3404b845b07a215e4494843d08d61e343be80bf0846186c27980ed004a1c3429f8ee280ef0e4c21e846b0f1e1b944a48945119617b4279866b04c201a60f2889c804f21ac1c9843d10fa220443d8453004e13cc23588690f1e1b940f287b904c22192026c01f000e10f40748013000a11a406d804d058e1adc2d48461089a1ab41d582f5011e186464d80150fe21154235878f0dca1fe42f6866509e62022026c43d102a11bc3c786e50ff2203c4058809004e13cc3fb87b903ca09843f940299176213c3bb400d8f4222ea003c00707ee248a003c0e9001a001c1b0878d1bba007c21e80e90026001430780290126203401eccf9005f07ac464402986c21e2c6ec8b0f087a237c3fc88cd054233e429e88bf17e62382003c3f7003e07e421e801f1f1607ac0148013007a08440458791005e1c040268807000e1fda01ec43d12ea11bc3c88701005e03cc01e804d99f2221445e838b117500f614e88070fe6203c3fb8801075a046434280e4805f1e44380887110ca21cc1c587f08053004c002801d917e006e3fc886b129a234a00cc07d11cd003600f843d01d2004c00c800d0b1e14ec237878d1bba026c260400d803200344918093125500661fb801f0d860a94006865b01d20b5400984690032079400d80290312) (q (ReplayFast.packedGroup 6 0x34003801f03c611a41d3800f081200a400c8451001224dc48f83ad004d00a60048912801f11a41d380090af6003c3688f851291007e00381df00190066003801b0949003600688be802f114c15a8548801b007c02780b1001a014400384a511f600e40588007094a003402880190eae1d34010843308a60afc3a78dd50d4a1d6414b876b005200cc22982970ed6001c2528009002e022479e892a80672a3c3e4894f151900a605884a506c22a7454f802901ba2a82016c00908d21da2014c43301810086004892c803f042c006401d801210fc48f400d80360032007c009120d0036006800708d207d408a400d801a25ac00e800f001a21a41cb8f7f08f10076004800d1101006614b82ee801f1fc4006c8bf001a200c14787190fda003c5c7803f0db6110400bc007094a11dc2fe8942801f00244a280191005003640188bf009a0a3c38c87ed1bb21e2c04c80af08aa00240068b8f0a362a5c31083611532100c04f400d815e247c004c01700120034002805903c60142006c0170012003402881e3000d003600d8017000e078c003800d117e0084014800912b60f1c51c400d802e002435a800d0e8a1cf4007843b0039005e016868908d2007c1688041000a03dc15381910036004400b805500661a2400f8041000a0b4407b8017005a006c252804900be01740ee87970dd623bc4808aad112d0126020800500661a2400f82d101ee005c016801b094a0774477805700b6012202ec06f1851015e3cb86eb0f1637645878965155a2542019c689003e010400282d101ee005c016801b0022064415384690066015602c80f508ca2e7c02a403380ba1a2400f8041000a0b4407b8017005a006c13f81dd0066015a02fc19105a2119434480f70ad2021c38140338f2e1bac1368033155a096444c403391e21e5c37584ef0065016e38986aa80af12ec401405580aa019417f40558da601540488b8b0f99005e153807504123aac5f780168083006c003805b0042002402084a5003e034c02b8cf3055e017c3d388cc80bf00b423487a880b7002446f80418036002446d8021003e0024003812f11ba00a41cb8009000e3d8413181dd110d00a600487f88043002401688ce803f006c004805100ad006614783970dd9002602c8021000e006c00486b91e562acc4c281f300ba006400384a50126100c49040198c32001c010800d11e6226c11e88c88013016400f8927004200243d3801b000e129402f8441042a016c2288803072e11c420180188013006c00384a500be110414b845100122024462856b0db9002600d8007094a017c0498441042a008402d829708a211a40208803072e141406c86dd055e14dc01488b90012279431d83730152092a02fc2150042001c00d805b1255010640280411181007e02c802d0036001c252805f0126007c010405f805a085401080070036241402dc2d30d6639fc155812f130a18cc02d4009801201b4038404185621412010c9290036008402c804100ba017c07388030ad63e0a02fc00700ba0104010844b0e8a030a010c01b00d2017402c804100be3c5c00382970e8a10ec01088be80bf114402f836100e6201202fc0c900bb00b447d40598036015e0168e2a809b004400340419256006c003801112461434494403988a20a7c22082b119c900d62868902805b001c0ef801b006a00b445f805100b21adc02082c708d20174370800702b202ac06983a700be32e402b804d102100d602c86b7008200b4028805d00d6001a016c10b003601dc03c80590d6e01042c78007094a07bc01c864d006a00b43f8407980b2125c003407780ba001c02c86b7008201ae0f78ebf00d611a432683a7015636cc65c807710ea02644014077918e13d4442406b9232202446280af10f501a6252800680bf11a4055864d074e32e4378885880bb016435b873d000d016e232860a80b3042c45f892b08820104027856b0eee21d202bc7a112b5013e00d8802809b0264418404183ea001a01ec4db0495009601287a4807716e4431403590ea1b843bb8034807339b463d863b083a0174270824a806b063c3cf8081117100b640387f70ff600b43f9402f84ee3dc2016c253057a0502013c43d070e0ba4236878d0efa0f141e1821d0436014c0fd8d588027004c53e86251485009601c89490c4a23d2010c2b10189003e15585610d6a1854007401b803607dc003401b821e006a00fc40311f9006e47d8927004a007c01084411256009400f8021087e0a5c003801b004e2454010843d005a02f42008920805b001c39e86b31f0624a2013c43f08aa11a40138d0f0e7a32f40dd402991921dc445e4027917a1dac48f4025924e00943c4801e804b235400f8455004a2b1c3cb86eb003622fc0668007004e24a427781f11121009e13f892c804b001c48a845511aa1f8c38981f11252248444887c109d9007e08488748037078400340198f1a1e5c6ee86eb093600d200ac6a10dbd004e1e887bc801f1ad41c4400d8d8204f2004c0850325001e45480070802242c0048441001e03a40358455003e001400680130f1a377400a83930eee015a00ac7f90eb6202a009c4710726200a004c00f01d201ac00f80090ffe24447c58909087e006a004c00f001207e400f4009801a0014074800911be20344a3889b0726103408c87910e620282004c00f01d2) (ReplayFast.packedGroup 6 0x307402a8c2280572a940a48a70801300ac004407b80f6002201cc0390011009e0138008802b0054004408789420022042c7050011020e76f800881031174004407f87ca002203ec3fd001101e61fd800880d70fbc0044067880a0022032c6c50011018e35e800880bf0434004405d873e0022029c05300ba31b402a8c7280bb016c02b8db080a7364462b803f1b15012e026805118d9012623e8008800b1494002851c808f31f46dc804f1b5100f629280050079010e1f88008807b00ec01e851c807714940028df2806f010c032402b98c6101c1f883fd08f6368401f80431b4a0f7c7aa81110062326405c8d23007e36942578807005600dc29181f31152068c2e08da8806f00fc6d284af0a16135c26a805d1b5a00ec4108621104500ae25787851be613546d684a110b6188442f40198a6a0022007c457056a11d45f64005830a003c25880050106014c25784ab095a144c28b848702d200dc6b38d871b6a351401584a70e3616740238e7318ce32d403380190102000a023c005010612ac01b84af0a2e01e201bc00f0106001425884af095a144c28b80470fce0ddc35381bd006e012c03e816900be018c38d823509a2051201bc513008e0ddc0de87e70d42003c35384b1000a020c02984af095a145c243849502d23e0418a806b07a200dc03f80490e4e1cac716877b0246021425380871b1102166b58ce71ada13442ea82390c6101fe69b8d4919b2352c32f823700fd01260a1814709a235b41198d02808f12c4002808300a612bc2568517090e12540b480491ce63e0403583d1008e021400c8caf196e02b465240859a6e35246a38cd907f2352c264823702b9006600c8c691ad2019c1fc8dba808f1c9c7168123010a1c9c7168123010e35ac69b8d69195e339c29481bf008e0fe46b64087843203c466340498962001425784ad0a2e05a402487271c5a017a024c005095e145c0b4807d009601246cd84cd0b0a33c2024c7931842012467640859f363562007c00d000a020c25785170012003c70f806580ca3632007c083000a144c28b851502d2003a03ec07d186d017e029806b00be129c025cd591aba0124621400f8962014c25784ad092a36346a68f970056048c38d859d010a003c0438377037a012c1fc8da0810f117c0488dbd0156006465c40858b3a12b46df84ab1b72121c24a8cf51b7a133429480191bc232e42ea8e731b8236847cf85268107145c19f40818d4e1f9a030c4d100c101e603c8d8680fb34f40248d3e80f336640248c66801f12840078376800b144c03c8487010212bc2898079000a145c03e40819dbe001203ec47d008501ee02b847d18f901e600481110a2e016440140779b1a31bc02d8db280eb01dc03a805700aa311203bcd591886016c6b24075987e00fc6ad407399fe015c67740719b7a31fc6e2804f1f0236aa037c3831a4a37c2021c06f0086013c62c406f98c6015c6c1405f80be367463580491b1101b66f78e8680d7014c7bc802b189d017e02f8d81009e315202fc05700bd006e00d87aa80d335b4624804f1ac1019663780491b41018e6c58d9f009231b202fcc5f008631aa00dc01b00be188452d40618d1a08e4385400b80160c0a02fc625003501760278ee10a46348c26d816d1a81016e196890a80b30e5448540578656242a02ac32912150146193890a809f0c94485404d8646242a024c3211215010e18e890a80830c24485403f865e242a01cc341007100660218018805300a4004403b8d7a128201cc3fd03a100d612f882c805b324c0168c0d190900ce6f78314800f001c403402d816e02d460240298552009e3628e34802f0d1400b890a8043101c004401f88f6002200ec3df0449006e555836f14b1006626686f4802f005c179806106fd005e179801706560c7462e401798a20c946bf401587f234942504013802a004c53c401182260022002c005127d003e16886d4801b0014088892480130014492400789e200ea002c007001a00140f1801d001e12f400e801900220c143f6874d081a013c003801b000a00340ef800908d21f7c14080628023001c002800d0322006c0088017059e007c474400f8042110400e8007000a00340c8801b0022005c167801f0032077c4718901001e1ff2010c01d000e001400681910036004400b82cf003e00640ef800908d2241447189010ffa0a0415d862d072e06dc47c401d803a00cc14d8441000e001400681910036004400b82cf003e00642288009101e23d40638944803b001c002800d0322006c0088017059e007c00c845103be0024234894b120e23d401c8281003a11c43cb86eb155a009a00fc2a702622cac2c6863d1d19005e003801b000a00340ef8e2a800f001c46a400f857618b41cb89be800f006c00f8021000e003c2018019002e1d6425e8946802f00d44824007801a001c0ef8007001e003400b81e30059005e40180070032008400788fb0eb2100c0068583002e078c4a0402783ba2272007c027001e269c0068007003200a4003800d007e077c47e403f800e003414581df1209009e0078009126e252c0498018801f00340078027000e078c003873d001211a426786d08073002416f4033801a0024013890680530a5c041825d03ba224c049889a801f3d44007845308de1e5c3758029052e3bd2014c01f11f5009e0ef8006801f))) (q (q (ReplayFast.packedGroup 4 0x37040278c828027196c012400f80ce01f4021800100ba196c7c580270052019413b8275052a37bc188876f001a017c12480370cb637bc3b783110e22378c053800f00d200b4003400f9246196c6f7876f062200540078013008e01b40f4896314d628f406580fc801f196c12c825f143e1a5400740158ffa096401a400180ba017c00680670086018c00a803700fa019c1ef80190156018c021801512461a842d0800309d616d42e08f55000200c40048071008214a4401857f01661edc027870718120d64618404b80ae015463a4047809636c4639804f1b4501160248002807f0224039805b007e33b2019cf81006d000e019808d0006013c63a40339b6636840288c6e804719b402586bf0007013404640018002007c024804680030124000801f00f636e2000c0930002363c26c80828003023c629804500fe1c24022807f07be30bc24e8c2507c2000c1ee806b01020f4456b84eb00020dd46038e1f004630ec331868d0e4e38b4091821500c231e4758803280c3197403040458fc230ec0058079079a31e40228c1107f23494612800318ee08e432e81bf14a201bc505408f811e024e021807d0017020c18984870015024603e8708811f00fc00f8d868097012c630803f1b3d02366d2803f18c501862ea80608117135400240899842) (ReplayFast.packedGroup 3 0xc00280070036016401b8f551ebe029c05940058076022c043400389b20012000c001004224a2000c04300fa019c00f80490002003c0018383010a0022001c003002d003e01c80328013019c04880430fc2196c125802500a5000e0e8800280030004024800d00ce010c007868b00123e041c183568013012400f801100ce00246df804f1901004602f806700fa007c0248003006e3d54053803107be08ac02180111246196c41985ef005a197c009802a8033019c02180931f020e0c02940139aa624aa007c001001e017432d804300fa3d343b78067062215d4024803707be1c446f1834d003a00bc00980159b5a)) (q (ReplayFast.packedGroup 2 0x10c002800700060052003c01f00a6002c02340058086019c03e800700160004021807d00ce0124006801f000a001c03b87e104960084005803f00ea003c00486610096364a007c237001601d2004c83d00b22962003c0050086248c00f804900ce008a002c01f001a012402f80670002008403e8043007a) (ReplayFast.packedGroup 1 0x1f0006186400c8067003e0004010800300760112001c01f0092019c000802100fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25744 : (runProg 6 (evenMask 217) (s25744,get4 s25744 0) p25744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h64 h76 h78 h80 h88 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have good : Claims4 f s25744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4759 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1252 88),Z5542,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6708 u64 64),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z2987⟩,⟨⟨(R Z269 u14 14),(R (R Z5072 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1490 93),Z5757,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2491 49),(R (R Z6882 u64 64) u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3100 u92 92)⟩,⟨⟨(R Z748 u16 16),(R (R Z5144 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1761 u97 97),(R Z6097 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2652,(R Z7374 u75 75),Z2652,Z2652⟩,Z3395⟩,⟨⟨(R u88 Z1016 88),Z5318,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1975,(R Z6494 u92 92),Z1975,Z1975⟩,⟨Z2809,Z7738,Z2809,Z2809⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4796,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1342,Z5598,Z1342,Z1342⟩,⟨(R u109 Z2315 109),(R (R Z6771 u68 68) u75 75),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3005⟩,⟨⟨Z340,(R (R Z5089 u14 14) u78 78),Z340,Z340⟩,⟨(R u29 Z1509 29),(R (R Z5821 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),(R Z7058 u75 75),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3211⟩,⟨⟨(R Z906 u17 17),(R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1822,(R (R Z6192 u74 74) u92 92),Z1822,Z1822⟩,⟨Z2677,Z7531,Z2677,Z2677⟩,Z3495⟩,⟨⟨Z1112,Z5361,Z1112,Z1112⟩,⟨Z2072,Z6540,Z2072,Z2072⟩,⟨Z2840,(R Z7775 u64 64),Z2840,Z2840⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4848,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1401,Z5660,Z1401,Z1401⟩,⟨(R u45 Z2332 45),(R (R Z6830 u68 68) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3035⟩,⟨⟨(R u80 Z381 80),(R (R Z5108 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1569 29),(R Z5980 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2576 49),(R Z7248 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3301⟩,⟨⟨Z941,(R (R Z5187 u14 14) u78 78),Z941,Z941⟩,⟨(R u108 Z1858 108),(R Z6260 u75 75),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2748,(R Z7604 u64 64),Z2748,Z2748⟩,Z3581⟩,⟨⟨(R Z1169 u24 24),Z5383,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2156,Z6592,Z2156,Z2156⟩,⟨(R u88 Z2879 88),(R Z7817 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z3829⟩⟩,⟨⟨⟨Z164,Z4887,Z164,Z164⟩,⟨Z1428,Z5714,Z1428,Z1428⟩,⟨(R u109 Z2420 109),(R Z6854 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3061⟩,⟨⟨Z525,(R (R Z5126 u14 14) u78 78),Z525,Z525⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6026 u64 64) u68 68),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7329 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3328⟩,⟨⟨(R Z984 u81 81),Z5254,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1950,(R Z6398 u64 64),Z1950,Z1950⟩,⟨Z2775,(R Z7703 u92 92),Z2775,Z2775⟩,Z3635⟩,⟨⟨(R u88 Z1230 88),Z5432,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u108 Z2223 108),Z6668,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u113 Z2939 113),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4764 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1281 93),(R (R Z5562 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z6730 u64 64) u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z2991⟩,⟨⟨(R Z294 u78 78),(R (R Z5076 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1494 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R (R Z6916 u64 64) u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5148 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1773,(R Z6126 u92 92),Z1773,Z1773⟩,⟨Z2660,(R Z7390 u75 75),Z2660,Z2660⟩,Z3420⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5340,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2042,(R Z6504 u92 92),Z2042,Z2042⟩,⟨Z2817,Z7745,Z2817,Z2817⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5606,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2319 109),(R (R Z6795 u68 68) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3012⟩,⟨⟨(R Z349 u103 103),(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1533 93),Z5859,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),Z7087,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3258⟩,⟨⟨Z923,(R (R (R (R Z5169 u14 14) u39 39) u78 78) u103 103),Z923,Z923⟩,⟨Z1830,(R Z6212 u74 74),Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z7542,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3501⟩,⟨⟨(R Z1118 u24 24),Z5370,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2081 u103 103),Z6552,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2852,(R Z7790 u64 64),Z2852,Z2852⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4860 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5669,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2360 109),(R (R Z6837 u68 68) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3043⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R Z5113 u14 14) u78 78),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1590 93),(R Z5992 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),(R (R Z7271 u64 64) u74 74),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3311⟩,⟨⟨(R Z960 u17 17),(R (R Z5191 u14 14) u78 78),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z6280 u75 75),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2754,Z7609,Z2754,Z2754⟩,Z3589⟩,⟨⟨(R u88 Z1178 88),Z5388,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u108 Z2164 108),Z6608,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2883,(R Z7842 u64 64),Z2883,Z2883⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5059 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1438 u12 12),Z5723,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2435,(R Z6859 u68 68),Z2435,Z2435⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R Z534 u12 12),(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1723,(R Z6058 u92 92),Z1723,Z1723⟩,⟨Z2626,(R (R (R Z7352 u64 64) u75 75) u92 92),Z2626,Z2626⟩,Z3335⟩,⟨⟨Z989,(R (R Z5286 u39 39) u103 103),Z989,Z989⟩,⟨Z1957,Z6412,Z1957,Z1957⟩,⟨Z2780,(R Z7708 u92 92),Z2780,Z2780⟩,Z3642⟩,⟨⟨(R u88 Z1234 88),Z5451,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 Z2271 108),Z6676,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2958,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4771,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1293 93),Z5571,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2299 45),(R Z6743 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2995⟩,⟨⟨(R Z299 u78 78),(R (R (R (R Z5080 u14 14) u39 39) u78 78) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1498 93),(R (R Z5795 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R Z6970 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5155 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6148,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2664,Z7495,Z2664,Z2664⟩,Z3428⟩,⟨⟨(R u93 Z1070 93),Z5350,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2047,(R Z6516 u92 92),Z2047,Z2047⟩,⟨Z2828,Z7757,Z2828,Z2828⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4830 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,Z5614,Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3025⟩,⟨⟨Z353,(R (R Z5099 u14 14) u78 78),Z353,Z353⟩,⟨(R u29 Z1555 29),(R Z5956 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R Z7122 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3263⟩,⟨⟨Z927,(R (R Z5174 u14 14) u78 78),Z927,Z927⟩,⟨Z1845,(R Z6224 u74 74),Z1845,Z1845⟩,⟨(R u113 Z2720 113),Z7552,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3512⟩,⟨⟨(R u88 Z1132 88),Z5375,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2110 109),(R Z6566 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2871,Z7806,Z2871,Z2871⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4868 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1414,(R (R Z5684 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2383 45),(R Z6842 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3047⟩,⟨⟨(R u1 Z408 1),(R (R Z5117 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1594 93),(R Z6006 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),(R Z7312 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3315⟩,⟨⟨Z969,Z5204,Z969,Z969⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨Z2760,(R Z7622 u64 64),Z2760,Z2760⟩,Z3615⟩,⟨⟨(R u88 Z1182 88),(R (R Z5394 u39 39) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2189,Z6620,Z2189,Z2189⟩,⟨Z2887,(R Z7848 u64 64),Z2887,Z2887⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5063 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1477 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6869 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u108 Z3081 108)⟩,⟨⟨Z618,(R (R Z5135 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1735 u33 33),Z6070,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2644,(R Z7362 u75 75),Z2644,Z2644⟩,Z3352⟩,⟨⟨Z997,(R (R Z5291 u39 39) u103 103),Z997,Z997⟩,⟨Z1966,Z6428,Z1966,Z1966⟩,⟨Z2784,(R Z7718 u92 92),Z2784,Z2784⟩,Z3649⟩,⟨⟨(R u88 Z1239 88),Z5471,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6683,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z2970,(R (R Z4751 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4789,Z35,Z35⟩,⟨Z1322,Z5591,Z1322,Z1322⟩,⟨(R u45 Z2306 45),(R (R Z6756 u68 68) u74 74),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2999⟩,⟨⟨Z308,(R (R Z5085 u14 14) u78 78),Z308,Z308⟩,⟨(R u29 Z1502 29),Z5811,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R Z7008 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3206⟩,⟨⟨Z894,(R (R Z5161 u14 14) u78 78),Z894,Z894⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6168 u64 64),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2673,(R Z7516 u92 92),Z2673,Z2673⟩,Z3465⟩,⟨⟨(R u93 Z1083 93),Z5357,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2053 u39 39),(R (R Z6530 u64 64) u92 92),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2836 u103 103),Z7771,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4839,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1380,(R (R Z5630 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2328 109),(R Z6812 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3031⟩,⟨⟨Z366,(R (R Z5103 u14 14) u78 78),Z366,Z366⟩,⟨(R u29 Z1565 29),(R (R Z5968 u68 68) u75 75),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R Z7151 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3295⟩,⟨⟨(R Z932 u81 81),(R (R Z5179 u14 14) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1850,(R Z6242 u75 75),Z1850,Z1850⟩,⟨Z2736,(R Z7582 u92 92),Z2736,Z2736⟩,Z3538⟩,⟨⟨Z1140,Z5379,Z1140,Z1140⟩,⟨(R u109 Z2122 109),Z6580,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2875 88),(R Z7811 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z3823⟩⟩,⟨⟨⟨Z154,(R (R Z4879 u39 39) u103 103),Z154,Z154⟩,⟨Z1420,Z5702,Z1420,Z1420⟩,⟨(R u45 Z2395 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3051⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z5121 u14 14) u78 78),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6014 u68 68),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7324 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3320⟩,⟨⟨Z979,Z5220,Z979,Z979⟩,⟨Z1940,Z6378,Z1940,Z1940⟩,⟨Z2769,(R Z7689 u92 92),Z2769,Z2769⟩,Z3619⟩,⟨⟨Z1193,Z5402,Z1193,Z1193⟩,⟨(R Z2210 u44 44),Z6656,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u113 Z2927 113),Z3868⟩⟩,⟨⟨⟨Z259,(R (R Z5067 u14 14) u78 78),Z259,Z259⟩,⟨(R u93 Z1486 93),Z5742,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2478 108),(R Z6875 u68 68),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3089⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5139 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,Z6082,Z1755,Z1755⟩,⟨Z2648,(R Z7367 u75 75),Z2648,Z2648⟩,Z3373⟩,⟨⟨Z1004,Z5309,Z1004,Z1004⟩,⟨Z1971,Z6440,Z1971,Z1971⟩,⟨Z2789,(R (R Z7731 u64 64) u92 92),Z2789,Z2789⟩,Z3672⟩,⟨⟨(R u88 Z1245 88),Z5522,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u108 Z2279 108),Z6692,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z2979,(R (R Z4755 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4760 u14 14) u39 39) u78 78) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1253 88),Z5548,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6712 u64 64),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z2988⟩,⟨⟨Z270,(R (R Z5073 u14 14) u78 78),Z270,Z270⟩,⟨(R u93 Z1491 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2492 49),(R (R Z6883 u64 64) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z758 80),(R (R Z5145 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1762 u97 97),(R Z6098 u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2653,(R Z7375 u75 75),Z2653,Z2653⟩,Z3399⟩,⟨⟨Z1019,Z5330,Z1019,Z1019⟩,⟨Z1976,(R Z6496 u92 92),Z1976,Z1976⟩,⟨(R Z2810 u39 39),(R Z7740 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4798,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1351,(R (R Z5600 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u109 Z2316 109),(R (R Z6773 u68 68) u75 75),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3006⟩,⟨⟨Z343,(R (R Z5090 u14 14) u78 78),Z343,Z343⟩,⟨(R u93 Z1527 93),(R (R Z5827 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),(R Z7059 u75 75),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z907 u17 17),(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1824,(R Z6196 u74 74),Z1824,Z1824⟩,⟨Z2678,(R Z7538 u64 64),Z2678,Z2678⟩,Z3496⟩,⟨⟨Z1114,Z5362,Z1114,Z1114⟩,⟨(R Z2078 u103 103),Z6546,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2841,Z7785,Z2841,Z2841⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4851 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1404,Z5662,Z1404,Z1404⟩,⟨(R u45 Z2335 45),(R (R Z6831 u68 68) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3037⟩,⟨⟨(R u88 Z382 88),(R (R Z5109 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1580 93),(R (R Z5986 u68 68) u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R Z7249 u74 74),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3303⟩,⟨⟨(R Z957 u17 17),(R (R Z5188 u14 14) u78 78),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u108 Z1861 108),(R Z6272 u75 75),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2749,Z7606,Z2749,Z2749⟩,Z3582⟩,⟨⟨(R Z1172 u24 24),Z5384,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2157 u44 44),Z6596,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2880,Z7835,Z2880,Z2880⟩,Z3830⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4902,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1431,Z5715,Z1431,Z1431⟩,⟨(R u109 Z2421 109),(R (R Z6855 u64 64) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3067⟩,⟨⟨Z530,(R (R Z5127 u14 14) u78 78),Z530,Z530⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z6028 u64 64) u68 68),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2615 113),(R Z7330 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3331⟩,⟨⟨(R Z985 u81 81),(R (R Z5260 u39 39) u103 103),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1951,(R Z6400 u64 64),Z1951,Z1951⟩,⟨Z2776,(R (R Z7704 u64 64) u92 92),Z2776,Z2776⟩,Z3637⟩,⟨⟨(R u88 Z1231 88),(R (R Z5435 u39 39) u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2241 u75 75),(R Z6670 u64 64),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z2942,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4765 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1286 93),(R (R Z5563 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2289 108),(R Z6734 u68 68),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z2992⟩,⟨⟨(R Z295 u78 78),(R (R Z5077 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1495 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R (R Z6931 u64 64) u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6132,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2661,(R (R Z7396 u64 64) u75 75),Z2661,Z2661⟩,Z3422⟩,⟨⟨Z1042,Z5342,Z1042,Z1042⟩,⟨Z2043,(R Z6510 u92 92),Z2043,Z2043⟩,⟨Z2818,Z7746,Z2818,Z2818⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4818 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z5609 u39 39) u103 103),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2320 109),(R Z6798 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3016⟩,⟨⟨(R Z350 u103 103),(R (R Z5095 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1535 93),Z5870,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),Z7089,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3259⟩,⟨⟨Z924,(R (R (R (R Z5170 u14 14) u39 39) u78 78) u103 103),Z924,Z924⟩,⟨Z1831,(R Z6214 u74 74),Z1831,Z1831⟩,⟨(R u113 Z2708 113),Z7543,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3503⟩,⟨⟨(R Z1119 u24 24),Z5371,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2082,Z6556,Z2082,Z2082⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7793 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5670,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2361 109),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3044⟩,⟨⟨(R u88 Z395 88),(R (R Z5114 u14 14) u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1591 93),(R Z5996 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),(R Z7285 u74 74),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3312⟩,⟨⟨(R Z962 u17 17),(R (R Z5192 u14 14) u78 78),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u109 Z1905 109),(R Z6284 u75 75),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2755,Z7610,Z2755,Z2755⟩,Z3591⟩,⟨⟨(R u88 Z1179 88),Z5389,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u108 Z2173 108),Z6610,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u88 Z2884 88),Z7844,(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5060 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1439 u12 12),(R (R Z5725 u39 39) u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6860 u68 68),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R Z535 u12 12),(R (R Z5131 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1727,(R Z6060 u92 92),Z1727,Z1727⟩,⟨Z2628,(R Z7353 u75 75),Z2628,Z2628⟩,Z3339⟩,⟨⟨Z991,(R (R Z5288 u39 39) u103 103),Z991,Z991⟩,⟨Z1961,Z6416,Z1961,Z1961⟩,⟨Z2781,(R Z7709 u92 92),Z2781,Z2781⟩,Z3644⟩,⟨⟨(R u88 Z1236 88),Z5454,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6680,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z2959,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4776 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1304 u81 81),Z5585,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2300 45),(R (R Z6747 u64 64) u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2996⟩,⟨⟨Z300,(R (R Z5081 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1499 93),Z5798,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6984 u92 92),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5156 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6150,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2667,Z7496,Z2667,Z2667⟩,Z3430⟩,⟨⟨(R u93 Z1076 93),Z5353,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2048,(R Z6520 u92 92),Z2048,Z2048⟩,⟨Z2831,(R Z7758 u64 64),Z2831,Z2831⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,Z5615,Z1368,Z1368⟩,⟨(R u109 Z2324 109),(R (R Z6807 u68 68) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3026⟩,⟨⟨Z354,(R (R Z5100 u14 14) u78 78),Z354,Z354⟩,⟨(R u29 Z1556 29),(R Z5958 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3291⟩,⟨⟨Z929,(R (R Z5175 u14 14) u78 78),Z929,Z929⟩,⟨(R u108 Z1846 108),(R Z6228 u74 74),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2726 113),(R Z7556 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3528⟩,⟨⟨(R u88 Z1133 88),Z5376,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2115 109),(R Z6568 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,(R Z7807 u64 64),Z2872,Z2872⟩,Z3813⟩⟩,⟨⟨⟨Z147,Z4872,Z147,Z147⟩,⟨Z1415,(R (R Z5685 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u45 Z2385 45),(R Z6843 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3048⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z5118 u14 14) u78 78),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1595 93),(R Z6008 u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2591 49),(R (R Z7321 u75 75) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3316⟩,⟨⟨Z970,Z5205,Z970,Z970⟩,⟨Z1934,Z6352,Z1934,Z1934⟩,⟨Z2762,Z7625,Z2762,Z2762⟩,Z3616⟩,⟨⟨(R u88 Z1184 88),(R (R Z5396 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2205,Z6624,Z2205,Z2205⟩,⟨Z2893,(R Z7852 u64 64),Z2893,Z2893⟩,Z3861⟩⟩,⟨⟨⟨Z244,(R (R Z5064 u14 14) u78 78),Z244,Z244⟩,⟨(R u29 Z1483 29),Z5735,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6872 u68 68),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3083⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5136 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1736 u33 33),Z6072,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2645,(R Z7364 u75 75),Z2645,Z2645⟩,Z3355⟩,⟨⟨Z998,Z5296,Z998,Z998⟩,⟨Z1967,Z6430,Z1967,Z1967⟩,⟨Z2785,(R (R Z7722 u64 64) u92 92),Z2785,Z2785⟩,Z3651⟩,⟨⟨(R u88 Z1240 88),Z5503,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u108 Z2276 108),Z6684,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z2973,(R (R Z4752 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4790,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1323,Z5592,Z1323,Z1323⟩,⟨(R u45 Z2312 45),(R (R Z6766 u68 68) u75 75),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3000⟩,⟨⟨Z314,(R (R Z5086 u14 14) u78 78),Z314,Z314⟩,⟨(R u29 Z1504 29),Z5815,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),(R Z7015 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3207⟩,⟨⟨Z900,(R (R Z5162 u14 14) u78 78),Z900,Z900⟩,⟨Z1818,(R (R Z6172 u74 74) u75 75),Z1818,Z1818⟩,⟨Z2674,(R Z7517 u92 92),Z2674,Z2674⟩,Z3488⟩,⟨⟨(R Z1091 u81 81),Z5358,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2067,(R (R Z6532 u64 64) u92 92),Z2067,Z2067⟩,⟨(R Z2837 u103 103),Z7772,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4840,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1381,Z5653,Z1381,Z1381⟩,⟨Z2329,(R Z6813 u68 68),Z2329,Z2329⟩,Z3032⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5105 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1566 29),(R Z5974 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),Z7165,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3297⟩,⟨⟨(R Z933 u81 81),(R (R Z5180 u14 14) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u108 Z1852 108),(R Z6244 u75 75),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2742,(R (R Z7587 u64 64) u92 92),Z2742,Z2742⟩,Z3564⟩,⟨⟨Z1146,Z5380,Z1146,Z1146⟩,⟨(R u109 Z2128 109),Z6582,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2876 88),Z7813,(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z3824⟩⟩,⟨⟨⟨Z160,(R (R Z4880 u39 39) u103 103),Z160,Z160⟩,⟨Z1422,Z5704,Z1422,Z1422⟩,⟨(R u45 Z2398 45),(R Z6848 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3052⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5123 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6016 u68 68),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7326 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3321⟩,⟨⟨Z980,(R (R Z5239 u39 39) u103 103),Z980,Z980⟩,⟨Z1943,Z6380,Z1943,Z1943⟩,⟨Z2771,(R Z7691 u92 92),Z2771,Z2771⟩,Z3620⟩,⟨⟨Z1200,Z5405,Z1200,Z1200⟩,⟨(R Z2212 u44 44),Z6658,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u113 Z2928 113),Z3874⟩⟩,⟨⟨⟨Z263,(R (R Z5069 u14 14) u78 78),Z263,Z263⟩,⟨(R u93 Z1487 93),Z5750,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6876 u68 68),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z724,(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103),Z724,Z724⟩,⟨Z1756,Z6084,Z1756,Z1756⟩,⟨Z2649,(R Z7368 u75 75),Z2649,Z2649⟩,Z3382⟩,⟨⟨Z1005,Z5314,Z1005,Z1005⟩,⟨Z1972,Z6444,Z1972,Z1972⟩,⟨Z2792,(R (R Z7732 u64 64) u92 92),Z2792,Z2792⟩,Z3691⟩,⟨⟨(R u88 Z1249 88),(R (R Z5524 u39 39) u103 103),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 Z2280 108),Z6696,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z2983,(R (R Z4756 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4761 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1254,(R (R Z5551 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z6720 u68 68) u92 92),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z2989⟩,⟨⟨Z283,(R (R Z5074 u14 14) u78 78),Z283,Z283⟩,⟨(R u93 Z1492 93),(R (R Z5765 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6890 u92 92),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 Z759 80),(R (R Z5146 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1763 u97 97),(R Z6099 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2654,(R (R Z7376 u64 64) u75 75),Z2654,Z2654⟩,Z3413⟩,⟨⟨(R u88 Z1022 88),(R (R Z5332 u39 39) u103 103),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2030,(R Z6500 u92 92),Z2030,Z2030⟩,⟨(R Z2813 u39 39),Z7742,(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5601,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z6774 u68 68) u75 75),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3009⟩,⟨⟨Z347,(R (R Z5091 u14 14) u78 78),Z347,Z347⟩,⟨(R u93 Z1530 93),(R (R Z5836 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),(R Z7060 u75 75),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z920,(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),Z920,Z920⟩,⟨Z1825,(R Z6200 u74 74),Z1825,Z1825⟩,⟨Z2679,Z7540,Z2679,Z2679⟩,Z3498⟩,⟨⟨(R Z1116 u24 24),Z5363,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2079 u103 103),Z6548,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2843,(R Z7786 u64 64),Z2843,Z2843⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4852,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5666,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2337 45),(R (R Z6833 u68 68) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3038⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R Z5111 u14 14) u78 78),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1581 93),(R (R Z5988 u68 68) u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R Z7257 u74 74),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3304⟩,⟨⟨(R Z958 u17 17),(R (R Z5189 u14 14) u78 78),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R Z1867 u68 68),(R Z6274 u75 75),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2750,Z7607,Z2750,Z2750⟩,Z3585⟩,⟨⟨(R u88 Z1175 88),Z5386,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2158 u44 44),(R Z6600 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u88 Z2881 88),(R Z7839 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z3842⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5057 u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1434 u12 12),Z5716,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2424 109),(R Z6857 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z531,(R (R Z5128 u14 14) u78 78),Z531,Z531⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6030,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2616 113),(R (R Z7344 u75 75) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3333⟩,⟨⟨(R Z986 u81 81),Z5264,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1953,(R Z6406 u92 92),Z1953,Z1953⟩,⟨Z2777,(R Z7706 u92 92),Z2777,Z2777⟩,Z3639⟩,⟨⟨(R u88 Z1232 88),Z5441,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2269 108),(R Z6672 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2946,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4766 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1287 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),(R (R Z6737 u68 68) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2993⟩,⟨⟨Z296,(R (R Z5078 u14 14) u78 78),Z296,Z296⟩,⟨(R u93 Z1496 93),(R (R Z5793 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z6951,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5153 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6138,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2662,(R Z7490 u92 92),Z2662,Z2662⟩,Z3424⟩,⟨⟨(R u29 Z1044 29),Z5343,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2044,(R Z6512 u92 92),Z2044,Z2044⟩,⟨Z2820,(R Z7747 u64 64),Z2820,Z2820⟩,Z3759⟩⟩,⟨⟨⟨Z61,Z4826,Z61,Z61⟩,⟨(R Z1358 u74 74),Z5611,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2321 109),(R Z6800 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3018⟩,⟨⟨(R Z351 u103 103),(R (R Z5096 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1552 u78 78),Z5935,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2550 113),(R Z7106 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3260⟩,⟨⟨Z925,(R (R (R (R Z5171 u14 14) u39 39) u78 78) u103 103),Z925,Z925⟩,⟨Z1834,(R Z6216 u74 74),Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z7544,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3505⟩,⟨⟨(R Z1121 u24 24),Z5373,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2084 45),Z6560,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7796 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4865,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5671,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2363 109),(R Z6839 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3045⟩,⟨⟨(R u88 (R u80 Z399 80) 88),(R (R Z5115 u14 14) u78 78),(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u93 Z1592 93),(R Z5998 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),(R (R Z7291 u64 64) u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3313⟩,⟨⟨Z967,Z5198,Z967,Z967⟩,⟨(R u109 Z1906 109),(R Z6288 u75 75),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R Z7611 u64 64),Z2757,Z2757⟩,Z3613⟩,⟨⟨(R u88 Z1180 88),(R (R Z5391 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2176 108),Z6612,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u88 Z2885 88),Z7846,(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5061 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1468 29),(R (R Z5729 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6861 u68 68),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3079⟩,⟨⟨(R Z536 u12 12),(R (R Z5132 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1730,Z6064,Z1730,Z1730⟩,⟨Z2640,(R Z7354 u75 75),Z2640,Z2640⟩,Z3341⟩,⟨⟨Z992,(R (R Z5289 u39 39) u103 103),Z992,Z992⟩,⟨Z1962,Z6420,Z1962,Z1962⟩,⟨Z2782,(R Z7710 u92 92),Z2782,Z2782⟩,Z3645⟩,⟨⟨(R u88 Z1237 88),(R (R Z5456 u39 39) u103 103),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u108 Z2273 108),Z6681,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z2962,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z5586,Z1307,Z1307⟩,⟨(R u45 Z2304 45),(R (R Z6754 u68 68) u74 74),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z2997⟩,⟨⟨Z302,(R (R Z5082 u14 14) u78 78),Z302,Z302⟩,⟨Z1500,Z5801,Z1500,Z1500⟩,⟨Z2522,(R (R Z6991 u64 64) u92 92),Z2522,Z2522⟩,Z3195⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6152,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2669,(R Z7500 u64 64),Z2669,Z2669⟩,Z3460⟩,⟨⟨(R u93 Z1077 93),(R (R Z5355 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2049,(R Z6524 u92 92),Z2049,Z2049⟩,⟨(R Z2834 u103 103),Z7761,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4835,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1369,Z5616,Z1369,Z1369⟩,⟨(R u109 Z2325 109),(R Z6809 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3029⟩,⟨⟨Z357,(R (R Z5101 u14 14) u78 78),Z357,Z357⟩,⟨(R u29 Z1557 29),(R Z5960 u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),Z7147,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3292⟩,⟨⟨(R Z930 u81 81),(R (R Z5176 u14 14) u78 78),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1847,(R (R Z6230 u64 64) u74 74),Z1847,Z1847⟩,⟨Z2731,Z7559,Z2731,Z2731⟩,Z3531⟩,⟨⟨(R u88 Z1134 88),Z5377,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2116 109),Z6572,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2873 88),Z7809,(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3818⟩⟩,⟨⟨⟨Z148,Z4873,Z148,Z148⟩,⟨Z1417,Z5694,Z1417,Z1417⟩,⟨(R u45 Z2386 45),(R Z6845 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3049⟩,⟨⟨Z469,(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103),Z469,Z469⟩,⟨Z1606,(R Z6010 u68 68),Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R Z7322 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3318⟩,⟨⟨Z971,Z5207,Z971,Z971⟩,⟨Z1936,(R Z6358 u92 92),Z1936,Z1936⟩,⟨Z2763,(R Z7629 u64 64),Z2763,Z2763⟩,Z3617⟩,⟨⟨Z1186,Z5399,Z1186,Z1186⟩,⟨Z2208,(R Z6628 u64 64),Z2208,Z2208⟩,(R u49 Z2895 49),Z3864⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103),Z247,Z247⟩,⟨(R u93 Z1484 93),Z5736,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6873 u64 64) u68 68),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R u108 Z3084 108)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5137 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1737 u33 33),Z6078,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2646,(R Z7365 u75 75),Z2646,Z2646⟩,Z3357⟩,⟨⟨Z999,Z5302,Z999,Z999⟩,⟨Z1968,Z6432,Z1968,Z1968⟩,⟨Z2786,(R Z7725 u92 92),Z2786,Z2786⟩,Z3665⟩,⟨⟨(R u88 Z1242 88),Z5505,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6686 u64 64),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z2976,(R (R Z4753 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4791 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,Z5595,Z1327,Z1327⟩,⟨(R u109 Z2313 109),(R (R Z6769 u68 68) u75 75),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3002⟩,⟨⟨(R Z322 u39 39),(R (R Z5087 u14 14) u78 78),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1505 29),(R (R Z5819 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z7029,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3208⟩,⟨⟨Z901,(R (R Z5163 u14 14) u78 78),Z901,Z901⟩,⟨Z1819,(R Z6180 u74 74),Z1819,Z1819⟩,⟨Z2675,(R (R Z7521 u64 64) u92 92),Z2675,Z2675⟩,Z3489⟩,⟨⟨Z1095,Z5359,Z1095,Z1095⟩,⟨Z2068,Z6536,Z2068,Z2068⟩,⟨(R Z2838 u103 103),Z7773,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4846,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1382,(R (R Z5655 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u45 Z2330 45),(R (R Z6817 u64 64) u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3033⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5106 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1567 29),(R Z5976 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R Z7207 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3298⟩,⟨⟨(R Z934 u81 81),(R (R Z5182 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u108 Z1855 108),(R (R Z6252 u75 75) u92 92),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2743,Z7589,Z2743,Z2743⟩,Z3575⟩,⟨⟨Z1148,Z5381,Z1148,Z1148⟩,⟨(R Z2133 u97 97),Z6584,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2877,(R Z7814 u64 64),Z2877,Z2877⟩,Z3825⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4881 u39 39) u103 103),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1424,Z5708,Z1424,Z1424⟩,⟨(R u109 Z2409 109),(R Z6850 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3054⟩,⟨⟨(R Z483 u12 12),(R (R Z5124 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6020 u68 68),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7327 u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3324⟩,⟨⟨Z982,Z5243,Z982,Z982⟩,⟨Z1946,Z6382,Z1946,Z1946⟩,⟨Z2772,(R Z7697 u92 92),Z2772,Z2772⟩,Z3632⟩,⟨⟨(R u88 Z1228 88),Z5412,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2217 108),Z6660,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u113 Z2933 113),Z3875⟩⟩,⟨⟨⟨Z266,(R (R Z5070 u14 14) u78 78),Z266,Z266⟩,⟨(R u93 Z1488 93),Z5751,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z6877 u64 64) u68 68),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,(R u108 Z3092 108)⟩,⟨⟨(R Z745 u16 16),(R (R Z5141 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1759 u97 97),Z6088,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2650,(R (R Z7369 u64 64) u75 75),Z2650,Z2650⟩,Z3384⟩,⟨⟨Z1009,Z5316,Z1009,Z1009⟩,⟨Z1973,(R Z6446 u64 64),Z1973,Z1973⟩,⟨Z2796,Z7733,Z2796,Z2796⟩,Z3708⟩,⟨⟨(R u88 Z1250 88),Z5531,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6700 u64 64),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z2984,(R (R Z4757 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4762 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1255 29),Z5555,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6726 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z2990⟩,⟨⟨Z292,(R (R Z5075 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1493 93),(R (R Z5766 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z6907 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z776 u75 75),(R (R Z5147 u14 14) u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1765,(R Z6100 u64 64),Z1765,Z1765⟩,⟨Z2659,(R (R Z7387 u64 64) u75 75),Z2659,Z2659⟩,Z3417⟩,⟨⟨(R u88 Z1028 88),Z5337,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2041,(R Z6502 u92 92),Z2041,Z2041⟩,⟨Z2815,Z7743,Z2815,Z2815⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4802,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1355 u92 92),Z5605,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2318 109),(R Z6793 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3011⟩,⟨⟨(R Z348 u103 103),(R (R Z5092 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1531 93),Z5857,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),(R Z7084 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3242⟩,⟨⟨Z922,(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103),Z922,Z922⟩,⟨Z1828,(R Z6204 u74 74),Z1828,Z1828⟩,⟨Z2680,Z7541,Z2680,Z2680⟩,Z3500⟩,⟨⟨(R Z1117 u24 24),Z5366,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2080 u103 103),Z6550,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2846,Z7789,Z2846,Z2846⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4859,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1408 u92 92),Z5668,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2357 109),(R (R Z6834 u68 68) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3042⟩,⟨⟨(R u88 Z389 88),(R (R Z5112 u14 14) u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1583 93),(R Z5990 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),(R Z7269 u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3305⟩,⟨⟨(R Z959 u17 17),(R (R Z5190 u14 14) u78 78),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u45 Z1880 45),(R Z6276 u75 75),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2752,Z7608,Z2752,Z2752⟩,Z3586⟩,⟨⟨(R u88 Z1177 88),Z5387,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2159 u44 44),Z6606,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u88 Z2882 88),(R Z7841 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z3849⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5058 u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1437 u12 12),(R (R Z5717 u39 39) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2433 u103 103),(R Z6858 u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R Z533 u12 12),(R (R Z5129 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1712,(R Z6036 u74 74),Z1712,Z1712⟩,⟨(R u113 Z2617 113),(R (R Z7345 u75 75) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3334⟩,⟨⟨(R Z988 u81 81),(R (R Z5285 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1956,(R Z6408 u92 92),Z1956,Z1956⟩,⟨Z2778,(R Z7707 u92 92),Z2778,Z2778⟩,Z3641⟩,⟨⟨(R u88 Z1233 88),Z5450,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u108 Z2270 108),Z6674,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2953,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4767 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1292 93),Z5569,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2298 45),(R Z6742 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2994⟩,⟨⟨(R Z297 u78 78),(R (R Z5079 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1497 93),(R (R Z5794 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R Z6958 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3158⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5154 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1789 u33 33),Z6146,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2663,Z7493,Z2663,Z2663⟩,Z3427⟩,⟨⟨(R u29 Z1050 29),Z5345,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2045,(R Z6514 u92 92),Z2045,Z2045⟩,⟨Z2822,Z7754,Z2822,Z2822⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5612,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2322 109),(R Z6801 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3023⟩,⟨⟨(R Z352 u103 103),(R (R Z5098 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1554 29),(R Z5954 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R Z7120 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3261⟩,⟨⟨Z926,(R (R Z5172 u14 14) u78 78),Z926,Z926⟩,⟨Z1837,(R Z6220 u74 74),Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R Z7545 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3506⟩,⟨⟨(R u88 Z1122 88),(R (R Z5374 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 Z2090 45),Z6564,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u88 Z2870 88),Z7804,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4867,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1412 u75 75),(R (R Z5683 u39 39) u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2381 u78 78),(R Z6840 u68 68),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3046⟩,⟨⟨Z406,(R (R Z5116 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1593 93),(R Z6000 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),(R Z7311 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3314⟩,⟨⟨Z968,(R (R Z5200 u39 39) u103 103),Z968,Z968⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6292 u64 64) u75 75),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2758,Z7618,Z2758,Z2758⟩,Z3614⟩,⟨⟨(R u88 Z1181 88),(R (R Z5393 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2187 u74 74),Z6616,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u88 Z2886 88),(R Z7847 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5062 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1470 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6862 u64 64) u68 68),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3080⟩,⟨⟨(R Z537 u12 12),(R (R Z5134 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1734 u33 33),Z6068,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2642,(R Z7356 u75 75),Z2642,Z2642⟩,Z3351⟩,⟨⟨Z993,(R (R Z5290 u39 39) u103 103),Z993,Z993⟩,⟨Z1963,Z6426,Z1963,Z1963⟩,⟨Z2783,(R (R Z7711 u64 64) u92 92),Z2783,Z2783⟩,Z3647⟩,⟨⟨(R u88 Z1238 88),Z5469,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u108 Z2274 108),Z6682,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z2965,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4787,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1321,Z5588,Z1321,Z1321⟩,⟨(R u45 Z2305 45),(R (R Z6755 u68 68) u74 74),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z2998⟩,⟨⟨Z305,(R (R Z5084 u14 14) u78 78),Z305,Z305⟩,⟨(R u29 Z1501 29),Z5803,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R Z7000 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3205⟩,⟨⟨Z883,(R (R Z5158 u14 14) u78 78),Z883,Z883⟩,⟨(R Z1815 u97 97),(R Z6166 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2670,(R Z7514 u92 92),Z2670,Z2670⟩,Z3463⟩,⟨⟨(R u93 Z1082 93),Z5356,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2050,(R Z6528 u92 92),Z2050,Z2050⟩,⟨Z2835,Z7770,Z2835,Z2835⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4836,Z88,Z88⟩,⟨Z1370,(R (R Z5628 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2326 109),(R Z6810 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3030⟩,⟨⟨Z360,(R (R Z5102 u14 14) u78 78),Z360,Z360⟩,⟨(R u29 Z1564 29),(R (R Z5964 u68 68) u74 74),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),Z7148,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3294⟩,⟨⟨(R Z931 u81 81),(R (R Z5177 u14 14) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u108 Z1849 108),(R (R Z6232 u64 64) u74 74),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2734,(R Z7580 u92 92),Z2734,Z2734⟩,Z3536⟩,⟨⟨(R u88 Z1137 88),Z5378,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z2121 109),Z6578,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2874,Z7810,Z2874,Z2874⟩,Z3820⟩⟩,⟨⟨⟨Z153,Z4875,Z153,Z153⟩,⟨Z1418,Z5696,Z1418,Z1418⟩,⟨(R u45 Z2394 45),(R Z6846 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3050⟩,⟨⟨Z479,(R (R Z5120 u14 14) u78 78),Z479,Z479⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6012 u68 68),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2603 113),(R Z7323 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3319⟩,⟨⟨Z972,Z5215,Z972,Z972⟩,⟨Z1937,(R Z6360 u92 92),Z1937,Z1937⟩,⟨Z2768,(R Z7688 u92 92),Z2768,Z2768⟩,Z3618⟩,⟨⟨Z1190,Z5401,Z1190,Z1190⟩,⟨Z2209,Z6654,Z2209,Z2209⟩,(R u113 Z2921 113),Z3866⟩⟩,⟨⟨⟨Z250,(R (R Z5066 u14 14) u78 78),Z250,Z250⟩,⟨(R u93 Z1485 93),Z5740,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2476 80),(R Z6874 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u108 Z3086 108)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5138 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,Z6080,Z1749,Z1749⟩,⟨Z2647,(R Z7366 u75 75),Z2647,Z2647⟩,Z3359⟩,⟨⟨Z1003,Z5307,Z1003,Z1003⟩,⟨Z1969,Z6436,Z1969,Z1969⟩,⟨Z2787,(R (R Z7729 u64 64) u92 92),Z2787,Z2787⟩,Z3668⟩,⟨⟨(R u88 Z1243 88),Z5518,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6688 u64 64),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z2978,(R (R Z4754 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1329,Z5597,Z1329,Z1329⟩,⟨(R u109 Z2314 109),(R (R Z6770 u68 68) u75 75),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3004⟩,⟨⟨(R Z323 u39 39),(R (R Z5088 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1507 29),(R (R Z5820 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),(R Z7055 u75 75),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3209⟩,⟨⟨(R Z904 u17 17),(R (R Z5164 u14 14) u78 78),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1821,(R Z6184 u74 74),Z1821,Z1821⟩,⟨Z2676,Z7523,Z2676,Z2676⟩,Z3493⟩,⟨⟨Z1101,Z5360,Z1101,Z1101⟩,⟨Z2070,Z6538,Z2070,Z2070⟩,⟨(R Z2839 u103 103),Z7774,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1383,Z5657,Z1383,Z1383⟩,⟨(R u45 Z2331 45),(R (R Z6829 u68 68) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3034⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1568 29),(R Z5978 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,(R (R Z7240 u74 74) u92 92),Z2575,Z2575⟩,Z3299⟩,⟨⟨Z936,(R (R Z5183 u14 14) u78 78),Z936,Z936⟩,⟨Z1856,(R Z6256 u75 75),Z1856,Z1856⟩,⟨Z2747,Z7597,Z2747,Z2747⟩,Z3579⟩,⟨⟨Z1167,(R (R Z5382 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2136,Z6588,Z2136,Z2136⟩,⟨Z2878,(R Z7816 u64 64),Z2878,Z2878⟩,Z3826⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4882 u39 39) u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1426,Z5710,Z1426,Z1426⟩,⟨(R u109 Z2411 109),(R Z6853 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3056⟩,⟨⟨Z524,(R (R Z5125 u14 14) u78 78),Z524,Z524⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6024 u68 68),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R Z7328 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3325⟩,⟨⟨(R Z983 u81 81),Z5246,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1947,Z6392,Z1947,Z1947⟩,⟨Z2774,(R Z7699 u92 92),Z2774,Z2774⟩,Z3633⟩,⟨⟨(R u88 Z1229 88),Z5417,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2220 108),Z6664,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u113 Z2934 113),Z3876⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5071 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1489 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R (R Z6880 u64 64) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u108 Z3095 108)⟩,⟨⟨(R Z747 u16 16),(R (R Z5142 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1760 u97 97),Z6092,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2651,(R Z7371 u75 75),Z2651,Z2651⟩,Z3385⟩,⟨⟨(R Z1015 u24 24),Z5317,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1974,(R Z6448 u64 64),Z1974,Z1974⟩,⟨(R Z2808 u39 39),Z7735,(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3716⟩,⟨⟨(R u88 Z1251 88),(R (R Z5534 u39 39) u103 103),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u108 Z2282 108),Z6704,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z2985,(R (R Z4758 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25744 ok25744)
