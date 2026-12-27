import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s43807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 76971183112204) (lf 57349)) (node (lf 2751782921) (lf 918844280247222307) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 9298059819944828796958) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 1044920335097200652) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 810737552788455440) (lf 7305793449980110340134) (lf 2885804043)) (node (lf 131403384971407) (lf 7379454313390888255504) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 7822203208151649861676) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 90170355810340) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 819744752982736926) (lf 11745222791) (lf 11745222791)) (node (lf 135802505322663) (lf 6641539521041959993372) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 8265060175009817395246) (lf 1810643) (lf 1810643)) (node (lf 9445872513899808129212) (lf 1130534361507938372) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12953297041) (lf 878300895061114926) (lf 12953297041) (lf 12953297041)) (node (lf 4362592287) (lf 7822338307344378200092) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 8265105220901695832128) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 78069083783176) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3309929) (lf 1153012773601722382) (lf 1204363)) (node (lf 127554691580068) (lf 1008918477656555596) (lf 127554691580068) (lf 127554691580068)) (node (lf 127556839325892) (lf 7527046293573482151976) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792429613) (lf 882790748645785614) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42334217707533) (lf 1008885487811190800) (lf 1108015258624950328) (lf 42334217707533)) (node (lf 4362444841) (lf 6641611572038928285712) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 7896026213243641315372) (lf 16309182611) (lf 16309182611)) (node (lf 139104664330421) (lf 140748495478820) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731948684) (lf 774711505823563816) (lf 9731948684) (lf 9731948684)) (node (lf 4362543145) (lf 7822176177757792567324) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 7822284277342989189172) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 1107994370387132486) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 1135002774548742190) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 7822176178857304195102) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 8265105231896812109908) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 91264834125832) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 140753058463766) (lf 4630814725)) (node (lf 3020251173) (lf 1135030259721961539) (lf 3020251173) (lf 3020251173)) (node (lf 44535388872717) (lf 7527082322370501181480) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 91269867290644) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049477) (lf 810733698323603484) (lf 9076843027138708570180) (lf 95118293049477)) (node (lf 16308920467) (lf 9297969740255699828752) (lf 16308920467) (lf 16308920467)) (node (lf 16443416773) (lf 8265060173910305767468) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 1098969578946330662) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371475) (lf 963877533915988008) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056383) (lf 7084333436405832597532) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 9298167918430513791028) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 1130533264412213352) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565637) (lf 1008905279020490804) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734143692805) (lf 7084333437505344225310) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676901) (lf 138001863180296) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 1062957271447273480) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 882795692287361060) (lf 11208351879)) (node (lf 1062952877763674276) (lf 6346391609265000529936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 8265042157312772997160) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960233) (lf 138005219033108) (lf 16040960233) (lf 16040960233))) (node (node (lf 81604190059559036492267526) (lf 963856087936163868) (lf 140753863868496) (lf 81604190059559036492267526)) (node (lf 134152566751396) (lf 7896107262643771342864) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843415) (lf 7527091332868290822190) (lf 1843415) (lf 1843415)) (node (lf 206715971502136) (lf 138004682096696) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 7379517370382741323804) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 9298113876334496874550) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473693) (lf 1108016360619688046) (lf 3473693) (lf 3473693))) (node (node (lf 100616656707719) (lf 918839882200645667) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 7379517371482252951582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 17181925384) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 140753863868424) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 7305793435686459179020) (lf 155659)) (node (lf 3825541157) (lf 954873085252239432) (lf 3825541157) (lf 3825541157)) (node (lf 44535120453641) (lf 9298077834343338311710) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 1071941932861472780) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 878307490117713936) (lf 891820483057057848) (lf 13624254603)) (node (lf 855780147877691534) (lf 8264898028930557345808) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513254010118275088) (lf 6715425585324827770924) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8389566579) (lf 891802896575283236) (lf 8389566579) (lf 8389566579))) (node (node (lf 9346855575561) (lf 878307491057238046) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252212596902) (lf 7526983236581629083676) (lf 135252212596902) (lf 135252212596902)) (node (lf 1827027) (lf 8265105211006091182126) (lf 1827027) (lf 1827027)) (node (lf 210014640521278) (lf 1130538759554515012) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1843345) (lf 864786796906020910) (lf 1843345) (lf 1843345)) (node (lf 516151) (lf 8265096193911231774748) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 7896125307828606435400) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 140747017928712) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3244397) (lf 1107963581578215438) (lf 1597587)) (node (lf 1400875) (lf 963886874261880899) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 9297933724652820332584) (lf 1679563) (lf 1679563)) (node (lf 16980484331) (lf 85221681266702) (lf 16980484331) (lf 16980484331))) (node (node (lf 81000833945388945089052676) (lf 1135014318145765392) (lf 140753998102584) (lf 81000833945388945089052676)) (node (lf 1369129474180087848) (lf 7527055287578597376016) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 51132995510293) (lf 7527136367765052981292) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513849524) (lf 882796796832153638) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3422740499) (lf 810740302842593320) (lf 3422740499) (lf 3422740499)) (node (lf 516147) (lf 6420241642551826022428) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 7527172400960118521908) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 127553751547984) (lf 3416479) (lf 3416479))) (node (node (lf 55528894275589) (lf 864790088797028387) (lf 55528894275589) (lf 55528894275589)) (node (lf 140750441922748) (lf 6420241643651337650206) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 137998104625160) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 140748628738056) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 747687703466000420) (lf 13221798021)) (node (lf 3020201997) (lf 6346382602065745772560) (lf 3020201997) (lf 3020201997)) (node (lf 100344827885064449117683724) (lf 7896026211044618059816) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 108862053597204) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6346382602072256233604) (lf 864780749122306076) (lf 1153056757691367492) (lf 6346382602072256233604)) (node (lf 31339638579221) (lf 7822239221555506102288) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003799) (lf 8265105209906579554348) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928259766) (lf 140748629696550) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 237595) (lf 1134999476013858856) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 7895990175650529263644) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 7896071254737473241142) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 1130537662458789992) (lf 3244303) (lf 3244303))) (node (node (lf 8412490009117514285188) (lf 864791188308672547) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 7895990176750040891422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 16844980232) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 1044943972181000200) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133315338247) (lf 702640711203520528) (lf 1071946878650286116) (lf 40133315338247)) (node (lf 1062952877763625100) (lf 7084261372214724771856) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13624729743) (lf 8265060171711282511912) (lf 13624729743) (lf 13624729743)) (node (lf 140753462198504) (lf 16844783638) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 96216999387275) (lf 1008913529384468508) (lf 1153056760107286632) (lf 96216999387275)) (node (lf 31339772796951) (lf 7896125277042280857616) (lf 31339772796951) (lf 31339772796951)) (node (lf 1745097) (lf 7379562416274619760686) (lf 1745097) (lf 1745097)) (node (lf 2072701) (lf 138005219033144) (lf 2072701) (lf 2072701))) (node (node (lf 14966579343) (lf 954870334929666092) (lf 14966579343) (lf 14966579343)) (node (lf 12953559213) (lf 8264961085922410414108) (lf 12953559213) (lf 12953559213)) (node (lf 193520556802128) (lf 7527172407557188288576) (lf 193520556802128) (lf 193520556802128)) (node (lf 3408159) (lf 140753998405750) (lf 3408159) (lf 3408159))) (node (node (lf 127005875364007) (lf 954868679756505152) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 8264961087021922041886) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 137998104690700) (lf 16577847527) (lf 16577847527)) (node (lf 3342673) (lf 9076437672385918910476) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1062926485121794060) (lf 1138821)) (node (lf 57728185999397) (lf 1008916280780783688) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 8265105202209998159902) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 1107970729880502284) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 918841536031588368) (lf 1044943972181000248) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 6715389541134645952528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 7822230229749414133804) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 1044925283906158628) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361898505) (lf 954870333990141982) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772813353) (lf 9297870667660967264284) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 7379517383576880857140) (lf 1728715) (lf 1728715)) (node (lf 17249050817) (lf 138001997496390) (lf 17249050817) (lf 17249050817))) (node (node (lf 1335331) (lf 918841538044854318) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 9298167905236374257692) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 8265105225299742343240) (lf 1892515) (lf 1892515)) (node (lf 3178801) (lf 90165322481672) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3211631) (lf 134148203675668) (lf 1409359877)) (node (lf 11745468587) (lf 1008922877850550356) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 7379481348182792060968) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1062934733740933134) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049483) (lf 878288799225069596) (lf 8781541999571487998020) (lf 95118293049483)) (node (lf 1466419) (lf 9297942718657935556624) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 9298023798844391161900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 91269867634726) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 878307491728326696) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564861) (lf 7379472334386467536924) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 7822338320538517733428) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 130852286480464) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 900827139937992756) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 7379472335485979164702) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 10402054152) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 127550328602632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 9002758795676143108132) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 7084252365015470014480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 7527136365566029725736) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648378493627318318) (lf 138004279394324) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7527046286980775231620) (lf 900827138327379996) (lf 140750776565830) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 7379562399781945344016) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134471) (lf 7379508373079091216430) (lf 14430134471) (lf 14430134471)) (node (lf 7986913385) (lf 138001997414456) (lf 7986913385) (lf 7986913385))) (node (node (lf 1269907) (lf 810742501865848876) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 7896107283534492270646) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 1071986464089030764) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 954870335600754742) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 7084360459103108497438) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 138004547862536) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 127550328799240) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 756694357259911184) (lf 1153049058962374692) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 7895918111459421437968) (lf 7449468971) (lf 7449468971)) (node (lf 16040648847) (lf 8265105207707556298792) (lf 16040648847) (lf 16040648847)) (node (lf 17181819112) (lf 127553751547926) (lf 17181819112) (lf 17181819112))) (node (node (lf 96217938927759) (lf 756694358199435294) (lf 1153056760912593012) (lf 96217938927759)) (node (lf 65424767508503) (lf 8265096187314162008080) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 8265006131814288850990) (lf 761939) (lf 761939)) (node (lf 1711436585126035516) (lf 1130512371275055172) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 15100797085) (lf 1008900880973791267) (lf 15100797085) (lf 15100797085)) (node (lf 12685058205) (lf 7822284264148849655836) (lf 12685058205) (lf 12685058205)) (node (lf 2105569) (lf 9298059838636526469184) (lf 2105569) (lf 2105569)) (node (lf 3522847) (lf 76969572139016) (lf 3522847) (lf 3522847))) (node (node (lf 8486285992611741450374) (lf 963877535526600768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430052551) (lf 7822284265248361283614) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 747682759690207244) (lf 16577781927) (lf 16577781927)) (node (lf 3539285) (lf 738667308461096972) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 9076861010750892507148) (lf 1138823)) (node (lf 57728185999369) (lf 954875284275494988) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512069) (lf 6641602578033813061672) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 747682759824424974) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 963849490866135056) (lf 17180524600) (lf 42333143932939)) (node (lf 3154485265) (lf 7822194185559232315408) (lf 3154485265) (lf 3154485265)) (node (lf 16309199059) (lf 7084369473998944649260) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 1071946881670430756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435957261) (lf 1008893184392585246) (lf 5435957261) (lf 5435957261)) (node (lf 3825655849) (lf 6715371533333206204444) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 8264961099116549947444) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 1130533262130511942) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 1008901980485435427) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 6715371534432717832222) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 9298113888429124780108) (lf 1990851) (lf 1990851)) (node (lf 3195187) (lf 140748494503944) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 134148203675670) (lf 2483134469)) (node (lf 15772016811) (lf 1135024764781297750) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 8264925063722461151272) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676909) (lf 1107970730014720014) (lf 15906676909) (lf 15906676909))) (node (node (lf 112709673787525) (lf 878296495806578716) (lf 1071964470836330564) (lf 112709673787525)) (node (lf 12148170899) (lf 7527082309176361648144) (lf 12148170899) (lf 12148170899)) (node (lf 16443416787) (lf 8265042159511796252716) (lf 16443416787) (lf 16443416787)) (node (lf 974903) (lf 1062940781927301158) (lf 974903) (lf 974903))) (node (node (lf 46732801122309) (lf 918841537642201128) (lf 46732801122309) (lf 46732801122309)) (node (lf 2056381) (lf 8264916049926136627228) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 7896161325630509187124) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 138005219033168) (lf 3227913) (lf 3227913))) (node (node (lf 125906229469349) (lf 963869287243235380) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 8264916051025648255006) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 137999849668616) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 17180327944) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 1062939679261130788) (lf 2617368583)) (node (lf 130304812884133) (lf 7895909104260166680592) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 9298023796645367906344) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 138004682096660) (lf 16040911023) (lf 16040911023))) (node (node (lf 17043571204103) (lf 954848888547205148) (lf 1108013059601662032) (lf 17043571204103)) (node (lf 134702322573477) (lf 8265006115321614434320) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951430) (lf 8264952088618760306734) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 206716105818216) (lf 138004279394360) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10478164998020038606860) (lf 878301994438541356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 7896017197248293535772) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 7896125297933001785398) (lf 14967038111) (lf 14967038111)) (node (lf 3277079) (lf 1108015258624950299) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120682653817520134) (lf 1008913531129298998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907571875973) (lf 7896017198347805163550) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 138005084798984) (lf 7449927719) (lf 7449927719)) (node (lf 3244363) (lf 1099005860212703240) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205152083120300036) (lf 878296495001272336) (lf 1044926379994841126) (lf 9740205152083120300036)) (node (lf 61026049810471) (lf 6420223621556246741008) (lf 61026049810471) (lf 61026049810471)) (node (lf 130855441318030) (lf 6715398563727063498796) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577896691) (lf 135250333057046) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 783715955963707422) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 9298167898639304491024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 8265042160611307880494) (lf 778267) (lf 778267)) (node (lf 141304224653533) (lf 1130531062973005892) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12953313425) (lf 1135001675037114412) (lf 12953313425) (lf 12953313425)) (node (lf 16980091037) (lf 7527172387765978988572) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 9298077853035035983936) (lf 827459) (lf 827459)) (node (lf 3309861) (lf 1044912086343319560) (lf 3309861) (lf 3309861))) (node (node (lf 2751782949) (lf 1008913531800387648) (lf 2751782949) (lf 2751782949)) (node (lf 14430036103) (lf 7527172388865490616350) (lf 14430036103) (lf 14430036103)) (node (lf 7047028777) (lf 882790748511567884) (lf 7047028777) (lf 7047028777)) (node (lf 3359067) (lf 9076536751577721241612) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1044912086343680012) (lf 90117)) (node (lf 7046766631) (lf 918844280247222339) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 7822338308443889827870) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241449) (lf 1130531059214909452) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033287691) (lf 819744752043212816) (lf 882796791798988838) (lf 5033287691)) (node (lf 105015105872015) (lf 7527028265980833103888) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388905489) (lf 7895990184446622285868) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 137999715598372) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745353871) (lf 878301993499017246) (lf 11745353871) (lf 11745353871)) (node (lf 104465887019174) (lf 6715326497336932417564) (lf 104465887019174) (lf 104465887019174)) (node (lf 1810635) (lf 9298077843139431333934) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 1098986071620747332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100780689) (lf 819750793317302307) (lf 15100780689) (lf 15100780689)) (node (lf 532543) (lf 7896125283639350624284) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 9298122889031309770816) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 891790796242665480) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3342697) (lf 78070694739982) (lf 1335435)) (node (lf 127554691580068) (lf 1008918473160097859) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663051) (lf 7822194198753371848744) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1130511268139532302) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888517) (lf 1008913528579162128) (lf 1108016358136594488) (lf 24740957888517)) (node (lf 3020234769) (lf 6715398548333900709904) (lf 3020234769) (lf 3020234769)) (node (lf 8929188018558074372242) (lf 8264961094718503436332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 140754334023716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1204243) (lf 878296496611885096) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 7895963154052764991516) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 7896071253637961613364) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 1130538759688732742) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 1135014320159031342) (lf 1351717) (lf 1351717)) (node (lf 4362575929) (lf 7895963155152276619294) (lf 4362575929) (lf 4362575929)) (node (lf 7852597349) (lf 9298167936022699835476) (lf 7852597349) (lf 7852597349)) (node (lf 3506485) (lf 1044926379994693640) (lf 3506485) (lf 3506485)))) (node (node (node (lf 78582687194285503361908741) (lf 3449251) (lf 1108015258624950294) (lf 78582687194285503361908741)) (node (lf 3020251149) (lf 1135030264486920288) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162573) (lf 8264952085320225423400) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 16844783636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093893) (lf 810737553593761820) (lf 1153049061109858372) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 7084369458605781860368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 9298077842039919706156) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805995245751) (lf 1130537658029604902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 1008898686447255592) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 7379481341585722294300) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 7379562420672666271798) (lf 16980353181) (lf 16980353181)) (node (lf 3195149) (lf 1071984265065775208) (lf 3195149) (lf 3195149))) (node (node (lf 125906229436549) (lf 1008913530995081268) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412128261) (lf 7379481342685233922078) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 108862053597192) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 1107993268392067080) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 98966985793588) (lf 891802891542118436) (lf 13355835527)) (node (lf 1062944631225090188) (lf 6420178585559972954128) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 9298059825442386935848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936173) (lf 17181925396) (lf 17248936173) (lf 17248936173))) (node (node (lf 9961448974183116652550) (lf 963877533110681628) (lf 140753998102608) (lf 9961448974183116652550)) (node (lf 1098981675319574692) (lf 8265042144118633463824) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761481) (lf 7822239238048180518958) (lf 1761481) (lf 1761481)) (node (lf 2072827) (lf 134150821412920) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399830) (lf 918828892922937388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 7527091322972686172188) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818524) (lf 8265105215404137693238) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490077) (lf 1130538762373087342) (lf 3490077) (lf 3490077))) (node (node (lf 127005875314855) (lf 918839888039215168) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 7527091324072197799966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 698136016963354636) (lf 16577798375) (lf 16577798375)) (node (lf 3178833) (lf 140753998102536) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3473761) (lf 882782498147827724) (lf 286731)) (node (lf 2751766537) (lf 963880284506996808) (lf 2751766537) (lf 2751766537)) (node (lf 57729259986953) (lf 7896161313535881281566) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 1130534357749841932) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 900827137522073616) (lf 1044942872669356088) (lf 11476787339)) (node (lf 1071961176664260774) (lf 9297915697060171284496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256791060496) (lf 7084360466799689891884) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 68727329415221) (lf 1130512369127571492) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140973581) (lf 918823944785068062) (lf 1140973581) (lf 1140973581)) (node (lf 135252682399910) (lf 7822131141761518780444) (lf 135252682399910) (lf 135252682399910)) (node (lf 1827019) (lf 9298122879135705120814) (lf 1827019) (lf 1827019)) (node (lf 210014103650366) (lf 140750642962500) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1843393) (lf 878307492130979886) (lf 1843393) (lf 1843393)) (node (lf 4228243487) (lf 9298113862040845713436) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 8265060189303468556360) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 108856348950536) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 140747018469390) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 963886881576763476) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 6641611585233067819048) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 137998239399950) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017446539126980612) (lf 711654505380560924) (lf 891820483728162884) (lf 81000834017446539126980612)) (node (lf 1369119578441187344) (lf 7822203192758487072784) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 64327135043605) (lf 7822284272944942678060) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 1130511269750145062) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 115460667555987) (lf 878300894658461736) (lf 115460667555987) (lf 115460667555987)) (node (lf 516123) (lf 6641602571436743295004) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 7896107282434980642868) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 138004279394384) (lf 3449251) (lf 3449251))) (node (node (lf 88253503491431971867082756) (lf 864790095440904244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 6641602572536254922782) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 85221680726024) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 107756703383560) (lf 3391803) (lf 3391803)))) (node (node (node (lf 107763146522757) (lf 3391869) (lf 8560036937906308562980) (lf 107763146522757)) (node (lf 7315234853) (lf 6420169578360718196752) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 8264961092519480180776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 10402529300) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 864776894858919964) (lf 1044943972181082182) (lf 7526974222789667537028)) (node (lf 64325255864371) (lf 7896026197850478526480) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426780905495) (lf 9298122878036193493036) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928128694) (lf 140754334040102) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 253979) (lf 1135014319756378152) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 8264925057125391384604) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 8265006136212335362102) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 1108013062084804712) (lf 3457297) (lf 3457297))) (node (node (lf 8412526037914533249156) (lf 878307492667850806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 8264925058224903012382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 127553751547912) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 1062958370958917640) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133315338245) (lf 878287698908119056) (lf 1098968476817162276) (lf 40133315338245)) (node (lf 1433647) (lf 7379409277394614468624) (lf 1433647) (lf 1433647)) (node (lf 16040681615) (lf 9298077839840896450600) (lf 16040681615) (lf 16040681615)) (node (lf 140753462198504) (lf 107762541953046) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9731956875) (lf 1134996726765027356) (lf 9076870070726705397868) (lf 9731956875)) (node (lf 65424767508531) (lf 8265060158517142978576) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843401) (lf 7527136368864564609070) (lf 1843401) (lf 1843401)) (node (lf 1711436585663037532) (lf 17181139000) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 999903581552459918) (lf 963864889196724268) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559197) (lf 9297978754052024352796) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 7822320312737077985344) (lf 1843423) (lf 1843423)) (node (lf 3440927) (lf 140754334695542) (lf 3440927) (lf 3440927))) (node (node (lf 127005875298439) (lf 954870336271843392) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027664485213765386246) (lf 9297978755151535980574) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 85221546573836) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 140746883760140) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1107962482066587660) (lf 1204357)) (node (lf 3825541129) (lf 1135017065582231619) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874249) (lf 9298122870339612098590) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1130538755796418572) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 954842291477176336) (lf 1098987168514752568) (lf 1155085)) (node (lf 8781505959233624260750) (lf 7084324422609508073488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 7896017206044386557996) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 1130531060825522212) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957263) (lf 963857187447791646) (lf 5435957263) (lf 5435957263)) (node (lf 3825655861) (lf 6346436651858344083484) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 7527091336166825705524) (lf 2056403) (lf 2056403)) (node (lf 17248821441) (lf 1044943975603830854) (lf 17248821441) (lf 17248821441))) (node (node (lf 303139) (lf 954858784151683107) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 6346436652957855711262) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 9298167929425630068808) (lf 1990891) (lf 1990891)) (node (lf 3211569) (lf 1044925280483049480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 1108015258624950292) (lf 2483101701)) (node (lf 11611234443) (lf 1135023665269669972) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 7527055300772736909352) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 1130533258372415502) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 756694358065217564) (lf 1153030369411907652) (lf 112710479093899)) (node (lf 3691421747) (lf 6715425569931664982032) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 7527172396562072010796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974963) (lf 137999850012710) (lf 974963) (lf 974963))) (node (node (lf 29139004465157) (lf 900812289282998307) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548467) (lf 7527046286976412385308) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 7896125296833490157620) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 134150821412944) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 918833290969448500) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 7527046288075924013086) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 90170355646472) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 129749620293640) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 1153012775078117412) (lf 2617319431)) (node (lf 95119232770189) (lf 7379400270195359711248) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 7822284270745919422504) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 129752774836244) (lf 1958123) (lf 1958123))) (node (node (lf 7527046286980976582788) (lf 918820090991370268) (lf 1153049061244076102) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 7527136352371890192400) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650899) (lf 7527082325669036064814) (lf 16577650899) (lf 16577650899)) (node (lf 7986913337) (lf 10402529336) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269899) (lf 810742495423397932) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 7379508363183486566428) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 8265042165009354391606) (lf 778271) (lf 778271)) (node (lf 3293461) (lf 1130534364192292972) (lf 3293461) (lf 3293461))) (node (node (lf 25841275035655) (lf 963877534855512118) (lf 25841275035655) (lf 25841275035655)) (node (lf 125907840344261) (lf 7379508364282998194206) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 130852286480392) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 129749620490248) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 878294295977984016) (lf 9076861023945032040484) (lf 79791760605864921497911300)) (node (lf 3154436111) (lf 8264852992934283558928) (lf 3154436111) (lf 3154436111)) (node (lf 16040845455) (lf 9298122875837170237480) (lf 16040845455) (lf 16040845455)) (node (lf 17181802728) (lf 129752774836246) (lf 17181802728) (lf 17181802728))) (node (node (lf 10671497359) (lf 878294296917508126) (lf 10671497359) (lf 10671497359)) (node (lf 65424633258007) (lf 9298113855443775946768) (lf 65424633258007) (lf 65424633258007)) (node (lf 761931) (lf 9298023799943902789678) (lf 761931) (lf 761931)) (node (lf 14020088509751603462204) (lf 107762542051396) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1302673) (lf 1008900885470511148) (lf 1302673) (lf 1302673)) (node (lf 16980091061) (lf 7896071240443822080028) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 7822338327135587500096) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 882782497342062600) (lf 3178789) (lf 3178789))) (node (node (lf 8486322021408760414342) (lf 1008911876090232867) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 7896071241543333707806) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1130494775330652172) (lf 15503777959) (lf 15503777959)) (node (lf 3408215) (lf 7231862344203410636812) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1153056753933271052) (lf 1204359)) (node (lf 128104447402149) (lf 963882481382768716) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 6715389554328785485864) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 1130494775464869902) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 24740152582149) (lf 963849490866397200) (lf 1108013059601662008) (lf 24740152582149)) (node (lf 4362461225) (lf 7895981161854204739600) (lf 4362461225) (lf 4362461225)) (node (lf 14295916691) (lf 7379517379178834346028) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 1098968479434702884) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5435957257) (lf 1008913529518686238) (lf 5435957257) (lf 5435957257)) (node (lf 35737953542185) (lf 7084306414808068325404) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 9297978767246163886132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 1130534361642156102) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7084306415907579953182) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 8265105227498765598796) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 91263223513096) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 135247849521174) (lf 4630618117)) (node (lf 15771984011) (lf 1135024766928781398) (lf 15771984011) (lf 15771984011)) (node (lf 42336231399437) (lf 9297942731852075089960) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 140754333843470) (lf 16980484301) (lf 16980484301))) (node (node (lf 95118293082253) (lf 783715955829489692) (lf 1098986069003206724) (lf 95118293082253)) (node (lf 16308936883) (lf 7822230214356251344912) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 9298059827641410191404) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 1130533259983028262) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 954855490918711336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564851) (lf 9297933718055750565916) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 8265096207105371308084) (lf 16980353237) (lf 16980353237)) (node (lf 3260681) (lf 17181139024) (lf 3260681) (lf 3260681))) (node (node (lf 125905424130181) (lf 963877534721294388) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 9297933719155262193694) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 10402332680) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 891820483057057800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 1098968476816965668) (lf 4764852231)) (node (lf 130303739076749) (lf 8264843985735028801552) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 7527172394363048755240) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958063) (lf 134150821412884) (lf 1958063) (lf 1958063))) (node (node (lf 25840603766799) (lf 954870333855924252) (lf 140753058463824) (lf 25840603766799)) (node (lf 103366241173668) (lf 9298023783451228373008) (lf 103366241173668) (lf 103366241173668)) (node (lf 15101255893) (lf 9297969756748374245422) (lf 15101255893) (lf 15101255893)) (node (lf 1693418338862825528) (lf 129752774836280) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 85837127663780156267462668) (lf 864785697394393132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 8264952078723155656732) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 8265060179407863906358) (lf 1826975) (lf 1826975)) (node (lf 3375389) (lf 1108015261108060268) (lf 3375389) (lf 3375389))) (node (node (lf 100617059377319) (lf 1135014320695902262) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 8264952079822667284510) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 135250333057032) (lf 7986798663) (lf 7986798663)) (node (lf 3293515) (lf 1108013059601661960) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1006739467) (lf 783715955024183312) (lf 1062940778772758566) (lf 1006739467)) (node (lf 61026049810447) (lf 6641584550441164013584) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783528078) (lf 7084333445201925619756) (lf 130856783528078) (lf 130856783528078)) (node (lf 16443662547) (lf 138005219033110) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 878297595452440606) (lf 11745222795) (lf 11745222795)) (node (lf 93696104703966975552176150) (lf 6198817663272125448220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 9298059828740921819182) (lf 680011) (lf 680011)) (node (lf 9445872513900345131228) (lf 1062957274601717828) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286289) (lf 1135014320024813612) (lf 1286289) (lf 1286289)) (node (lf 1564735) (lf 7822320292945868685340) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 7896161332227578953792) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 1098955282677071880) (lf 3326245) (lf 3326245))) (node (node (lf 31338833174565) (lf 1135012667535654947) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 7822320294045380313118) (lf 15503777927) (lf 15503777927)) (node (lf 13282128667113555558440) (lf 891797947766325260) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391835) (lf 747674509326467084) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 1107962482066391052) (lf 155653)) (node (lf 31338833174537) (lf 918844288233209928) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 7896125284738862252062) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638012073) (lf 1062934733606715404) (lf 15638012073) (lf 15638012073))) (node (node (lf 9597722763) (lf 864770297587589136) (lf 1062940778772955174) (lf 9597722763)) (node (lf 131404458746023) (lf 7822176171160722800656) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395921) (lf 8264925065921484406828) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 882795697320525860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6420178585566483398790) (lf 864780749256523806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974220161190) (lf 7084261378811794538524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 8265096203806836424750) (lf 2056413) (lf 2056413)) (node (lf 210014640652382) (lf 1130537660042870852) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15101075613) (lf 819750800632234030) (lf 15101075613) (lf 15101075613)) (node (lf 4228309039) (lf 8265060165114212745244) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 9298167925027583557696) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 78070694395912) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3178861) (lf 1107963581578018830) (lf 1597579)) (node (lf 15570641062) (lf 1008918479804039244) (lf 15570641062) (lf 15570641062)) (node (lf 5167996939) (lf 7895981175048344272936) (lf 5167996939) (lf 5167996939)) (node (lf 13429720636300764741676) (lf 891797947900542990) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42333143932933) (lf 1134996725959720976) (lf 1108019656671526968) (lf 42333143932933)) (node (lf 4362444817) (lf 7084333429808762830864) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 9297978762848117375020) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 91269867438118) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 783718705078321192) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 8264898035527627112476) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 8265006135112823734324) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 140750777180230) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 819754099167117364) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 8264898036627138740254) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 9298167937122211463254) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 1062940778772611080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 140753863868438) (lf 11074117765)) (node (lf 7315234859) (lf 5829873768000938803216) (lf 7315234859) (lf 7315234859)) (node (lf 59928551661581) (lf 9297969753449839362088) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 107762541953044) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 878300893853155356) (lf 9076861041537218084932) (lf 112711552835717)) (node (lf 1482805) (lf 7379517363785671557136) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 8265096202707324796972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805189939383) (lf 1107976778201088038) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10256632915856606773254) (lf 1008898681950724136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466523) (lf 7527055294175667142684) (lf 1466523) (lf 1466523)) (node (lf 9298167940976408625308) (lf 7527136373262611120182) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3244301) (lf 1130534363923857512) (lf 3244301) (lf 3244301))) (node (node (lf 6641602578041397330052) (lf 1135006073083625524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505150469) (lf 7527055295275178770462) (lf 55530505150469) (lf 55530505150469)) (node (lf 16443547813) (lf 138001997414408) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 140750642249736) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 123158389325859) (lf 1044925280483409956) (lf 13356032135)) (node (lf 1062952877763674252) (lf 6641539514444890226704) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 7822338313941447966760) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17248936169) (lf 90170355646486) (lf 17248936169) (lf 17248936169))) (node (node (lf 9961448981879765196810) (lf 1008895937198424092) (lf 9076861061328427384936) (lf 9961448981879765196810)) (node (lf 134153036538020) (lf 9298059812248247402512) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101239497) (lf 7896026214343152943150) (lf 15101239497) (lf 15101239497)) (node (lf 2056435) (lf 138005084799032) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 918841537910636588) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 7822239228152575868956) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 9298122883533751631926) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 1130538762775740532) (lf 3522845) (lf 3522845))) (node (node (lf 127004935774343) (lf 918839882200670272) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670170696942895236) (lf 7822239229252087496734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1130481581190922252) (lf 15638257863) (lf 15638257863)) (node (lf 3211601) (lf 639588116658765836) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 1153029266142167052) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1008916274136809507) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 8265096195010743402526) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 1098963530625744908) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 918813493921341456) (lf 1098986069003108408) (lf 13624270987)) (node (lf 1071952929991475342) (lf 6420241635954756255760) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513262256791027728) (lf 7379508371979579588652) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8389566565) (lf 90170356006948) (lf 8389566565) (lf 8389566565))) (node (node (lf 44531361898509) (lf 918841536971112478) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220161190) (lf 7895918118056491204636) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 9298167915131978907694) (lf 2056415) (lf 2056415)) (node (lf 1720439936224313406) (lf 140754334285892) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 15101075601) (lf 900827139535339566) (lf 15101075601) (lf 15101075601)) (node (lf 516143) (lf 8265105201110486532124) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 9298077857433082495048) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 90163711868936) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3342701) (lf 9076861011850404134926) (lf 1089541)) (node (lf 7181033515) (lf 1008922871206674467) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 6715398561528040243240) (lf 13758980235) (lf 13758980235)) (node (lf 15906726061) (lf 1044920335231418382) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743115) (lf 734173611149213724) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 1369129474180055056) (lf 7895990169053459496976) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 12544308438262509879364) (lf 7896071249239915102252) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298262528114529304756) (lf 891803996086911014) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29139004465171) (lf 819747502097350696) (lf 29139004465171) (lf 29139004465171)) (node (lf 417835) (lf 6715389547731715719196) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 8265042163909842763828) (lf 8389369933) (lf 8389369933)) (node (lf 3457285) (lf 129752774836304) (lf 3457285) (lf 3457285))) (node (node (lf 88255274378863047984037892) (lf 878307492533633076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 6715389548831227346974) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 10402037768) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 108856349229064) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3416479) (lf 8707610890496253411364) (lf 1105927)) (node (lf 7315234829) (lf 6641530507245635469328) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939107644646129676) (lf 9297978760649094119464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960495) (lf 16844980244) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046280383705464964) (lf 878307490923020316) (lf 1062958370958999622) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 8264961079325340647440) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 9298167914032467279916) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1112522164304265398) (lf 107762541953080) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286299) (lf 783720904101576748) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 9297942725255005323292) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 9298023804341949300790) (lf 6510338079) (lf 6510338079)) (node (lf 3178773) (lf 1130538761970434152) (lf 3178773) (lf 3178773))) (node (node (lf 8412526040113556504708) (lf 900827140072210486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9297942726354516951070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 138004279394312) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 1071965570347876360) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926016521) (lf 734173610343907344) (lf 1107975676206120996) (lf 40134926016521)) (node (lf 3154468903) (lf 7526983229984559317008) (lf 3154468903) (lf 3154468903)) (node (lf 16040845511) (lf 8265096200508301541416) (lf 16040845511) (lf 16040845511)) (node (lf 15973843176) (lf 108862053597206) (lf 15973843176) (lf 15973843176))) (node (node (lf 96216999387271) (lf 1134992876326379548) (lf 9076897092324469669996) (lf 96216999387271)) (node (lf 31339772698647) (lf 9298077826646756917264) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159665344712) (lf 7822284274044454305838) (lf 123159665344712) (lf 123159665344712)) (node (lf 1711436585663037500) (lf 17181925432) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1302685) (lf 963864884029186092) (lf 1302685) (lf 1302685)) (node (lf 16980123837) (lf 7379562406379015110684) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 7896107289032050409536) (lf 17248821469) (lf 17248821469)) (node (lf 3473695) (lf 639588113840177160) (lf 3473695) (lf 3473695))) (node (node (lf 6715398561535624495238) (lf 963875879145439267) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 7379562407478526738462) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 738675560435449868) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 140746883776524) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 140746884251660) (lf 1335429)) (node (lf 7046897705) (lf 1135017070347386952) (lf 7046897705) (lf 7046897705)) (node (lf 12101532530700077023300) (lf 9298167906335885885470) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943787) (lf 140746883817484) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 954842291477438480) (lf 134148203872312) (lf 15944059559947)) (node (lf 3154485289) (lf 7379472327789397770256) (lf 3154485289) (lf 3154485289)) (node (lf 5704933395) (lf 8264952087519248678956) (lf 5704933395) (lf 5704933395)) (node (lf 68727329169461) (lf 1062939682415673380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140957193) (lf 963877533244899358) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558569) (lf 6420223628153316507676) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 7822239241346715402292) (lf 1728667) (lf 1728667)) (node (lf 141304157438144) (lf 1130531063107223622) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 954870335063883822) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 6420223629252828135454) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 7896161338824648720460) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 1062939679260966920) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 140753863868436) (lf 4630585349)) (node (lf 15772000427) (lf 1008923970718318659) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 7822203205952626606120) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1071941932995690510) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552835723) (lf 774708756574732316) (lf 1044942872669454404) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 7084360451406527102992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509764628) (lf 7822320301741961707564) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 974951) (lf 1044926383417786406) (lf 974951) (lf 974951))) (node (node (lf 46731190509573) (lf 900812289283219496) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548459) (lf 7822194192156302082076) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 8265060178308352278580) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 138005084799056) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 918841538447507508) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 7822194193255813709854) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 137999715434504) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 134148203675656) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 90165322645540) (lf 4764803079)) (node (lf 130303739125925) (lf 7526974222785304559632) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 7896071247040891846696) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 138004547862548) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 918841536836894748) (lf 9076861042636729712710) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 7822284257551779889168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 7822230230848925761582) (lf 14967038151) (lf 14967038151)) (node (lf 7986815033) (lf 16844980280) (lf 7986815033) (lf 7986815033))) (node (node (lf 1286173) (lf 878300894926897196) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 7527082315773431414812) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 9298059833138968330294) (lf 1843423) (lf 1843423)) (node (lf 3162391) (lf 1099008061853302892) (lf 3162391) (lf 3162391))) (node (node (lf 88858040197222780681601030) (lf 1008906378532012067) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713432342661) (lf 7527082316872943042590) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 138004682096648) (lf 7986864231) (lf 7986864231)) (node (lf 3457353) (lf 135247849717768) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205152082650513412) (lf 774698303698001936) (lf 1153055656032239652) (lf 9740205152082650513412)) (node (lf 7449468967) (lf 9297870661063897497616) (lf 7449468967) (lf 7449468967)) (node (lf 130856783528134) (lf 9298167911833444024360) (lf 130856783528134) (lf 130856783528134)) (node (lf 1990771) (lf 138004547862550) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 774708756708950046) (lf 11745239183) (lf 11745239183)) (node (lf 65424633159703) (lf 8265105194513416765456) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 7527172397661583638574) (lf 778323) (lf 778323)) (node (lf 141304224719085) (lf 138001863278660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1581215) (lf 1008900880973979692) (lf 1581215) (lf 1581215)) (node (lf 12684992669) (lf 8265006121918684200988) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 7896125303430559924288) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 891789696731021320) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 8265006123018195828766) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 85221546852364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424599) (lf 7305649320498383061004) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 6125057700878335901710) (lf 1335431)) (node (lf 11342758052) (lf 963882476215304259) (lf 11342758052) (lf 11342758052)) (node (lf 15638012103) (lf 7084324435803647606824) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478765) (lf 85221681070094) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740957921293) (lf 963877532305375248) (lf 140753058463800) (lf 24740957921293)) (node (lf 3154452497) (lf 8264916043329066860560) (lf 3154452497) (lf 3154452497)) (node (lf 16309215443) (lf 7527091331768779194412) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 1130537657895387172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035389073414974177288) (lf 1134996726899245086) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543157) (lf 7379454319987958022172) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 7379562419573154644020) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 1098987171132375110) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 1008901980485607470) (lf 1368227) (lf 1368227)) (node (lf 864796144030826654) (lf 7379454321087469649950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8929278100447367282850) (lf 9298122895628379537484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 882796790993436680) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 134148203872278) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 1135030259721961507) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 7084360464600666636328) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484269) (lf 90170355646484) (lf 16980484269) (lf 16980484269))) (node (node (lf 112710479126669) (lf 783712101566103580) (lf 1107993268392165444) (lf 112710479126669)) (node (lf 12282388627) (lf 7896017190651223769104) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 7822338316140471222316) (lf 14832804037) (lf 14832804037)) (node (lf 7986896983) (lf 1071947981182058534) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981059645083369476) (lf 954870334661230632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564843) (lf 6641611578635998052380) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 8265105214304626065460) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 17181925456) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499013) (lf 1008905279020367907) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 6641611579735509680158) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 16844783624) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 107757508788232) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 1107975676205924388) (lf 2617434119)) (node (lf 130304812884109) (lf 9297861653864642740240) (lf 130304812884109) (lf 130304812884109)) (node (lf 990904631520952460) (lf 7822320299542938452008) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 138005084798996) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603750411) (lf 963856087935901724) (lf 1071986461069115472) (lf 25840603750411)) (node (lf 1098981675319574692) (lf 7527172381168909221904) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430150857) (lf 7084369475098456277038) (lf 14430150857) (lf 14430150857)) (node (lf 206716105818168) (lf 138004547862584) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 14832345229) (lf 878307491996762156) (lf 14832345229) (lf 14832345229)) (node (lf 4094074909) (lf 9297969746852769595420) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 9298077847537477845046) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 1130538762238869612) (lf 3391773) (lf 3391773))) (node (node (lf 96218610196615) (lf 900825483422728227) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 9297969747952281223198) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 138005219033096) (lf 7986798631) (lf 7986798631)) (node (lf 3391821) (lf 140753058463752) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2885787659) (lf 878297594512916496) (lf 1107976775717552166) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 6715371526736136437776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130856783495310) (lf 7379481350381815316524) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443662515) (lf 17181925398) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 810737553727979550) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407757334) (lf 6346391615862070296604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765570287955020955674) (lf 7822338317239982850094) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445872513900345131196) (lf 1130533261996294212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1581213) (lf 810743593928343587) (lf 1581213) (lf 1581213)) (node (lf 4362592311) (lf 8265042150715703230492) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 8265096213702441074752) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 1107962482066030600) (lf 3162407) (lf 3162407))) (node (node (lf 22542605918217) (lf 1135012670153392192) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 7896107270340352737310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 1130512367516958732) (lf 15638257865) (lf 15638257865)) (node (lf 3440987) (lf 882782497342423052) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 140746884055052) (lf 90119)) (node (lf 57727112241161) (lf 954873077803057219) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 8265060166213724373022) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 1130533258238197772) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 9076861025044543668262) (lf 11476770955)) (node (lf 131403384938639) (lf 7895963147455695224848) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 9297942734051098345516) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 1130511269615927332) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 864777994370547742) (lf 1187857) (lf 1187857)) (node (lf 135252682399922) (lf 7379409283991684235292) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810587) (lf 9298113871936450363438) (lf 1810587) (lf 1810587)) (node (lf 210014640652350) (lf 1107993270875504708) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1581201) (lf 864786790262095907) (lf 1581201) (lf 1581201)) (node (lf 4228309023) (lf 9298077833243826683932) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 7822338331533634011208) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 1107963581577674760) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3195245) (lf 1044913185855504398) (lf 1335443)) (node (lf 15570641060) (lf 1135019269370642508) (lf 15570641060) (lf 15570641060)) (node (lf 12175328511995280900106) (lf 8264916056523206393896) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13429788191944845393964) (lf 1130512367651176462) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 42334217805837) (lf 1134986279256612880) (lf 140753863868472) (lf 42334217805837)) (node (lf 4362412049) (lf 7379481334988652527632) (lf 4362412049) (lf 4362412049)) (node (lf 64327135158293) (lf 7379562415175108132908) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980596) (lf 137999849816102) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 878297596123529256) (lf 3422724115) (lf 3422724115)) (node (lf 499739) (lf 9297915703657241051164) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 9298023803242437673012) (lf 6241820749) (lf 6241820749)) (node (lf 3391749) (lf 140754334302278) (lf 3391749) (lf 3391749))) (node (node (lf 29140078338053) (lf 878301994975412276) (lf 29140078338053) (lf 29140078338053)) (node (lf 17248559295) (lf 9297915704756752678942) (lf 17248559295) (lf 17248559295)) (node (lf 7047258149) (lf 85221546491912) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 1098969576328445960) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 747687701855387684) (lf 13221601413)) (node (lf 59926403964941) (lf 6198808649475800924176) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 7379517376979811090472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 138001863180308) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552966797) (lf 819744752848519196) (lf 1153055658179723332) (lf 112711552966797)) (node (lf 31339638579237) (lf 7527091316375616405520) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 9298113870836938735660) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 1130538757541249062) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10256777044238822162438) (lf 1008913530189774888) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 7822203199355556839452) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 7822284278442500816950) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1099005862830047336) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113757855906) (lf 1135014320561684532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 7822203200455068467230) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15369543845) (lf 10402529288) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 108857020432392) (lf 3293509) (lf 3293509)))) (node (node (node (lf 108862792384647) (lf 734172510832263184) (lf 1062939679261327396) (lf 108862792384647)) (node (lf 8707709974640019669132) (lf 6715326490739862650896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681671) (lf 7896125290236420390952) (lf 16040681671) (lf 16040681671)) (node (lf 17248919785) (lf 91269867290646) (lf 17248919785) (lf 17248919785))) (node (node (lf 9961448981879765196806) (lf 1008892084880957468) (lf 1153055660595642472) (lf 9961448981879765196806)) (node (lf 1499191) (lf 7822338300747308433424) (lf 1499191) (lf 1499191)) (node (lf 1843413) (lf 8264961095818015064110) (lf 1843413) (lf 1843413)) (node (lf 2056427) (lf 135250333057080) (lf 2056427) (lf 2056427))) (node (node (lf 12819095695) (lf 954857684640227372) (lf 12819095695) (lf 12819095695)) (node (lf 12953559221) (lf 7896026204447548293148) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818512) (lf 9298167919530025418806) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359007) (lf 140754334679156) (lf 3359007) (lf 3359007))) (node (node (lf 100617059360903) (lf 918841539252813888) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 7896026205547059920926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 85221546557452) (lf 15638257831) (lf 15638257831)) (node (lf 3244369) (lf 639588118269378572) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 891789697402585100) (lf 1106053)) (node (lf 31338833158153) (lf 1008916274136809539) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 9298113863140357341214) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 1130537656284774412) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 918823943845543952) (lf 140750642249784) (lf 13624500363)) (node (lf 1071961176664260750) (lf 6641602564839673528336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396644407632368042000) (lf 7527082324569524437036) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566549) (lf 137999715794980) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140973577) (lf 954849988058832926) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558581) (lf 8264852999531353325596) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 7084369478396991160372) (lf 1826971) (lf 1826971)) (node (lf 17249050849) (lf 108862053679174) (lf 17249050849) (lf 17249050849))) (node (node (lf 1008911880251736208) (lf 918829992434565166) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 516127) (lf 9298122869240100470812) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 8265096218100487585864) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 891802890870751240) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3162479) (lf 90165322481684) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1008922871206674499) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925323) (lf 7084333443002902364200) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 1130531059349127182) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787531) (lf 711654507528044572) (lf 8707755023276515573828) (lf 112709673787531)) (node (lf 1369129474045837328) (lf 8264925050528321617936) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 12544200348022960848916) (lf 8265006130714777223212) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1135041811574325428) (lf 1130512369261789222) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46731190509587) (lf 864783498371137576) (lf 46731190509587) (lf 46731190509587)) (node (lf 11584834534455200006170) (lf 7084324429206577840156) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241755165) (lf 9298059832039456702516) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 138004547862608) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 900818886352986164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 7084324430306089467934) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 16844488712) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 5369167880) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 8781397866791225835556) (lf 1006706695)) (node (lf 59926403915789) (lf 6715317483540607893520) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 7379562412976084877352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927727) (lf 127553751547924) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046286980976582794) (lf 900805692213452828) (lf 1098987168514834502) (lf 7527046286980976582794)) (node (lf 64325255864357) (lf 9297978747454954586128) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 7084360467899201519662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805122822326) (lf 138001863180344) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1302683) (lf 878297596391964716) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 6715425576528734748700) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 7527172402059630149686) (lf 778327) (lf 778327)) (node (lf 3195157) (lf 140754334580840) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 918841538581725238) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 6715425577628246376478) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 129752774836232) (lf 7986815079) (lf 7986815079)) (node (lf 3260743) (lf 140750776483848) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061023700435124228) (lf 878288798419763216) (lf 140748494864420) (lf 9740061023700435124228)) (node (lf 3154468879) (lf 7822131135164449013776) (lf 3154468879) (lf 3154468879)) (node (lf 14966907023) (lf 9298113868637915480104) (lf 14966907023) (lf 14966907023)) (node (lf 17181819116) (lf 10402529302) (lf 17181819116) (lf 17181819116))) (node (node (lf 9731956871) (lf 1135014318951071772) (lf 1153056760375722092) (lf 9731956871)) (node (lf 65424767508519) (lf 7896161305839299887120) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 7896071250339426730030) (lf 778333) (lf 778333)) (node (lf 1711436585662906428) (lf 891820488761327684) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12953313437) (lf 963877534184423468) (lf 12953313437) (lf 12953313437)) (node (lf 12685058221) (lf 7527136358968959959068) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 8265042170506912530496) (lf 1843421) (lf 1843421)) (node (lf 3490079) (lf 738667307118723080) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707362447522) (lf 963875879145463872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 7527136360068471586846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1130493675819008012) (lf 16577781959) (lf 16577781959)) (node (lf 3424597) (lf 6125057699778824273932) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 9076842996352382992396) (lf 1597573)) (node (lf 7046766601) (lf 954875276826345539) (lf 7046766601) (lf 7046766601)) (node (lf 12101424440460528091144) (lf 6420241649148895789096) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9224444023324234301610) (lf 738675560569667598) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 954870333050617872) (lf 135247849717816) (lf 24740957888523)) (node (lf 4362461229) (lf 7527046280379342618640) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 9297969755648862617644) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 1130533259848810532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361882121) (lf 1008895937332641822) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543159) (lf 6641584557038233780252) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 7896026217641687826484) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 1062958374113345606) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 963877534318641198) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 6641584558137745408030) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 8265096220299510841420) (lf 1925283) (lf 1925283)) (node (lf 3309873) (lf 1098968476816801800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 90165322481686) (lf 1409392645)) (node (lf 11745452171) (lf 1008923977362178134) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 7895990182247599030312) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 1130534357884059662) (lf 15906676941) (lf 15906676941))) (node (node (lf 95117487743109) (lf 774704902311346204) (lf 1062957271447371844) (lf 95117487743109)) (node (lf 12282405043) (lf 7379508356586416799760) (lf 12282405043) (lf 12282405043)) (node (lf 14295916741) (lf 7896107278036934131756) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 1130531060959739942) (lf 974935) (lf 974935))) (node (node (lf 46732801187861) (lf 900827139132686376) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548443) (lf 7895981168451274506268) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 9298077846437966217268) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 135250333057104) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 954862087988478004) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 7895981169550786134046) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 91269867290632) (lf 16443580645) (lf 16443580645)) (node (lf 3440961) (lf 135247849521160) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1044925280483213348) (lf 1543626759)) (node (lf 103915460010125) (lf 7822122127965194256400) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 8265006128515753967656) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958119) (lf 130852286480404) (lf 1958119) (lf 1958119))) (node (node (lf 17043571204107) (lf 954852741669879836) (lf 1153056757825585222) (lf 17043571204107)) (node (lf 93091568025198314593222676) (lf 7896071233846752313360) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577650887) (lf 7896017207143898185774) (lf 16577650887) (lf 16577650887)) (node (lf 7852597305) (lf 127553751547960) (lf 7852597305) (lf 7852597305))) (node (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 7822230220953321111580) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 7822338321638029361206) (lf 1827031) (lf 1827031)) (node (lf 3211543) (lf 1130537662727225452) (lf 3211543) (lf 3211543))) (node (node (lf 88859811084653856798556166) (lf 1008906378532118582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 7822230222052832739358) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 134150821412872) (lf 7449927751) (lf 7449927751)) (node (lf 3162443) (lf 17180524552) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205152083120300038) (lf 774708755769425936) (lf 91264834273318) (lf 9740205152083120300038)) (node (lf 7449468943) (lf 6346436645261274316816) (lf 7449468943) (lf 7449468943)) (node (lf 122059348295822) (lf 6641611587432091074604) (lf 122059348295822) (lf 122059348295822)) (node (lf 7986913395) (lf 130852286480406) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 878296495940796446) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 9298122862643030704144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 7896107279136445759534) (lf 778315) (lf 778315)) (node (lf 141304224719069) (lf 1044942876092203076) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1843359) (lf 1008913530458210348) (lf 1843359) (lf 1843359)) (node (lf 16980091053) (lf 9298023790048298139676) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 8265060184905422045248) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 76971182751752) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 1008911876090257472) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 9298023791147809767454) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 137998104985612) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 738667310071709708) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 738668409583337486) (lf 1597575)) (node (lf 127554691580068) (lf 1008918473160097827) (lf 127554691580068) (lf 127554691580068)) (node (lf 15638012101) (lf 7379472340983537303592) (lf 15638012101) (lf 15638012101)) (node (lf 68726792429645) (lf 137998239203342) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42333143965709) (lf 1008885487810928656) (lf 1099008059235991608) (lf 42333143965709)) (node (lf 4362461201) (lf 9297933711458680799248) (lf 4362461201) (lf 4362461201)) (node (lf 14430134419) (lf 7822239236948668891180) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 1107975678689460260) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956877) (lf 1135014319085289502) (lf 9731956877) (lf 9731956877)) (node (lf 3825639465) (lf 7527028272577902870556) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 7527136372163099492404) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 1130537660177088582) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 1008913530592428078) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 7527028273677414498334) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 9298167931624653324364) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 891803990382395400) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 17180524566) (lf 4630683653)) (node (lf 1417261) (lf 1135030262339436640) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 7379508369780556333096) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 137999715434516) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 878297595318222876) (lf 140750642348100) (lf 112711552868493)) (node (lf 16308953267) (lf 8264952072126085890064) (lf 16308953267) (lf 16308953267)) (node (lf 16443482325) (lf 7896125292435443646508) (lf 16443482325) (lf 16443482325)) (node (lf 7986798679) (lf 1130534359494672422) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650327059) (lf 963862690173468712) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 6715398554930970476572) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 9298122882434240004148) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 1062977065811017832) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 1008905283517022260) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 6715398556030482104350) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 107762541953032) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 1044942872669356040) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 140748494667812) (lf 4765048839)) (node (lf 846771849111306380) (lf 6198817656675055681552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 7896107275837910876200) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 135250333057044) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750407) (lf 963859940924637212) (lf 1108015258624950352) (lf 25840603750407)) (node (lf 134153036538034) (lf 7822320286348798918672) (lf 134153036538034) (lf 134153036538034)) (node (lf 1761493) (lf 7379517380278345973806) (lf 1761493) (lf 1761493)) (node (lf 206716105719864) (lf 130852286480440) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 990895282651873420) (lf 900814488306475052) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107765) (lf 7084369465202851627036) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 8265096208204882935862) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440925) (lf 140754334613612) (lf 3440925) (lf 3440925))) (node (node (lf 127005338443943) (lf 900827140743299136) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172896167502018) (lf 7084369466302363254814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 17181138952) (lf 6912794663) (lf 6912794663)) (node (lf 3440973) (lf 1108015258624950280) (lf 3440973) (lf 3440973)))) (node (node (node (lf 5033271307) (lf 810727101253836816) (lf 140748628885542) (lf 5033271307)) (node (lf 96218744414351) (lf 7084306408210998558736) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770662473870) (lf 7527055302971760164908) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577880275) (lf 747687708499165220) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 878300893987373086) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418983) (lf 6420178592157042720796) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 7896125293534955274286) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345000124) (lf 1071964473856475204) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1843357) (lf 810743601377476654) (lf 1843357) (lf 1843357)) (node (lf 4362592303) (lf 9298059818845317169180) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 9298113881832055013440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 140746883694600) (lf 3211559) (lf 3211559))) (node (node (lf 3825541159) (lf 1135014321366990912) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 8265042151815214858270) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 85221547048972) (lf 15638257833) (lf 15638257833)) (node (lf 3490139) (lf 891789696731381772) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p43807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbe83385ab20c216a4835859f0af215cc02a83b524ae107c260807307ca463439f8015008e1ec43e983ef098e13b42998461085648d4836922f206d49669399258a4f3211c40a857e83e706740f952778e6e01c293ac5e5083616e4303527384264152926c055249a01c28f5c19500a601e62ee91ea80ef01dc0008078a4e30eb401a83cca4b719e492d526f895640ba936c6790dea1a92931c66720dd4966832926324b149ae39e88030f06014c0ca906f0cca41a42ec923ea4d31d743b4526784720d3a8e8d1d10f81499633c86c6a4c740dc028807724c31cd442287550bca0edc20e83fd09ae41b481b926105e24152930c5e5076e10741fe903700a2131c92fc147024a40ba92cd06324b2419292dc6ab094a130492d525d832a177c0ec525b879a418292cd2590bae494e9299068a4b3472c92bc031205d47760ca82ed23ba01da92ac0312395494e332906ea4a309cc0eb524f80aa01dc926c73f0f621f4c8f3524b801e007c2e184c107c9492691d8074a48f211439a8074a48b01d41d687370e7e211c3d887c10fa60f341f784a5098e13b2921c8030f0549068f291b5103548fe13a81d6a47b164c352523b8e7e1ec43e991e4a4730b4409e5237875e0faa91ac6790b8616723e7d22f0f9e051a409c3b5102500160288147000a01d2919c03500e948c6019802f1fed1f3e90f87cea45f176c26583eea45b2084915c0750617200c39e430986120cec18552298b6e181a913c05700f600328d3c193234d489635282bb0d51488e3c08749907a1d22910c195040a075c8ed8074a43f20d43ac42e5836e0b86172833305c1452e032914aa43b0d641a98355192d1abe21484768d531abc2c286a8a4371a443498d7ea43311f423a808d0209485e2e381cca42b021406452138cf21a9a908c6790b861a9a907c0a1202148361cc839b03e9482e1cb8302a41302845c252078f62208a127c8450f9647920d6c1930072093c0d652058cf244ba901c0850209480604280cca3ff1b8c38a46cf8cf21aaa365c6cb0b1a1b3a8fec39322bd47ee43087af865e1ef43d751f985f221743d3c8430f4d47de13082690466032a8fac085019547ce0a9814d019547c624c8684a3df067c119802aa3db47948e48076a39701548e551eb85de07628f4c01d0b39479e2ef91e5875e0fb28f1c3af00be0fba8f0c2b7069d477e0ce85ed0b3947760ec91db8f761cd28ddc409237547662aa8476a3af046408d8f7ca3ab4754560868f15754756348869315e5474e03987758eea47464238736903f207c3cac83d0f29473e2fd81d7239b1eec40d51c7908a1e428ddd1bb238e01ca8e5c3af07da01cc8e4c7cb238f211439a485790ae21643f551c58826101c6e251c39dca0b3472e51c1895a213c3f7c8430fdd46fe2ce86e50cfe146a8ddc3af032a1df43e581d90d760fba425c53123761ca64258729237b201c2b151bb8a621baa8dcc3570749210642786dd0e571cac42051b78a461baa1e5c3ad079546d642287caa367141c28c845ca3630bbc62351af832606b28d6c35f0dd946a637291a8a3570eb42d2840d079546a633d851aa34f0b342d3803d035d4696118808b0209468e35086fe81a715640b540cf819e004406951a18a720f4422e519f8d3a1a5c2ce519d8d6e1c12279c3630c461bc2227c80d101e1ee2224c44909e6113a8cdc51f0abd466626791430ed51c0629f8700a32f1b8c37f87010cf216f42ce51958e6e1c76006871d0e35464e2b291918e16463e8808804a31b16e41ef47538b4e06b2391c7230ea5462e26b83fc897712ec261851aa31305548c3c55d031d4616045827f0209460e15f834ea30314e4230517f856e0c128bec3b503360124015517b892e146a8bcc5390a3545de423874e905f21144174e3786ce063a71ace371c6a146a8bac77b103945162e3804907c51f1e40187c68ef7211c3ba47258e4a1dea048c15301211d9e8a28766a2e717ac2f9828aa2e314cc8b7c42908b945b60d9802aa2d714c42928ccca2c7458c3b351698c960a3a399c7670e6620142b25167833a07d28b2c103051d458e42c8804a2c305b45a0515f84620a3a8aed1470ac9456e0ce85f303e945663e18745907a1d123a8c7510279455e41a8750905320f441451558cf21a928a9c63b0c7e33328a8c53506e6453e3718700a29b211c3e0514b8be607ca8a4c75d100d1e36426878ca28f4424403514590b221223fbc80f0fed450e39587f4a2830da4891513f8f42210c3af513d8f82211c40e513b8d220d7c37751398f42210c427513784620a2a89ac5810d9144ce3978852a263024c30c9122a25f17a4364512d871e2f82895d1011091447e1ae911ea2530c34893c343052544960cf81a1069d448e1188264a2431b8c1bb86470e05447e29886910ddd447688683a4a2371ed43aec84d0eb944660d8836f04bd445e1dc83bb0a35445624984b0a2270adc888c23106de0d3a887c1490a62055a886d1090f69442e29886ee9027170c1f247bb908a1df2398c7310f751c6638c88130afd1e3e41d878ea213213442551078f66441642c8766a207217c3b7c80f0edd440642c8856a1ff024c13250fd86de098287dc85710b21eca397c72f0ec543e60a4852506ae055a87bc14b0a9a0e040b145698856116a2b3c56909de159a87ac6170692146a879c42f08e9) (q (ReplayFast.packedGroup 6 0x44822bac343067a0c12134c5750ca1098e131833504d1490e281847aa483196c336523f8cb619c2836c20320d948e62df926aa2270e5c88947638ec60cbc40787ac8f0b1ec43c25227842a17ea903c42908c1473e2f486c6a0db065413a91cea0d747342fd5069a48217ea833c51109b141962ad9061885211d282ac4ad100e1fb642687eca093156c0c743cd875a0f320ecc19503b140de2e8923aa05f04240394f918b7a49b2411c5d123c91ff633c86c88feb03ec015473d833a196c0f843ed832a48fa054c0a907da41548368f9101521cf4208906107fe0fb482a83b701521fd41fe85ef20d11fd6054924b0dae41aa39ecf9107da40bc82a80a920da40dc0549069006202a410b805100ea17bc39e906520911f2e26684fd0fea210c3fe473d8152174c10b873f0e7a1ec440188230f06419c3e551938ba61f12837c0890a3541b626b90698daa41b2833c063076e02a41fe841908e2418483490638b4a407e2e685fa8f971f1480f43eda0c63e4402a80a9081617441d787cb07d9419605486d70daa41ac83686791fef17c43634e8f8e7e481c2fd4e8da40e1cfa3e5c0a90816085c3e588450e6a49fa413c06f049a205639e82ab10061e5a3e7c4d70d951df63be88450f831cd4037475588de146a3a3c10f00dd07d6328857f1062211c40a40a9a0aa41940fa85b720d64a248328585015217941f5c4d70d8d07d605481f520ca17941f583ff0adb087430343e58a96464a0facf9120ca02a40329055231641b40fa85b70f8107d61f583ff20ca02a42f290550426019481b8051231641b41789257076e0ff426381f5203e043c0378735108a1d1c3aa81470012038c13b925283eb0fac1ff90650152179482a8065231641b41db83fd09a2155c7478e8d08d2146c3e0819d1d1e3a341f281f5050609fc83784bf0ada1bdc35492250e2a0d9c1a743e5897e41bc2b683e488fb0e4418343e58dee489418383910e2902a60548f9082d3211c41340a9a0aa418c0b4804d07ca018481b87cf015241b223cc4790a1611f2449c0e310ff21143a34833907a20ca41cc24d0b561114942474fa38e0aaa0b4c16920c51c6e32884578f0a1ec441c416982d23e441f2d04920aa017c1f583ff20ca101410e90610b72181c2f1906d0f9e40da0b4c16900aa3e420b4d055206e48e481b81691f2202a680f90650bce067482a83af07d60ffc20292570426043c830806f076a16e439b88470e361d0c3a7845707ca46340238435205e3fdc090812500f6489c05580a91126093409b906710fe18ac91a82e08f5321643d4832e82d3415481b8169247341b47c887cf85e2132c1f583ff20ca101492b821320c20ed42dc87cf07ca011c8178ff7024a04540a3806f0eb31d6441a873a8f9f13043e0c6d320d505a681b90650bce067482a83eb07fe3e442029257042641841da85b90c0e05a403787370e7a1cd44238803108a1d3c3cb875508ae0f9400880471fee1f0417381f504d6498c92f82aa8f8340dc817812520aa41942f383eb07fe051c0a284c702c213b43e0906b05c206241688ab303b6041222bc4a5098240bc8358125247105a67478e8d020e04540b48ff687d7419422b83eb00c6407c7c8806520920134100810f00ee1cf440187830f8a176492943eb88ae0fac83247c5832a080492847518ae647921f7c0db23950fae7c89063206e0fac82a804d24ae107c27184e920c20fbc92b9055075e01342f3902f024a1d4483684cb05e21f3a3a8d02f20aa490c3e087c520d620d416884ab0ea1490e81787c120d616bc25583cc8f8316dc33c86ab0d4a1b3415b837305b50fae81b8f9120aa418c1f587c120aa013492b924307df4124102807523b60fba3e0c04d206e496c82485e7075e495c914807120d61cdc42387c10c0e167c2dc906124de0f3292dc2050bbe4772921c06124850fae0fb90371f224154026925700ea1cf4401878307de4124030901f021e0faa1f7c2ed24b90fae0269037075e07dc7c8925700ea1cfc3d887d3245e41b439e88030f061cdc423874f0f82415400e801f205e04941f7813d094a0fac0fb804d098e13b40bb818914d6050c562925d03c241221f7c5e324ae0ebc16282d120d616dc33c925b0d4e167431483ee88af115c7c8514b833a452a944c6d320d949ce1b4825ea4bf09348335259876a0f928e3d1c70ef94926422875488af419492c905508ae492492b85e5076e167c20e918b07fa181c8369037098e07dc02882f100ea1cd4422875524bd49ae1da804724d54926939906308ae01542b9925724914a1e214847a80f3065403c522180a6177491052858c121892930c125028d115e939845700a240da22bd25700ea115c9309062a487043c80f47d1875e0bd4917925d24861f4222bc45720da015494087cb108a1cd492b928380aa01d2940c5db23c949ae22c83e288af498c92b84572092014c9358074a4fb155c28d5247a3ce491c3e5445788ae418c8c5c3b70bc610748c54457833a419c2f1805508ae07c493e927fa4ae01d293ec26b0e7e1ec441c810f203e0a1c83486090bae1942922c5d723c9115e083810f022a407c7fb906f1d1a3a3c301860502d2418492b80550cca15c483485d7248905a61da804707c60f9422b8453096e146c2ab81692406076c365527b80aa479217fc2ff06020d3a2bcc5732395) (ReplayFast.packedGroup 6 0x267ef80090236437a232c24f0ee5002623290d525d643ac23290d525ce00243c290868013130c86290eb08ca43542eb8fdf00124b9c7ae8f5b00c215dc8398033239515de02483ec898743ac23290d50bae3f7c9738035239511967ef846500a2410a232d0eb0012437c03185e525ce3f7c7ae8f5b206600c403787350e721eec9248795055a421c26183ff08ca103c26390c509a216e482182c7024a051c25e82e724b2459c023804904d6406483982490555130e87592e71fbe40cc018806f0e6a1eec15690870e721f6439b877b0012437c0318f5d1eb6130c86292f5203215dc839804507d915de2d992e12141130e39c87d90e6e1dec86f80631eba3d6c2dc841b107611a42448435231a4514977849720e6011c261901921da16c497143ed84364b3a163c4690ea90ab62ec83ec801340b400490a084a31224072c7d90e7100267ef8009010300c4819400b859e4bf2004d0eb1eb24b9c13b8fdf021e224c02792ff0e6e1cd439c879510fe0394071800b001202043bd82ab055a0d541d085530e12216c42f878d0f161dbc12882c702c606bc17485770f11224e7ef810f21d609dc02792e7005e01ec44992ff80de3f7a97ec5b1035d4bee2eb802f022e472a215c42b0c2d4be615b8306a5ef01cc8ed81d6a5eb3f7c08a92f388821222978c5e5083a181a449c8930e694bbe20d83e2a5db17cc0f851c98bae0154017811723924792975cfdf25d3102486f52e7a142084c7ef51c9a39201c2972c4070bf54b8e01c8249235d4b8601f82cd035d076602e82ed03b14b7e2e281caa5bb0adc1cb8306a5b70dbc89152d98b76072296bc77b103a17ea24bc49724f94b5629c9206a5a71f2439281aea5274a4c2fd52d18bee19b2967c5e70b764b360f981f10396444c0e452cb8b8e072a964c33d04c94b1e2e381c8a39b174c8e652c58ba6081c0eb446587fe104c41d90e488bf117c28184648f0b177c02f82750f094b0e31f866ca58345bc21484ff08e94afe14385ed22cd211e1438846a45f48bc8ce52bd87320c1a95dc4a10d0204aa0a2c1250289184e4028562810f184c04352b987220ea295bc03b08821d4295ac5630f3a201a3a8c4890fca1f8c8a691b50ea14ace15b82daa56317c40f852af90b61c2a956c2390b394aae1478343046e00ac095920d8a12144423d40e7a41a4a92072c0e7000e0392954c50f0a3211da953c2770ca14a962ad816aa5471854043c08704794a868ce844125354976244925d233945662d5807b00760934055915907954a7e2f79264a53b10fc8d5529ba4ba122294cc42908b54a5e2df83e6a39b473491152958cf2473a949c81b236a479a948c6110ff1467601d919ca51f16bc1e643c7a27a0f1a946c7bb03b14a2e2ad839902d54a2613981d68e931d24071527f8b720f8a937c65b08f121661398858a4db178c303526b8bc64992931c19d0055213642690570406411a92fc57307951d263a4871ea4bb1f643e1525b80f61c7292bc42d0121494e7448e8b0a3544a61cb9128a46b0d0c18647518ea20f2a917d13d23b947368e691dca44f47742d2803f103a45341e6522380b209cc2e981d6a3bb16942fd51bb8bd60ff28d1c24305921e2a8cec4412355464e02d904a8f0b1e148f351578a12144423b50f5872e0c12836c4310055412e8f385df04e61e1242cc0e32446075a3c2c7d30f0a075a426c21503fe412a423c5ed03e1206627f8818908b15543574843a2ae003241ec5f307f920ee2f283fc906b037438e48198a0611da40bc5dd2375203e2928562901b08148ee48038ba641b2400c5a1244d1ffe37390f48ff7013c8c947c580a61f123fcc3b524691f4602f87d08fcf0ebc917475383261d4a3f0c6e323451ef62a7919c82af05240ab4165829605920d5c193035506be0c981ae82b305240ac415b8292056a1e3c3ad078d0f261d683c8879f0eb41e741638296058a0eac19503a9075e0ca81d68ee31ef43b847658f7a1d923d5c80f0f551ec6407880c8e4f1ec4393473f8f621cfa3ccc8030f31010e41d80428fbb20ec3f047d590761f523a5c83b0e951e8642187a08f3b21343ce478b909a1e2a390c84d0e411f6e42687dc8f5b21643d647a590b21e923c3c8350f0d109e41e8426845f20f411747d9907a1f9a3c4c8470f111cb6423872c8e87211c3a1479b908a1e6a38bc8450e2d15fe40c857e8faf205c2bf44fd900213f23d6c7f909f91eae3ff84fc8f3b1fec27e44278fb2109a3cdc7d7084d1e663ed8426865f1eb4197478b8f560cba15ac79d05691e263cc82b48f0f1e6c15a422f8f1208ba396c787045d1c9e3c5822e80871cb402147218e4e010a006c72100191c7e38f800c8e2f1c5c006524580b64912928c05f24b948360ce920ca42f066c90b51f18dca47c20d6c5ad0359479e02f91e681a7053c06947018dc61c028d3c211234d46361da918ca30b01848c2412b82a204aa342c6e50d0908f60cf823c83e306740f841ef833a07ba0afc14d02bd07360cd81cc8397066c0e541c78336071a0e4c19b039107b60ce81ec87c30ed41f043e7876a0f9a30bc6e70c2d1bfe37186fe8dfb1b8c37e46fb8dc61bea1fec3b707f90b0e0d082c289470eec25141c5833607120b5c14f02d51c0e3718702a2170d9488543e3876a0f8a1efc3b507bd456e032915aa28b0ed48a251218a7e))) (q (ReplayFast.packedGroup 6 0x14641da846327c6141c28c83b508c6092c4b293e51bf210fc6ff53e5876a4f929f3c055259d4f8e2c383b7076a4f8c126896527cb11142218ef2a7c737e46fd8ded0b5607240fb821b1b4e380401a841100aa174491685faa7c3382470285a1066e0d241328151067e054c6f8828b04ea4f7c1258ded033645f40158df9076e37ec02f840310054f7e0a88153129e253401553dd849637b23f0c53b06e61f827acc5f300ca3d629edc0a702b14f660ed822483771814110819b005606ec2ce53d78c5618dc2ce53d58f4e1eda9e9c19f033a0a229e8c237051d4f3e1da83b908b54f3631a86290b394f2e34c869f0b394f262a590df231e158a9e3c58d0b021aaa9e2c1db241608941a1866505154f0e29293aca1bf0e2486f53c188524edc22d53bf8a4a4eb49ded1490ac54eee29293ad277345242b253b78b8649649dac0c302bd4ece0b29163a2c6158a9d8d101220a0e3c9bd81650c96035423f53af8aae419c23f53ad86c202740ac50cba16a3f4420290caa75710042078faca753103c2068fdca74f42fc7e2841321854e960ed828ca74703bc1fc8478a7430784184539f86f21bfa9b7c54326dd4e7691282daa737077410e429183c20872146c291067a0a329ccc0f5272f196c14744f38a42457427953958c76116a9c9c1db06114e468d484a2a71f076c9c6c57505154cc63849247063a4cc29c5c64b039e0e4c14553898be207ba9c3c52322754e1624f812aa7070fe4357538186da453a9bfc06103d94df68a58478a6f70e3c2a9870aa6f30d6c0d2831f05ad02462188090a6ef0d8c1b08b7ea6eb17040e451fb8d720acc8fd8708a2d303548b441c78b82071a9b9c5c50b821c0a86fc54b21bd4dc6311852d0de54dbe1bc914ea6db14b4279536b8cb603d423d43fb87f611e29b4c43101d602429b3c1e724154d9631c862d0b394cfe2a7933ea6c70e0c384536190aa4c2a9afc35f0d2a1bba9aec1b126b70ae416d485789261adc25888570e1142862a8838f0d6e4284985534386ee4d0a9abc0b726ad4d660d882daa6af02b40155355856e0b7a9a9c5bf24b14d463588308a69f0784181534d8aa643929a5c1cf05ed44e61af91390ddd1dae3d3876aa68714d49a153498bda07ba9a3d1010e154d1624d812a8fe31d943f853438e1e4c9a9a0d1090ddd4cfe35b8708a67b097c99dc5c103954ce61b28531266f186437853358dea0982999c1b105b94cc634986dca65f44ec5a9532d87ee1672995c68705bd4ca6030802aa64f18f48a753258f62157a991d0e50d1e216c88491b6a6430e341c78bc2a63f0e3c384931da206059298dd1a90d554c66049861904c944e689c82d4a62f216c98ad10922754c4e27a84aca6230d0c130530f867a0982986c5290d1e1bba985c68f22154c2689586eea5cf1b74923c72b10b912e625c851aa4771b0438450e58712437e35c8708a1ab0d6c29380a702b704dc0ad50a1a2561c223fbc7f710bd421e2e281c690a321443ee844aa0e71ac4183503383b60a227efc5bb038d1d1e2d992e28103013c3a34009a5c21dd403b40059fbe02048198009000a11c486a8fdf21be102491d92e7261140ce004800508e243547ef90df081248ec872924725ce1cdc39a877b236a479c8f290870ae6086c83990a1006606bc1669032a613046c0395307823601da967d2e3022a474a91dc009000a48ec7ef50e5800a00247ef90e52477015496750e5800a00249678fdf01023f7c872840b0ba248ec98352bf80c24afa983d2e700ea3f7a982c033022a474c87752e98ba6169c2fd5247800a00247ef924708e24ba486a52478012001492392cf88e24352947c8210bf5491e7ef9033006200240028847210e014c9739246a4ab12ac947484780c2211a8f6c7350f761fea862c73f00ed20d602281c8828b1cd492487bb0e6e06540ec82ed024a15f40ea88350289410e16681aa800b40cc821800521c940b62e392ce800b00148438fdf040e00c4816804f021e1df49115043a3da002280cc20b0b620b4c0378775035d3d7610d81ca9eb3171c02492cc8e7b07c488981f2897b011c1f040059fbe40b4087804f0e7a07dc982800521aa3f7c2e8840b1fbe49548194005a18a00247ae8f5b00ca4c1c80c8047000a106441e83e108ce12f424b40059eb243140fb843521be106403280091fbe20f432d84c70912456c3f187e905ce492439f800520854c1e7ac90c503ee3f7c0178073260e1ce421a87d90912437a983cfdf005e07dc03987370ef643bc8398419228943be2d392e2a1db171c02483e6a18b07dc7ef90c5082200d42d280730e6e1ce4185914d0fb220841e683cb23ba10d42e890d521be43b48ce9018a1db002487790df094a43147ef84110bee3d6c983907321421b5c87685c5076e11b43298467091a477c2ae91a90dee05742a253078346089a982d30500111cf681680090e7a4c1687291ed8cca43ba39ecfdf021e00242f682170e7a3f7c027806521aa102c2e891eca607174420580330b4e3a3a980c23d069d4bfe30a823ca5fb164c2c186aaa5af169c2e692d725c540be017804f205d4bd602982aca5d7045403b52cf80924962875c02f0b9a045c747ce8f00e53d667ac8fdea0d31354268851a9eb3104c86f4893886a0f2a004c0090cd91e362fd875590420c2c03b45778b4a41a2261c5cd20d1) (q (ReplayFast.packedGroup 6 0xabc0dd84c30c4f046c08a8dfe8987054c0a8917d04d600b42618797104e189a3cbc15302a245f43cb80728987054c0a8917d098601dc3cbc7370e7245343ca82ab049a1c6e6fc85ab27ee0f2a261c0070986189a327c71b1dfd189e6fc840f1bfd130e12682ab0f261d0c9fb80aa891700b471a8ded022a0aac3c987970e860c2c03780070156110c05442af8986254c97a864f1b66045419b834904ca06ec41586091c6a1464283814f27ba1cdc39c81690f2a1f6487582af05560dfc23080a90886122c5d986270a464f962a693b2a7bb0454016806f00a2399297acdb303ee4fb410b81f10bce3a424a9c4c312a607dc9f6820b041a07c42f38dca92a716b432781bb098620ac3048e35035a1ddc41486250886371c32781bb098620ac3048e350b5a06b43bb88290c4a110c3bc8115037600b43ffc30b00de0144737464f866e0d2413281bb098620ac71a85070a1e146428a87ff005a37b46d385ad041646bc3b987bb0c9e4bd46f8464f8c1237b42d6802d041646bc3bb88290c4a1dec40e877324924f7470085e70c9e4fda33ac0811bc5193e6fa8ded0326005400b8337068a16e46f382db0b3a0b3433a895318ee193c38c53dd8b9a17ec1ff840b1bf620f48ad8de71bd6131c173926180a24982875c27702160aaa415ce351d32374c704802d041606b43bb87790e8a20aa4b1c445184120ae1858e09022a382479884430156001c037471b881e3cc2261c1bb066e0d24132851902a2141c0a9917d08c6130c77f8e091ba611141268115152e1c6c0db8c8f030e32a418e8ede8e37308410082171d7a3d0c2f381f08987141c28c815302a245f423181bb005a0cdc1a482650c12258c4158df91b4e16ac38d8df103e217cc2f38dfb1c02101402a821709851c6e100871a9057093487584450b5620e463f882b04ea1f1c1e593dd1b6e103c75853dd83e2471e2f3866ca1d709346df91c71d5207c42f985e71dde3bdc02a840b0b42085c8758ef2a38f09d41008c1692c7054c0a8917d005a07dc0db8963049a4f746df811527ca3aa413a85d900a60aac8e381d6a7cb07dc0a9815122fa086c7668ef70b9a4f8440093e39d1a4baa9f0c4131de54f7e26b8306a7bb09340a684450b5620e463f8b33191e20ac13a87c707960f3c09b8e411b5a086c2088e4e92c707dc304815302a245f40168df91b4e1c6c6f8821b1bea380420885cd100237fc40e914d25391c6e13a85d900a61c6c0eb41bb866e0d24132851902a20cfc283815303764f740cd81a322fa4fec0158463076e258c9ef824d27c638246fc8dfb1be24f8414582751c0218146d3840513194f7e1db85070a32118c1a4814d067e38147a88efb1e2e4f7c1458eb904ea264405388bea7bf175c01d81f70436373c79f8115080a498e02a904b80e63a348ee4963866e0d2413293dd02a60544283851922fa118c4b193df066e0d2413285070a32054c0a893dd22fa118c4b1819b0056068c0dd833f27c60a2c931904aa7bb06ec19b834904ca054419f815327ea38d44b193dd0516067401583b527ee0ed49efce0527d23bea9eece3512c605440a993df2096498c7a88e9504ea3ae40ce802b0b1e07c40fb93e6a4c74f7c4b1851902a2143c0a984431e6211d413a83b724c63ac2825d3df02a2054c7028e0904ea37c40ce802b076a4fda71ace3527ba381271ac249049a3a521f1c3e304ee09cc75e43e38a32143c28385151c32093e13a8e3483770cdc1a482650a32054419f850702a64f949f581bb0512093c1f1819b22fa00ac23183b727e637c46f18df91bf6016482584051b4d4fce12693ff27bd0f8e19f8337069209949f281bb05124fac28c81510a0e054c9f9824d07c64f7c01583b508c64ffe4b184451d5209cc71053f39be2378c6f6827304964f7a1f1d3eb049a0cdc1a4826527d606ec9f2824f1242162428c850f0a0e118423b896327e64fda127d3e50a32141c1f18461049d4fee0a8815327f50f8e0fb83e283774fac19b834904ca4f9428c850708c206ec0fb824f07c737c40fc82031bda4b64700424f82a2054c126896327ee110c8be8eb103f202a20ddc47102a2054c0dd824d12c64fdc22183b522fa3ac4787802b0152177c02f8589035a0f8c3b983ff049d06ee0a8815327fe37b4125896327ee0ed4015859b0b1216442cb892103760f8a9ffc4711bf637fc0a88153033645f40158df927ee100449c8a0527fb181421053fb8392066c2c3802aa7f30e041d2496382a2054c4b1896500554fde9fb8443087e37e29fbcdff088a3bca9f6d3ed03f2082c6db53ed9cfe08046d953eb866e0d2413293e502a2054c7028eb927d600ac0cd85891d2a09240fc892127da3bec9f98f170bbe38140cd8e950492053445a80390b124fd44b183e3013e0ffc8e58dcea7eb14642838460a7e7146428393f108c20f8a9f8c41b04414fb619b834904ca066c74a8e050492146428383bd08c64fa44b153eb866e0d2413293e51c0a146428383b508c63bec9f693eb1d294fb675c83b71e2e177c1da8efb0076161c0e481f71b9e045420291caa7cb14640a8850702a6067401583b5076e161c23193e51c0a3bec78b803b27da3a540e481f70436373c79f811508224fbe2e891caa7db0ed477d93eb849225949f4c4411e594f9e1da8efb0b6600ec1db8f171b9e10149f353e58a0e) (ReplayFast.packedGroup 6 0x10346df47ff8e8e17dc3ff8da71ba636cc6e38249041a43bc20381190eee370c3ca82ab04d609d46db85f3044e07c23ffc2170826189c6ff9231015243bc3ff87789073029c54647479d1e085c0dd8627107200bc499874727de085c28c850f0a0e1454929930500a239b24a9ceef21d63a123a3c02f0c4e085c0a8815322fa1d1c49ad3ef1ddd1d1e01787471e1e174493147478e8e4672499c1bb1d1e20e410b85f706920cdc4a98dfb1c1a097c74c80a90b9a48bc7428419005e05349758e3d1cca089c39a8051024a24d44998c1f163a025c38b4e0d8bee06ec74788391bf619c4313802f042e05440a9917d1c1a3bfc2e693e30bf6168c7818e6b00a219d439a87bb055a3aa40dd815302a245f471c8f070daa3b3271cc4d71f2213a441e4e0d842e4f8c83192a11e6137ee4a983b7005e085c0a881530c22198c2f592eb0e6e0c2c8a688211d42066c2e0917d1bf61674785919d23ba49542e78f330cf23cda6fdc15102a645f4725919d1c8920e631382171bf60edc94d8ded0b4e00cc41c8737061645343bd8821035e4ba46f8819d1c1a17ec6fc85cd0b9e10647048e3909ae46ea706c217058a37b401985a7066e141c1e6906323ba12943498e090b96173c70686110cc638e48cb86a8a537085c6fd83b702a2054c0cd85c122fa00ac6fc802d1bce20e439b830b229a208492a906323ba383470485cf0ba618447088df10cf2477a6fdc15102a637ec94d85d100aa45f46fc803520954a6e6f68dfb21d701549814e8f9d1e36fc6d390eb1b8d45d628c850f08e945662388120a1d74674220811925353a3e6d381bb02a2054c8be8db3041a4b5c6e98e818cc6377a71cc2171c223a7c98292d700aa013c7b08f2108e238e241cc07725d620e271ace350bda17a47624e359ec217c475e4de38c22477a4b1c20f00e9162e2c586488e8f1f2439f92ea855f107c30341bb855e06ec6e744c3952a2cc404f8cb283770abc0dd84c31df6381401681150e8e3cfc10b841112c6378c78b84711ea217349178f2c9bc7104410b93ee92c70abc0dd84c31df600b470287471e7e104410b8e31205e1cdc8a6919d1e591d1e77d89631bc61d1a4b1c2131db51d1e77d87471d2a04544b187350f7638d47408f17256e3cb2740c5bb0bca10748c58607000a086c75c80791db538d60288e7292c704544b1474784161d1c3bc830b25d6378e2078f2c8987381401680491c6a3a546e78e530416045426189639ce619d6028806e8987082c39b877b20863b6a245c3ff00ed0f5e03d810b01550abe19b834904ca06ec15783d71b4e093401685190a0e11846e3844302322a5c090848b098636fc33a8cb308e2370c2038dcb0e3719946ef46758b5a107c20c8dcb1b8608342e892e522ea06b2245c24d088604642d5848b07fe19d2245ccb308e210046e143d787ae06ec016815102a637fc08d848b22fa37e49fb85ab081e19d694d83ca89170f5c2458dfb055e06ec0168ded0b5a082c4b18779061611c433a448b87ae0abc0dd848b1bc63a0438d84091bfd1c6e016810f00aa01cc39b914d0ef61c6c6f685ad12c51c6e016815102a645f438d4e81842637d2245c02d1072122c7008dff08123a040fb8201108e37c2740c05500e6472c39b85730bbe1dec6f888470436258e71a91af1bd920e608d8dfe891701542d082170816174474743d789160abc0dd802d07ae20e422193f71e523c3c0248217015202068778779061611c40408e2890730f5c28c850708c2122c08a824d055e06ec19b834904ca2a5c0908839049a3a04659896308e21082740c41308e23c4a4b1c04908e23a247898953841643bc3bc830b25d50f5e28c850708c2122c08a824d03760cdc1a48265029a053c1f4895316662ecc54b812101aa258c2048cb30ce610841eb8571197a33042958e1d8a9a0e3c9d9496380aa0fa40a881531e52085c981840b015232cc8be842092a7015408a844327ee3ca40248217260602a2245c115055e06ec016848b0b5a082c97187790616258c10585ad25c61de418587770e8a0454126802d00de001c02780ab0886254a4b1c05500dd254e714883988e23c3a245c2af049a06ec19b834904ca14640a8850702a6122c41c917d036e118c9fb8c8f066e0cfc33283a919520c747754797a3a201ca245c48b055e20e415783370692099428c81510a0e054c8be84630f2e09347528ecd0402258a3cbc24d0426254a245c24d055e0cdc1a482650a32054428381530916084c3cb883922fa118c4a9cc210cca111478548398cca3a823cbc48b055e045412681bb04361e5c109811527ba1ce423887d901523a2422184090911122e245821b1d01122e1578115049a122c4238797866e0d2413285190a0e118409080a908862a5a245c8470bc205440a9917d0b763874766844522b20ffc30342af89161e5c1098df50a0e14640dd8349067e0abc24587970416084c41c8463051e0cdc132811527ee093407a8a96907301247404797891606ec3cb83bd098608246dd47979b4e093419b834904ca0cfc157828f0a32141c2318dbf088a03d441c8a9689170abc13581bb09161e5c41ccda7105704646e347979ba61e5c6d348278ef61e4a3cbc24d05561e4c0b4877b107206b4261cdbf009236ca245c2af04d606ec01684c31c6a122c2d691af0eee1e5431382aa8987)))) (q (q (ReplayFast.packedGroup 6 0x14640a8850f02a600ac1db847701c238140a980450a0e14640a8917d08b6047c8f940e18126038471881951b9e045c0708e31012606ec02981cf00c61c6a0caceb900c200e2070cdcf01aa1464049850f01c200e409fc06508ed038675c82010126038428c850708c21024209840f1e2e3cfc77d85b925de003c0dd40e180f604340278eb91ce600bc817873504e6065443f87bb03ae0754070857d027e1c5a6ffc55302c937ee499904b1de537e629883650de137b61008ec89b4f050c3608e7890b3441c1d2482b80ca4bb23fcc14d0fa3053c0c7479581de04823c0c0771d1a20023a7c40925f51c6e75c8e731e2e3b6c79685df08122032155c627007201340078349066e369c42c8dab00c20aac3a782651b9e093438d8db706920cfc6e9828b04ea37ec0fb82ac8e9f094415542ad84ea1d3c15642ab807221646d580631b8601846db85df1b62369c313801d1b96080c15582751ba6371c20387d1245e376c6df85e90f0218443fc8dd70b464a4a3c0c03910b236ac6e58dc700c236dc1018da70a320d2419b850704ca373c230824d0886089461042ab9b5601846e5822500c236dc101804d00c6370c2ef81d70f021e546fc8dcf001e20ac1554859807237b46e18065067e03541a482891b6e09cc42c8db11b6e0cfc1a28dbb060607fc1768c2c9087210c09e4dfba5b24fb460b4859807237b46e180651b6e09cc19f80d506920a246d38627066e21641328dcf049a0484546485990b203543c9485983ee00e46f68dc300ca36dc6d3807b0c4e01346e585d310b137e612682aa9bdb035428c850f07d211da6efce811b9d20ae11f824926ea36ca313c82b0c4e369a415c115105528062e891dc92bf0edc23b482f876e11d2003c441000d1f1671682731d691e4e28c850f0f23198423d477d95ba294c0538a948e8f196c145474386920cfc0a9814f020a11c414545798cb60412040c2cf1831001e200803b09124adc3f280070e8602aa038c0730e6e45342bc83ca807306ec040803900e20f2628c850f04d3198423a40718a3205440a6850702a638046e58f291e2600bc3138409075e01543a3807104923a448be845d08423bdc5bc8a01012e393c93b914d0e3a04bc1e440719c02372c7948f130c4e1d1c02a8409005e14640a8814d0a0e054c1348e91033645f422e84211dee2de46598a05005606f47278d29026e01c48e883c884d30154204802f04d11d1e02a8409005e05440a984411dee45f47488269841615e49674039810200e41348dcb0e8e38040a9815122fa3a44124820b076e06740158e4f0c4e00b473886750e6e1dec8218ed68e8f02041348f291b96189c700815302a20edc01c819d005600b477b840f08821d1c738426983761984134474780a21224072807084d300e4134821b0bba452a134c03904d2054c0a883b7033a012c01547458d621ce62a9931e84d306ec01c83370692054c0a8917d04be0944313841b107a131c1db819d005600b41348ded1bce082c8c58e111bd6014409286750e6a49240a382f11be909a6287851908f609a48ad85dd867e0d14186d18b060d09a607a815302a245f42f9826904920abe3338ea084d316d433382af066e0cfc1a281db05b60ea45488a8f15260c3c77542518cce377a01cc34902a20cfc0a9874504a2369c6e38db70232177439c828b1ba609d42ec830d22fa36cc01c824905561e4c3c8877b105e09a48d7430d9b6e371c6d38519067e141c1a2845d1b7e11048c58ddb061a36c417a8ce08bbb09446db81ff1b750946128820104263a92128c6270e8a06ec1288df100a617743a38dfb00e61cd43dd82ad0cc238223a3c5dd04a237c4029862702a2054c8be87390e8e3824327c07323b60ab22eec2511be237fc313815102a6103c6fc917d0e721d1c3be8e0884a3189c3a281bb0b6a05440a9802f04a20ffc327917d0bba39fc1248e411cce014433a90190e6e3b043bd84c103560f7c162863b0d51177631387450e7200bc02987c5231601bc7b08e770e6a177417a928c8e731ce43a247c5805e189c3be464f805e189c39c864f0efa3ac42078ea88efb014c3be82ac8e7319840dd42518c4e1d140dd87c50cc200bc128805300e61cd439c87bb0fb20ab479892f31dfd09467588ea90882094403b47c58c4e1d140dd834902a20cdc0a9917d0836097c33087c500a6257a3e2c7c512bf199c76447c5805e01cc39c87d90e6a1eec39b877b02a605448be814d032a0ab474c82490356257c5988e57025a1c7404c84891e611d16040834902a20cdc0a98e011b963ca475a8115040239947a187451dee45f412f8e91044209248ac8a768e8b39947a18053040204540178441081e01cc39b8735229a1eec1e585730f8a1d12732c05304020454017815102a609d415687810f061e5418582ab00e609242078e9122fa3bda71cc2131dad38362f2847e9bf700bc01a8df88fff175c8e54747806600bc6f6474588e238b21ebcdc3080636fa040c1bb0ffe18443a383ff0692054419b83450a2a054c49983b50b7e45f412f80811b4e36cc6e3824900720834877840702321ddc6e187450bd611c48dd8dab0242135c1eb8877086a16741ef86490d2e1a12040c15302a21d1c499917d0ffe085c209840b1bfe48c405480811e1d1ffe3a3815102a61ffc8be8933926610449f049339b8e) (q (ReplayFast.packedGroup 6 0x168c1db871b07ea01143aa819d00ee1cdc8a689528f1b418c79846cf8b460fd412888150f8a011c022880d02361b3c238878d0b4a1d548318e991cae002476f478d9d0a169c77f85cd0f191b3e023811b008a0edc12880e10d9e3a147228e210b4e013c039873706161dec41081af0bf60b4c2e785cd1e063c1c6f38efe8d9f046c022801504a21b3c6f5d0c50f911b3e1288deb04a21d543bd85a5079a129412880e123ba173c4a98e3d1cbe06bc16286931cb616f4367495384a247742e790630b4a0f341db80e124aa254c74c8e9f1d36379e30886790b7a477a4a9c77b094a16942f983b704a2038419b8507035e00241628edf1dc63b9c30886a91f22465a406c11b04a201dc1fa87c5008a011c00a88150b4609441858821101a254c18588210e6e45341db825101c23aa42be8e410c2217ac92a91dd1d82173c2de8ec50cf216724a9c25106162084974480d9d0a39fc3fdc5a50ba617ea3e2c8150b460edc1fa825101c205440a9871b101a10d422c811b12a6379c03987370e6a45343dd91ab1d0a3aa40cd87fb0056018c3e24de782a2054c02680530056066c73f495387ea2054406811b0b460edc38d8251034608846f38073009e254c0394de781c2116421a82510e6e0c2c8a6882123564ba4754495382a2054c02680530056386408f8870901b168c1db871b102a0fd4128814d02a603448f9823f020e20343a98779061601cc029804f023e3862406d1f3020e03840a9814d01a2096c11f83b70e36094473f80530ba60ab40398e990e6a0c2c3dd88210ff6477440648158b460fd407080350062391420c9238901b11c43e245a387ea03848ba85a3005a00d40198031101a1164722480d829a054c068825b1c791f3640680d104b602a22d1c25101c205340a987cd0b46205408380cb019224d411f825b0f92379c05448158b4620547874935886a37b440645a38f9a094408d85a30e6e01cc0268055009e37c408f8e248b47046c12880e10a32053428785070a2a054c8a6877b0b4624d48d5843501a208fc12d8753102a494a2d1c11b04a2038428c814d0a1e141c28a81530b7e11641f380d1098208fc12d875324a63a6c02a85d10b4601cc74692e4926b094449a47cd81c209440078047008a37d44a9843501721f348a68ded1dde2034742811b21d537d6022800f04a2146428785070a2a08fc05b87cd0ef61d4c9298815023602a23e6cdf10e6e1f34039811b10463c3a6f8c153029e0154029804f1d5a3894143810492a701140238251029a033c08389531bd71cdc03b495384a2254c3bd914d04a203842d283cd094a20547248e8924aa06bc78e82c50b7a01dc355830b0cf2208479085cf23b9379e392875288cb11943a9481584a24fba406c4591de51f160a681531c42385c22c825b01a1193e01691ca8bb747b403943f584a200e41fa85db00c220543e2864f1be23ab475e92fb1d61193e12880390bb6018440a83f50f8a193c406802f0062379a406c039009a189c12880730e6a1eec9628275007201342e986271cee203476f464f807201343138e011d6a3d0c017864e902b038433180390bb601841fa804d0c4e3c9440a802f1c0237ac6f8840b0ba220346fa48158c4e00e41fa85db00c203843318f251c0a20549268eb49c0b1744205862704a2472a6f6c5a50795373e9488f468f8b1f14205881588123ca23e2cf1308263c3a2edc3f5255115f675a8ebd20c63aa21fac03900ca089401c806300ca189c128857d0f8a176c03183f502422a022edc4131d6209cc714457d867e00e4031834900ca0a24313812114f10946070857d04a207dc1558dcb055e08346d9457d84a2106e10b8e3884a3199c12881f7055e0aac20d85e71bd9106e0fb85b50a32143c3308607083a11d2157c04508350946128820b055d106e2e0825b0391065609b88e881c30384796413f86920cdc0a681530196033c022826081c306547188dcf009e044409f8e950066082c40a80730e6e1cd476d877b236a002c7aa80e11e2e472c92292370bb63d4426392951eb5038609f8e951b9e00cc10581951c620444027881500e61cd43dd80e11c0a0d242be8047076a0cfc38d8eb90512087491182731862106c79f4815832a38c40278111027e3a5401980e11c0a15f402383ff08263cfc2dc92591ca6130480c8f548e3705440a9819d00ca00aa2bec13f1d2a3bec2d9857d020e373c207871b1ca6002476d471b827e082c74a457d827e03847028349066e09840a241d58b6601048e991ae832b04fc0708e0506920cdc130811f028b14640a6850702a6033c064804708b504fe0708e050a32054428381530336011409f8eb9028a06548be802b1df6116c1db91f31e2e041c6e78035249906566e7813f1d72065478b81450236080492741bb81aa11da0cac04d028a04fc75c80e11c0a011428c814d0a0e054c0318dcf1c6204440ca8efb08b600d4068823f04e6080440a8072832b018c6e7804d1c6204447398145027e3ae40ca8f3f0ba6203476d41959ce638c475c8349067e0d1420d82891db60c0c13982ed19bd051609f8eb9032a01346e7840908263c5c79f8e7300c638c47298111006206ec0fb8675028a3b6a0ddc5bb25e106560708e05008a066c0a8815322fa00ac1db8efb08023c5a09fc5190a1e0654030813e832b038470280450336) (ReplayFast.packedGroup 6 0x37ee29793da9beb14bc1d2911b27b537c62a98849220a44046f3c1651bbf09dc9bd4dd7871e1c226e9d1092656442a6e7c3730d420b7a6e3c1db241536fe2a7923a9b6f0f7c2a093b69b6714ac9d64db18aa644148808dad82c60bc438442fd8a5e0bf26d5c39b020605aa688c54b0ac5254e118837504be0304058939b005524d6449859d0dca0aec88849338572176a449c1df0cb244da421c2e105b619f415c859d0cb2176a40ac6670bb920362a4880e8fcf46640b147cd867a1e4e19882608f2301ec01b88428f1b10a429f864708c11de61c4912c8ea7158c3a1d18f0e111b3e1cb90328c9f0e6418145dd86860ccc0d882608bb70a2c14780852651173e1b7931105b916c61ac930c8afb14c40ac44658c7e099222ac15907c71d9442a86f085570aac23d43d78c8e1c021e4c73302c90bf604f815885f74a1c21482aba406018c23a428788a2115428d42698b7a378a128c2fd06520bea070c5390852125a02ec15102a616c201ed06b03ad0026070800904a209a41ff803d083236fc20e8dcb0b4a0edc02e871b005a0aac6d680451b6611946eb82871ba617348319227103a12943bd81af058a1aa437a8670850f00246ef405d883236fc20e8dcb0b4a0ffc6db91cd1b5611c46db83ff1ba6200c02e8db084d3002413482ab023e002407082870f26372a143c0090556038491c8933050d09a614380090556038491c803d04d224cc6e54269855609a4155800f008a20ec8c58ddb1b6636b46d88337068a371c6dd85dd05b60bc41668ab3090e138468c428780120aac01e80e1066e0d141438dcb1b621e4c031811f23161d0c6ed857d1b7617746d98dad05b60f8a143c00901c20aac91c8dbf007a0edc12883c90e360a1c6db811f239a36aa1e4c5a5001e176c40e90630bf6374c2e791bb09ae376a143c009055609a4070403d801200f41e480e1055648e41eb8dbf0b4a370c2e882510a32143c6e392e5103646d423a847723ce047c1438db68bb71dec0228dad1b66469c6dd43c9879200246e54465a4aa0b4c969403d807a00246db83c91b860aac1ff825101c21084023919304d2047c6d5403d879200241558dcb1b8617440ce83ff04a203840a8814d02a610841da804708b200ac068804d047e096c6d68db3007a11922d1c11f01910f261e480e084d305340a980c900d318fc065400981c21464287800904d2002407085190a1e01a401c80630f2101c6031874280d30edc034871b0b46018c03845a381c21e4c004457d84360aba143c153029e0a1c030810487eb007c8f441d587ea48ac3bc406980d245d40708661001101a600780390012038428c850f00d2073c330847b00e3047c3a1406981c2002400780390126011403481d500e10fd62d992e083ab003c28c83370a1e0d148c5841d0cc211ec16d85dd01aa456c07a81d50236392c0548f371cde3b4c1f1c2cd05e234420eac14f029a294c5358ab70aa60e3c1ae81650ed21d740ac85250a562b8c2738ade80e301a4004800f00720114023802d04a2038428c814d0a1e3aa47208e7f0b663ac408d80770e6e45343bd83cd035e04dc20e866114a6047c23d40698012003c01c804500e201a40078039008a00b4128840f1c9602a42d98e6f1da619d43ba92e080d3103c1288e4b00d2103c1ff883b098e02a48c585b31e6e39bc0928ed325c20bc43b99249028d01c60078039008e01c408d8ef280e3003c01c80471c8a00241ff802d04a220ec263918b1e0e39ac0288675024a1cd4924814705e23b32004c0e107ea00241ff9239126600241fa80e107fe48e477b840f1e51002612883e300123ad40388f1303aa168c2ef864e83ab0f8c0048eb500a60fd407081d51d220894157407187c6002475a805307ea15f477b803504a203840a6815300e2003c03185a303aa38b40398e910e6e1cd412d914d0f760344944843524bd01c61db83e307ea05440a980711d2216c60cd8045005501c61fa83e30b6100261f185a307c60fd42be8ef700e20edc38d80451d2216cc0048e4e80e315f477b803504a203840a681531e2601542d88e9104b6011406885a3086a01c22d8c57d1dee393c2d185b3001309440048ed683ab15f477b85b3006a09440a681530b4601cc0ea8737047e453444980d08b47046c794457d84a203840a8814d02a60ed42df804708b20f9c06891f3047e096c0838e91006615f475a819d0e3600ac789804d00c201cc7168e710e6e1cd43bd91b5235e49143f385b11e863d2c71a8dce8afb00cc083805300e61cdc3bd91af0b6213047a343e387ea03840a681530d9e0f8c016803500661f321f1c6cf0b460fd43a983e3102a0edc2be43e387ea168c3678753076e0f8c2bec71b008e3bca1f1c5a30d9e1d4c2ed825102a2054c1f1917d01523cc475885a70f890f8e754878d00a63884087807307c615f22edc251009a01942ed47538d9e168c1288753101a01342edc0630bb63ac2406c7530d9e168c40688159d62014c12884710bb738a408785da901b1d4c2d283bd0d9e168c128878d07c62034027857d021e01ca2bec73506161eec41092c50af9203670c8f310f8b014c401478d8e863cc408385cd1d62014c6fd47538d9e168c1fa87c5101a041c1db871b008a0944070814d0f1a20748a6877b126a033c11f875301512036238810f1c511f163678e4b04a2))) (q (ReplayFast.packedGroup 6 0x394c1ab852b085609840498045126605649e5875d0f6a0e9487781e9241549de3259276a4d349a476b52ad8c7a177213cc2790e0d254e03e92ad25c60dc403e8a43147e0a9c14f8c751a1a06c49ad8952a5d7146430b52e98d62192c3864e6f86de39bc16d52e58362098a971c07d255a041c38a807d0ff22e441ab829f1a1a4b8c6b382b722263bb4190818f256e31d2971c383062e1ae41d287b32202375c6d58c14a5c3150c170815f04b61c0a32fc63f04c50fee32f802b0fea0fea96bc70327964b4e11c8f46a59f1bdc88b93caa58f06dc16d52c5994636cc6af52bda4ea117a95bc1db0c9d4ab61528ccca5470dcc740c1b10c7a3a02950c63b0e014a6e31f8260a5270d5c17e52918bee1b6a93bc0d5250d20b69a68ba4812b30e406d8ba480fb01f404a927700fa20b40b682a507060d64651922f062e4a367508860a5130fc423c522fa45e328a499c33b068624ca416c07d012a20b493bc2b71b8e3bda924d10302c541ce8398dd6905b041c0c7807d012a0a94651839b24921d6c8808dbf105a3322924c09500fa0a9459c835905fa33047a1c55b0cb63d0a915c2b926893d0e08192869087068479f482d8206034a03ec36f012a041c153807d029a20b415b8397222638d416d86e50dce17140cd81b1128e167472981e9226d20b61c1823106de0d647a181b1223220b4170826105b6030442488550b7a18b40d0833b0e62210c1d289d91b6205b448d4f4386de3c741ac8c4b18d214b40b68ba522d21bbc7a18687067638d28b4c38324553d0e1b78f1d18d214b44a186f10dde18643438e5b1c6a0d1c15d8f4280fb0e0c1ac807d056e371c1cb8231164a494c42d87691b562e946d6d37b22d237fa03ec38304620dbc1ac807d0362446413080930c3218fc316863900123d54378884910a6215439787310afa469c1d288e911ca36c449a839b161d01f61c1826b06b22c94625807d24a60e9442d87691b562e942a98dac9e8720b44a392491ca618647a152639b56063a92fd109266d49560498454a4a744243ae85310afa1bc4049924f8c324b6a926c33b05b54926378882d0a5a31a2922d1090eba0dbc2988dd30afa1bc41a19318812b3bfc04a82b706de0b6c0d88ebca4771b9c11a834e812b025477f52318aae4a1a917d34d17713b5e2a98ed6865b0cec19882de812b3b7c1ac8095053e339c5e5832d2457212442a860b9b623a82196c359105a3af204ac16d1dbe0a7c04a8ce680fb14c41b7823f0f6a0cb43ae91090afa0bf488586f100fa16a4305482d86de06c44164f1d818e3c728f4c2bb05b502565a5853106b20c5c1d287b5012a47a2911cc851ce22d2a80cc0ff2031485e0d886190d0e173a416c2db05c2177434386190dd91c9e083818e8d1b14c437840958f6a44243ae836f047e2d2c885857d05fa0cb434680950c17182c393882d0c490cb63da87b30292374c15887a884f30cb413c82f6a3db0e2c0b251e9a2121bc28edc16d16e91fd608087f4a3a7054415c911081fb14c41b291c902ad03de07e80f6a39b06f417051c9a266442a285c50b1cfd43be19090eea34f2da417e8d5aa33b2d2c17e8d00a3330c5c5b45193837a47d28c5d203001e48028bac36f22b3094c16d512d9ba61da2883c6a505bd3d0e72d8f42a1df0c5c62550eb86860a2a75cc5391d7141ae30293d8a0970f4422f50438c0219b2819d10702c940be2559226a03303e40154f91862e2fa27b0c343066a0d2478140f781ee00aa7aec2bb0d093d6e4b989770b393d56296853117093d461b7853d02be096c1704f47885e185a7a1c23106de44dc14792db04c206740428061027e06c40de92cd2222163c79fc2b900553cde0a6818e9e670dbc88891251e630aec2ce4f2d995e0a6467843e386c614c41f18e709e530a8c62b4f1d8a82057a78bc15f1e270abc1714f0f8a2211d2783c28b1df60a3a0a2c5070a3205142304f03a24a4ab41a7423d87020df45f4408fa54608f404784609dff0a7c1528c849dbf0dfc76f4efb80c207ca77bc2a7054a309a775ccf11dc70a7462b4edf86fa339a76dc2bb069d3b5e06d81649da739bc171477790521dda766c34f224a08d42ce482f877220ba764cc6905fa2c92762c1bf04c53b0602383e69d7b0a9c14f8c388cff19fc2ce4eb987a2116a75ac08b04793ac60de82629d5b0fb41314ea9846a10aa752c37d22393a8639883a49d3f0a9464a4e9b8c0a19b274cc55102c93a563ae82fc9d230dd406382649d1f0dd406391229d130e641a74e8583623a062ee82da9cff08d430b4e798c0a399273bc1430aa2058a739c1b9044d39c629893ac9cdf0d0c1334e6d85620b7a735c6530cae1672733c2b7257939960d882269cbf155c23d4e5b86de06fc72bc23104c1394e32a86590b39393e10592ce9c97100495b4e498a3e12c2722c54b264539062e892e49c7b10349174db78b8636da71cc0310ce938d61b882de9c630dbc9994e2d8812472215ac19905691e1e0cc87868f1306643c44727832e1c9a117c197045d1cb60cb872c884f0ec4213479987621e623cdc3b10f3537ee1b08dfa9baf154c6eb4dbf871236fa714c555250d15f61b2857c9c4b14cc9034e218a524d7a70cc03f24a9385e1b193709c2316ec7ae4dab8ab636aa38dc3b70e35382602492c69c0b150c9cf483d80ca20f2700c049242d) (q (ReplayFast.packedGroup 6 0x13fc281833d0d321a7c1308265033606f406591f5004a0c640e8912f0d724094089909683a319ac30b8e0d0b39025604a833b06de4d6404a81d104220a0c1cb914b050a11e28edc36505f908460e89329012a0dec1c9839b17ea0e5c6a591db042149a61098217040241e2929c64b26f5476e06a91a78cb60a32771d3af1b013b2635b87389b770d948874a3f87e611e20e8d32903a233c404a833b06de0b6c0d88ee283a3025419d836f26b202541c881d122b628fc1b7934927124dfc1c883951b960dec19e8dba9b97339c14e8c4a9b7705f46dd829d174a49a46e54dbb97963b242a9875b220a058c0a1941283a3503c04a839507220dec19e8a3f06de07446738be91dae1da43ae817d16d20d942be8dbb234d467631f866e9e6f4d9438fcf470b3908be117871e9d932d2c1b2857d1b7646726e5cb2506ca15f47648dbb812611920e8c095072a0dec19d8a3f06de36ec04a83a703a20c6483f41d1812a0e541bd833b147e0dbc0e88bcb1b9605f45a54dcb8aa64dc46e982f5280136ee61c8ba51dae1da46e9817d164908466dd8dfe812b502c9948dcb13ea27e404a93e31b964ca410889f513f202540838f37012a4ca46e58d4b04222fd41c7855304620a3c06a81651b771dbc42f934c8423372c994940b13ea27e404a91db056e079c0f481db27c236ec62b91ff037e4fbc10851db9b964ca46a58389012a08c451f9419051e192c35c870710b6494c8ed533386de3c7279bcf371e6549567ee820d1f31372ea058095147e372c92a819d02fa23a4118836f0362098430c80092665506e35b8d629b97502c04a941b03d2079c0be8175033a28fc72d865b23fa03546dd891b11d20e3c6ff92530ed136ee9f086e50dce167220dc41b1b9608546dd541ba81602540be8175046228fc32d91fd1e0e03542f885e721360e3c6ff87690ede217c929941aa1372e945f483190d723edc10b909aa8374d345b4541982060252a0bc4031f8d502e04a865b226d4c8e1c79322a4a70d94929445586ca14c422a53f3a39215f2379c8550de501a6034825e902b44046df4095a652025440a8eeb036227d44fc836f05b6089c15d85dd0bce4d9240ad40f26523bac04ac09503620dbc1d482db036220541134095a7e628fc0ba8094a7d336f410a8dcc88ff13fc281847e812b0dbc0be93e9056e0c1c35880951696502c5e54095a7d20adc183829d012950563328478a7df0dbc9f740958d62025439c8ba4a8031da40b153e990564d249c4937f28024fa2a09d3af1a11504635282dca7e74fcca07c1b1043949560d8836f05b614c41b283430bba446430c9254a81b17fc2ce540b9ba6216c6eb53f3a7e6502615b8302a80f0d0c1325405a212442aa01d1a5240609929f9c17d147e05d4a018ce717962d2c35c934d27e61ce2a01c17528030a74625809527ff2e949fdc6b90e714fde1f893f58aae11d29f9c85b02161d742be53ef837e16dc16e42119dda3d3c1088ea2a7d34ebc9f453ed8bc61b229b0c365221e1d949b053eb8946146a9f4cce71a122f2c924c551071e36fc0a19248a7cf0e3499f539f8ab640640b55375a0fe3ea41079052a6e31c246e9885aa6bf03049b8524586ca491299bc6b10e1928fe9ba8c75148628fc9948d8526be0e4499b939f27c7079c0f493e10dca1b9c72d859ca7c3041c88991d302a60024313802b0c32031409f5337a65236149af8391056e4cdc60a830527c64f8468653e38d6208c414480d50e714f869af82b7265236141c883050d624cdc60a93dd81b61ce2991c231051244dc06a864b264637fa9edc6b90e724e5e06a9396a76f179c145539f853a3432799ce5b0caa19647998e52a6eb06c41b792b326bf4cdc60a93291b0a4d7c6b34f338dca3cca9b8c36f01623cfc16d535f8d721ce406a80db1a1a4d6e1c9865b22bd4cde99481751b094cce72d862d12694ca61cf807ca647440c9bd531f8462459298cc39b2221396e31c8e5aa2cb0e6c8b253058182097a981c53d02bd4bee29684430de14bce0638e818a82481a4a9c39704620dbc0d881db04c244dc330821e905b0d64377407d854a01f44a98107105a3bfc77b816d177225cc4bb838325e61a6434f8e531d021ecc97d82b7072e4e940ed80d50e8a0c1297dcbb9070648bc651885d062e1ae43d383a526061ce2740cbb9220a44046ff922f01aa4e92416c14d0dc64bec8898373054e05b496286990d3e20b442e885f10c21e9c3b787311d020a9c1c190ef128e250c6258ba5074a394c35c8dff26070c9417b80d5039e0a32416c3731d0220b462552fb86e63a0475e52f583be17fc11252f386e6150c0af8e3505c23814381833b0686011431d866324020a3a971c4f90e114b865dc8ed719094b161b992e0a2a705348ba834e80fb254c03e92e3054a3bfc77b8b3925da0e0c8a98cc105fa1d743da83a5062e4bc4651515386e614fc8a987030d424b14978c2b71b8d4b16976838319460c5c1d287b30f6a44043ae92c4a5df0bf49d68cc0a2cb196c8b252c5a58a2da435c8dd71e862c3a962d2c50d72375c7a18bb91b663032976c35706aa2ce2971c9530c7a0a9c1b986e30706041c97192a31d7a2c94634823125b60d5c17e8261008a47cc3ae91130f6a43bc1d252e386e63a04890869f0d321a8431e82a706e60e0c75e8947164a250c636823125b6) (ReplayFast.packedGroup 6 0x4d3442d9109261a385c3768d7d1aee186432d869b25c210ac904532ba6821da298ec19f033a0a2a801c7f520054bbe0be8f7aa5c30dc441a9302a4cf4dec1c785532639494e16d943d039148262ce909b8bfe19b2839c1df0519405e37392669fd344049298387029644148808dff1efa03543d48229051d3dee0838f7b031e01f47f48b749ff30adc95b4fe9812a01f46578d851ce21d9442a8db326da3d0c6bb4f7b9ef63fa41518ff8a0070a349e881e700553fe615b8db307260d9c9958db328a23fc60ed94089fd30adc04a8ccd06ce2ce46e9885b1b660e4c0ba907317713df61c485531bae0bcc0b14f7b9b663fa47be865b1ef53df66d980950216482404e945b1e8650627bdcfe905463df41b38db3213605d47bd92ef01aa4ffc9708ff928b60f8c125922f07260a2c36986d11fe2086c8014ff986ce0a8c0ba80d527fe5064917862706ce36cc1c98edb0516077c364900507c6092c7fc821b0dae405a977c36707260a3c917c34305bd45ae9b08a309ef751040878f7a9fd302549f98ccd0d1e331459c836522d6426c7f4875b10924bbca1986f09fd344040ba922e9efb0d9c6d983930752426c313868727e651747be8663240a0014125824d1ff2384c80982d902260d3c1408fe89efb1a1c9f98175288203540858f7ca8835174a2092e1a5c2359aa20d1c928331ce45874f7d82ea0d9c6d983930d0e4fcc151945121364f4c147828d068608e40ef82db0d0e51742e294192392290c6b3859d1efa4b82a0cc8e9161e167439c8f7d8cf2043c7be53f39b6602549f9810b241251647a19418a137041c04a83671b660e4c84d91e9242a0324a2b93d3004a054c11b93d11db6394c0dc82e09db71b9476d51e9808a0b8284dc3671b660254083909b23d20d0c11b92c7019147a6067836707260ea4a208227043a199c2ff86030cca0674147842b242a005c8f4859ca8830e4c1b3819b05b217140db921501920a3c01281532882394aa2ed45b23921ae46b3545b8d722da29f9cccd27e62ce284dc3671b660e4c04a810728ae003c02282db068605d484d5451a8a231d284dcdb30726025497f80d50cb60a2c78385e70be2426ca2c82a327ff4ffc6255459a7f6328a97fd2ff051d515e90a80c9003208dc9e892ff851217b40f9517b8a7245ea904d2091672027c660408b81164bfa904c09d24114ed62a08371276951563028670a8a71d749d65451a3922c9289ac679226a1a92a27c6b7267e124ca26c7f70999512e24f851aa8570dc49634db39b6650aaa24c2df287a46a435254478336068416e544580fa3612996c47b08f210bc9964a21944228940154835a87a20d416d5443a2124c32a20c6e5069d50fe8809072a87b0b6c2e282dea8771ac426c54398ab611e423a8167260150de3ed87ed286b111ca17c4fb0959504e214847b0ca6504a9a7c399269d3a2615b8e88865f0cbc76b4eff9dfe3cb2a05c429281536ce0be8db2865f1dbc197542d848e1e2a994c53f265136cea178db3285950be6d9942ea65318ec3815103a202375a6d9cdb322060dcc38883a906760b7a881d329220550ce30c92d484f30e1488087a504f21ea2a18c5e722cd488e903845b225b011c90a5103812a3cb41b3922302ea0e3414c8095225a0adc881522386ce36cc04a8d0d24461d6c88082df056e339c9a68175179550be03e8cf09b6736cca15c095285650b614c809500fa32baa15ceff19e150a6901800f2429509e886910aa84b14e422d54238ab64a1aa0ec5ef0d9136ce0ba941d28460a64a1186a11a0a2d2c6d9875b22022f2c6eb86b10d72339c23ec2b708f9133e35d84930286133aa11c09506ce1c446428bb907160ea41c89102a84317c4364541d82ea5072a0fc72f10bd46568ca8074a83b0d9ca0e838d28420adca0f51c9a39239c2a10d41d012a0e3414c9102a5c34fec60a5103a5c2440c917541f853244b604a8ccd167244b4970541d8d0e0254a0e46f38eca1bcaa0ecd0d1696472491153018a2e02342179300a8332ee404e8b0ea82711ec32b859d27ae502e2e1845a822f045c7c054018eb60e348828ed6a7c706c4170530f8c7a395a982d11b07494b160d885ce8fcf1aec24981d18aa21f9a04ac095254607428a9d203001e47d2799c5fd0cd93b8e1fb8f368fa3036c9fd42518ab6445a0e8c1d100fa27d44fc930f012a1b8c12891d30462041c77192c5239a063c3e880f71e660a3a771c095261e09443718ee30a8618f48a94ee383a208c404a86e306de041c3e8911105b218f41304251a61e074404a836f020e0cec1cd8397031e01f42a18e3513f227d462b8d4b17ea0b6c34c869f260a0c6435c87391bae394c06a885d051a1e9c0e7914b25ae09442f881431dc5454e1b7937122a64f861a182d904c14dc61b7815ea61f074475e4eeb8d721b7275ecebd1dd54c161b7825b02bd07461b7809503a206c4897c7110c7a4c3c1d4502586de06f498241d1812a07441b78dcb87261c441d441d182ea0742108c36f0d3e190c37e41d183a22f2c14e8ba483a3074404a836f0e220ea41c88dca83a302540838387042230e476b85530ede217c4a1894706de1c4431e92a107524dbc37e9381067a1a6434f84ff0a061ae413082650e1a06f432591f503a13836388863d0cd5084604a817d05ce0dbc08387110c7a1c048a783a90dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x553629185211af154d62438d8caa23449479fcf3f069d30be18b8a7c94ff2ebca9a8bc094ef29dc617951114fd305ea0d91e9244a16f42db866c94ef305c53b554b8b1a1604352541183360684a0855498a0611d2aa3d22505c155162fc86e0aa874f949d9838b070e3372a08c59b0b125042aa0cb9b17820a545d7553f8b620d6488e553d853e54a2a9dd53b17520a7c530553b852e0a9453143c98a9a0e041e4553997362ebc1518a68aa6f0df417b5535853229a2a99c85902c954c61c593e486332e6c18c8bdeaa5f0a945d4552d94d20a645d7552b862e2eb253fca7f183954a6243848519e9549e65285b1193d54962428c5a985f2a9461782a318f529fe14a829914fd548e29185210a3e3662a90c4851ae9547ea8f8b95052e2e4aa8fc29b05422ea29d9c54d07024ecaa8ec2010559546e16f86792a2d54669159018aa2f50f48834a798f62159a53bca77151a0a8453c4c17854a0a7c1538c16aa2b31ec1b18cf2aa2731641b18c1c94ef0a5c14d8a76aa230a7414a8a92aa1f314c9868c589b5b44048828231072e36b28c0c429017e4602a86c5990b0e1aaaa71c53b233e1bfa346c3650eba44242be868d0126538aa76c69329d9542e0ed80f50511542689586f0a9cb17143535087a10e53946a050878d22421a0eac03503a91dd603a8775235d540ea7595030b3905760ae845b2401541e70081cd0b82116aa38d4711896310c1878c56a97b52f46a055058bf2432a33fd1170cfe146aa81c3f5004a0412a80c343060553fe161834ea9fb06dc10e46818d020b0a17cc38705f1056e1ae852b02b553ee0a4814b161d47e60a191f89e3b0dd478e453d8a7a0dd4060815ea9f30d749a54ed7871a3b5aa44c3972911421e3478d3a838f421c0e386fca5c70d4c16a4279a2024b8c13c406787f2019aa56c3590de113e688094ad09f243928dfc5ef237d469e0ed91a68c2b124c1df84ac811f185404754f784560d6c3c554f58c7e3a42a79c0d508f144a606a912887af0ddc1eb53d585660df4a3d93d505ed53c632594cca9df0ddc1a7540d8c065032a76c35d28da51faa75c023003a0412a74c6bb0db9539e1b483a8a9cb1a4c6d154e38c32098a3b1c2b30ec5538689887b48d071a0c24f82c2a9bf0c3ca3d54dd86ee191ca359120a9b718f4a3586fca90f0e4c1b49486a9b334641ab94d7a8f6535635c8db2a9a7534c69283171a31534e18e83131a95534615f8304a99f076c1cb9322a48713fc92154cd83b60e5c89b534187064d02a65d4c90232046c7bf502ba056043c7eb54c9a02a04547eb42c18dca0b041a754c78042004c06554c5a20a44046d654c386a652aaa60c10b1bfd52b615994aca97f1d74a3f54bd861e359aa5dd47f22663882a5ac365296952e60d98226a96f44cc8ed54b590b62184a59c76b1d4152c60cd819d043d51b609b946ca95f0af418354ad8d7209e2a55c38329530c741d254a78c761beaa52c7b322024cfa9a5c6b92695528e3028672a2531ac43259128a943192c149534b87120c4c159814b0aa6375c39c91fb10ba035411487a726960a22a4fc553071e44148808163267e375c35c8146a93b17942ce549b8a7e18ec90352238a7e18ec2149222a93319e49e386c8a72f37fc9cb833528dd525e0ed9128a71b0e5c0ed94970ede217c6eb937b0d62192c9c654979bfe0354a4954958686371aa49c65b27491dae1b2876aa867024ca194281857a371a045c281011547e61c486c123f236faa48c1e70511523e15e834ea91b0114a45c5bb039552268829101287e0d0c6d65487846244c442d87691b59521688f912b267d520e30c845e8ecf1d9c89d54818eca215488f547f86ba14ac09b8156a8fb1ed4a3dc37d074944c61b285310eba44248984dad871e36b273bc3871ced51e634891c8a8ef212489d51318afa44c437854758a624c5e98b934ca5971d740ab510f80924b2a3b5c75d2212443c168910a85f3050c2a882f90ed6058aa39c5b70d4d51c6a388d190636352aa38c311062a3492a37c393075151b689f82d48de714c41b286f30af951ae1328261008a4b7aa33c023002a032aa2bc20d04163ec2a0dc04505b54f6e35c941a9c2f1a84a31945a9b67440c3d949f5a0023ebc084902292671ae497340959ca624ca03ed467012a4f6ca2b807d13ea27e470b854306e636cc32d92f525ae51a637a93cd057638d2a33c09527b6515c03e89f513f2385c6d9936f1c0a1a6497a93cca8cb0adc41a53dba8ae041c0c78dab1b65025604a945727b5518e15782e0a8c3005c929545f804a005c0644db1871236c43ad545d8aa60e3c0b1545b86e61a8429d8702a8b30e3c6d84dff871e37faa2bcdb30726385c3888373075151462fe83f30841511629c84630a221312a20c75b283344049a653ff8cb64a1a9f9c5bb0b6e0b828d3c103234d4f6e77b937d9e5232ba977c64b01aa0a32904d37d05193dee31183e29c2f4bbc70b8db3012a01f465782a325e2315a70bd2ef00fa3dec0b68bf51a9648241a18e1727b636ca904d2ef288a36cc32d8f7b1c6a1a1c6d98e17263a4bbc7bd8371029a405c04a807d02da32bc4fc8d4b17ea50f41b18fe910924c343768d7d0c321a6c90492e0a6834a343854e17a5de3dec6d9833b067a0e6c03e8bf500fa361404a8caf06c60dc4a1e8e350d0e352c4fa89f91b66) (q (ReplayFast.packedGroup 6 0x3b4c1b387112b12089478b862b27ae4a5c76d827f1d694a5e1c8839322b53c5e1f883671e2e05f42a24ed38aba01c4302866d08d211bc1f8861900121c541b986f90dea56ea481c5250a42147c5c043d9836e089a024c0491da501c603883d92872240c210866d25864a5a481c9030e2250e41ec80710cce571c9f583a702ea4e74ae655d18d722d9aae7d3c916055736a89836f01aa47d413292db06864614a8084e32b97572c77d854b0ac6201440391051ba637fc53a55cbab92201488293711bfe4f2435b8be6ab93158c2b3854d0a92121460255c782fa240a9b8c54b0ea61ce41c68389177d240ea1c836f07b201c49f5855d0e2a18f4381869f120610841f3842925e6412423a49038aba1c541b7863d27d61c0c34c869f23fe17f49f0890326e2571c04292990195571e1b7826525b60cf41a482351d9a0944a81537186de0ed41f3842908ea143c766833d04c2066c79b490386de4fac38193e126e24bcc0a686990d3e0dbc06a917502da3d1c1a78903072e540a9f0c36f27c1240e0a6836f22ea0b6c7a3834f03360dec9e589032b8b148428f8a1892074f949e48902ab830dbc88983092b270184a01543987b201c42ae94392b8a1084ac995c0ab8b0f64a1c855d0c025702ae1c2b724a55706ae083670e2239faae0c715031e0dcc2ad80f901fe494cadec82f108550e61ec80710aba50e4210817d0e2a56d433654398cce0f64038837127d6057c900939d8852107c22d522192420a9449743d980e20f641b781bd244210840238ffb04bd391652e8a571c8a293a910c3d9037a0dbc33390f384c23fee1a182da9df74f2452743d98aba01c477d842107b201247fd83670e224e727fdc71505c21bd43364efb8aba01c400a801727d6199c2fe860121e64b4c2ce95b705761c541b38efb00920b6a77dc0710aba199c2fe860121e64fac96995b70e2a0e4c1b394392a26005c00a859d0576040c135802d07fe035460b951b240e0c1c77d92212b823fecade5221aa264c049108ffb9ff612147bb8fd3088a3ef2ae0c54b0ac6201440391050eba56fe6ff95aaab7b152c2b193bf100e374c6615301a7922d8a879c015002e4fac008814f0ab611d4879859d057656dc38a8367072a4c02adbc015002e56c61b99549a7961c0aa1cc015002e4fac0a6837102be030402394510842199c300943925ae305aa1cc015002e00442ad943921e63cc29f5c4ff2a9149a660d8c2524922e4a910ca5d14ae295452495b1149d475e49f8f79a79229f249fc54b0ac620144039101221224fc9df910b185124fe58a93e7164518de2a5875282bb24fc4789249125901c60ae83f108de11a42ae8f792b7a0d9c388807123ae199c78b8545258618dc73fc1c91cfd475e038871107e2018c2378469076e19b493a91d680e31c6c03851d786ce0e9c0ba8f170a0a151422f8085242a480c42191109e2f3c5ca244f7982ba0fc41f9806308de11a41db83ff0aba56f41b38711182e00e49f5866d0c3256dca8d951700c600e41b3802d074e05d476d801104fe09ac7bc884b1f4749a47d18203042a3e6a7d1d2691f4607fc7d84f799ff63de47e88fd50daa3eba7bcd1d702323de436a8f709ff7046c08a90131ff6488480053eb8cce4faaadec3f108de11a42ae871506e6107433686190df21bd400495bb9e2e0b7aadcc53f08b53c5e15c8f16ab6f005400982bb1e2e4f5c2a255b58c6a18ec1f353eb8026305c95e854528923c5e1a382bb27d505761f883f308de11a42ae8371076e05f40ae866d1e2e1c54ad9c5430c7a18ec900815e9e2f05f400a871506e24f342a186f505763c5a0aec371076e199c93a939100260572aa3c54108b539feaa3925282bb0dc438a93910a861c0c013815f279639fc0ae539da73a0b82ad8c6231c894e460a687152b5e150c9c88702ab5f053438a91ff0a86146aad5d5ab14c156260cd9588ab5b451417055ab948a37ec53655a9a8360342ad3c8f1276624baad2cbef2b472ebc6fd8b04817302e401555a18a46149459345978b12165c324458b8b02162aacfcaa31cee2ab2acec6a305b9566e29185250a422e1aaccca61054254e2acbc69b23e112fe291852115d90046008800f020912e625f84b8ab2b12146b44d8d95ca12146c65591ab225654153829d19d15656568829b154d564e2df866cab232a04618829f189d563e3788a8b18d60bf45934ecd86de3b32ac6c7ed09594af695e866caa27148c292851f1715543ea89950eab1753f4a0780d0ab13067410e555d976e2eecaae8bb4ab0f2bfcac2c29715f9560e23495809e7f066c2e08f3f0c91560683484ec9e7f0dbc12a81bd1e7d55fe2df83de9d8316fc760431986320c8418b8b98aa83550ca8fd51f2a8155f62a6915caaf70dbc97281b11cae454aabcc297153d55de0c7810314ed55d61ab835506b22cea425ca5f150a291c4258a8aa2c715348b18162aae755bcab8c0a1013a2c22819c381206555be53680a7148955b6243848115053b4e1b780471da529fea9d8a7eaad706fc2db85cea087199c301925908bd18de31b9042aad30a5c659556787fa163425155658b3a4c74a815563857204aaab0c0612811212e2a6868f1095557e1528b92aabb1a3c2a4884aaab72aa4aacc297152d555e29185211811555673b8cdcaaa7148c41655519cee2b0aaa7c29919dd) (ReplayFast.packedGroup 6 0x121c5bc444b86e24c0a0b3c55d2ad619b4acb816701fe040c038956b0ab620bc9f495e528123e8c336861901f2053cae395250ace201c3ed91092bf60d9c388816f2b363de461095190126032ca0d91e9068e1a1c25c91b70846112c6355519ab7e54640de95bd09820b82610c567100e44243ae880522023082afdc55d02061c544988a76ab8f13a403855bf8336067c12f55bd837a012aacbc63b2ab94fa6ac493e9044d55ee498955caad701c42ae866728b655760ba8714a7df032c0de931128354fa60db9518a603566caae95bf275a37fc95ed3c9175945d69e48a669ef714942908a549843566c8ba8f7b184230a48ed8b129ef7566c7bd9300a2eb0a8c14e93c918f13b8e15d95969d6b571c9e48ac49d134f245484df5829e3a2260bc3611be924c631e945a924f2244240888a90e74fa410982171db10e8e4988927053e21ca038c3a300e245d4771863f25861c441b783a7182e55ac75a8231226e09842f391558362181a75ad2c30c7e10a400894031d6a018c9f54c17a58610a41b7855b020603e407f882f08ea305c0d88603043a45548ad4c17a586179431f836f257a181c60b884327dd3b8e8ba817d00e20e8c1b78711074e1574771810101f608c4afc825f007206f476d84ed2a2e155cade526d8e6637fa771d5fb22ea05f48a9855d0e2215141d1836f28220e9ca91807101aa13b42ab926d0cda186431c80091dc6018cab084750a2213649b8c6b126e13b8e2ab882f06de469490c8edb1dc549b61b786672ad655ec132926d06920d2c78755fb82ea45d2afccc17019557de0239258abd7152c2b255c186de03ec11892db04c2011406551758746157438a863d23fe0dbc03895eb031e05342a1870302be4f8406084ed0aae35a48ba82db222e3d1c1a7819b0fea4f2c1ce86c52b8157ae1d1855d0e2a18f48ff80712bd619b2afac36f037a47349f082daabe70eec2cc858f2be31b2426c55eb89da35a41b7814f02ce44942ad863d2ad620bc83395eb273d57be1ab8158abd74ab496355e9833e0982ae9c5210a3e35caaccd3c91a85557e290851f19f9337e9e48cdeaa7354e4aaf82a72b3157361128a76aabf557c52f52258b8219228e3d02d08bd46168f49200a0870894336858b22cd0e8e038855d238e0e8cae9871506ce05d4ae983a702fa57349129043230a19b4a32c619001148960db92c705ca012c2e19224a30b5624821866d044a4d4c8c292c11db60edcaf552d7836e012a769c18f029e059c892939f09da35a624f956287475194388855d238e4b5c0c781670206240c03895d9074635a42b38805100e44043ae95690a963b4c6fd8a9326c64f2435892f9152155a6528900194920a5c5254d699ad240042a58563100e1d746fd8ed2a0032a5c2408a949ad329542408a528747033c3888d690ace201c3ae92f5278655a404f82fd2002402c1d18ca7077e32aaab4cca9053e31fa97ad2f5165e0a7c59452f5854a0a645a04d69890e1214a9495691ad14b5e1b9816d0a86057c900918b25ea005c00a82e50dea4b5aaaed301287151968e3855d0e2a0d9caae817500e203540be94651b1b548caf495ef1b1a38745304d8d9bf61d743b2880710aa159c9b684811b1957be70e8a6cabd3387452254658aba1c540ba95232bb2579c2b38805100e4414880875d221257a49e19465013e476c8058cbb077e331aaf4c55d0e2a05f41d381752a4650e414c95e9278a4c06980936d2bdb437c5b555e9968a4db45a655e7890e121470e8bf8a38f157403891c72ba61c541b3817d2b9a579c30c80090cce05d41d3941101aa57b442595e90ace201440391050eba55dc9e18dff172557b62148fa309da46142ab8edb105e11d4af5c5f327ad57a62438c63163a0f8c60f55e78852118495e93eaabcb4dfc95892f8abc7148428f8ae6abc31534aefc5652b57531440255779bfe2beaa32ccc3261632f2a1ccdff15f9441e06a910728713dee14c8c3b1ef630caa1cc567100a201c882875d1f4637fc5ca8b93053256aa883c061220d471ea1c87110aba471cabb5067a0ce181c2f293eaa38f0dcc0b6854302be20d4a32920123160cec1a191e905163c1c37a91c6abbb148428f82a718c9560e12580a8a87301c42ae871506ce05f42a294390cda18642c5923d00120b7c1a382b705761b24787c4ed2b06155c78784d8a873157438a807102fa15141b39439068a0d1c833556d8412082c7d7506789da560c2ab93f308ea49b48335525aada549454055db8942545a883c1f10b1a441aaecd14507be575e2e182e0a20f01840f8937f0b020adc88355d5a1be2e62ae9c3730a7e488c994863b2781455615b9409060e086c8aa82dcab9b305c90a55c7890256ee9e48ac6ab6b17fc8b3523d8b7a48f4324555d982e4802a1cd39d0c0e0b7c2c686a4a73b16dc2dd82dca52f147c9e44f178a7e56e489684609da7556c5694eb58cce116c237c5b924b101c603886051cca11ba722c5230a3e35fa315d1470ddd11be03886050cda1864004846f084218ac3888225044e43b4214847527ee14342a3855b230a05f4a89836701aa0e9c2b1834f100a201c15b910522123ad47228dff14ea4c2c5374eb5aa26158c40291051bfe573c9df955c8c5701c4302846f084219b42ae871507b256d2237c0710c0a19b430c80090aba0edc234846f07e6))) (q (ReplayFast.packedGroup 6 0x173c16f81bf07453eb67d584031f59422e84584052121012602483e09e6f167411a8f36a5e700b4073855d08f205d42ad814f23fe4bcc38a535f8c7a0dbc2f2847b1b1a140c21786a2a64b437c6ab52f388f610bc31e8503220e18f41b7866d1b1a179496752a58a22140c90ad5ad0989464e2c083fc865b066c16d40e7805a157407381750e2a1bd4196510786e61c0a879d32510bd1d0e3a185649beb152c9b1432d865a4a921d1c2bb1cd5039e016855d074656246fa86650cae194c11281750ab6053c38a91ff0d46206403280e69beb0e8cac4855b029e00b42ae847b08f219b42818517085e1794aae86a386e61a8a1d1c175074524ee2ae871506e647fc0a791170e061a7c34c92cf23be067c7d18df512750e8e1d1865b14ed3c1e38a8373104e009c9c843a38ab600b423d84790cda140c28b842f02ea17942ad814f0aba1c541b983a29da70dcc3298657085214fc99495b9281656dc92c46a3a59e1c0a1d1c703259e067c8b28a7681174a1c23d8479085e10c42f295b7019900b601686630cb6195c329808b06de0e8c76986a30b9e06fca8182bb05bd3b4e0ba855d005a198c1d1945b0e290e8e01686630cca196c32b865301160e8c3888e65108e3e8c0be951306de3634239847108d603541d381751e0e441c879836f037e40b4a81845b08be141c769510799be0aec16f854b0d0e158c4028807220a4ec4884957722162e9a783c36f0aba2e642a2834306925122769c2531db50e8e2ae802d0cc611ac32b865308e6022c1b78d8d104e47fc38a86651cca211c7d184710cb6063c0a792cf265247348aa83a31da536360cd95e897330dbc130919304c9209e5cc8714896f150c381408b904e00b432986570cb6198ca2d808b08d6157438a8367074e05d435184e9096e0514a1283db24291a8e351869b2a0524ee49d92971259209e016808b0ca6195c238865b0cca198c41383670e220e9c783817d285236340a2845f1db6540c2e395d69b1b50a4008808b01aa45546c691070c4e39cc90acedb2a05441e4238fa32a4a441a8aac42121da575c1f34f0782ea209a66fc421076a0f4c2ce4827805a11cc329865708d6196c331855d0e2a0dcc41394eb031e2e66ad7854307765522413c55d0e2a0dcc8ff802d0116196c3328df5257e57321fdc877052a21ea0d5c38307c9059e9e48b9880e31ae45cc402d80e20fec498836f0aba1c5466f82311cb60e4c145802d085218fc961942504c2179c1e89154805b01c40b3855d07f624c438a8cdf02020e4c7838231051609ac1cf836f047e0354162959b2b82199c3168e65242a097c16d809323ea0adc0168047229610849f480a9035645d42a695aa8357159c405874b023a082c15488270355485630c800904620a2c07d810109be13a441e86010e7a163c79f4f07a63a08c41458e5b06de0534225853d1db63c1c333825b1cca4d7c16d858f2a313c1e33682610bce0fb479b83b70c01337e1fd855d00e224c438a8cdf0cce399430c863f02ce03541d38f0709d23d447d1918580c257927a8d59b2a4a159c4028807220a1d7488495771bfe563c1b28ba69e0f157403883fb12621c541d38cdf0cce399431f861902ce53ac2258f5124061a1c34d801f00c60184ab093651f4617d436584dd2a4a159c4028807220244248db90df1899337e1fd807112620dbc0b3940300c64fac783842925e6509490383d1012601842ae871501aa0e9cab0940f2b66337c2438567100a201c40591050eba1d2c08e806d2aee15f46ff8ba699bf565c66f953127922f82783c55d12621c541b7940301aa0e9cab0817d22a6566c132834309be572a300c50d0a2e11d22c5c5230a4231aa25bc0d5230a112c16f82b724a50fee0b3807101aa1574300866d096e040407d9439031e0d9c38883a709d2137c2c584290a7255ac90a834305720a2c41e84750a120fec11382d922fa13121fdc42908ea151c98e8f070b1e0fec1ee95052b5756f42b195ab22e95416adf95a12b2e121ca8255bf8ac6201440391050eba56fa90ac53905be13048b7941b242955ae15b8dc705b620d4ab2ce0908b950e6336844b2aca1a8431d9184896f157403886010cda1864004816701aa55ac0c7942906ce1c441d384e909be162c214853908ba12dc26082df068e0adc14385472b6650e42b38805100e4414880875d2b7e148c29295ecab7f37fc95e93ad2b9d56cead995bd8a46149452e55b39c3a45d2a1cc4872b2e158c66f8805100e0a6408c91050eba50e42be8cbaab2f148c2928b7e8b17162c92982b7060e0b7c34d86c6aad7004433683712b6655960be87148c031574038866728b61c5430084290a72481ca1283dd02fa4852a30c52323af29d457b9249159d18062ae80710cce516c38a83a706ce059c06a91d725a61804a309565278a494aab2d3f30c0e179c2f1917f24a5518698e844b27e64614900869b002e506c2ce8343276d18062fe86011d36546416f869b28c25592a8cc343056e3c1a8ebc55d00e2199ca2d8715074e0d9c0b380d52316112c8eb860524a60adca04821b05b5494eacd93e90ace2014403910522021d748849300a3af01c40b3855d2316112c9f9866728b6566c008871506ce035496c925305c20d0c15b82bb0d0e3d1ca8185fd09be475c9f4956d01514fa6af38eb4a6070d946584c21890a) (q (ReplayFast.packedGroup 6 0xe8a351c54b0ac62014880937b2a3d142e8b4936c8a130d84981439d9b7e2f7a196c1bd05b50a0e06a82df06760adc42195e52a863e8c47941f1a79232620b3d30502b1039e88090de811715740b3871506e647fc016832d01ce022c15b943d05b60b7c0cd90ed0dea1a6433681f10aae4e8c2718d69105e4cb4075811f005600e4963906683e313b493594510c0a107418492f9282a018414181f081cf10a431d95b90a7e481c33680e70b7257da045c32d005a05cc0bd855d02ce1c541b991ff120614242ab84e31ad220bc285839d011619b430c86f90dea18d4004944705be0aec99680d526e23c3a045c4e32bb2155c4178d69274605ec9f9808b01d6047c01c912520ce4b5c015408b89c611e4090808b1cbe456c30384312b15142e2ab882f01ea0a3490481df26d611e40ce842f0a164f2c17245099206157438a802d09da152c365856310121cac28486a30bee199c302841d282a4fac06a91072a861a1c18c86e08d470dcc33686f5288e0b7c17082bb21da514421083b72799142607a828d2412077c23c920d033a3a6c1db86f520850cb6016817302f615740b3871528b6373c35084e9126214ec333863b03420cec1a182b705764a9490a93990776142490693cd08ea03542f98fa3044a55040f7c5250a422c7a0b3c1870059039e214866d083e10749f5845a811f1064276408b88f228fc1fb84ec8097143423b402d80961574016808b06e2194c32b86630e2a150c883815f2b6e1a7c34c83f5011e02cc9e78843065a56c2047c6570cc61c5432985432b6e0dc40af91ff029a199404785570d46008ca0580cc811f1c542a195b728b613b47839154811705f4016c04b0cae196c33286630c96039c016855d011607bc047855709be1abc38a951307f2212c8b38fa3044a059c66fc54d25d6158a047c0e70aba023c0c741ef8852194c32b837328b656e429f8ed3076a0f5423095b100463634064408f8096196c33180e706ce1c4494a808f03dd24ee26082de83df152c96191b923ae0524292836522ea158c4028807220a1d7491e8dd32b3e15f474482b1071650b2047c04b252a1c441b3808b0cae196c33280e7074e023c73281ef1f46568449d408f8096194c32b865b0cca198c073802d0aba051477d9513282213b404782df0576337c8ad8fa3044a24ee0b3893b127f036ca98408faa261a1c49f8e73044a1a948ad8edb1032023a49fc1ef1f4624fa77dc4290cb614e4a12808f279e13041ed8edb288e39aa045c0e70aba063c025865b0cca039c3888efb09be138c425959b24a6022a425c4df06ce0adc1c894388117212c73293490115494e1b383a724a60adca1c5253ab36192c9298e6526923e8c0b395250ace4bae402910126f5494e067906d24a53bee388804b0cb6199433180e7252a4bac77d529586ce0e4494a4efbab363bec8eb884b22ea48f42a691bca5d7566c1b3864b2b920e9c4028807220a44043ae9109252a4bac73293491f464dec0b352eb819e41b49805295856e0c1c94a82dea58751849615133a2664db2961d1b923ae0d94955c6f110a649a63d88d10a47b1d742be809306de09948f6c3431ba543fe6e9857d068643fa8dcca59149e492452250439eba4f32425cf7b22ea212c2a693bc9ef30e048dc47538a9a0e3c3a9484b9d123bec6fd95ba81173e8c7bc4087ab3e298a025c55d011600b442594b1044a012c0be871508f219b41db85f328d1012e425808b0aba039c11381b7044a3994a58802d031e0d9c38883a723da11e433683b70be6019438d804b2556410c921841908524f5c22e80871db5410e3368e65247a4d5482151ed89be46de2748f51907a11e279fc0db23d924ee61b92491859212e2ae80e7011600b423c9243241a19b430c92eb06ce1c441d3817d1096012c26f883d1f460a34a0495a11276059c2a68563100e442479f92c3242a3d4434380db236e30ea79fd5a124d1012e9af86190012449423c83b7248613b4ac08d6907f210bc21884290a1657e479f957f0095212e016935f0aba039c921808b0cda4bac1b3861900120e9c892817d0e2211e41db83f309d20fc4a24884b26ca0aec76d825505b55126415914b2a3250e6a8d83069097544c7d1828d2812212c934c16724d215349df95bf01b62c52975c18f0e2a0dc40af86f528c5185eac48606811700b4a0a841d0bca0edc90692430cce17dc073855d27e6185c303812b2b12022c1b38711074e05f416f82db258e1a1c0d8821b2812142c276883b09821a6c9c8929907ea566c929842f08f6151c2b1880710124424395906d1df61b6488586b9159d41b6087810b02263dda285c3b71cbe0fe4836408ba82a10749218667031e142c38a837102be022ca2d855709d9142e1b78667282a490c9af8d8d076e179438a850b2b620d24975535f8a1a145c23d450b8cca490c2f28667076e4d7c28595b0a853201c2b2540b86de4fa60cd81a105b53db608d81191ed94e4600c800f01913c1e23684671e0d4bce2f9859ca12315343ad875d220a201c760c1650226159230bc1a10c2d24ee41594091ef11c7e72f83fc88b31164760461786860aec38f45cf8a42147c632423b8476185a073c55d01ce55ec97980e70cc6194c32b86650ab600b42ae8e650b9e20640ba893a8b9f0dbc3318d8d0ca6195c1db83a3279655721d1c36f1b1a) (ReplayFast.packedGroup 6 0x4176821b0dce1b940cd8dcd1b7a37141db85f30b3a171436b8dd8800301d470f8dc11b920bb410d80751b9a16942bb85d103ee390471e881d103636a48a691b523e200042e08dd08003174437386e3104647c40008dd11bda096c4104e1f85da0fa437385170dca14341da85c70fa7477c23a457785da086c03a8dcd07d24fb203ac2ed043615dc9b882ed043615dc02a8e1f0fa61cfc03a80311ca1387e70f90630b9649ea70fc2ed043615dc02a8ef9006a387c03ac1f700e9387e02a8735236a387c9408f4c9c3f0154a1684c7246d208621a86488aef0bb42bb90630be2208436b86d525d63d92410c2ed0aee418c2f892d71dd115de20585d100aa07dc2bb8e471d9e3b948f281b70362477401a881d104245341858ded00e610d40838115021e37dc9008e1e9c8f391c20580552371479637286e329c9391e20585d100aa07dc8f287d30e7e01d40188e468aef15dc36b8ece8aef07dc20585d100aa15daa16c6e51fed507637283ea8eab046c3aa54118dca50729f6d1c51b910fae2f783eaa78b169420892709d1b17ec746907aa7831cd48da9059098e1b2a9d8cef926eb103c795537188123caa9afc7851e894cc611f906300a617ac7a28f2b02360ab2996c40f1e214c1637386e5076e5272981c6e70a2e0d3428685051e123bc41db91bea60300bc0188de8a5d7171c37286e31d8d4b5e37186d11dca1304aa552d3927640b2919c44507953b1e26086a49cf710449194e698816104477842ed844a17fc17649d38d6e339217acf0d080a3782176c19b068e0d0418182250b764b3c37386e520c61674112850d0a260edc26c834706820c0c30282ed13a60bd46ee8f23080a3c2217ac9cd05de0bd473449d39b723abc2028eaa939b1adc4e942ed8a1a144c1db84d9068e0d0418189cd14161b047748ec705da39ea967c6e527d93c7e76886d71e3d4b0e77686d51ed5418e37386e503360ed42e3859c8ff7418c75387fb1d9d418e1db86e70a2e1b941a6850d0a0a066c96191bf0b3a17ac83186d51e11418e83186d51ec54b0e2e085c5254a174c36b8ec2a54b200494ac6d71ead4a363318f0ca4a73a9c916c6d51d8d485636a8f64a3f73c5477c84051b9900f602c820304e600f22f6c5e10bda08828f8c401087e16ac8f28001079500f62e9803ca0870e0c2919042a3c7147c68851d7862e51ea8bcc42922f11dd6125820b0ee946e601a82190ba248b48ee4f99868a0cfc18141fba6ea08140fd8f9888af0b34167903483af09dc0ff85d903ae115c953519185ce1eec928507b80a6080403950598bbe478a826d28d26c53ece2a590f326c53e961988333107a0c0a7cad04d1f2a3ecc0fd8fa4a09b416410782052099416682c81fd20f51d0e2a58742a2ab0db437e5067900e1d74884857d1bf2024ca41504386b2344431b880710224424398882d1ef71b4c1d24841908220b221cc68f0a5a124c2a4919b100a201c3f69109095a1bbc375832708721eb204ac2bb01293d561b6871125413c5e0d280a88c5f159c22794aa88db3c5c23685250a3e295c433886b2b7a3dec28e863b25320f6c8218a451eaa18bc2ab86b714b118be214862f08e9410e2ad862f20c93d56433886b0e72035423c8e6b0cb61a5c994912106da55a278bc46d0a4a3dec214865708ea11e4832855701aa29147648a5888db56f47bd846d1e2e179431d866c9e2f11b4292851f14ae219c43595bd1ef61474274863b240e4a641ed8f1722421a5c79b4f1788523c5c9c8871e88db3dec292851f14ae56f4433886b0a3a17ac236862f88521b8c31d86532532467c1ed93291cd60ccc19b867f23e110ae317842a9e63190434e87029e1f0e3c99f4f0786a652a277dc5490ac53b4e1ae81568e3f1c7c23c4e9b871a18da267c551099d14261ab85089d13148c7aa465d8cba4b4a1a4c3490012186419b82648bb74c742ed4e738a824f026f8c5532761215e2a78856902f0e248fd475188021d4202fc05f102d2c7e1cb93c4947f0e0c998495f871233720b3c35702cd0b060a882c091e70e3447d484b86fe37c2413c54b2322158a3c6d3c916d51be61b186ee8747148c29288ee83870d840ac415d885256e2045c08b0ca6195c3328663005a15741d180ef01d611ac239815d296208947328227257e06dc15b818703851a8e198830683871c548ff8373104e070c37c80d083870dcc01c92cf05bd05761d1808b108e11cc01680eb01de03cc32986570cb61994331855d02ba061c38a945b03860a0e05f878c83873e8c2ae91ff03861c520aec08b0746211c3328fa308e611ac01680eb01de03cc32986570cb6198c2ae81870e2a47fc1b9945b038656e429f93291da60ed4adb84e32796570c0ae41c3823e0dcc06a817b0072240cad392cf05c20a0c16f801703863cc21d1c08b005a05ec0c381210ca6195c32d86650cc6157438a83a3296208947328227036e1a8c06884290df356e429f83b52b611a8e1b98019004a459c9e5935487471574016808b030e1c541b981210ca6195c33183a3085256e499480bf076a20d40d093ca8747022c016865b0cae194c2ae81870e2a198ca2d837302e605ec32589030df2155c3518d8d07460ee44af46f9805a022c0bd86630aba061c38a945b12060dcc0b981210ca6195c32d86650c9613b43518d8d016e45541db83a3a796)))) (q (q (ReplayFast.packedGroup 6 0x16c1578e0303761e5c6f2405b8d2a0f1c00383eb0002206c7a080031c5e211c75b82011b99000e2d5805b022612243a887e50fc6000c0b4914d236a21fc8f880e30af60a54312481b8d2a0fa428b850d08ee1e5e0038001108e1e5c3e9c2171b711e5e101800683770fa428b850d037500ee3cb83c70fa61a541f58001023249743728f411c5e16ac01d88470f7e3adc8da9059098e1adc8e78f4c8f2f1a543318695000e00043cb8ecb04023b2c00382031b991f4e02d810d1c951e5e1f485170a1a1f4a2fdc38d0a4618da1e3c695009600044238eab000e08046e0404b87d2145c0254007800e0f1c77e928d0d290f1e0038e4707d6000437386e50dc6066c30c83c71df217442d085fb1036280449b8c6318b6188c60f866d127639048ef8f090f2e3aaa49dc3eb0002141437185130b8a06fc262893b1e0928061e383e908411f4e42384768f2f46d43dd92510d8241621e3c007078d0f362f08600878f0fa4786803f8cca1802003ce4707d6000437386e50336001c3cb85bb1c9a1e5c2dd80070b560f1c01f83eb0002066c3e987ff094a0f343e4873f250637223ffc6e50dc61a923e9c6e70dca141428984c51e6a36bc255893d1bd11e5e00383c7007e391c1f580010a0a144c3cb85c5098a1f4c2e887ff205e3cd23ffd29d227a28023e9cf2b1e9210fc2558c648f2f001c2d583c7007e0fac37286e30fa617442fd9227103a1294255914d253a1e5a3e9c0071c8e0fa41f580011e5610fc2108c5a800f0f1c1f586e50dc6001c79785c118d63cac2e89227094a12ac3cbc6a51e69001e1e38e4707d6000400387d31cb239843ff85af0956317449e8e690f2e3d02734c0010dce1b940cd82af0b8237a47014e618002110463284ab1eae1a543308f489cb3174471e83c7000e1f4c2e883eb205e1ffa3e9c6e50dc617143524007878e391c1f585050a26131472c819b0a1a1b9428b86e700020fac1f485c5000e137449b859d0cae11d2003c5c507d2000437385170dca14341a08347000e1ac435b89410d7231243e983049cbb477c30040078b8a0fac00086e70dc639741578649047e39847098119000d3986372926b285a1b1c75b85e926bd39767a0926b0009396625285d1244d1ffe0008f57055e383a3cbc3eb00021ffc1578dd100aa00d4938811b0f2d393621f8c5b127237a62fe859c9b5f1b8c62e868f18c500ee01d923298d7199c79e4c418f0a3d4a3ffc3eb1b52381c01a866102361ffc705469587d218021e3c6951c9a31ac72383eb0002141428984a5098a310472883c71c8531ae000843f088239541578de89883316c26e8c6724d61adc73043c78ba20f1c71e8de8878f16941f58001055e395421f83c710011a567238e4d0d2a1b9437186a51c9a0fa41f580010dce1b9419c86e3068e066c72e82df1276072c00b80450b3a36bc2108de90e9e178472c469580020ce428286e3068e144c2e085c5287a395472e84c5087e31946358695188139068da86e70dca24dc2ce85f123ce3aaa49dcc6318ba1a5461f4205840a47aa232c2011d950fae1ff8465228a0fac49d8409080a3bd249dcdc9080237021f5c3ff08ca45141f58dc5265a3bc2232c3ff08ca40b472344659c82000419c834708ca523449d8e478002119415785170a0a116a232c0010a2e1414ab2834b06721192720ce4107d60ffc0008339068e47ec969910e9c830fac1ff80011042443c816882106720d1c49d48219cd237142018dc08fd347146e4840b1e210fae41087e90eaa0fac77c8e1f8eaa066c2e388231d6e0004704820126610fae3f4841307d6418c70f86d525ad387e28683b7033614143738517069a171c8df8f3887d71b946f583eb1e1137ae36a8ece9043066c3f48dc10b8e14341db85050dce145c1a691bf1bba1d546e683ff205a13043688dd885db37546dc834b06820a2c10182ec8fd31fa44108755833616ec98242ed84ea30b203ad14b27be20f2000c2ed043601d400085f320c61d543f48821a6ea37323f4c411081a37223aacdc11df2104c77a400180ea0004176821b1b8a3c542098f1080eb00043aa80751e211e060288e7a8eab066c17688230b8a01d410d8f2b1daa15ce36b8f3480ef17c476885731e2901d600082ed0436066c03b85c510463b4478a80751de2418c2f885738daa3c8a03ac19b05da01dc2e28823000215cc78c821b1e2a01d408d81f70dce1b8c3aa84350882192412d8dfc8eab169401a8deb079515ce176821b0002066c03b85c510461b9c28b86e50a0a18642b9845b08423bc421f8a0523be19b22b9c07505da00040cd80770b8a208c08d821b1e2a3b440fb90630b961e0203bc07505da086c0cd857310421d542f990631046167c0fb811b0fd2122403b843f06164a3c77c47e9a18a1fa23aac8210c3215cc03a800105da086c0fb8ed10eaa3c526f6c03525392086410857300ea07dc6f685c11dba1d563aa92a49bdb208400082ed03363c7c411c6e70dca0edc979482180020bb410d86e70dca066c78a8f41076e17cc411457380ea0004176821b0dce1b940cd85cb20c615cc4108f151e820edc411c5c10b392086176821b000201d42e59063033615cc37386e50b9a20842e0859d076e3c6c3318f2690434a5476e45738ae61f667678ef90dae3c122b9c5730aef00d421f83cb0f861f6408d848880eb) (q (ReplayFast.packedGroup 6 0x14c420f8441900e344220fc75d22120ed42be80931bf2186422f930b087d080e0dd8531076a0ab420f820301c63444403875d221215f46fc80930c32117c21fc4e91431080e27282031431038e5188a250a72038a20fc1bb040a201c41f84eb09c60fae3478531076e0ed46888a37084217dc35b86d8879f0e0c1d243cd8642059a1e5c8a300fa270a1e3c3650eba442497d857c85db21bc242890c855b110421f8454840b1d748848dbb0956442a101c53301c506ee1b28155002e00940dd8a05040a080c44580cb013e0bf43ae8765100e21544068df9142215c41da900d087e4052101c189040508661da83bb2212442c103c6870989080e0dd8a05040614c45088563100e1d748848dfb221637e44b086190d2248f44d842058376281410185310292282c2708a110ac6201c3ae91091b7615f48858df9087a1e7425384df1411080e2a78a0b09c2080a0ddc1bb01c614cc101c54b142106ee29883b501c614cc50890670ac5038e1dc83b5279e117430c809308a901de25583ce80e716b43ba405f80a200cc4b1405bab1224ba017c6a126a9000e12682ac80030004017805b1e5500060008003221e0ce41a3841f25a5016e0178ed50ae64bac001405386ca44746fc404f84061f4a017c05b0006418c2e383b500021b9c28b834d0a1a0d042828347033600bc6e28dbd0eaa208c8df85eb1b9a36e4182803d9bba0bbc176402f80b6000c831802f0bce17cc03b402f8236016c00080031c1208fc831802f1c3e3c547688eaf0bc2084c02982ad1e3500be08d805b007a000c83185cb07d600042fb887300be0abc0278dfd1da23abc01781690daa09d479185e91e35013e2fb811b0006418c2e580011c1208fc2e383b507d61b9c28b834d0a1a14140cd91bf0bd6013c98080731dc218947534073a45a014c36a82ad1ec5017e00080031c1208fc8318f191d7617ac02982ad1ea5016e1f486e700060ed437285c71cba0fac001906300b601cc08d803d0b96000402f85e11e823adc15782012602472a02fc03d0002017c75d8ebf055e38b46f9405f823600f4001906300020fac10087851ea63d1415785e303763d8c017805e80e70fa41e68dcc80b70fac02d80731b723754101878480e717dc1f4800320c617d401e800107d6015410b80e3040a046c039802f03760abc62042058e6a46449e041bb8f0a382a071c03d00023aec75f82af0e9e37ca02dc00320c617a402d9253007a06ec02a83eb0236038c83d41bb800200c498082af1ca9038e1f5903680b7000c83185e91bba1b546de403d8c3200f2027ce031c261b546fb403d8006418c01e87550bd619b201ec00320c60f3400185c7076a1b940cd8e6b0cd900ee029811b2a39001e029951c8007066c102803b1046167c001875508ca001c1f5803d0aee3be201ec00308ca001c1f5803d1bda1f2439f8217260d00f60cd82050076208c2e287550fb100ee00182050eaa119400383eb007616840278eab007a014c711880308e23c02027c00700060fac23282050eaa00ec6f6914d103a085c3fd403b9df23adc01a85ab087e046c0dd83ca800708143aa8465000e0fac0018efd1e8200d42d2803b1d76081c2e9811b1d1900ee001819b0dca1b9c10283b700763d4c2f5859d0b8a3d5c2328efd006a001c1f58001108e0864719811b009e01cc39b914d1c32395201dc003040a1d541e3400381c608143aa83b708ca001c72383eb00021b940cd82af0b8200ec9b288230bd6000c2208e031c1637cc2d287c48007066c10285c10eaa000c02d8ef881c70814723800106960d040cd80e31dfa15ec2e0864b104608641458eab04ea30ca071c5cd040a1d541db84651c8e0fac372819b006a038c7a085c100764d9473488230b9617ac75b8f450c4b09d40b440e388ca00d4102800707d616948d587c9229a1cfc40e821901c6407c34a40e38432038c23245cd9c8e0fac0008c5b043308143aa83b708ca391c372819b042e08047a08eb7007617cc9b2420588ca001c723800307d6000477882051e2a108410c8f19055e37f4220821718b508660018ef1040a3c5400384650842391c1f58001087e316c10c8ed0840b11940018ef1006a001c1f585cd1e3216ac21f83cb0f8620a4102823f250a189478d420580063bc400385cd1e3210fc232803507d616ac1e587bf0f7616ec00086e70dca066c96c80170b3a178c2f38f231d5e08147684465800611943aa86010c4b199479345cd80061d543338f2688cb000c6e280070002066c2328dcd1ba2370415785c10d2a36a441185cd0c4a36e234ac3b7000e000437386e503360abc2e088230b3a172c2f58e0b1d7e18961018e3c8af70edc37386e503363bf478085c10bd61672232c465076e1b9c372819b1b9a37542f5859d0b8a3764368941d1bb91226221824d2509119630c83c78c9619b20ddd1d120f505a6100811500a64bda071c7811ce9016e6f59302800f000c78887551e56001c0018f110eaa3cac1db86e70a2e0d342868505033617148df804b9e721b5476a403b8dce1b8c91240079e6a1b44a0e8f388007000c01d8f2b000e085c6e4403b87d2180400186651e79000e1e3800707d6000434a803b0cc21994025843f000638ec42384651bc1012e02588471d7608046e8403b878e000401d843f0882206c7a082af1c0500ee34a80010076) (ReplayFast.packedGroup 6 0x23a40018a4302e6246c1c0835709c613a451b8a31026e270c2f094a527f117861b98317064227644a38547856e371c16d899f03620a5c4bb44a991460f2c2f0807d032a27e42c383b70b320ed427184e9146e28c4355831d026e04c409c86932072424c474908d099605b4254891b0a8e210452145e1832a27e42f0816d12360e0450888a300fa0f2c2c383b70b320ed418e85f50b96290c35386911f6a423420290928beb155c51b85eb86a65294a5545e1879606541dc83bb11d2063c09b814f1462000c521853b0dc6156c28d41958b0e005c0c3817d02ea06541e588e9123628c416284e909be284451b85d913b20e442f081cd29ce17a638881928bc323a445183cb076e0ed42f4897728be178404e82cd1fe63dbc2028ff48bd30da489781928bc323a445183b7076a25dca2f809d1ffa3dc42028ffe8bb30acc18991f88ba741441008f96832b061c0be81950795151e1a985cb0a8e0e0443283ab063a4fe43d9910502ca036406b85cd801a487ca4f45cb8dc605342a191168b8f446c0ab45af871a209a2d6c3830c6d16ae0be88e88b4b061c1e545a38a82118e06384628af7201c8848e208af305ec1e54577890a15922b9c3b9076a4e52244c3b70772155423b8059003e00940c481770af1111650a803b11a10f1e89585b0840b233401d89fe83af21ac01d88a883770e4c89b41938076290a03bc8b9013e259202cc555105d00ee0dd800300760edc1dc83bb0af615c42b5856f08023c94793851a80770ed42b8856b0ade3c34785911680070f1c0fb81bb02aa0edc001803b081e0ab4200840d1f9e3f2433286671f9a3f2c2d580591f1e010412591af0eee4a1202cc5ab0c120edc207840d08023f246e28dc303ee007c00b83ed1f3e4eac2ec80591f0601dc41287bb03b23e2a03bc3b7002e009424492851eea08fc2d1405980b2075a01dc003078e00ec03b80930afa1d9442a8df90c32442c34383c706ca14c40aa801707720ed4012930d227628c44e19425258a0342071c411282d01de03b876901c652ec1e581731236048406a8dfe81c701dc3da81bb076e038c0c9876510aa37e4222900f080a3dda0c9c0e3078e0d942ca858f0b0e16646fd82fd1eb6228c0c989c3035b06c41b78ffb2231064e0b98187123627e418e93f880ef08142bb80e2807707dc1da8567100e1d7488485771b7615f48858df9006e024c2d7861908be01dc3e48725035a02a434889b5036209344b24003878e07dc0dd83b7003e005c1da803b215642fc77a8ef303263ef402a840b216a199433390b9216e15cc2b388070eba15f40498115000609348418ead10f115ce37485870b320ed445183cb00fa1a4435390ba83270ed401d90bf076e42ac0dd8193023e3ef420594152169064e08383b500763bcc77a90bf076e42ac1e381f7037616542c785870756007c00b859920163ef402a840b216a199433390b9216e175c3048003049a420c1f680a904c6064c2d681ad1eb61dcc2b38719100e1a24a02403b83760edc1da8573007642b42d0c4131f7500ee1db83b50ae642cc29886651f76199c858811b0076024c2be875d100e16842cf88a28b4315cc1da83b721663eec3338665216200ec08f85a080770ed41db90af1dde3bc400f80172012117c221824d0076259475690808b4315cc1db83b5282a42ca2b9c1bb076a10247e281bb080e10241da8fbf0376102429883b70cca199c2b980930afa1d743b2880710aa167c23c913b023e0f2a2cfc5630a8e20ba2b9c3b51f8200a400f8017004a117c7b9811908862244510812101e603d406a890d2a6226421e3c1bb078e0ffc2c78587076e0ed42b98fbd1f8e100c2cf457387fe163c2c383b70ae6100420686071f9115ce1ff858f0b0e0edc1da8fbb080e181c7df43c783760ffc2c78587076e0ed42d083c7100e159c20784090826181c85643c783760d9429883b50eba44241e3857d1bf2024c30c845f127201b44488173030e24344f3854d0ae61ee43d885628b4306ec1b283b5128e01b44518173030e246c4fc85730f6a1d74884857d1bf218641e3809308be28921e3c1bb07fe163c2c383b7076a0f1c2bb90ab0816167e30390ca8ae7084c9fc441f856e0dbc9ac4219a26637ea101c19703321e2a0ddc2190ae6107c2cf8a31040a20fc10181bb0dd2161c1db8599076a168425584e308421a9451b903d0bee433c26586d88b43107c2cf857322d5167e101857b8ae215ac2b78f3b1e7a445a2b9c4e90375107e10185670ae6107c1da90668ae708642b988070aef1d74884857d088a37e22b9c2030a6257aa20fc2030ace08640dd8807040a10fa10cc203083e08642be84e58eba129e40385668433024c101841f094e086488583eb94f2214a10cc20307d60ed47798ef502aa1ba42c785990d1e08642a291170aae1b1c51586b721790866101841f0a620edc272882f27d6151c10c942889cb080c1da90bf0376166426e91cf0cca42f436890b4894f0ed485f83b708be198c9604465876e0ed49fe441f8376080c1f584e90dd2161c2cc83b514621a9434790ba87d70ed42b890be840706ec10184eb06ca107c23280e328860faa232c3c7083e0fac27484eb146103ce1db83b90ab603ca1f5c4e30dd2161c2cc84a50d4a20fc40383b50d1e431c2b883ea883f14c420f83c7088103ce0798476883f))) (q (q (ReplayFast.packedGroup 6 0x1dc24480f30b2a163c2c383b7002e1664324866706da4ae436483a9105e07241ca81cd0fc213b40c39503275d07262ca85870b1e19241b688210cce072495c801f105e459c10e41c980ee20842ca85870cce19241b680f30b1e0edc91493eb0dfd03365028961002e0094066920f1115000e30c8489005203cc33787110b560bb44bd854b0abe201440391012212439489d895912aa0e4415b8003287e072445c42ed891200a430c80f30cde1c442d582ed144e152c2af8805100e440488490e50df244ec4e78687136a0adc0018e3511a90bb630c80f30cde1c4424480290b56152c2af88070eba188c6fd817d11dd07260b788f681a3152c9df4077830e20842b9871102fa005c17685870c0a07240548017004a034480a824900ee21e22b9c2ed076e0ed42108605002e161c0e480a9091200a4ab6854b0fc50bb60c383b701e611e406a83b908ea156c244802905da05f424480290ae63872417c0f30b2a161c337946f06da19223fdc11f002e00943fd8120904303cc2ca85870ce219b438886488ff7060406847c98a96148c1b187290de11efe00095828f0b0d2c3e445a1880e168221fd04704023e32079c0f302f3122401440f38c9605e421f88210ae606ac3258179087e03cc3c287fb104215cc4f388cd0a960f942b283230f7d20860b6843f0a96192c2b3865b100a440441047fb91221fec4444785887e05e43258784904b0e3c48440f382f22094079865b087e152c32590f310434dec479870a887f2084079882102f2192c21f890d071e209c412c17b0ae510fe21f865b0c9614842409321104d10fe0bc864b0cb610fc486882511f510fe0bc864b071e209c290851f087d2086325882102f2224432d887d104b0e342908826904305e4242865b1322208414f89e6904312140bc865b1322192c2a5838d0e16217c3b78ed705da05bc325848502f2196c4c8838d0ae6209a40ec927090a121c502481b86ce4ae23c2c175030e05f43c247fb8a4206aa201cfc508063f3a0bcc3b9076a064c0bc845b2a8e1fea401c0d524cd1fee28e87fb0c9600ec32d85af117d1fee325865b0b5e268a0bcc7fb02f218fc30c81930c96200c3a8881b10be1dbc40e891f11523b5c32d89a2903b206c42f876f10b6442429186f106c623dc43c8ed70cb6253a40dc54b0c964dec385838d0cb623ea401c8ef117222c429183632a124dea3fdc0f30326186431f81790ff605bc40d880312f622a415289fe9007148c40186f09037064c30c863f02f21fec0b788492202192c2a5870b07060e3432d898a90070d641b1895c8ff7192c47788b90a96148c1b1865b0de222fc424838d268d05e631f81930aba1fec001864b12f6152c29293bf104e22a41c1817913fd1fee29281930c961fec66f891e8ff7157400147e5823e00e236ac6d50fca43a4369909c8fcb1b4436b90a88dab429c87886d521cd100e2018fdc8fc7248c49c84f312951f6604981208fa71ae44e647c980020982312d3a9274d12e61dc83b5077612e431247c5904247ea3e1c361049a05623dfce95100d1e5e000834b067209823c2c5730a960f942b28323071e201c43788b11d2a24323c0c3b7077613623bbd3b928fd1dd645f803b13451d8e292851f11b51d562058fbc8e9f1f74405473f889e0e922bcc579116117d6889898a8b9b4c5440345cb8c764dba2d5c5230a42289a2bcc03b123d15ce292852111a912c692683a8879714ac3499114840f0ddc31e86fc832b0ddc9934029805205ec103802906f20f2c95081948797081c1e5871113f10f2e1e582070052172c1c185f4832b4dbc31e84b08053081c01481938a7e15ca014c8e9032627e41ab8195002e00a4012801f144214bc0ab875d0f6a15e4a5589c28af3081c2bc8695146115e64748195032627e41ab80170052009400f8a210a5e055c3ae87b50ebe1fbc3ad91010af228441df84b5095e13d41c18f7b26c515e60ca819313f20d5c0ab875d0f6a11944a38321079d12c61bc8543002e0094066815e865351fc3f884b0840f0ca45218579040d168e2e6908b1f610ca6194873e88c70ee41da863f0b450ca62d589f9148606541dc83b5000623a4194851d0a5a289431f846286530c743488359227644e442a83291d411cfe521874f0e7d1d461dc83b50a8202f422e474f82f6081a39fc977114616ac15289f88b57064c2d547358b0e166435386ab0bd314ec2d2c7110c7a4e020c9c19314860db42d285e90e2218f437e93810a7654322f4c9770bd2267c115819314860db42d289c306ba05243888f55075228941bd83911bf61d8c4ec41938dd2064a2f4c19306da17a4a3745a5858a1692370c7110fc117ae88693f88bc3150405e815e8a8f0e0c2f544a986f2057a1d5c36726a9081e00188e8832b1784508819513f212a40bd88e90006290c1ab817312360edc1da83bb0a8e4fe42e683ab0f6e1474295872b1462081c3704547863a0c5c19089c313b2251c1b985468e4b192c38cc0d50d624eba1d5c5e1142206544fc84a902f623a40018a4302e6246c1c08357076e0ed41dd93f902ce1edc39583ab146214ec26286870dc217367d6840b082242221d5c4a902e6246c0ca89f902f623a41ab93f90f66441401b838110ca0eac09785531bfe058c02b807b0b991a561da83bb0d42189629d84c48bc306544fc84a902f6) (ReplayFast.packedGroup 6 0x1369b5882a806709346f7400b80163bb401992cf1ed61b4c1dd8f6680673bb400086e506721b8c1a38f4f0dae4b0c7b386c90b020ee2005cde100163d3c026819d00be3c9c41180011d463bb401986d71ece170c78684110b7a3d7c73e805100e5002e02f8f2700160d041a3830c80bf000c026819d1dda000475186e706961b9419c834700be3d3c2f3859d0b6e16e42da939d1ece0bd47af8261059e092c646405f9dda00047518de1041e00cc20585a71cfa017c39b877b076e06ba026c341068e0c0a005c341068e002c181800b1dda00047518de1041e00cc37386e50a1a0d0403081e100ca07ac0f38e3b02d63c9c1fa804d1e9e102c2e88c3107de2e72026ceed00023a8c6f0820f06720d1c2db85b9273a3d9c17a82cf187d002e77680011d46378410786e70dca1434289800b00ca3c9c73e804d1ed6136417884cb189235440f282f508160fd42dc8f4e809b1b94a10400b809a3dac00594111e4d002e7658eed00023a8c6f0820f0bbe002c3c1807880173b2c2ef804d1ed63bb40008ea31bc2083c01987c700de3d9c00587730f7601e60ec8e7c80df1b8c89a924b259e129478693c51e9d013677680011d46378410780331d96013403c877f0ef6002c7b38783061639f402f806f089e1114793444fa4960bd2222c0631c76044479e43bb80021b9419c86e3068e0b6ca3943b985b6484a1dbc0011d460b3473142518b021b1a106c341068e1ac418291b083270e041ab852521220562042c00304ca0984042916c82f3000c1cb8231056e444c8e981530692506c0159561292103ce1fb93ae81730d0c19a82da815f000c05780b88083000c2e08de28077000c02e8038805335dc69a85471b35007e15b9358802f0c941d24003803e000c35880168007010400f800307061224014803b076e0eec26f89110a3e18dc35881c881530d4c317401f83261224014803b0006007c48a8547208623fc48f869509d9007e00f804180821ce200fc58f0b321b1c0c98003091200a407983b707721f4c35b8a0b208628ec3718179113a121c2b388051be244142878dff1dae02a406a801f12de525c88989410642113a0bcc6b7091200a4001817900824eca0bcc489005214940bc419381e60edc23c80d504a23b2407983b927ee000c1c184890052064c106863684a30edc079847907724fdc232800312820a9c14d889d01ea265a106c4890052147c01d84e91221064e01d86b7122905e60bd88e281530a94001404181aa15da01dc1790006010401d83570a4a1114402881122021cc4054820d1bea52ac1cc86b125f2271a020c04102da053c001904311de1b8c29d91170ab2238c2a38695118902a6020814f0dc614ec1284041800605b40bb81930052152c3b18d11100a4404054804111c502a60b6817302ee064c014876300063444403875d100a44042a5814f007602a4a3f85791376227451d93bf053e0a9c371896f132e250495693188153152c00180f3112e02a49df829f054e25a44ca94cd127915e60b6817700521d8c00185739a2212e6402910108eb152c020419382da05dc014876300060edc1dd855909b21ac42228805220237d202cc35723ad010635b93628007064c0b98475000603cc1dc890900824fdc35b89f080830e3c0c9847501e6016401484e9008218da23ac0f308ea01640144475800612e426f89f10d6e11d44668525032605cc41286368973000c23a88cd0a4a15740c980f3076e13b40b98909071e18dc38c93e488eb05ec0c942058fde1f7a0c9c003032605b44848489005222241c7820513d613a426f89df13e2121c99f918f0acd08161c784890052147c00180f3076e4f9431b80d50d621adc23a4193800622242448029119a152c292820503261594403875d278625744029101031e1b8c2c785990ae627c425c8dbf09d2272c36389eb07324be4a3f89ac8ae7053c24480290a4a000c1db83bb09be156426c95f313d61ac4a3f8e9b0bea26b225cc489000608140c7814f0dc615cc25c84ec8ae7000c24490488327000c242819313cd11d69d789f0840b000c102444f870603cc402881122021cc486f83a5054a0a7c153835312aa26044d394cd12551116079859e87471494688844f0049075e9d98277104d0106ae287510ec500961ab83ce803f155c4cb40178aae1e02001c003030e15ca001c025000603cc2c78587076e007c00b83b9072647f489b80d5008205d40be85791bfe1ce43b486b708ea18042878557259a238c3468a3a8083000c1188393030e00941d18489005205d40be81d70082121c23284448aef03cc1db84788ae705d401283a3091200a40be857903ae0e3c3ba83b581b64f92012c003004a05f431e8f550e22081c39a8369030e4fbc1da44638176097a1dad2c907510e8e0018489005216ac23183a2865f152c2bb42eda1e6437a106d0df13b507262ab84d882d3514c40340cd909a082410681f920f102a65158dbf13a101de0a5838f065d0106af08578806b03d41464003830e03cc1da8003076e05f4a2f92c08007122401480770006061c40e400380ee163c2c388210c0e0ed400181c9216e00d405480410b660edc86680771fa6101402a8e4f019a1fec808403581e6000c0e490dd076e43342eb83b5216e208403b821b210a3f4c13a8405006a26340b480cd051a047c80841c99042)) (q (ReplayFast.packedGroup 6 0x1dee452869111011dce1ca836d22491d8e10581f91f4d01a61b48015033e066c01180691b191cde0ce81a121e91c4e187868d28f912263ae910909111bce0bb817f1159174648e839b1341145630294b0868b16440ce859b0d8e0c22154c9510d2225e212dc19d033e52c4330828a837f0a8c0ce819f054e0a744ad894d07261d1a08ac1b3043903ee0ed917e80e341b47b68f85022a3f9a02ec6b9159900b6135839f047e00b41a487370726474c1188367068a506c13483a905be0b6c0d8866500ba1d8c0cd8179240a096c20d943d240a05342878515029e03ec902814f037e01c212dc41b0012376c7a58f211dce102c2e88801103e0aa20dfc50f0a2a521c26c825b1b4e06fc626425b98e606fe34c81d881f72bec58c924909b22c8a016c737072608c41b39125222203ec0df86f301f60e4c11883671db60ea412d82e10b7a1c4c08f802c8e270a3c1248288837f43f40df804500051bce07d8093072608c41b38edb0e6e44948e983a90e221c4c72d81d900fa47f4134811f018203148f48b9915f2296c34386190de503ee39b91130726444411883672232097c0de8773088a03ec97f477580fa2b8a3b9c3670462097c1c9873725b6170476d912503b247f403081ba8ec7018c03282888ea31d443b1821504263e4a3b1c75120ae085c7c647518412515a39bc367068f0d1c00082da8e6b0a3c98e80f68e330adc0bc86e500021e1410f82dc8e0b006400780ca8daf21640b146d18a5e027c0b346958c8e3a42317c5290f3918ae22384fb095d185e1ab885b10be1d743b794c102b118061a194c4885708e421545f5890e159a2efc3bf0a4e12d2226c527077e11320e2c1c51e2d176e2a485768baf43ec01245c78a4a34422d9c54d1e7d16ae2a18647018e481a2d3c6471d1d167e2a5851f0e523882020c23122be0a24891804104bd024611880b101f602422cec3570b8e00922ccc61903c90ca61b986fe84b314ac09b832884ab095412c834e8b2b0b8470494448b1f08c43c991368b0f087c30886970c9115e609482e90f121d5c0a345778a3e158a286c84910a6441439781650a0b36ec3c8857c87cf154c1f344b18eb62124244c57d1bf2024c30c8e2487cf0e3c88291011bfe1c2c06a864b1c510256023845907ce170c381400380060252232c0031d99116e0018f36889f000cad844458006210a1fac0032a210fbe00194e28777000c80143b98006504a1dbc0031cd50c36001939e8617000c3fa42f58006406207bc00301ed0b4e0018f0285a3000c7b042698006176a127c00312690176001805c8493000c6f1421f800609a20f6c00326c907660018e52835f000c9e6416b80064f5a03cc003279501d6001935680e7000c8f7406f8006477a027c003233d012e0019196807f000c2ce402b800600aa01ec3670961002e1a3834100ea002c01e806f0fd200fa01ec3030f9d002e005806f007e01d402787e908e200f4209804a807b00042fb821f068e0d04182803d1b79013e75984131b71002e0378075007e17dc005800106961b941a0821f0512076402780731c3609dc75f91cf09ae05aa039c6e504e601e48e784d7035d013e358803f00ea013c005800106721b8c1a38c3b03da01cc16e8c2b0d2209220f6c03f00ea013c3718c3b0d6201bc00581ed0dae0926106857118710836291854b0c6e158c191862a83db3b3c2088dbc83b30d2c1a08289000217dc10f804f0dc60d1c182820d03b2494c2b881ed187230ec6168523279107b61398e23081a38aa037c075007e17dc0008223007e01d4027800b03da00fc03a804f0dc6318c1a083470a4601bc3588305041f4f24623406f807e01d4027854b0dc6318c2918563100a4404037834b06823a6c38294a1186107b62b88c6083cb148c955406f807e17dc03a80010446013c1a3833905b630fc0ea800b0dc61b9435385bd0696098460f803303b2145c282845b00de15c408f952518c101d601f85f70002089c0f680750a2e14341a0834703ca018423b420d841a1b5c90a420d9dca1b4477441ed807e01d43f4800b007e17dc000822710e60d2c1a086e318c615c48ff8c610a46152c2b18805298a05d45ce40758bee00041a08347044e01d20f2d2b1060e07b2039c2db2421013639894de807f013400580010dce0d2c37283390dc600fca39866704c202040f2807303aa00041a5833904c230fc60c806f081e1024106824b1d0e49d4745420d9dfa49d478c408180065624a06407383ca00046de8db500e602046ec41e5800207946de82091b690796000820b04263a0a01fc339068e4e740f29305007d07962c8861683ab00040ea8e831d3a0b4471f41d5a3860b3c1698e4280ab30045838bd329762fea026c0011d263b641048339068e3734113804d05ba3d241678c3f27620004749805f1832092c12481e4809b00041138dcd1d263b6410480551e56046c1278a81009a3adc107820d1e99013628b850d009901560008e931b9a3b641048f1505ea01540ec8ef903aa394217ac1d90f89093e20781d91df1083e3728341068e17bc18186c883cb380c91c8f4083b31b9437185c31d8d06be71584071c4d05ae75b8eaf080e3aca03cc5170a1a14142898273049d01ce0008db504963742037c7bf1e5d00ce000806f00663a5a037c24b0492381a02fc00106960ce412f92390f09) (ReplayFast.packedGroup 6 0x166c0cd86a70d22174c02d4015907e008c01c801501e224140ce819f0336031c034825e818f066c0cf84631192031c30c809304ba115498789fc818f03c4482819d1b1a01a61989322802b067400a819f0336221c3b989fd00d2163c6c6826306620dd4049828923ea23242be875b020610a423984711be22412034c8870ee627f40ce819f0c3218fc4f1852d00d2031c424910522021e448b28904818f06840cd86f10dd60d7c34382e3135501a63b989fd0a5a0d441ba86f1296e232201cc83f004f061c0be8068804720fc0ce819b037e00e4078802310460e0cac4894911e21f143f394b50f21008e0cd819f08c65624459401d802a0074013802302ce10fc2928a20807300e4063420986ae1c4a063c19d0336031c31f865b0b1d031e0cd819f28ce097c19884a88073066c1ba803906b20d4c41193e9138900e60cf819b06ea097c0638d8d037e208c01c84a9072e08249f487e88413067437940398c32067c01c838304120e9427787b5221252b48b2891c841309ac0ce819f07060e943d987b522024424385864b05160e6c2e8890b0a5a52b201cc61904d60e8416e820910b6442401c89490ba2096a16ec54b05ba05fc48b42dd833e4592104c19d033e1c2c9b1864b0d620a2c39b839b062e240201cc1a103361bb4a5686870a5a0b7401c41bf833e066c15381bf104622941ac820922ca21b20dfc19f0336118c0df835106ae363431e8240837f066c0cf846301e208244568823123a0d141c1868d122e216c3da854b26c606fc35887371201118e1ba8462841306740cd88030de60cc40ff82091b1a03343339052907f0674019895b2b122484356829b10ee253407888f5107e200c3798397062a255a379c6f327f120fe0bd883e900706740cf828b0512192c40148419bbe37fa13cc6b904f120fe1aa8357116920be15991f8887f14bc0b341f9833a066c21f81f904163e6a3bfc77f0065209618782b325c5208e1bb930e8ee71dcc410c3770c7a363240fc0db07912076045807c9003562435647fb8a5604dc18e859c8fa70d7417e4773ab1200cc356d221054e0a8c4ad450d862e24b21fdc14f0dc61dca154c3570a5e055a0c8c191135506fe1b28315074906464e2824103221fa44d2837d055106463e9824107f612941a289bf138a0644292850d068a26fc12083fb094a27140c881bf07020aa2286c6d30b5906464318357032203f4aa9884910aa441439891d7134a1f4c47e83810a9a059487b8057024a14321fdc34507f626fc82189c487f709041fd85890b361ab418e87fb063a0d5c51983830f751fee09b90308feb14ac2ce434589c20d12154c53106ae066c1d287bb00a6059c3da824d0d1a0aa23f4c31d062e26923f3c68d0ed11f16494940b12411efe881875a868b0d1412083570342066c1c187bf004a1ecc3da91010eba442499f8a3900a61eec2be911f0c321a1c04989b905c638941b78a1b014e25aa3dfc3170642562449646f38f661b3688291010f211b261ac8ea50ddd09063e288c70d921ae412046c98f8a16442cd86c8848309043e288c7062e137c47585890b36235c35287be84831f1446383170b22166c46f86cd0d761bcc12088ac8de71f1446383170b22166c36688df0d7642a41cf81610de61c523f1c73123ad1f1647587d3115a1f8c46187df11ca06740d0920b11760a7c3e247e3833a06840cd940906620b6a3efc5230bd70d6418e85eb22751f4e0ce81a10c9d1f1e8a38efa8f8b062443347bf8d1e42923ddd42707491e4e0a187e68f0b0d5c3c247919bfe4bbc9bd47858a9a14941d281670f66024c882878102c91e0e29185628f03035409040f1833a067c1cd80f08ef7152c3854747801603822cbc0e70f6512a60ce819f0e8d0f8e2a184a8872b36cc0124241828640ea019c24100660cc49f4424ba0b6092c84f424180660e54120839311f223d414a958911e1090601981870aa6052c1c8837b0b22166c0cd83e30d92062c2cb877b0f023b5c12088768f030acc3b4876f29ee217c86f89728ef7255c14c88828b2f254414c888087c700cc1c9894d12fe0e441c989850b22166c0cd86c904810dae13b82752041090635c835b0626205c120905c837f1a4447e40398d2226ca019c597007206fc1b581870ef616242cd86e30d4e0054011817d019200cc30c83e311861e0c79a81191c1d165e01c81bf06d6061c3bd800b02fa16242cd86e30d4e145c00a8023019223ac019809d0b2e383c8d083fa8ef716242cd86e30d4e066c3bd88811d3a002c0d287638a2a21c21b5c19b037e16242cd80390dc61a9c1548e9d033a3b0c0fc89210a2a002a0dfc03906724fa201cc19f034206fc1b68038837f06fc3b183672b121e441b5818b0f010dae1b395890f220dac00a80230f091e462c4859b0d4e06740cd89210552174a3c2c24d0f0a061c0644785833a066c125843f03fe3fba3c0c36b033a067c45989491286061c2988871275a1d6c882817511e2153479f87808ec7067c0d08039869e061c01c43fb87f627143498a3287f71a4434789b6837f06fc1fd45d38ec6174a078c0f105111e0e34888ea87f71e0c0cd819d019a067c7ca86610516061c1fd4783833a066c10e818710e106feac481bf033a067c49082990f031d1c4924039802a0074011814d019200e23bfc19f03420da46c69465069d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ecca6147f987061fca3fbc69304b11fce1d983af0a9e1adca26933e8fd31e7442d933e8fcf1d748ed47df82ee241a3e2c35927f11e4e0c589ee8a530eb41d9868f0a5247042d841d18d760e1c0a181d08eff15440a583b3075e1adc26687f307de0fea25ac17f0316232a1f7c3ef0fee3c3a259c4b309e212d23bac1b50c06089a3b9c07d15b1112e225837122b24b823b1c07d15f11d26a2d86a11e251d1e1188333057a0984891804500551b361cb81db292a0a2a356c6ad2186101486946ad8822102c859467faa6a367a0eac1d51601162e88291011081143619c8463a2921f4a227c52d065d0fee1d883b30f3908be0cb8243045d0fbe27884ef0d6e13321dcc06310750ede1cb938e868b18fc8a043398a420cba186c63d01164dba185c7751a590bd619d912685a31b042d6425b8aaa418200ac0150b15093e00a825a82f300540bc4085802a0212057c015015d000e00a8002849b005416841fb802a113a0fcc0150cfd07b600a83ee83b300541dc41af802a0eda0cfc0150619067600a830a8337005417a40f7802a03da0b7c015049d05ae00a81ec81e300540ec40cd802a06ba03cc01502d501d600a8078809f005403a404b802a013a01fc015009500ce00a803e805700ac00ac0150066061c06681f9135503369f4833106721dfc0ce80f1033603340fd819f0cca0a2c0b741f981e20c7c0fc40338d5a03c4019895b0546221a0fec53f294d07ee078819d033607ec078819d033607f200ac01501e105be078816f002b0a8400a416f81e2262414a801481e35624126816f0d5a03c20b7c19b00660da40cf82610c3209341fd89490e8e024c22a816f116509361268345125e20840194345849a1dcc43888f1033a0d1400a8297124a1bcc40183970a190d160cf819b06aa0d5c49084631165093612687490d5a20040bd8870849b23c43a4892f1292067445983450a62250c35689210ec60a5c1268925295a1b3442447638a6215341ac93bd02b11d2601986ad847e0052078c921125e1ab414b887101e224923a3c19f033649cc0194625a74e189486d84111fad1cfe05e8e8083fb41fc82f81fd1f711cde76b910509611c6632593468e27148c8ae8e208ddb4c2478746eb8c964fda353d10126a2375a32fc1b51cad18460ee81010519174633886110ce5166e09280570e2d164602b807b0e91163e15e93848b1301941f64499893245e225bc379096d0bfe2db85b50df5095e12b825305fd087e09282f1028d07565888e21161501be887845e80831e5c373839722be08c414486e500de16d44398339072e1b9402080930f2e457c1188289043e1864000846327a616242c586cf03aa311422a8b168b170e5c118828903ce1b8c1bb858b00ea0544a47458b86ee1b8c1cb82310692460c020458986de1c62138c31d0045097609b859c83df14840df825d03de05ec541425d837e147c292825d164205ec542425d80d209740a686e3037e09c4350817b14f6151c0708a8686970d4c1a542dd872e0b7212ac00104a914561c38792879704dc1e544a9829e4c62071c40d01c511ce1cb950a88b700047ac43ed80020fb21ddc36928dd00be1b9802e874314fc79842cb867a0b2a1a8c6331d51093e72d824e86970c3c9ea42e386e220d216ed31d07750126abf804885a30edc22d42cf86ee44ba165c34b05a109c6034825d06f24ca212ec0690a4a09c43d99105220209742928f0f164509c631d945b29862c5a12ec38109de059429280690dc622cc0df846d01aa096e07092a902a605441fc80af00560f748d94209857e1a120dfc521037e082412d84df18cd096e104825d04b509be24380a884bb01a47aa81070dc615743fc80e084b701a47aa81bf0a4a2c8c62a8f1d054a3092104c5250a3e2c84104851f00d2173c2928b21054a16ac61142418aae4ffa104c17d18a506fe35b81a102261ce20d0c5670323463c7874103a9121eca034c52300d22a2c2c58525164e05f462c8f1d054a30a205dc4dd0e8d01a6291852502f62c9a013c23129e9008e39f8562803b02fc32f4015907e009c00a883f033e066c0118d8d04c643f41a8837706ea024c0c8801d13fa00e4464401d8322024c120834501760a7c1bf829b020602fc00e80690292024c0ce819b0afa1d6c3b2885522160b2c16787a904da09bc08f901c820709044528531018f0c740b340bb8482268401cc5310afa1d9442a913a8047005441f802300720cc41bd819f0336097c04986190c7a18fc05d80c71342263c1ac852d0de2215439883a5063a4fa44bf40c7853e229444783590a5a1bc442a8731074a0c749f488808177067c0cd8463048211544d0829b00d1016e37194ee807318640cf819b0c7a18fc01c846304820d1402d89a113361154049825f06de06440b987df11f1016e31e819b033e118c14d805b00d356244a4405b86fe18f41208357029218640ce819b1bf2014c42488530e5e502c6dd819105920b343d4826d04e2414c331904e807300e44c7829f111d00e600485910b1206740cf859b0342066c01c834f08ca0dd40c8824100b60a7c45282090606220a02dc9a110f6027c22a4039801600e443d82a70a2a249201cc29f05361d8a011c015107e008c31e8093131218644fe8455119202ec443829d00b5008e41f819f0336097c41f837713fa0dbc4d58589033a) (q (ReplayFast.packedGroup 6 0x44043c8870903b61ae45654455879a2af43ef8af708a62b5c52c838f06ee4d0c31e912315ea024c29280c6879b1f7c57b8a5908a62b5c1b983cd15360a84543845515d24a84994870f0d321a7c57a80f10a4a1b349e48aca88ab37ec05387710eb6522456543cd8fbe2bdc1b9845315ae29641c78455150e4d0c31e912315ea024c29283cc8fbf29642298ad706ae154c1c78803153608c43ef8abd296a1c2c325881322621dac1988025298a1eca409c38f0ed21ed46ff83a501aa0c3c14783971595200e52c845315ae0d5c1c7814b05421dfc543910522021e440ed8acb22d23df46fc82450f511f7e1ab8553071e0dbc22a9131150e216c3da8709074a1ac418a92dd1595114e52c845315ee1eae1b68dca88a70e4c44c8365290e2a6c2298abd0efe44147f48133a8ba04cc6ff477f8a621d6c42487c31bf1114e3bf83670726114c402880723da53123c9c523072608c4a6294768eff062c57a445586de08c4a6781b122322b2c72b80930c32115457b864715d21dc40168ad68ee314bc1c7843f1b6257ba124c3750362395c118902522320b8416d833b05720aec2de9323049209a2375c33d287d175e0c28af4826702543488057223e03f4429812502661cbc0a3857d24b61d5a258c85b1bae1ac423e44538a6234421d9c71110350ec63ad8805109215f497d8564875f2044398805884b3138c8164095812a0964292814907660ec42a592b484b309641d789f708a6154c48c81731b5612c445044fd8126526a229c259075e27dc04a8453128a0c8427e87b3004913f612c83af13ee0e0c04a814907660ec488087ad267e14ac51a84df145d114e12c83af13ee025422989d70bae267437588a102e6246427e852b0a6214bc5178a41144600bc37189c101c2151c51a44fd812a09641d789f7070605241d983b10f5613f442f87711bcd1bae12c83af0fbd175e12c845313ae0ebc4fb809506ae0e5c0ed86eb114201f44e085d7063a24649a092b70c9643aa375c2590bae05cc48c45d783b609641d789f7012a0d5c6e386f3056e1e4a229c259075e27dc04a83170d72175c9b143af830e0964450825908a628bc1d784df14690ebe12c86eb075e05d41f789188dd709643bf83b10766096404a81490dd61eb43ad807d13820d740ac80930fa6288c9d6897509fa1dc476b834513391bae12c85530efd114e12c80950a561bac3ad947f08a51bae12c86eb0efd1fe634393548fe70d5c0a185510dad1fae21491a08fcb0acc18994ec8fbf0a7c4fb477f82ea2462229c45313811c061f8842927e91bae0a583b30762200a317c09307c50fee1bc8db70fbe0f8a1d6c6e3029a150c214851b093e0fe41f180b38166030c015432b8b6e16d425b43278a9a148c1c08ec085571a1c1d54095864e025419582ab029a05f40b689ef120e0fec290851f13ca02ec4f44327812a0cac155816d02f60c9c1d6891311360fec2908a1d1e3a0a944b643ad89be243c1fd88950efe3c741528966864f152c1d683b30a3e15dc19385ac812b0cac155809488b30fe49d7409584b228d404a825908b2096418e817d13ed11664e0807d0e01114e03e81871141025626f825902da24640be89f7145e114c04a8a4088a7154c0a583b307621f1431787b4812b0964517817d13ee05b448c8553075a05ec450807d1382138c1f18a0f012a28fc7d5829f0d621ae4036899d13ae4e4c4a2409584b201f44e0835306f2150c2a98459012a12dc2298db70dd64d023efc459096d1f2e16384d88f8f0df4011470182f622821fdc3b30762052c2a692b486570aac470825911ce0cac28f84df11b10cae19588cb04b2239c2a583b307624ad40a587c686570964473854b065622bc1fd8869054a0a7c45b931f11790fee12c88e70a960cac3e542ab8e020aac46583fb0f8f05d445743fb8e021f1c12c88e70a92052c1fd86128f9705cc45747c78e020964473852311da0aac46585211eaa234a155c701098e0aaa3c9c31d13811dfe12c877f145e149c511477f8a3e148450b470182fa1fe40b6877f120d0c9e19388070da65632195c3b30762052c95a432787660ec42b1832b100a0c9c3d645298a461f1c89d44b5896a45e2195c3b30762008c19592b4896b126c0cd44b1853e2672257c3790a8602541f143fb87660ec42a787ac84b30fec12c84b487f7052412c84af03160fec3ef83af07dd12be27082590f250fee270825913de0ecc1d783b10a9e1adc3e54205888e081425742ab8ff2238212cc4eb07f60aac50185330ae2139c1d98a070a5218ec38086fb26de0dcc34388cf04b226ba155c7eb07f60aac3fc84e114390aae2b884e709c213ac40985550962058415593ff0cb6040412d83fd107617bcaa586d48557041c21485330aaa1f948b892990c4a198415547e5820e1f9492c8047002201c23f2c5850b0216e42e186c70da912c60c487e487cf0f9c25847e58fe612943f247f389d6204c41047e58702062444a87f309be226a070c0e1049e03bc3f24813885214cc31d870f293656e437d8047102514a65098529140d208644a8529114d200e2a987ac87f70fec3f5c4e102ee1fe448943e187c20f7c007919287f705fc27383fb0a5e149c46c43fb8aa6052c1d983b10f5a0fec3d987eb10b6375c1d683b30ff2138440188e1095a1b4c012480389ce13843fc8a289003) (ReplayFast.packedGroup 6 0x395c708866a80070dd41188e5b0362409488c800305b5113e1c183591746319c2278805102253143988397074a516462448438e32009c0738d8110ee35d238cc0e710ce1e5c2d480e70e320a7c1538d09179230dc291854d1e3a33fc2428565100e4424aa9868727c6210a38cc5a901ce36046778bf30b6644144028d8117e6153407385231e3a54842b245a981ce05b438c931f11120a9459b8cc9115e3d0c65f422f8b5208ba444ccad16e60864444471990ce1c643cbcc83053e32b238cc797053e2d2468488af19fe18fc684854b07061c5433787190bad1e5e0a78d8119de2dcc14e836518aa152c2ad88af1aea18fc3cb87150cde19cc25d86031af612640d748afa3b6452422748ad86ba0562407c3391b3a3c744078b8e8fcf53345d1473797e61cdc76b8d750fce1da2454c6910d1e34e2436c7df17cd08be1179284838b348c65681c518a91a9632286a490cb05d45c6948718211806291839304d605d42a58565100a201c3ae910910ca0d9c4368e711ba618045db486d961a2cdc46e81f490cb148c4328e7110d922961188369114a18fc1a28261018a196c453d2411c2206ea452cb83290e3012451c52310ca218c2b248658a462c34abe886491133d0c6ba4877890a21dc65684f3043215344444877890a148c98f8bf30a9a1594402880722021d7488491db22762dcc691814d06ea439443b47678a462d24586876716b1228660584e917f90ed61c6852307691d9e3b385b2913b1d7487f489b8d72328244cc4872775129e253868da2121a3488f81b117b1225e1b184ba912b1ae44e948918d723562447d40123b5222e44580a1013e2cda445ccbf013a2e0a399c54d0e6616ca444cbf302da2dca419c65110661f5a443c6e52305220e0d890fc905304ac015422f90521f5a04ac095045d166e04a859a8b2302542c84505812a1412440c0952329003604a800c8e2f025438b47d7812a1f5a43fc09524f115fe04a857e8e3b025438e487d87020dfc5e4487b853e33fa43cce2526a645c239ac39b029e18fc1b782311cb64b6c76d8797018a03c48e9873490ef114c6a44873877a12b2438c63f209521be325934090db44ec649486b890a3d0c6ce46778a4a2e3a30ec3971a9107d604a8363071e148c2b283e5100a201c88091091bae1be437886770baa16a430e81f490d3064c08581190791219e152954e90cb44ec5ac4863a262201a42cc29d17452136a448804908744ec66b48418d722f9a41fcbb705322f223a3c0a720351c2e0b587468767150c2d240e78766039c538854b0e1520063da80588e1705dc57a43b387662bd4073817714e11a56394913a87670ecc073816d14e112ee98691470aed031e04980c687671a541d9871115ae12ec23685628977039c53888051022440439890df26c6530c56586b11cce2af21f9c63d0ab61b8c0a791210a7e526c21495b92352170c25d80c5035e093492c83f320c91a561d9855d0d2a1c521d9c70b10022bdc1eb837701ce29c40a7863d040e0ecc55682310736208c891805b0b8a01148fa867d01e20a3a1d9c80115ee1c2c0ca853b15de0f5c5748a59076612045708669157a2086a3f88138eba201c2bb4669840e18f41088699035e09342fe866887670e344008af70e16065429d8aef0c7a11b452c8565100a201c880875d0e1251fc55e86b915960ecc56b95ef0536024c9728a8690031a548218ad68e172a6c2368a590e162ba43c9d3bd1bf51c2e34a8ad707062a6c3c98af7254218ec1b98abd10024404385864b0cdd200e2b288110e62530a3c9c0e714e2296410c8ae91e862ab434a829715ad1a56073817514e1175e402878288ab0e3c0a5910522023df43d443cd86ce0adc6e984b081cf039c556858b0eb60f3454d829715ae175c57b8f5515d237ec22a43cd879a2af40738aad0b161ecc34a94c315ad1a561e68abd01ce2ab42c5875b0d2a2bdc31e87110b4a4dbc29d8a5928fe2bba34ac3cd157a039c556858b1092447c22a43cd81ce2ab42c588050eb6154c1e68a9b052e2b5c2eb8af70dc23d545778ae91bf629640c2857715e9175e3bf8454879b039c556858b100a154c1e6934312622bd42bb8aee879b0f3457b445582fa29621e6c0e7155a162c42483cd14b23c74574852d02fa2b5c14d94ad105a485c54343cd86de039c556858b10921d6c2be8df92216024c30c8687245e0992073c5d708aa2af40738a9b06b60f340be8ad705422a1c34a8acb061e1bcc0e786b906951a560ed81cb863a1bca073c455079a2af41bc8543268618f441185a515ea12dc89180450b8a072c56b94c3299e1ecc0738aca88ab1a5454d83cd06f2154c6e58ad705420d5454392f108aa2b2a34ac6e3079a053411891130d2a2b2c9a1893115ea578c9e445d795ee175c54d8793157a0d8c1e6855302fa2b5c1508a87063a1f7c37981db15951e4e1e6855302fa2b5c1508a870fbe4bc456545d795ee200c55e835f079a0dd41188553004e2ba429685d715ae1e4c5659169061e388437893410de62bbc30c864b0a7a0984708817f0e2a19aa3c9c231071e0e5ca6794c5150e1ecc18d83a48baf1e4c2eb4803879a0dd40a68553005a2b5c3ef845315951f7e1ac8455a1ca43ec8eb445384620e5c88993231db61e5c0f4816a879b154c1c7845315ae0f3455e845515360a845438801220a))) (q (ReplayFast.packedGroup 6 0x1bea20cc1db29a10a4e0a28555240e0714896929883b30134001934303b2033c38794cb01cd07660bf80028037006c1fe400383b2063c00180e71b020a7c684931f052507660018d8101ce01340b68c1103b20a4e1528cc883b3150c1bc807d1a7a18f438194c3053e1ecc68491011046448c6eb804525be1ae4a678d62838b10a48d481d8832714841df85610e9e1122001c0e7009a07140018193052618ec29f865d054a0a9c9208c250c0a17fc0fd8c9304de32da149c0e70c3a064e0268003038a039c2d581930526063a0c9c5ab0c7614fc90383f301260a7c253819317910a4e89088230b8a0ddc31d9123008a08c40a7873507364b7c02d88930cfa03c41a8803280070714073800305260c3c44584190672201c152875d2bde2cda149c0e702da1874149852108330a9465f42938cb60a941538cbf176e309424283390792201406a9101274a226c6fa4003838a000c0738601053e129c67f81cba526452419c4003809a039c20c816d009a18f425b80e70cb619740e582a700061214243866d18ce18146c440038cb601341bb863d224602c425b88230b8a0114118816d0a9615944029105220237d414983c9298a1e4406a833b072e000c96f861103be00ac126867b0255116e86f8d168007196c001920885271f9c42041cb86ee18f48918823008a14841498c051262012c96f8d3303be0d4c0e5441986ee0a7c2d48cff0672201440891010e6237d4a618895003e335a149c51f0a4236520e2c04d01ce07145b984191aea152c14993bf19590a4e292863b0a7e10a41f9929917e60e3c9e493e5104e352406a80db0c9611ec23c8cef0a1e208c11894cf072e116c1494419838a2dcc02686e301ce12142a583390a1a4eec4028d23195a4414880837321be352415b9355287a0b6c34c824d03620f445f98ed70d4e07a467743d1856e12a49458399230a193a0e2c04d01ce1cdc31d83790b5618740b68bf3071e4ca42a192070cb6197494c80c3038a121c6b683d11af6147c9f280d5083211e20e2c79728b6012c84d81c48f2f0e3c6bd851f279218dc9f28d490d6203549d292dd03891cde02680e71aea1cdc6568339100a4414880816d17e60a646ff937b1bae33bc06a864b0d7235249d282a318a91cde1bc863d096e0ce440291052202437c6a4816d17e637fc76b937b1bae0354677864b0d624b74a4b823128d51a36060802a8c630674147444f828e487c006430f8a4a14845c142498c8618c4019404d81ce113c026824919960c3c0be8b8f0a4a4f0c0ba8c13071e4242124c04d0316113c02680e7049200b469f8231072636942a5817d02ea2e3c609852506ba53141c7909102b2201438c424984920c3e0c58da48493342c0ba8c130aa616cc8828805101d013622780e71b060a9414f82a71996342c639804d049205dc1cb81db2646304a124cd650d7205fc0bb8b8f182603de6d98058809b113c0738d83054a332c14f8d0b04620a9c639804d1aca0a0436781db299e045407b8c12809b113c6c183831b4a152c07382a718e60a7c68582a5199601345c7818f0a4a0d5c4358565100e20443ae873105fa0e946ce830f0e6a34fa026c16d004e304c6ce8249067234fc40883530099180698f818e889f039c22786010316187439b868d02fe1e5c0bb81db10b20d641528bb725e21bcc18e8c9290b332b45b98bf31ce220fea44875a8f2f05fc0bb8797054a226c59b8617176d1e5e6568d4916e62fcca208e708ecf1ae46a44737854e0a8c656468d984a0a9462a461d90ce1e5a300c44f0316113c07387370ece187415386010706039c42c868d1746185c41f83e718cd1a3634683830cb653341f38617107e2242346c68d0f6a0164a618be712a62f6242ccb23161a533c2a987df16cd18763b3873704622dcc3008bf30c3a1d6c424857d223e37e4049924f1a4518762a99101298a439430e46178a62185c6eb473781ce18043b384a70a62113c39b829f10fa2f2430b8dd7107e0f9c43d483f8a624a4c36887650da6215441647378e6e33ba3b3c17f089d18060bb844e8b5316a462a829f186d16a6153829d19dd129e5b9829f1691113e073844f094e16a4664817d171a01f4a3c8d3c8b53039c22784a70b5205f40ba854b0c021d9c08982a3277e2c345918739271a57423b3cb3702322eda2d4c5a919920a6468445a982fa16a40ba8119107d16a659b82991691129e22780e70b52129c5c6876710ca34223b3c17518223b5c03e87691a7a442488f44a78b52113c1b480e7094e00b40ba854b1146121445244a78b52113c0738175094e1d9c42c829d10d9216608c8b228ecf21645e444a782ea129c08c8b490ece036c39c86b108fa5742253c54b161a0d9425d84a7090e2282436cb4902331534291838f212215f408c810b24d9210e44a829d0d7231222d4c17d089f16a4227818e8e3304642b2444f8b52039c38c844f0cb6210c15282a7176e3324612854d0d9a1f7c650484384d636044f68cad17e6152c2918363054607d41c78c55090e044c6b681650c0a1da492f9240889f1c642d480e710860a9c2278c711822196ca668d630a7b154c3ef444f81ce210c38c85a9004e08c4153844f0a960e0c291865b299a1c5443680030a7a1594242811311221ce229ec52306ea2014403910522120594aa994ad01aa22a430c828d0a7a) (q (ReplayFast.packedGroup 6 0x202c3a589031a3a1cdc68f8ccf16a20e64945809f1d36035407f811d0d620c1c0368343057a021461e48958fa63b4c09b8d7291274c7c01888930ace201c3ae80a9112a4a4c14f8cd2912b0a7c59e4893890a121c5bc8d29063a0e8a445c0310aba063c0188903111612ce25984409117138c44586a911260c3427d90e091274c7c44586a92a7a159c402910121c242643698df49123300c5ea94bb1811222e2ae87149113121439948859ad62db468e94bb1ae121f688291011bfe49dc9bd4877890a2fe2259c75d221204ec2598a5d15e651fc560486d8d262932435ca5128fe2ad2432cad514ae016456448598aba00c40c747d58336175a3e0c15128951cee5228a6514de52ec53a45d78bae02d40154267a05a4d4c133468d958a0efc563459b87023c1a259d1d5105910561ba868d02bd0cbe7d7820120ed04268098fd5021240a2186d21b1a4e1a3c690403189be00c2161c2c30b1a07ca018c32f1e3a578c20a80311a222044398816d061a12cc20b886510b2578c68888110e622014a61858b14c912ce35c85ac861b0c340184417a9862aca20ac4df065e05b4534838f0e762ad456a8f1d15a61484442854b00621d3c34393c90aee4f948b188270c6e2b0c403880b01aa015c32586b110ca1fb43ea8aa5275e03741f483f115a212041df84b3082a105c09c859b0bf21f0239dc32f02da29a41c78f1d15a61484018874f0d321a7c9f28637104e0354358864b01e6093233ac7750499182e1c188050c16204210fca6f1c42299209dcad515b6388455a403189be21dc2ae8715065e3c7425f8155098e05b42a5886d0ac620144039105220244244358dd726f65174358864b00ae21f444491d50d5240d47f090a7024a00c410f8757243e45dc39d813b063e19d2444d2dd056e0c24253882b275d21f69e48ac320862b3a43dc64b104d21de06a832f1e3a12fc26f816d10db152c2b18805100e44148848dff10d729bc53485b114e9219e1c785ad14d1191674d8aa48c67191431980328baf175c0154859a9862a82414c5230a3e2bca3ffd5172a36127426c47e7aba64f2466e4755a196038c3aa90aa8f2f0e0c356c38d12bd100e35684028baf01cc92b44fb890e565224fc49d0d09116635885ac888f03040d98262865f111c999832f09be574c2239333065e148428f8459053e33f222cc44726660cbc6b485d72bb90cbe26f844708b20cbc1c7854b0ac64f9431b8827100a035406d86b10c964414880849f21be4ebc66e82b70d4e129c415449f9ad2175c3cb432f82da4ccc5f7832f100e1fb43ed8805220205b45f88375029a437c5ef82b726aa50f425386870ffe444c5e08e9b0d62155c27d83090a0220ac26c4459893e111c6888375100a1164882910102be37fc9bd80d50c96490a22cc0b11ad20304015845910091e5e96e93af22961e4222cd105220237fc6eb937b01aa1ac43258458893f127c22345d78462175a24fc16d1a220c3424f9043053e2f3224fc805220237d43588d6904624b7424f85d7a23216a481287e68b5306c49cd449f900a440415395d4864f212442991050f620c9a223c4df088e127c78e85210a3e34c4a9194c3053e1ecc67e910110ca4c92223c4df1e3a16a424f85d70df61e5c22393b30d0e036c3a7881fa086336a3cbccd50f2e34c2223c3830a9615dc9d985ad104e201c40580d501b61ac432587db0fda1f5466993af090a0fa41f8844719a11e5e242881e8baf16a424f82310df61e5c2a5882906b21f7c2eb84bb298a0e5c68a48299a6e0cbc40293c9298a0e5c68d479787c60304048865b0c7a208c42c84b725be127433e8611105116a678e849f02da1e5c37d85a88f2f1bec3cb93c910ca2f3a37dc3830a9621022b0c35329bd127e26f849f0a46147cae985ab1afd127e78e8867071e152c2b193e50c6e209c40580d501b61ac432587d5275e0fa41f8849f1a42347c39b8ccf1a3a1214a6783bf187a17e420a449f8a96219c2b1880722120e3c9f280db0c6e127c67686b92276351c4328d7e893f219c1c7863727ca036c2a58563100e1ac4413864b01aa4ebc1f883f907d2202c3ea87ed0fb6167c2b086fb01220f8c060849e8df733a467595290d26111e1df8417095a042422345618df615846bc8d71299e12141df841700da3162346c0b10d19219e26f816d17a2152c1ba8bf10aee1a4c2cf880717ee1f6c3f6854309f616ac5f744fb8a3e05b424284e317da057c1df80932869111e27d844690cb0dd40a68231072e221c42cc63d104612dc2e286aa908718f4891449f8056127c095833b22bd21061a98270901f0af402d47e7816200aa2b0d52319e6333c676856119d51e5e8218c0917ba1214054474f8c7a12da39bcd21252e343a37dd5230c3b4f246a646018a3e148460145a9853e2ef22b0ce21228e0cba287c6930953437c35c831325cd129e1ba935888b71a1c994429388920134001836d257251bc0738449009a0f5c14981d900060c3c1b683a906f6210c31b429388b6013400185a50a76112431e81d907ae0c3c1b680e72572539c19e839304c206c425384a9090a0a4a254cd591a661f946ca4293852657aa253cb0d169257449ee445b82ea000a224c04d0e22000a149c805100e44043ae87d308b502e605c933505c107660be8003809a000c29a93430e1e076431d85cb0526) (ReplayFast.packedGroup 6 0xc4010808d103a155c1b48175002205f419782fb0ea23e8c99d959285f7199c332948b04c60bec8fb432f9862318c1da8b9c83ff15740188021011a20742ab8175065e07fc415884700c24862197c54b00d215944039109065e4e1c61d8733174d0cbe6158733172d02362ae881d00621c44005802100e2024c0468485090e0cbc20d8665282a1794a4692311056181c33f8d290b6e1a442e9441b8aae106c7d1875110561ab48ab825709b10cbea9280691862318c78e9231071a21642a5864b255d02360108105065e07fc10a882b282a0232197c0310e220084034855d103a1ddc2a58565100e442426f86a4820b408c0878fae811b3f44087902680c71b14184402189be00840188369011a05d42ab863f2806018c3ff866520c102e695f8224811b138c0108031074e0da40be817522a6189c3ba808d0ad21ffc11291a52806078c2e4408d806215741b483a7004205f40ba91530c4e1c4440e86a90a8a1dd4481800b011a1ffc33385ff04ca09341a1849f0d62135405c8485090e222a05cc9032bd602e44039109065d02362ab8105234a02343a545c9910e05aa2b4c6670bfe0d4413244d590be1dbc3d884d52a52159a010c4df004113562d995571d3512f600781b3044e56d410e4351868608d418386c300650cbe6eb81d5013e2242010c031074e0da401084e300e2002c062832f0eea18fc92c84bd0d861b14019823506a215a413088930a0e095a25ec309060e0af40f085d6865f00c401080710126138c0ba817d0e2218fca8987370172121c3bc855710f64a1a05cc567100a201c882875d0bd902260d880b8804300c41d383690aba05f4271807100421c4419794150111032e184830704364c42044c0310e2201c425e800b0aba52e473280cb0d5202242e4432f89c6002c26a84d109ae0cbc18394b903660d0c333826090b344243ae857d265d0086271800b006205f42ae8711112a505401045ed8bda4f244568858804305f43828225004216348b3489589aa13448ad8115065d00860be83a706d252e41138e6523e6032c129802129fd172672f88950cc619940da85c8912b155c72f832f093a06ba036c26304ca06c40da834300e601b409548938cca0892445ce9b19e917b69e48b4f0afa346a042c0730109088611085ed22cd221689d8c0e865f151406591f320dd04768a0811d04c107fe197821303fd21964158fa28fff018411247e784620da499e91408eef05d4018474b8a26146a1b5c38d06d51ab68ad937f26924e249d7436b86d60f92352c6a50e662e845cb8e21174d1a9661a8c3b1c4230aa0ffc1ff1f411a360ff8fa88d0709942e0825e8c67221c319451781e206ea289c5130d060d3a196c51727ee002a069c5230a42340a036c49d0d0648ec01940498a4a1dda018c4df006215740c780d3009200c4236806d065a4f2456140498062157493180310aba063c018874b00920f5ca8980d300da0cb4346848709c65662346c74b006201b419683d72a26034c35683e50c961a9491840498aba00c40c7874b006201b419680d309c613ec02489030fce3a6c81f90bf21320bc434647d58aba498a3a5c08b00d91a366a38d45077e350a2d8c557049a06bc1fb906081a701b4018855d0b62137c0c780d30aba00c42d8818f07e61c52069c3d71ad215641b786a501a60cec3ff82db07f206f43ea45b189be00c42d8846d08b200c42ae84e300da57640c785b108da399c1c18eb50ace204439888650c6e022c81f9099217e0bc4346473786de3a12024c3df0b8601222d8c4df006215742d8818e8e6b13d42bb45b1a63e16c41ab806d0e6a0cb43a583f30e6d1d2e2ae87150a4a0e0c3a5919d0c962214af78093299522163ad91010ef51d2e1ab8737853e149439b848505fa4524af54737a3ae3382196c36f056e0e649c2832d033d1cd62d887b50eba1494af7809300da1cd431f845f09c640b473747358b6214943dc87b12bd6138ca9e45b1806215740c7874b0e6e201c884806d00621cd41f985b08d4b03e407f836f1ad200ac0de80c5239a0b6c73782bb0c8e1a923a5c0310aba1d2c0c74859960616cc59f474b806236ac4818737100a4404036829f279237d459f86b11ccd16c614f8b470b622d3239bc06d00621cdc3a5951312064484380869f0d32195c126474b8e6e00c43a591e310b121a629f81fa90b31c0432d829f168d1d2e01895eb090a478c5c0473780621cdc28f85f516f51cde01885670ac61214243854d0e6e2c1c03680312bd6121c39a829f16851cde2fa8b7887d70fac98546758a4a21a2272c5230a4a2dda259c5250a3e2dc2256c3dd018a117a248cd6b16da51fc68e406d89be01b220bc6030cd901b642c84e3006201b41f99513096601b41f986a9263e00c42ae871509220c3420b88848923157438a86a909220c7485386930d220e8c5c54491a0860a7c66d4417890e4382036c0310aba01b40c7411d808a47d2036c88b06ee18f403684e30062047456a8ad3156a2944568848109ca51fa08ec9031a22204439894c31a22204439888070eba16b43588a4d00b257bc20b80930732501c183406d89c6222c98f83770c7a00c44818557112613ec2b38805100e44043ae87ed00da22545b88b4116da2dbc86f86931d360efc5af84ad0d620e6424884d9060e0c241fb882b057e19d2036c4fb0ace)))) (q (q (ReplayFast.packedGroup 6 0x2d2a376c69106be1bb2467c1bd005511361df942f089900363c3800c919b0efc80643c787060f1c99f48cb8a4e1fa2464c7a72a6d231ea7087c488a70dbc22940178aa60e0435c83170e724d8c06a885d10c20a343d38731039e005c17b48c5864222fa461c58b0eb522fe2978383087e029404c80250b3a1ecc882910111534f9c45448bd8d32033245dc3212a7d20fe41f8dfa8fd3124c3f448b984ee1c32285c3550a1522dea6a94c2916b37eca0f933e916714bc1bf831d0a8e530c21f859d0f66029404c9105220222a2458c52f2bdd22a6a2e8dff1bae049406f86b9089d03de35c80f6914f0ddc381945b28d522969f0946a901f08c41cb880e8a0b049428248a38d220c742c348a186fa0fb244ec5232959226e5a282971665225666193ad15d9224611b802a85bb196c16e45ed86da14ec9c086ff0c6a18a434b85ed0095222e19182fc90f71a1c7364865846e1c7a0f6c1db06f21b3c1468725047207b242cc343066a0b7a428c6e302f111ce1188472908f2d3c59e94cd162d210e5498dfb14a120e69b68ace903b320c6fd8b488fff36fc9f38bbe8fe719c4336863d0e291f9e6df8b028f774f9c5a047798d6e3a6a3bbcac7054a32723a8c35506a6323a2cbc59723ad162607a865b08f249042c4828c8267447c4249105026505a60b485668e97451c98647498c06192239dc5bf0b864552392c65920e5088e0ed82228e3f0e5c8f0471b81ea4822385c1db246a1b3a09fc001027d1bf619891308daf0e0c60b46a581ea524a33fc3970cfd1a3607a865b2411005600a811f0b6d0ec61b2852107611a0619a93988cff08c49cc46399266437a313c1af0cdd17f62408485152917b60d785ec84bf148412f45f387e21442124c6391d89087e183830906860af415f81e303c205ac10f419f8b1e067a0e0c04f04920994131823500e6070401945ed8bfa19c2288d1010aae37c46eb85112875175e03a8f5c8ba7174c04f80a11651174e41c8a4a85db194c17645c9870e1fca2dec3730e91095e0008256882f18e420b4419872e10622ddc36f26b9112e1a1844a89331b9424c45b786ee210a149c0090525162638d858881f70e5c07d432f820e0cba13cc38504f1161e1ab87ba8a330e0436b45138b7a161a0bcc36f02f113ce4988b5489ab0ddc31e870288d711ac2b144bd80122a5a219c523086511ae2c5880488670d6401143ed8a4a0d5c01143d7871e0f5a176c65705d90f5e1f88557220a44040b280d52512455c325933709b10dae1b980750dfd0d062928521168907b60f682ed8096198c25b42c3860e1b1403a425f89e64db431184f710a108ee0279118843f013c13241ff8a960bb20ddc433047503160e6804507c500c62ab81ff263500867a38074801300c41b4802107260ea40188021018a002209fc231058503161b482310c7e09841a280c50cb64d6c0ce81bb0cda04040a883ec801300c4010839304620da4004813f02fa221c031811d82d604749ad413f806200842ae80090e22196c12f91fc80db0d045374009801204fc1a4402189be0082024c605044900f68848512804300c41b4806d00920ea40be833d00420f5c31e820704222e644418699035e138c235402180620da4036817d004205d495c803d0b6e1ab4100403d806201b402481b100790126010803106d201b410f83a9067a536c1b492b9076618f416083d70a961724a7394a3059e0cf475a81b304ca47d4382916706d62aac55080491495087e010803102ea152c1b4806d257217242b18805100e4404884821f1bae1ae426a40cb86ca12ea036c08b006205f40ba80210e2220a42ae86a90e760e3c2eb83f907ee0fc400588270c6e4f948ea864b0d62035491885ed0e3e146403685b71056181c2dd85d280db199c0be83a70e220da406584bd112a01b22f6c02100621c440be81750e76175c2f688650b6d17b6a5c8775044a00c4388817d02ea008439d83a706d2175c8ad85f30e360d44443824c8baf0e3c01880210e2220a441386370e4a4f9210fc21f14e917260be846c8403172483f82011f711726109868c8b6f2a2c5428a5f148e0d942b4c54d0975144e99c889c89ab162c55143bb8d8653421a0ca6528fe2912046d4d10aea0232105c217041641c2010c031068200841dd441b8c7e528a1a0c41b0042467420d803102fa00841eb842906d20ea419f8557068245ec1bd864b2a26209a24fc33d075111ae2d282071c1a11fc2db846a883700c40be81750aba0084a73833d06d2106c8a9826509c618f4a648485090e54a433f83b517f1125e338866f08f216d41f8846b87ee181a20dc02105f50d3e1c8888685f740ac08d81131f110b068a786fd0a764f1a010c03106d20084118802d05820d1431f80c504c2229c32d80208587079c17d803b069d0b060188021072608c41b4832f058205f44438063083605ac08e42c180620084197855d02fa106c08e87110cc6097e0be839304620da4196834f04be137c2a2425f82fa0da401682310726144c2ab82c70a3611ac0dd825f23ea004c34087ca84bf04042ab802d072608c41b4825f058606743f382c103be57c220dc03126b60082031c1e900c50b0e00981b305850476118836902390cbe0048627027f186409f42fb857e07a438541ff8dc614ec24b408d84920992010c4e300621c440ff84870aba) (q (ReplayFast.packedGroup 6 0x349468c8b5b0d720e5447f427f82e60d6c12e94d302f609fc6be8bf516ea352c349813705661ae416a91030f3d09fe12e817b077609fca6188b70f6a52fc6af43bb96d222dc587427f97d21f94606425d84ba34940b98bdb052e336413f8d3d104a0e5c0ed93d90d9a0eec30180f084ff1adc39c80d52926209212ec17310ae05ec3d0825d1afa33c45fa8b750aa61c2ca3f8c57087a1d6a12ec31d11b6234c13f8c0d0a56097213fc35b0aa6009447093410f660e5c32594c50de609fc91848d3863a00942a387b50eba234a46dc383161e232e5a5831d06b6040a3d0c8c5119635f46bb8b750d26435409b875f0f421fbc9bc85df18ae41ac6b748cb851e2e143fd8d9690af05cc0bd838d11960a5c6be8bf516ea1a4c295813710ae3604a3f875b11af155c43e48cb84d6232c46b8d7d1aee2dd434990d5026e1d7c3f784e30bbe35ba46bc28f170a301c6cb88c328fd232e46580991afa2dd446e88e491972e146cb88d91b3523266a5828f1ab5231667888f31a0122fe31d842c907f0a5c68048178e1a2fd2400c2a1052e30e221ec38f08791f760ed87dc887b44148808dff01aa4e94974843c8fbb0e0c97686f317722c3c60b8c06885b02bc2164781992a151c664476198860acc625470b8d2604dca3f913f26f11b7e94c92071c020a4405746db84861ea222ec3dd08b91b5e35892dc885b117c23083dd085a00aa320c125026a1642097c12f089d17e618e88d6899f1904434443d872e1c2a062c3790a864dcc062443b8c7a05cc5ed8bcb0e6e20fa21bc28f0132133c1618107086e2664673831711d510de1c08149086e230c40088b1012606b487788be886f26f4a6988be8587133c16184371a0a00bc66c443786ee18f446188b10126099421b8931035a28b44628c6c886f230c4588093087634f435b87810e710b0e26781610c7a041c25282c31332238415b88eb064230e44418e311cca08d434c808085870ddc31e8437118622c4049826506860cf411a843b05864d5221dc33d068626f44628c4306061dd40f18350886f12941c083770c7a154c46188b10126098c13290ed068608d421b843b26aa50f434c8075035e19b493585e70ae910ee25281491196234a21bc43d086e10ec85b44cf82f62d6c5a588fb02f624c45c486d716d2466435c8dd710ba450c39584cf171a18f42fc86870d3e1a6436d81af25a117e60bd863d09c62df436f85f9258a2c9236bc17b056e18f436b869f0d3209340d7866d0bfe1d8236bce310ec10266162809929a60a3c0bd86d7058a534c0b9835317d22f2c27c87b311b516a616294d302e60d4c5f48bcb181a13e43cf85a88daf3b7c1a983770c7a05840a5826d087e236c04987b304ca08a422a8801117e339a136c14b06a62da45a582b30d72154c9b1881710ba09b44644099851e1b5c04c87dc91671adc97393e690df2f2c41fc29b17491f7636b8173063a066426f852f04ba30320ccc54718210266297814905ce0d4c1bb863d02c20e042a9831d087e236c2ce85190126026405287b3025a099488282291bfe1ea402b81990e3a1d5c2a381468daf05ec47d817b0dae2d2a3b0c29b16491b5ea61858b0f650a3e14788b30dae328c0bd92ed11ee0c5c2a9886f002d1b5e459828f107e23c43b086d702e63e423b0c8f1014e1dc40538dfb0eb64414a2e8dff00ae1d7c3f787610fba44041c0852f06aa305c6eb933f0af24f6c369824509be357c22684e31aa523c647e88f506aa05ec8cc94d6907f0b14a69883f194605ec59c88f7050b0d4ca7c8017050a1bca41fc2c529a61b5c0bd8b69116e23ea386c2a117490a3e459817b25da05cc1c188f111f20a3c64a8bb925e2040c1908c26851f0e0c41f8c1684734b74a0486b103d21c34325828f047201d49aa483f82e60c8441f8bdb25e22e9247cc8f102e609ac08388f912e22ee418e88ea91f323c418e86d691e305ec59c88f116b622d615b8dc71169040e08183a491e305cc0bd8b0f16724bb418e86f303b622d61508b24916722cc64288b519ce0e0c18b88f0916b32141aa838311e63364017817b1a0a2d2c29380a70dae22d468481731796154c6fd875b0ec21d7c88291010fba1fbca2e8dff26c6015c2bc86d3048a11342718cf8916b2d2c45a8c8491e70e0c4798c84916722cc47c829719460c5c0b98971117e2ee247ac17b16d122ce47c88b3052e32541b982b711ea25c41ab852f118a230c6138159258e024c09080d501de03ac39c802b0d6e35a466448ff82e62f6a459c29711ee25c445948fd82f623ee0b98b0e8af3052c88087a91bae1acc2bc48f9852e05ec59c48f782e62ee247ac173052e2ee2479c31d11e305ec60b8b4a91df34d4a3f8d9691db05ec6fd8b748b7705ec5ba423b8b7608ea475c55306ae14bc1c1802502ce14642ce87b3014a0494882859102c923a66b4823a90030d5c0cb819913aa1e2c40046eb86861baa473c35d02b61a4ca3648e59b020f2e0ad87f1079520961508c42847708c411d406781de019a2d4c1370d26209217cc2b105f108ee2d4823a91c708cc9b442dfa58e00aa010c37306760cf416f86f5004123865e58d0519b20c74a3f911b1ef1237e17c83250a31237665780a716e9172618b85c891b74fe41d2837f1795236624987f691af0c8462148d5832e06643d448d39b4251fc69e48d1852e) (ReplayFast.packedGroup 6 0x1e54039408d810a00140b980ed011a012c2a989311afa02646c086b709263c3c42e9143099a0fa408f815b903211e426a86530cae01d204cc63d1ad2013c07783f927462064329865703f5023602580050c7a57d415b893125460ddc371834904c6099412490ed067a08cc04c84ed28a21e54232873d011a4aec0154099867a35a4a04835103d601ca042c005010a05cc02592a310dd0216042817b086e2e1407b8d5a810b012c00282c50c7a05cc39b80ed05860262002c04b0c7a0014003c8230b6e01142c44005800a05cc0764005800e012c31e80050a76135434e8687051e06546928c57063e1e843cf81af10ba19b43959290800f05ec0b98085032a34945ba8d771afa1a4c09b800701260f2c0ad8d810eb61d7c3f785df0be635ba003c04b02f606545ba8d251afa04dc349800518ae0c7c1ae863d04c6068c16b87a30e5e001a0cac005086e0266680829b18d102165fa8099180d001e0bd8289086e23bc5c240058096001c103863d0ce6180c1bb82c103324bf4019867d0cf20654280866f02e605ec12e8797000a024c0424005a9a6048423881c927b600a400290970886401212ec25d016e0b6c3e6830684bb098c13281b31c2215d204cc09917b5066631e853b051e135434e8252810b534c04240078332534c3cb804b02e605ec31e877504a60a3c0038093010b0974042843f02ce14ac6cb4085961e09b45ad4007809618f43ba82530b1a0664a69817306ee08fc37181070692098c132812103660d0c06a80ef010a459c250889305aa1bdc3fe82c703924f6c7db90a3000e41f216ac04b051e05ec34286b10e722fd458785a917b50666025863d0eea094c0cc828f8a761a5c26a4253849a06bc84d419980960ddc31e87750332047c147825305aa02dc35582bf0cf619e41808665025608941ddc1e1009d03b60768bf4860319b416dce1106110b5638185010a0e490c0d78665057e221c342830104490a3e3ba82610f9a087411381e30c0a50541a8883c8333012c3ba81730c7a0ddc132812106860cf406a830706061ac40f1873906a22fd40cc8bda851335f4692947f16e9019e6b486ad00ce013a13fc53b114d09765ba8d4b1afa534c13f8d24847302fc11c4259817e481a11cc53f240d03b61cf804b180e026421d404b847203b4025837326521a7c34c863b0d0e05ec59c814928b633147aa8caf070614ac16a8259199108e60b9804b06e603b499486990d3e1a1c31d945b1eaa09740a4823917ea35f42a9838f0a560a246c082599ad2526c0d793a3015d08e612e804b01da18eca2d8383051e0964606852b05b63e4411c42db85b60a5c5e5425984b2012c1b980ed0c760a5c99486990d3e03dc67382a101e2312c21580810cd9096602580ed0c76516c16d8259052e341212cc04b01da0b6c1b9863b28b614ac12c880085b70dcc99486990d3e18ec0788063085621a212cc2b71ad24b1c19a875b2bde024c22f825905b50cd688286eb0d4e37fc0f080d5015e495c015428f870609741b0804b06e603b499486870c76516c19a828f27b61b2c6eb800510b621843ae873123ae357c29587c2866b05246068c110a560b562a78288851f012c076863b28b60a3c6d086b7072a0c84636829725e23412147c52b0aa60e0c1b0814900960dcc07693290d0e18ec14b82891a124bc4081832118e10a26249933f0fd2216c21187ed10e656e212ec0ed1eaa16ec025837301da4ca434c869f04ba23d40bd8297161e2d2c142c0f1002d0976025817b116a234211cc4fd02cd03b60768cc1030e0a3c65740ed830e05cc07682391a962fd435c8d7702f62dd43df8dfa847303b45fa8d7702f62dd40258361071e154c17383731bf61d6c88291011bfe035412e8cf1072e08e212ed1051bfe0e3c2a9816300ae44040a5804b058a08ac3d4824f82520e3c2a98f0f0e12051c35987890ead03b60bd828f170a301c07680f7119103b6025817b051e2e140178d970a5603b41908c6925e220fa076c381143e0d541d281670b3a0e543d980a3012e1ac4882910111524b7468040358cb600d2025c18702e6012c076817b1672325465786e31772530c3c087b30f6a44143ae8dff28fe03541278cc481db32bc1478cc08097061c02588ff009634940bd8b5b01da534ca6c40ed80960974692828502f62d6c14b8cd90c760d8429d88cb0bf21bcc0f3885701d90a16692828f1a69012e0c381730096534c12e828517ea352c15991f90e150a1612e817b00960a2416a83bb29a60cd41508817050a312a19ac63b0cb603d421484df0c2211e49208eb910750b5614b804b19ce22dc5e5428991920a3c45b8c06809705cc02540ed8a7622fa025c82504ba14ec16a8cf1072e1b7c31d8857085a03b40f3828d0512195432c833500964ca236fc2d517ea1b7c12e470d81d24f4236fcd7711da1d6c880879e85ab0b5412e853b0fba18ec36f870d063a0d6c2a9802526821ecc32591051bfe035494c847924ea19b23eec31d104a05ec462828f0fba0a8463448cb83b60a049ec821d085a180c00781cc904b09741c6829717ea209414a8c570dbf18ec29d86df10af0af49a248259aee154c476875b220a44046ff88b90f431adc385479f9e1e1c2e26f8d8085ab05cc0bd8b7507062c3c465817b052e2dd212ec18704b909fe15988e684bb05ec12e94d304fe))) (q (q (ReplayFast.packedGroup 6 0x2de0be81870dc23d5422d854d0ac6201c3ae8805220202dc06981959e1e0a4a069cf0f0375021e2a68087277e320c73b8c78816f116c2a68563100e1d744029105098e00241c793c90c6e37fca2e86b100ae11f459f8ce3130604bc63c4095979a02545e4817d15fe149477d8805220208cc3ff837b07561a6423e8ff7281102560be8aff030e298c00480d1175100860468021012a06546798d0b070208cc29280d3169a3c740bd80b6832b065412781e1068208e422d41e18a3e1484278817b0006074419a955f2666078219ac239005e3382127c19507020dcc2a6856310221cc412783350466141a19ac381046615342b188070eba4ecc1c0916300ae20145a48c8306ae0fb4af782430af1093e1c0817b087106ee40e8cfe832b33bc07988051df6176c2908ced047233aa079d1011e1d02565e08bcd17920e0c11985210a3e2f1411c8bc68043023426385750a9a0084679838101e62d34292835707da158c9d99163100a201c02b875d21f257bc092803700f6209c04a857881e705ec00480b68043137c1b9854d029600841c081bb08b6158c9d99163100a201c408805722021d7407993c9032a209c12783350c7a0dcc59f86eb0b1106560dd84df08b615342b1881127920dcc07988070eba201488093b30702458c02b814b104e093c0ca833586ae43e4af787af024a00dc03d8094832b0e0426f81bb08b615342b1880710224f2431b87ed0fb620141b9814b1ad22d1c5948b3f06aa0adc01182a10f5e09143698b1504864b1c19a8b45089a138c5a140f388b60024079819488b7149428f8b46832b0e042a6814b0ac64ecc8b18805100e204402b91010eba093c0ca867506ae57bc54682430f5d06560ca8a4a83770e0426f83731ad205ec2a183e3001203cc22d82b726aa506c41a86990376147c0f0caab054a32020ddc54d0ac6209c402864b0d4e07840f1802b019a06ec0fd445b98f20a9455140f3a792097422d955e8043137c1b9854d098e261c676851f0aee0e3c9e48637104e4f948b18805100e3374358864b00ae1d7437586a700422d04079812f18f618f42c4c09904c904be1b081c3012e055c01b812e81e7002455293bf18f5008697c82b701aa0dcc0bd83e31c6a0024959869905c603cc010821b019a19aa2bacd6917822f341b984df178e0e0c28f854b279218dc4138bbf0d62192c15b83090aea05ec57f83ed06422e549aa943d258e07840f18699005603340dd80328aeb298c004952e8a0f2d24283805903624acc6724507969230dc19083ec812b183c04a44fd817e0482266c0370b2112e60a680ba89330d6425d419b978215340cd446586e64a820cdcced19e6545425d408d82e6066c046846502ea333a232c1750a962a942328ceb090a148424c80090006157c402880722021d740b6933f11162d0224cc54b154a1194675848518f64eec8b0446582ea2a940b68b410a4a1194679854b277e31ec1b782930d6e08cc10687f90f2d1196552816d168214940a786e30a964efc9e48c7b19ba44841cc82b71cce193c34f86990be211920cdc173093200240cd808d02ea348c1c6816d088512660cd808d093205d455a449982ea066c04682991915110e1ee8b50887f2d749df8c9681131f841b780888877201c2ed4437837256720cdc17303350c0635b8766833702340ba83010336149421b44398466000a21bc38d0c6e4f243588e6715850c060cd838d06020a4c1eec6b70a4a18da180c19b071a14941808e670d6218da180c54b060214949e44301a77e32620cdc17502da29442a5819b16de148424292f500120c045b9419b82da066c00483f316e61adc2fd8b7683372cbc0cd81bd16ed066e214855b071a053c291836307a22dc491580bb05862dcc0cd933f07ba216c92f942487b71a3c59043d18a9612ea180d0f327cd066e0cd942285b7121421c42d7a2121d741b2857d0de2024c30c859485ab12149dd422f8a9614942b188072212209c0a4836503ca1bbc101822e811b05cc04642d1862e344a163c0bf0c7e471c00e423986e608e2161c657085212640d7807907b65092144c1b10039097618b8638839714fc0e29328811b097404681cb04db2a841528c7705261adc2d685250a422cf42d58cd284bb023440f81cb811a072c0b6846d0b5a4f243588e67154508e63509328839702340e5823884931adc7d941cb83960a4c0b683f3068215ca0e5c16d073e4bd415281bd039631fa11cc08d04720a4c12484b9101909260b6824884730a9411c4249a0862d3211cd043190d023614f808d02da11b414b8a8f0ae60a4a0f5c5230a4a2d72046c29f011a08e41cf80090dc605b41f9863d03d6000c2a4846d06e60dfc12483570536008cafa91f7036230ba124c16d08da0b44527423982da11b414b85ad27921ac47338a9084671adc31b41eb8e6e0f420e4c2a5166906f61b9808b254102360b6829f0119068e403880c811b410c0469578832b0a9459440b795620a94643408d88da0a4c1bf86370d621b047338ace80df02fc31f806f0039021642b80ae80c3018423c4067816e3ac2025c6430d3a12da002c04b0c7a08e40024007867a5402002c187009618f4003804b000a4a8c49880851afa02346a581951a9605cc0338bf50a2a36020cac04b126235f431e837704c609940b981bd17ea14546c08d6901db) (ReplayFast.packedGroup 6 0x23406f817d030e3d54073830f0a960b5479f88890ed232fca298b8285ab2edc58682d51809037e0c3804c816f007c05b818701bd0ac69e48ca484f74f2459640df811a021c06f82b102fa00241c5854d0a4222241d58a9f14920d941d89105220205946eb877b04f61ac422a82da8757002429088890a9a137c14482191bf6204c5794341a7922b3a158c00901be05f438886e1086a033c2908889048e0ac474d93c90d620b6e23e8a90856315340538dfb200e1d6c3ae9459100e12c42bb8ac8848f3a6c9e486b108fa293a06fc17d030e002406f80ed100a201c880875d1bf6152c1c687090d621ae423e8bac81db148468840df8a423a6c9e486b108fa2c0a05bc01f030e021c076838b003e002415880df02fa566c12384a505b60d04576888d016d0d062a68f3f0ed21d741da889485b7295439984dd1841091e15880df02fa566c2a68341127e2bb41b282da81bf0e2c2a6817d0dc2240c1a0893f097a2234573857727ca458c9e4880701be091a1a0c903127e2952158c4df02fa3d54a8985570a9a15d2144ca5d0512295a156c09502c50a2644b8a48845f01e490340ed803e021c04680ec82b7291457e8b0b0a96121c1b1874b233503b60c3800901da29b45d9854b02fa4efc58440ed82fa056c26f80ec82b73d54282800914ea2eec58893c30eba1102076c38d0a963d542828e9b0b5e4f242b186b50d66192c32688070e02442422680ed045e2bf2076c3630df212ec34383ab17c902f614b8bb6803f007c043808d017a03b4156815b2086304a0adc297176e4a8c14d8ba281db007c04380bd011a2fcc0768d83071615344f6852105622dcc1b284bb016d03b61c5854d0a42000c0bd8b730ac62014403910522021d740b28dfb01aa32b40ad92a31056437c3538d48817b007c05e80871aea03b48218d9c81db0a5c65f92a30536319a00fc01f0512021c07682ad8a42141a076c01f0512021c05e80ed09be240c28340ed81da137c15642db95da12ec57342ad82f60ab414f95e2855b24fcaad428989be0a2205bc365016d0a2605e8087003e574c136c54d08d5086e045866881db05ec14940999526225c56a401f817a0234043826d2086007a033c2971765007e033955708722c4414b8bbb06de4f241d18beb0642007c5d3406786820dcc6b4821b0c7a026403380ed04c9086e26f84390c020dcc1bf82972a3e2bf41d18637104e022ca9586b10c9619c4184821b256509b604680bd010e09b45fb828902f6137c5828bef17e24c2c42787ef0d1e0d9429083eb09760ab49894289801254b2136cbef071a10e426f8bf10a960dcc29086370aee4f24358880717be1d7497c95a3067a18f42c4829282531d74884857d286637e205ec26d0512021c05e8003037a05ec16d8506817b09b4144808713da0e2c21a80bd16e614940de8d8306ca18dc41381290d6a1acc326822e825308ac1c5854d0296158c8b193c90c6e209c0f288050d6a1acc32686210f5215fc0948786817b000c05e8f1d0e7e526c65686190f92360a05cc0b90ce11656243873284db0a240438595037a09b426f95130a0f0e2c0eb426d837a0e2c0a680bb04da141c2d4c29f1051165614484df037a155c2a68e450aeb158c43e88048a0f35a42ab83710a82057c05983f90d5e03549f24289811a0a24043444d858e0a4a144c44d00062fcc14d829717460a245db444d89be1132282c5230a4a2c42226c44d0526138c163444d837a113414b84cda0862eea226c1bd17ee10e458284df06ca0f445f8443982f60d060048a7e866b149428f8b0a85b7148c33b42b182f6000a136c3710bc102de2a69163016e4f920ddc0bb069a03820c9c5572705021e0c981870042333c0468bbd0702064c083897d02f62cf42928357010e3bec9d99163100e05043ae8159099a055a043c021199e064c0bd8b3d011a2ef4083897d19ae06ec2a680870aed093e02b812e848f1d740974193804202345de8aa1032631dc1498247199e05f459e85250329091e010881f004209b20f0c5210465064e010808d177a15340c98b3d0a4a4f0c3ae88071df6335c2bb81bb89be33520c9c021054a05f466740d3830e0a4a043c525070215344028807220a1d7487b816521f21904af7403d8902064a010c0d3030e023401080d3007a148c043819b852606560c88efa810f023401080d3007a0d9c0ca817d03362ca42a685230ac6201440391051ba60adc26f8086833700f41b3819b06c615340a585230ac64efc403875d2212374c0ac86f105620adc1238aa3070e1e2a0cdc03d0a9a148c2b1817d06ce148c40288072202442437c868726aa4d3459f41958a9a065464084bb06ca05f459441958a9a0d8c25d8aab02fa4efc5a3403d830e0d9c291803d0a96298c0be93bf15fd00f65d482931df6201c0be803d15fd034e0109043130e023401080d30a9a148c2b188070eba44240ca8b4106ca0564885930b0d0e066c1b7935519ba0e1c8b1809527c9066e6768df90c32024c63d821925aa33aa0cac0d30a9a1ba42918563100e44244029101220a066c0bd81bb0d0e1be40ca8c7a837705ec1b884df26aa5554026419b8dd2066c676817b1e3a0a4c55282db19d5034e8218bc0816f02543ae88070f05025602b850502ad00860468021012a02dc0c3838f156215340be8b4d0a4a4efc1198293190d)) (q (ReplayFast.packedGroup 6 0x201c3ae8805220a0b143d5827b051a0e041ab93b321ee43e4af78f79075e015c092803700f608cc0cb428d832a32b213dc54d0a4a158c4088731100e1d744029105058a1eac263806303e20e041ab93b321ee43e4af78f79075e015c092803700f6065a122c03d166a147c1c786370dae09ea0cbc1470eae1c740cb8578807b03ec6d5803d066a09146d587ab160a0d542d6859705421ac41fa42459b5600f419a80fb025e01d66d58075048a018c2a58563100e1d746fd838304663012031c3730dc64d5434c82b7287a4acc9b3839700c61302122c3610b8e201c3ae8dfb0b2e2f8a03acdab06e612c4994869901e210ac03a854b048a0adc1cb81e908b20c12122c7ab07060fb40fd8318825f1eac2a58563100e1d746fd8bef0c7604bc121d3c917bd04be1b986e3056e0e5c9b39355256650f434c803b05a603c40f483050bc619b201ec12f05b60d5401e859716ca4bc41508b20807b04bc16d838106aa153407d82c50a3e15dc9d9802322c6201406a8057051a18dc305948916c608cc2bc95d10486091401e84e316c10b6e07d87ab09660b6a097c12f07020d84292854d058a158c9d9802322c62014403805722021d740e1824308ea15e2097c0fb025e1eac292838f0c6e4f2435892dd1a8d04be07d838f0a4a1eac2a685630c6e2014358910125ba0c0426390df025d0b6e1c7863727921ac496e8b5e825f15342928563100e1d741b0814b27ca458c02b8203025d03ee6d582db01f60ba45dd8a61030e410c5d742e981f60b6c17483411492061c8218b2e86830ba407d82db20860d942a683a3030e0d021d1c4bb15310d0625d8caa85d303ec16d951316762a7c0c38cb10a1215342b18805049f182ca448ca481f70b6c6d5824f01f62c44522818720862c1207dd51301f60f4468840fb86c2052412782db2a2636ac53a818717ee34442d683a30706201440386b105421d745d381c301f6090c5f582eb0f51093e16d9513049e0d0420e818706c6153417484bb16e10ba62a68563100e44241b186f10df22014882814b07024ecc21990f70542091406a83db0f52524c1748438883b153416d824f05110d062a6856310221cc452e818716ee0d549d982a101aa2c9ca4991d716d5093ea89854d0ac6201c884875d06c2093c3e186f0801b15342b18807100a052c8b193e504061ea402b800c849f544c1a08187083a093c6bf441d8a9a158c403875d03860d844029105058a0e049d983ed21ee090c02b9101267e15e2201c7e31021093e0c3854d0ac6201c3ae8805220244144fd838f279251746ff933f049d0d06a8982db00d24e341a043d1900e44241b186f10eba1f0a1d5c09528b90b6e083806907560f44201854d277e544c2b188052202201c1c98ff10f1a0b6c9a684388807544c1e8854d0ac6201c884806925e24f2420e82b087a336ac201849916222c2c1b183d0893336ac0688403976a2bf45dd836507a10eaea8984990a9a158c403910907560a94201844a8757544c2a68563100e44241d595750cea2cec25d8b3487570eac22544999b56152ca898563100e1d7488484f10aea4efc5888499160915d657e930b177513c66078b0b1ce22ed216bc5230a4a2cea157d10905ae1a1c15744af81321534534447d89be0132232d3bf2b9d117615b92bc88972ddc9df8cb088731a3c5b2441d993e4c2c596440387564efc37c868f16e10eae655930b165d0b665f88897175d0abe88586f915f908560de95d2841f351c28f83010ea507461c3814303a213c48b1420b828614620a9c15310c901a66d5855d08ba01a4045946e83e70a9456240698aba36ac0c7806907c60b8c15d83430676385c22e857503e6138c1fd808b08ca4dbc31a80cd055e03c48b9828b0bce082c20185cf041d07ce2ae84ed011611949b784af28a20332034c55d1b56063c22e857500d24b8422584df09d210e419d82bb03e64fcc30380f1276d07ce365855d0e2a18941d5820b042a0b6423e40698aba36ac22e85750afe4fcc73f800f00d2138c303858d2a9619642f3951710b20cec14540698aba1c5402686cb09da01a420e81f28aff157438a923e8757152c6238c630fbe313a034c04d0a9601a42b18805100e440488483ab2a1e0a946118c1b0a2a2e4a2bac397056e4b749b3920b03d24d54959943d0cf20004260c03b05a511761b88e368873130422e409981322b6a10acfb9042e4272100cdbf1ac107ce10081f30bce10e410a82171f71133e28f85db09264152265c84315a51316413863722524f92213c14b0ac620148828807071e209c31b8dff28ba080c30485d50d7a13243eb92b50106109a250c1e922fd0fd658180fb15f50f669788b1285972d7c1da8c9883bb089411381dd00760f64112802b088a0fd40ef9017059612842eb44bd815e117a258c5810b06133a24dc4291d7111f610a82131fb21b4c7ed446b8a72126c262845d9c120b82220d2cb100d05be11888830c5a05ba21cd0e921a6132c820420b8416495221bc89125fd0fae1a18437059507ee1b9863b265214fc34f869901e210ac33685ff03f50ed61b0852502ad0eae6df8a7c85b744243c686f904f50a361b9863b26521a7c34c80f108560a3433685e700e90b5629c842901de03ac057845d0055034e5f880b78a3e1de200fc01f01a602da06fc0bf10e102de05b801f010e) (ReplayFast.packedGroup 6 0x8400f84c70a4a08dc14b81d11659015e16280b7037a05ec097802f007a00841c584a5003e152426393e50ac6458c06e8805100e050c882875d01160a5c5af82cb0386028c02b408b816e06f40bd802f01162cb20dec0b7025e0b1401e801f004206f414b81d1005e0a6456141bd816e04bc162802f007a007c263802103f60744017829f152104be37080b7858a00f400f8549011a04bc05b81dd048609140de817b2a750916162803d011a007c2a4812f016e07740be824396162bf444b8b1083bb02dc0ee824702f6544a0eec1dd016e0b1401e8021048e16a472241dd830e0b1405b839f03ba0914a8940b7825e0b1401e808d0042090c05b82ab02f6561458242ab816e090c162803d011a29fa05bc2c5007a007c0468243025e00840be80b71615090e09782c5007a008412182ab02f6091c28f84b3052e2cd2155c243058a00f401082470a3e0aac14b829915a90abe06d8ec88557091c28f8243058a00f40108a99053e32aa123c2c5007a007c03a80208487061c0be820d1eaa240a106c2c503bb00f4010812f02fa24fc12341bd85b22fda006c6bd001904be29282c5007a025e00f87790041022e162803d0042007c2928075871608ca034c80522021ffa01ec097007a36ac097806902f601d457e83550116410c588408b82f600bc2cb8b0280eb00f403481bd01d2022c03a852502f604bc04b8dab03ba0864106854b055e46f2106c2a1173d07761508ba6837b01d40978357012e36ac2cb904317d5022e03a812f012e36ac26640759b56025c097803d005e137c045852500e903ee2cb8be681172edca958bad0a922282034c12f073e36ac2ae80690116018c0c7408b83ba04bc1cf81bd000603ec04b8dab0116148c1528a7481171524045856283bb04bc1cf81bd000615240ee80fb00d2025c6d58bbb15fa148c1ac80632a561f1c5d641dd825e0e7c6d59188825f025c01e8dab03ba061c0bd8baf160a14940978bf704322fbc26f8bf31df604a4403412f830e05ec5828525025d077604b8dab00d206f40ee81b901f601341068b0517ee018c2918242841b152404b8dab02fa14145888a450d6e1194155820c83bb06f404b8dab0a4a03ec026854903ba4efc2b18a7514d2201c1b38dd3056e14949df917483bb06f407d804d0a4a025c6d58bbb175e3bec1b3880708ba374a0dccafd02fa2eba04bc03d0372025c15c82bb03ba410c074802f02f60a8459341dd807a06e40bd82b903ba025c26f904316d607445c741dd812e0aec15c81b9007a05ec26f823903ba0b6c290830f03a22d8a16dc3550702153401191630b5a0a841788b18857700f40dc817b0572025c15d904316750aee3f0945b005e198c00b8b2c857306e404b85250a9a158c9d9880701aa09ee3ae820f8fb257ba04bc03d037205ec0c3809704f60adc017936709be13941078b2f16ee2dcc1b18efb100e44249b686ef0de22dbc34386190a7211ac216420f807a06e40bd818704f600bc27284df0a9a083c2b181b9056e0e5c40386811ba5083e0bd8187005e1394426820e8563137c146427b812e1a340dc42158eba085204bc03d037205ec0c380e9012e137c11b4097807a06e40c380e904f6153429281bd0ac60d840c384a5058a201440391050eba05640ab80a3012e0e3c02b41dd81d21b8c1b987e128b6373c33186670c6a1b2c19d870d03b909ee26f81fa846f2d7c0e88b7280af05940b18057024a04f43a687171392050c4f64215a20a052c0b288d5012903a615b81db05024d9ca7e802b01d208dc367420f9df6360a0fdcc9903a232b20dcc0fb007a01a40dc8063037a07640fd8efb0a46159c0e88acf09d2121c6aa41df9df607620dcc0fb037a013403481b90a461494978924916d506e607d81bd009a3bec4028069007a36ac2ae818f07260d9c8809105298a1e440ef81b883f703ec4029101037a3c3c02641bd89be00f2031c37100c6000495941b987d61a6c42c40fb807a1a8403482e51b9e0b8442c833b05760ae40dc80f10c6102665f58dbf1825022e4029101054a36fc533406386e20adc140815326ce50ac015403d807a05ec034808b00c636ac978809927922eb41528a66813300f40bd806925e2022c0318dab0a3e2ed45f283550b2d022e031803d1b5605ec0be806917e2147c978824280c700f40bd803d00c60764034808b0a46147c04c93b503f607446b0828105b90266290851f03a24bc46ab408b80c600f40ec81bd007a01a40be806303b215342b18805220a39dc978820e80c7018c04c80690116147c9788355054a165c564408b80d2018c04c854d007a158c9d980d50116201c88482a500d24bc41aa865b2462100c41c87768133018c2a6803d00d205f407d809925e200f4122817d0aba1c542a6826b0ac6201440391090cb6155ca2a861d26da21f42a684fb13c207d207dc03d00d205f410a838f04f64f92031c06300d203ec0cb854d0ac64bc440382b122120d64305952681f700f40be806301f506f61c0823280c7018c28f8521037a32f2031c03d00d2018c9d9827b81aa022e392808b0a864dbc314836a848b05f472241978a46147c66340fb9c8a0e3c0f886d70c6d018e01e817b00d205f465592f10a3e07c201ec03d032e36ac07d87ab175e0e0c19a93c904662eb40318bb6832f00f407d82450a9a14942b188110e62))))) (q (q (q (ReplayFast.packedGroup 6 0x3c1c3da875d1bf6019a092c021024a2eaa063c0850a4a04bc010838302ba2eac0d18bbb018e526a0d1c12f00422eaca5d8bb509be04a40d18bb682bb05740978383010a0d5c0068125048a137c16a83dd10ae03ea0aec0f500190216097855d031e003406a80850a9a0e040b291050f6603d47838021024a2caa05ecb6b1c422d92042c00d025e2bf407a830080af153424282ca801b04bc2ae818f017a00342a58085048e015c0ae852503860ac416cc5250f25070e1c7823309be35d20aec05716822dbc1c5852102b9015e097854b175e2f0417480570ac5057611984df16e5021609780bd0a960034178820f010a149426f828d0a4a158c402880722021d7409481c30126526c7878d82810b04bc00680bd05e2083c0108b2f16820e2c26f8b7324922d7c11984e50c76526c0ae80851c020a4414a8b1a841f2c145e08525041b0e3411981ab89be2fca05ec00d09d2091c05e800d041a0c140d582d90a42230c10742d98706021c16c8c7d090202a216cc2d9010d06ae18c82970a422cc424083c904ee06aa18cc4df05c90c16182889a841b091c09780bd00420ba40338319041a0a5c5d58bb10a961204401420d810e2ea45e1854b0902083218cc2e9160e2bf457f848100ae57aa033c12f00ce2f12123c00d09d2003401a865b08f2137c41e420d8aca201c40887310eba57bc87c8149048d02f617880bd041a0c16292838303ae15341c18087063a0fb2106c00d05e2137c172820d00420a5c2a38b2a85cb0b9404340bd825e0bc41c1800d060a137c1ee80bd17910c16097958686030a5c57f42f1801a0bae01a865b048246da174c5250a422c22172c54716910b7668e83d71a450aee097802105762c1216cc31d182d09ee1c0808e848720142bb4125852e021a006c12f00420034481812504860aec2a68563100e1d7413d42bb97a207745f84243824a0034481812f160a15342b1880504860ae62c58b40848704940068903025e2c142a68563100a44048828243071e209c32594890e3509ee13d8cab28fe322a13dcdfb076a35cc09b8d1e84871e440ed81bda1be2d7a092c00d120604942a683810ac620443988f0704850496006812f037a240c37d408f90221cc4783400d825e023c259854b0ac6201440391010eba00340e8937b071e192c092835d28fe22b404984292486526c23085991afd0496259923104662dca006d101220a12cc083802117a234845a88c8b13524dec6ff945d076a070c1b0864b024a04d42c892310456348c22a800c811f090c12283810aba0924a89808f0f663c1a047c63b22024dec325923108f2023c0ae4249870215344204245825e0cd437d4243825e06f42a682430a4a0922121c3810a9a00845ab8b2b0a3e15dc1aa860b03ae091440241bd80422c0419a8bab1a220e0c14b81bd0486209a124c56304f6201a122c08729122d3a121c2a1010e2f3c32593a5172d0746582947f17e104be0ba81d102e604bc11cc4df000507460b680210472074412282b9090a2ccc647854702ea090a122c1d10472091424282a502ea36ac14c8cea848b05d41228525047209246fd82ab8eba201c77d424982e62b4c6d5955a848b05d411c81d1004209142428b550a8e2dba0e8c17503a20aac11c81730042092415d854704850926292824919150b2e231856483a30744155c1750a920aac0ba81730472008411b82a516de148435b8e9b1b562d02155d3bb0a4a052411c817300420aac2b2880710221d7439884cb076a091c0e142aba776149455c8ab5014e4ee44584239825e08e416582d9090e0aac0ba84e90a8e329a16cc17505b214942a482390aca201c3ae880522020b2c01082db115a024c2a3949b0a52112a16dc47519150b6616581d180422cac2a381d0859705d411c854905964efc243812f054a13a45b642cb847215249dd82a50ace20148808f430f750aee2a38a92857305cc15c817515250ae60108547151d08e60ba82ab02e611b42a3823885573d0c046424786b60e0c8d183ce848b00840b9823684870084654850d191508e635b8dab0c8908de526854714a1083614b8b36825f05b409741fba23e35fa0eed47f0eba201c39a87f683a305d459741c98af62cea04bc693012d04be0e4812f03a207740ba80d1195507760e8812f02e605d456a41d1825e36ac0e882a5053e32020e8cdab025e05cc55582971531072609781c902ea2dc20e4c12f02e6072452b412f82e604bc0e8854b1042152c0ba8021156a4efc64541d1825e36ac3fd808c837b0e0c1ab8149100a201c40891010eba1cc46fa8159004a0bac36d412f82e636ac097817525ea2942097cdab02e60e7c97a9000816f36fc5af40a39b7e43ec2b04097862653a2045c1ff1a8501a6243848114d9015e403875d052e569201ec1e50c42109a006c38b22c605049f280dd001a3a6a010c2c5007a02340108069058a00f404680570042141404b405780420b1401e808d00d2015c2908525016e0084162803d011a08e4584406982f605f453f4057816e0b140178021007a007c2a4808d00d2158a010c08b00ae0b1401e8021048e148c051817b025e0a5c14c8ada825f2a7c14f8cb08147091c0458057058a00f401084e5052e0b5a045c2c502fa015c01e80210116061c16b829908d9022e0c3820c80af015c16280b7037a05ec097802f007a) (q (ReplayFast.packedGroup 6 0x54e2079c0970a42022c033803d025e29a42a68563100a44047878238812f022c033803d006204bc5f7823915a60e3c35b82330e720fbc06a80db07d249bc675408b807a00c4ae98067025e00840798097011612bc18680a1090a097c2b38d7f100e50dc1df84e31ae1022e0798021025e003401e80670062574c04b84c70a96138c2b18807100a44140b2808b17e222241518ced18a64f2421e8d468117121405087ed03da049434980d3286e0f0c1df89dd01160b9ca2e8dff01ae03642274125911204940438e1d05460e3c41380d5187a192c9d241ed97a22fb434983bf286d059655a8ad515a21a4c24080ed877e18bca1b40d38d2612540988e48812f00f401895d3025e03b42b188052202019c00180f30042059478780ed0ac62024395800317a22fc404b8bdf0d26034c5e086b720d61b7418f8b9a82cb574c0768563100e1fb4402910100063c3c5e88bed02ca2fc2079c03d0062019c006812f00422fbc56981ed01e6138c2a68d730aee201488295d3127e33ac01080c51a3e13ec1c793c907ca37fc6a2864b01aa4e9478b8c5081e715346b9857701e620120f6d54d17de347c6bc81df8a9a1a520e1d0c71c0241d20b2c6930c2903b62a4854d17e502162a6873303e900f607680850a9a148401e827b0ac500f62908067010a153401e8021151e12144448565010e201488082a71832437c64481db0d4d03b60338085007a00c40108c8f01da05762a3823881db00843a88c8f197a147c0e14085807a04bc0188bb30a42008437d8baa807b02140b28521007a019c010815d054a14842a680ed0f721ec42b2857709022aec26e8ab681db0e041aa829723ae0a840438ab314f6076c262408580ce05940978021010a530c3dc87b101d9072e2908481077e072c403855f09ee13d410241cb8fb61fb431541c3870215341384165807a137c03381c3070200f4018802102ca072c28f95e31e0e1ecc28883f104de361a0e5c02102ba05920e1c031025e019c1528a6c832315241384165854a2ae20aec3810a9a0d54138403d854a00c40108067000600f40c8808f023f151c55c408f8a423bea01ec031025e29b429085728063019c08f8003007a201404780310a9600340a68577017632aa08fc03d100a019c04780311526176c2fa8cab09d2329a01ec08f025e00c45d7838f00ce2a4c2a5910522023cfc0b28c7b01aa09041224031801a053401e80bb004204bc0068067011e152c018811f1c8a158a01ec021025e0034033808f007a00c408f85f502ba13a46b8852303bd0576010812f001a019c0478031023e000c7228efa823f00f42a58435100a201c882910102ba052c79f8dff28ba375c9bd80d501ae192c2ea8197023e12e4122411f9c8a1e74264811e832f18343288799106d0576403910917a24e1c5fb4031804204bc0068067011e00f40a6819702ba070c05d803083870de499480030bb63bec35b856707de1ce424383e901aa036c0e184e907421a5c67480f108f1070e9378cec82bb065c033815c80630de4994863b0a82053421480311ce60f4caa34197801a00840978067011e00f42a581970aee2fc427485f517d9065e047800d025e0de4994863b00ce15040a680210276000c94c85c3006104ee402910121be2f7c404872b00422f4434386b727ce1b7436c8bc1063e17dc9ec8b9a807b152c534819715b6148c3948adb0a462ad41ad84350276137c01e8002832f29a40a685cb032e15dc56a856301760bb400186b707de1ce41f494f2832f29a40aec38f100a44148808dff26f64cfc06a864b023f48c4001408f801a0534033811f011e065c0e184e902ba00842fa8c8c8387023c08f8067001a05340978021100a204439881c30176083a0cbc11f00ce0084547800d011e05340ae408f823e04bc04781ed0a9a072c0cb85628397047c047812f00ce07b41c0854d001a05341bc81ef0f664414880816501aa072c2ab82459e1e000a0f7c54d0b3600842bb8c90806310a401841eda3c62ed2047c08f023e04bc4028811220a1cc40f685b3048a410c0f74245a20a15341c0816501aa047c033800d029a0de40e58557041f000c1c0910100423c1c16d41ef900a008490e824f190d07b640887310042070ea618baa811f047c033812f14c22a642a683810aee00840478a8e823f410c152800d029a070c05d81c3023e1534033800d0006064414b82a10ac607bc0eb924907021534010816501aa151c5608ab303da021a079c0f30005075e3b7885f1e1d070e08f835500ce003401081d70386083c46b87b28387201420185110aae0eb456788290385083e2a680210aee530c55d41d7800603cc40285db0a8e2aea0e1c38103ae34444268ab0834715ec2ed411f80ce00340978021054a0534532811f14de057605d85470005047e18e83550a3e008e2a58022810b0a9453240238706008a033c17b001b04bc8c38085001a019c06a811e80cf003407a8067025e083c15d4125a792343a08fc5251c39031e5e88bf129762fda042c085025e461a042c067010a2dbc290812f160a003406a8e1c810b04bc0338b0500422d4400680d51bfe1da4884808509ca44ec5bb4085823e526a033c12f0aba063c042800d00ce035429293b280cf0214006812f01ea0494033812f03ba151c5da84df176d019e0978085018e003407a81250706) (ReplayFast.packedGroup 6 0xcf41a84043829e12d2006c02100620034097817d00ce01a4021809701a2015c045854d01a603cc0658a8e81e712149dc91da81a700c4006812f02fa019c04b80d101161534034804300ae00845958a49090a17342b2405780422cec5dd8a9f00ae325a068c12f006200340be804300ce01a40108cc3191e077c5d94043806200340218067012e034438885ed0bfa2a5c2438cb281a300c404b800d0086019c0be812f0116008426f81a101a6324a045c02117562bf45d9850d14c101a629285211665019e04b804300d2019c23e406980d204bc0188021101a201488080671e1e2eac2948bba810b51d40994069806200340be839f025e00840dc8b2b0a9a019c16b86951675019e7aa800c8063010c27480690a9a010c0068021012e019c04593bf156e00c404280d080633d540188adc81a315349df8ae481971ca488f408b80d2019c29280970086022c06880ca811701a40338525012e010c04580cb871e08cc23e408b80d2153403388990a4a025c0068043025e00841b687111eaa14ec37f8687006203cc2b18a8301962022042c52908f9019e03385230dd2025c034854d001a05f409780210ac6201c884913b0109019e04b800d02fa04bc0338a5316fe3d545bc85210115019e04b8069001a05f403380d114ba121c2b38805220a44042d98b4d21be4e345b540d1801a010c1b687111eaa14ec37f93810d2e03342ff82250a2619c2033c00d012e05f403380d114b9019e04b800d02fa008408c806705462c5a033c119090e010c29d800d06da1c4437f868702fa01a42b387ab100a2024882872b0b66019c58a4119801a1c44010836d038e05f452681a5148d03461518b26813703d4175406b8c9609a2034c04309d2025c006817d025e01a458380d114d501a6010812f001a05f404b809b00d2141408c8a75090e01aa034c00d012e05f409787111eaa033cab980692029046689d811910a501ae53a806b16210466006817d025e1414934409b96022f4c04d8a6481971cac033409b890e01ae2a593ba80870034021806b013601ac02180971532032c0978bb50232331a065c043025e01ac5da8097153215340108c91001a3d5465e8521090a1594403875d02fa1f4c59a409b82fa2cd2035c043001a01ac065817d0a9a008404d857703ba0722065c00d02fa003404b806b0a3e010c09887ab019504c60068021151e1eac49f808681a7039c59b850d197d032e2a6851f0ac6201c3ae947f149224fc594409b8a9a325c0658b2a80d700340be812f008600845d581dd15f9019e18f9544808700340be804280a303543a240438086025c006812f00420144033806b0a9a4efca898b5703be2e2a035c54d277e3d54481871106da2e041c784850e861ae495c8b6480cf0084097800d012e010c028854d157611b40338f550d2a2bca033ca5700622b9a028ca6f066a2f5c58593c30eca21544428f5517ae2c2c2868c02808700340be804300ce01ac2cf804300ce01ac28f812f013615340ee80510aed026e0ee8b1080d704bc010806b06c615a4580868f239101ae0108bdd0a9a10fa033c04300d5014649f80671009010e006817d012e010c02880d306b600347aa80cf0e22147c0f7893f0f562d142e9809a80a3010c04b80d306b6072a021c0970086034c0068f55019e1c441ff851f025e051cab88e150d26138c0ee8b0911562c342a48493099e3fac8038fed1efe4ad41e18131063e01442128880828f025c02180d3001a3d540978a452ade0f2c27180e681a700347aa871106da147c097802101a607b449f8dcb010d034e067802114ca55c45ea809b890a4052021c00d02fa010a02ac6b12741010e09780210086026c069937700aa15349df84bb16fd034e04d80430a3e025c243816901a615342ca855f100a051c3898067969a522403341478042225c21f40d3825e056c588409b808601ae04b812f004201ac1b0809b0a9a07bc25d8ac081370774532406b825e29142a682888087147c04b800d025e0084021806b1eaa022c9df81690a9a21da045cf5506da2c1c6e5816480d7147c5298a6b156e0d840454043801a0db428f8097025e1c447aa80cf03e2026c2438169040a121c28f854d0abe201c3f68805220a202c0a58169001a00840fa835b041e131c1c78dff28ba080c06b80d901a607fc0a387570e3a069c09c83c100d6010a107c55d09d90816ab888cd161107d69e492b9169d026e0068f55025e00840f6835b0136072e0f781ca83e33d54388873b07bd07be28f808b826e022a0e5c021025e00347aa81ed0e220db443684a92572293a0d2c1a5063e417a04dca452ade29b409b81ca8087026c02141ed81e6293203bc22b00ed05965a18c210e6504ee2cf8b10810b2d745268b5311822c042438084824b1f9c58640f394ca00c455c4097830e0032045c54d0882158a033cb8b0a1e2daa01ed4c50c2500c62a682d8801b003426f808a801b00f4097800d175e15340188ca90a4200846458cab0d26022c0338a93090a22248cd8c7b100a202439581f1071e13140ed8511183a0fc418f9545194d022e01e800d025e2ebc0188ca90a420a32006c08b09be025c079800d090a159c402910100ce0912006c08b00ce08e4097803d012e03cc010800d0142121412f8bf7018a159c402910100ce0e7409d93e71c0a12dc5e086670446))) (q (ReplayFast.packedGroup 6 0x10a4083800d052600c42ad808d029e0fcc31f8b77023e35fc1618eb90085068614f8107001a0a4c1c683dd03c22dba06cc07501b1066e31f82c30936010e25694230016010a06cc38d002a0364006411f834e51fa043c175006101d60b68031802a00c403a811f179a021c095c00d0a520a4a08fc00d006201d453180870526151c5e083b30bd23d5457f80c78a1a04aa03ac00d052601d4018811f0ef2149428285e91262031c580411f871a0cd411940d983420a4a03ac38d00ea00c4006829301b2003408f819f02fa066c149838d126206f40f08bd4837b1de4290854717dd047e0068f1d023e00320cdc29f17ed047e1c682930c0208ca03ac031071a0034149807514ea0366291823280eb0a4c1d98a690a8e08cc5328521266629b2018c0d9006200341498075010e047c29186ec823f0e3c1ee8b4c80eb047c03a41998c7e126a03ac00d052600c403a80870a522ac203ac0d908da01d206cc199033600340188f1d01b2075c2d940d9871612fc1194031806203640de8155038207162f4800c83830e3c26383dd00dd06f600680d905260abc149838b034311b411940d981b206620cdc19303b10666043800d033e05f414981410a8e33ac24281a08283151c55240d981b2047e2d9876f10be00349f3829281b300c4006819f02fa0a4c49880750a42047c569403180620364006838f037a0a4a06cc1990062544c03ac00d00ea0a4a018c1990336067c0c9804d038200c40be80872a460e3c06c8cfd132633b46838485064e2274aa983e50e86187c30d868b0baa20ca06cc087071e15340a580d70926068c95a93e522c618dc4138cf30c1a050435f86bd01b107060c982af0099066e0cc8193009a20a40ca41998aba066c7aa8199031d06f622d8232833306640cd41a99576151c56a419b8352240c0cd800c8353064c0ec838f03520abcaaf823283530e3caf1823281af0e3c2a6814b0a3e124c31b93e5104e4ad435f80d7032d042e0438b4d03462d1a06cc0d701b20ce44038521071e052c1a980230406042c08792a710621c7443f872d078a06a43c582c90e4106e6aa88a6882a70dbc0a982b725664d9c46741ab958219d45ae41a78eba10ea0d2cb5f0fa635120cfcf1d001906662d5800c83270024006419190d62b520b4d54d1e3a13920b2c23106d245041a4863282ab0a4c00641478a7e156c099d223038904ae46c8cfc82334e1401540fb81ea090206fc3330d4500d632d803501ea3d42063c547160901be1728b40809f08c42a685250aca04ac37e8806802f201c408801f0eba1cc4a3f85611ac100560c3800d002a013c2ae8016803f0d7440394b3102100560c380c70a9a005402783ff001a15741c780fb0e2a037c08c83dd003e0b740378d270762347a08cc0c701be021c099801481f7031c1c7854d002a013c00683ff02aa03ec10d8119028e34842bb844305ba20120a3c087002a04cc06340fb818e0e3c00a804f001a14940ee80fb023208cc2718d7a823318f429d828f09aa1a7412681af1e6503ee18e8784818f061c07d80150a4a031c0b9808702ca051c8218bdc818f03ec00a82c503ba05cc08c84df181e410c06341198a4a04645e0877917e504661ae85250706228c0c88c1280df106c03740fb830e003431e8377009e03ec0b980870506086c08c4165810e2f440a3c38d0466007a07dc04f002a14940ee817301f62f041068bf081f700340b9801503ba0d741628525063a0e0c0b381910126059426f814701f505962718c0a828f18f4131879506ee0a3c0cc8857221e51440e0412d842a1ed2095c54b0a4a577a01ec54b0a4a00f2027c00d025a08c432d803501ea4e6423c920d067620f41fc81210256013a096c18701be1574096871502e6005404385250a960e342d785630466192c403801f0cde442430c8df91a4e2f7404381338a4a141a096c0df001a18f41bb815b010e05cc00a85250a960e342b18233100a007c2c58119802a14942a58563100e1d7474d86b1279200345ea8bd1179e22c414d8093172e099419e821e81bf05cc00a810706ba14940aa81490a96158c402880710224414880875d0e6222b476994c3006e04b406f838f1bfe5174101807b1152164206fcbc103a24f9c0d540a9826e1a4c2ef401582f6005200bc65b01ea457c1cb868d0c0a1fca00ac187001a005400b85210232139200bc015030e05cc582854b001a158c40281470571005600680a9002a147400b81510c7e096200bc3810a9a00341a9831d0a8e54cc06a84fd002d00560548381002a037c0068233026639e400f867f0d1904ce2a68b5909be17cc1218b5681bf0924054c01502e6003406f8132802b003400a80a902a2056e31f9181058d0546290959b09e6240a054c00d0a8e005c31f91810899005e48184df061d00560068173002a0924054826b0462196c01a80f5273211e41cb883d0d1a07dc4748017108d02a60068173002a09241368086802b2c1c1c1904316220a0c1748b0904664f242408b030152005400f8b00828f44046d681bc81bf037c1744133870608cc2718b0c81bf037c19a41318d0e1a4c381853b16e104661418b6e81e714e421640d386862292021c55b008503461cc819e819703bc0c940ad82a2203a04bc08719b100c611f8030803f0b1400f408b815a238a034c5570f95019e1bb94da80af) (q (ReplayFast.packedGroup 6 0x2403e8a730a2a2b32021c0091a3214545ed403d853e2afa00ac16d002900c618984f8805b0024012c29f1795008e00493da804300247968ad8802b151c00a401f852e2a7200ac17d0029005e38785ca802b00240bf8bf515b20abc678400980620024010931f001200540108031005a01aa006c453069a05e2004c0150062003409580170a4a007c3d58175009600240ca8bdc803f005c018800d0046007c98f83650a4a04ac2a4800d001200c401283830cea0a9c5cb803d10b6217c3ae87b10e32056201ecdbf0ef653c45e74025915e04ac0068009006209ac5e8804f01ae121c69084e91a39008e0068009008600c40118d2703564c7c5ee4023802e149409582ab006200342db8093002e14940958159064608ca00fc0170a4a04ac00485731569005e018812b0012010c00b87ab02ea07ac0ca8b00802f0024021812b16a20e0c00b81eb0465005e021800916a20e0c095800d006208cc28e851f02a213545ab80250d0e09745a74009802a005c00f803d0062003409580090462008c4068805220201341c9804b298a0262026c12b0a5204ac011880d100a44046df88110e62530c6a6402382561524018800d0462010c02683930046148c2b18805220253146df81751605008e0068031072605d4011404d8256010c2948b7701462daa025c03105260da4431880c807b02340188397003e005c006812b04620da40ba804b0a4a2034403875d226222b404983490d060d3c01e8a750a1a30240268164809700c4006817502560e5c2948023806208c40218a5d1622531440283390bea2e1c0cc8b7e803f005c0e2802300620034095804b0a4a007a025c00d06ee04ac021863d0a8e04c42548b5e804b0ddc29d804a8047008c012404d83d2145a012c00d002e17a40068377002e14ec0188025009744841d0869701e201ba012c0250256151c095804300622dbc19c8805220236ac7878b04804b04ac0218236804700c400685250256007e40688070eba22b404985b6802f010c01880172a26007c2a58563100a201c40891010eba1cc4011835d025622b4a3f8dbf0126080400681e50ed6186401291411a8d008e02180172a26152c2b1880722122014880801f21be02f200fc043002e544c2a58563100e1d74025947f06ba00c4006806d009a0e0c0118827003e0c6c32594cd18dd01b6018800d0462010ca89854b0ac6201c1cb8369007a44c40ba8c0e809b010c00b95130a96158c403875d009651fc88481fa8097005c021951300620034095804b06a60e0c01188270636192ca66808e8097010ca89854b0ac62014018804b16e252240ba8b0a8097010c018859f16ee52240ba813a802f005c026812b0a8e00c40368525023e2034402880722021d746df88ad1a8e024c025800c80db02b40368804815b010c2ed8f5516e101b6018800d0462131c0219101016e0e4ca628175024901360958031002e131c026808c80d7010c8c3404d86da003411891210c8e4f1ca35865f24ca10643554017808600c40c9890300d601342a48563100a201c88091091b7e003403683530706008c413831b0c9602b4a668017017902b6047811f003e31ba047c0431642068c593406d806201ac0218903032601342a48563100e1d740068231100a44046df9109011e0e4c0368369017a5314898809982ea0262047c193009a010c0c881a1023e068c5bb406d832601343ae9109008600c40068369291205d403681d52262143408f8d9880d704ac2a380431206152c2b188052202201c3ae812b1b7e023c02189030a96158c0958805220200340188397046202b42db8823008a01ac3de408f811e00c400682310086240c2a58563100a0e4ca6291011b7e064c0ba812522ea14345f1408f834a0642046c0430faa00c203ac42924f9012e32391408087010c018800d0096009c03a4001829a000203ac075070604ac0b6808d2aae08ca046c00d02da023404785210c0224c45ea408f80ea0e0c119812a811b01d42a3812a80eb067c03a4001a566000438f407582da04ac046817d17de0e748c78338809700c400680270256003404785210a3e148c924804b1aae35740be8d451262151c689404b8086012c047800d0062533c15381be809700c4006817d011e05a4ae9804b00e9023e0ca812a811b0034018808786ea0534048865b04620e5c443913703d204fc0b5826080eb150c1188375029a0e5c056888700b6105407881e702020bd2021c015008605f4095816d033e12fc35b88670465010e00a807502fa1b8c0a68031001a04ac0b685a7008620140438931011e2ae2043d5e31a21010e01891052202010c8898f0f14c901d603a82c5006200341bc85430c7a1354147804b0462094ca354075802a04ac0be82c50352176c4029105220200c432d83790a8600340b6804300df18f426a8231299a51aa021c475037100c60958087018e00c42ad814f01b204bc0cd80430062023408580750086131c037410b8a1a151c67540d98062005402181410119031e0958075006203640ba8075001a00c4021808d018e042c08f85291a0d031e2638043006202341f980c700ea010c037412b802a055206cc0430062023400a8a4b023e2aaa059d0610a8210a419687c107ee146c059849d045d010e043807501b2010c018808d020e04aa0d0cd730a1a2dc2021c29f0342) (ReplayFast.packedGroup 6 0x306338866f085e1d2205ec0090312361202dc00917ea49246c040338dca1b9c0194007a51603e407f8399029e52e401582bd295e193c0038257044d001e94580ff01f252e401582bd073205cc0a7800700b60e640a7822704aa01ce38a8672800f001c0f18343269e0e64183823502ea02f413181b3036a01cc95d8032817b107c31e806f0e2a532a059c00901022dd46c08173001234945fa8009000a33c41c580b1801252146c240a9801234f45ed92491a31020e2a781490a621dfc10c9105220251746ff8dd726f61afc26487ad0106065a04cc7f10151023e004823d1145021e1c0853106ae3de428c812d0f6502060408189010e00241c18547171a228c6d2408780120e0c69e89bd1a822d6c35b854f267e0f1c42d885f0eba1dbc47f83650a620e0c1568738810300240c4800480d305fc01f4057801234b45ff88b71aa5013e0048ef6807b002401e4043801232bc7948ad8807f002400a800103b2137c271805700d200fc354908700860ef48c685b90a824964061815f0666429c0e194d30122115c6e3804e8087002426f90870d52138c021806b218e3f8420790e080870024021403f801201a402b800103b2138c26f816d002a150c1bc83e307f638149b785cb25fa4f1c330803f245202041db94d3001242648548fb902360172040d18b01020bec03740818012423c84c82fb1f72103c57140698012015c00081d909c6137c00a80690d52421c04083bd1c02021c85394d304460242043c009210e1aa400a90a7206a070c166804f809e025a040d0a700d6431c87384111fc101a602b800103b2137c00a814d0dc6150c1bc80c51c0a4dbc97e93c7019a00fc24e822714ee196c034849680af002400081d909c6137c00a8057012202043338fdf010e1aa48438fb5212a092c08d8a9c81031c5402b800103b2138c26f8015029a150c1fd808f0101024600485f91a4a0c7c62b408fa3fe023c048906909a2135c32d846907ee482492086f504120332048c0090b4617e49be806e811f00246b78cb905423182043c667065612dc9e386068103005453b8057800200540438b1f03b2015c10e8227039e179c333865d0102127438a800929a647fc0a68543096e1ff4034807d157e2b64566805d069501560048eff00a9021e00081d902da00540a6855700ae087411385e70cca0184148871501660f8c8c5805500fa021c044c29f063a025a043c0091e5901f6082811302363e0202ac00900a901360048d6f009a2b8a037c009157e0c7456c406b801235bc18e8d2c80c3456c030916680af031438a405595b22a7414b8aae802b05f400a404d853e33e2012c009297900560bf8009004a1c5400a800103b2021ca69804389be00f684386a9214d00b60048d251b0a35dc5fa8d4b0a5a4c5a012c01500020764118837501221d3c31e88230cb651ac22385c50c22137c355867d0231005678e8015004a05b401e802d001205b400a8025007a010c04b8d0100de3432021c16d002a009414f803d801233c46928d851aee2fd41af86910a5a4cac76b40258b56002401e801502da010c012829f0012025c45b8ce6808700246788bf50fa2352a01ec00103b2137c004874f278e005401e800103b205b402680430049013631e800103b20dd402685c500ae0992026c63d04c5010e06080b10b1e00ac1fc804300120a9c2cd80971886036c02a8738808714443d9403d801200540b6800103b233c46bb8bf50e9e1a1c76b876909be35f429384e31ade120c0764015801205b400081d9029a2afc5578ad914e60dfc18e801515f217aca9f852d15e202ec5754015801205b453985ab15d6002456c8abf063a2abc1bf8353113e00040ec874f074a1a1c3d987b5220a44042f984df0fda37fc5718af101ba177c09c88a8800305f40b6800900d605fc03e800900d605fc01e801f0002005456c8a7300860e0415b806325c22a2445d8af08003002401e806b02fe0dc400a823102da000404c801e808700240478ad8807b01ac0bf82c5002a1ba4371816d07c60134021803d056e018c171403d801201ac0bf86e902da02343718043153a0d5401e404380d605fc04682c5002a05348898043011101ae0bf806a815b155428d406f8a5a17aa035c06b00de05b40be80091a322f6c0a185510d763494a6988de80df0024035817d1a4a00240358abf00de3a7a035c17d00d5028e1c1933e80d7151c035406f810e0052035c00900d61ba400a86910e2a1adc0b68bf51bae217439586d90bee48fa035c16d014601bc2a3806a80df151c004806f002a2b645fa86b70012196c65780090e7203549d28f2880df00242a784c700de534c01180ad06a602de1c1904c815b00246a5882f17e9028e00485471b0901be1ba814d002a0e5c11888870a86016c3a7863d104601bc06981b501e101ae0048d4b0bb22fd200ac17f0029007e0048762802b002400a801f012e01f4557401f82da0054035817d0086007a035c01502fa0024026806b056e023414b8a9d0536129c544406b80122afc1578bda803f002400f806b013301b403e808f80120d6401eca73159a154418b820a803f05f4004804d007a0234044801e811b002403e4089801229cc57c8acd15e202241f183170d760be42de406d80121dca035c009009f349401ec009007901360048ad900fa3492021c0430097)))) (q (q (ReplayFast.packedGroup 6 0xa7c07c4113800e04943fa81e68207068409c81ef0fca078a07ac715007903be1f9814681c7068409c81e3297606e2070c23d04120376111829b02250296052875501c6168205fd0692acd02963aa80a5081e10047e440a59f7e1024856408b8d6e02da044c5350651021e0438afd02ee04ea043c087165e0224595808b0a8e2cda045c4e10275022609d84e102762cdc0448189149102260438b2f0d6e492439c8b2d01b62ca415383d8810f062c09d406f8a664a6201cc3692535009e0c381bf004e3d541a280d9012600e404681c2807300e40e4406d9eaa086c0e1838d1e3a03640e494bb290a11f40f24009800e001418e832100120504074819e8013001c0438321063a05cc1cb800901d20adc1308151287e00343bf8154801305cc004806f025a11cc0ed86a70efe01b2043c17b000d01fe39182b480df0c740e1406d863a06aa031d4790321008601f818e800f001c0108243062e02341124021800e008401f806f0012063c8d380888043001c15b808d0642044c01084a700c60152010c08d000e0c84089818f1ff2088c14b841f0335001e1048007011a0242003c209000e02341214007800e469c036818e800f0824036808d034204e4076802100fe0e641c681a1010e001c2ff86030499021e15f83070d86074405888d9051e078a03fc0ed02720d7410481c11dae1da43b7875d2212217c17e947f223e06d40f181b922420a3c787869d0b62000a036c06d00d101860da8191043204e2020c079097900962dc85bf0ce50076012836f058a05ec0b98187003a022c0028041037a070409c80bd1d120d942a9806103de439435c806590b6217c39c875d22121dbc98583aa80c30e3c15b8dd310b61da46eb937b267e37fc358864b03a2035496e8309275e35a4415806505bd0106012817b02e60074002807f06ae010411780d9041a14bc07b81ed00c21ecc3da9105220236b43ae8dff042a056415480dd014a22a2030c2b706de00149fc832126b20502020c17302f6009403f835707060dbc0208061038a0adc6e9885b0f6a4cfc1d281d7064235a40a8940f077606b2030c059248a1ed2020c01d02e605ec012807f00823a241ab8383030e001438a836f058a022c2a980bf06860adc0308237074a161c0b3859d072a021c3d986870956024c01184a50be64734133908e80c30adc732940f0bba179c3308060817f374c42d87690f6a375c9bd8dff0f8a1ac432580d504ee3c3c19080f102be35a49d783f905bd0106012836f01ea08ec4638237008205e203fc383000a082c0e483590aa61f7c0fd807f01f20984081407f8aa61f7c13181fa804b05ec0b98187000a00940e08139017a068402fc38f037a02c40424025800a01fc0bd817301b2017c002819f04160784012947e80ff061c0bd8081098e05cc00e8005020e3a241ac805f04961aa441688550e6201fc1738715007a3f841099035208a02ae71c875924c101fe11c82430749017e0bd84df0101016e29886ec803b056c02d80bf02f6138c0c381210102007202dc259011602fc09080ef02b60f54015800506de13a422295db2ac5007605f8173003a14e43f582d522de017c42b80e100b607ba00ec0ef02f603d40b98245038203ac06a8259003a078c00280bd02f604e41b2853101da0e2c083823f086a06f4816917d09c6048c0e880b30aa2124c74c81b10ed21db40a1875d0f3a1e3c0ab815900fe04d405587410f361c5c306822d03a609f2012c75b0eba1ed401288c304290096002820b1ef20974a44802484bb3de4002825d032e08ec0a08315291207b212ec00505420504074825c84c70dbc95981b10536047a130c317064207ec074811e84bf1ed48848e2109be04aa12ec05903d9096605f863f08bd095e1cb86c50941002600485f884ab00243b0424f80122002002c0090009092e004908684930024185405d80120172014c0090051091e0049470848b0024a7d42438012534a11ec0091d7908e6004823c846f0024877423580122752119c00912e108be0048a3c844f002444f422580122b32111c009155d087e0048c84843700245e5421580123432107c009133108360048d9e841700245c8420980122b62102c00915d5080e004848e8403002424641ff8012339a0fdc00916d107d60048d1883e300246a941ef8012352a0f6c0091acd07ae0048d8e83cf002457841e5801230320f1c0091af907860048da283bf002466441dd801236420ebc009182107560048b8c83a300246c041cb80122ffa0e4c009161d071e0048c06838b00245f441c380122f6a0e0c00917e906fe0048a72837b00244f941b9801236120dac0091aed06ce0048d6e8357002464a41a9801234d20d3c009157d06960048d3a8347002469e41a1801234920cfc0091a81066e0048a9c833300246514197801233320cac0091771064e0048cc083230024657416b801233120b4c0091885057e0048c3882ab0024613415180122e920a1c00918ad05060048c748277002459c413980122dd2098c00916f904be0048b84825b00245ad412b80122e22092c00914b5047e0048b2482330024634411380122a22085c00918c104160048af88203002468040f980122d2a078c0091a1103b60048cf081b3002460a40d78012364a069c009141903360048d8a818f002457140c5801233e2061c0091971) (q (ReplayFast.packedGroup 6 0x5d404287110132017404b80f9041e033e03382148133070c0e480d9038e52043e9405d9dae1da43ae910900ba04b404c820a80bb01740cf87d304190176744913b00b902a611880a90d9e0a040ed8115033902a60be818700610266744913a810b05f40c3808d008901860be806102fa041c1b492b9006101de0c3806582fa0112030c187008901760e1888f035100b6016804500ba07ec0ba808d03ea07bc1c188a3003d01760168045011a00c400f805d0d2206843ef854f009a068a02ec031008a007c3748715000e017426f86cb004642a202ec6e902b61f7c27786c8806305d4016c045011a00b40e481fb025a03bc1c788b705660c4c6eb87390272217406d87a701f20bdc1c9934b039e0d6c9918086805b0914022808d005a070c0e2801f07120d7488f88a31092070435c838906260acc88087a500621ea438382f7043608a49c5402d808a0234016823503ea019c00f402da7f6011400f80db01aa02340169419109100b6374911f012e03dc054824102ae00b2022c227024a01140df8065044a01dc16280850a620d9402e8060810b019400f407780ca089403b8045024a069c3f281e7010a02642f48104813304940228065037e0894a3a81a6810b08940d381bf040a51d4082406580ee01140df822700ca016c09284c70132069c042810501430db495c405b80ee019402281bf024a039c06781a700b604141b681bf25720282067c81b01434924112409980ee206c032c06500ef01140c74065808a06fc0928065034e089c388810500cf016c042406580ca089402281bf024a1c441e6810480cb01140df812505ce089c00f853106ca017498b806180ca4d32022c061024a05d41048357000e06f405b86b11cce0112030c12502ea0824003822506fa01643da875d003e54fc2be81e700c2066c09480a080c304940ba8209044a01643da875d003e15f4049837d000e014c30c88a3034e4b6c97280dc808b069c0ba820902ba044a014c0610371007e00f81af00520264046807706ee0114388849f00cd01160d78107003e00a404c808d00ee005431e8377048e03842db88230462024c38294c7008a09fca3591f5086e13541bd851d0206059c153811e80fb01f40d08357025901f61a9835d027101de083804300ee02340be807d019e06640d58311035605f40438199056605d40ca88e70bb205ac26f81de819f0a8c03bc08d02d2055412a835b024605d43d5815100ee057a053c17d00d1026600f81af020e3d5405381af003e00a404c8f550e4d02667aa810707e6010a014c01f035e00a404c8f43019d03be35c81fa819f05b40a7863b0a7e041c1f9855b009a10a4a4d929901de488c35792872722011c88391bb22b6541c9f84099835e041c00f80291eaa0082024c1950532086a014c1af003e00a40d6817d009201f408380cf011a1eac388900703fe0a640cc8313035501f60838098809306bc00f8029035a02341b6871107520cf43d5817d020e17a431e82cf040e099416094990e0a480c8b3804921da023403e81ff021e408413a821105de499c0e2410f821e036c1398f9d038e07941df81ca83ff07fc189809684233e1c08d9028835b041c0104029835e041c0ba804d0006000404681ad0052151c09641ed854a021a014c175009a0e0c0468107000e1b4401441ad835e041c0ba804d000600040f781b5027206b440a875a803f06bc083821103da007c0cf41ed837207b410980d903720acc1be8107000e0a9414f8197042a0e6c11885610cb61ecc14587a5039e1ae417b4213916e07b2108c1ed02ea03641c381af0d72154c384885f0ede084476b821484230e4c046817d033e53e410541af809606bc0dc810503da05ec105817301ee03620d7c04b030e0412025c005044a084c10283b30bd204940f3822d0e2200142f481e7040e18f42d283b302ea3d541b682110d32012c1d480e7067a09340d78b9907ee11fa102c0051eaa0814112819b0f5605f4111812502ea0e14115814906c206fc2a98dfb0eb6441488087a91bfe517417988b8842700141128209000e0174117812506ae084a117c005000e08241be806902da06fc2a98dd70e7202dc42e832506aa1e9c17b819b04e61d3c111869f0d320a12116c7e5034d084e07b81bf0412017405b81bd8a9e06f20e9c1a1054a06aa027c1ef054a0662021c04f0085026604c80a1032506f602680e68043023401041ad811a1f4c0d0415b811a038a0acc58504a1055ea4381ab26da06a20a3c691235904ee29a8004815b14cc21480ac826f01340014123854a08fc0838042814f023403440a18142081405381248143028404e812e81ff08fc07f877d013a2de207fc0990ef903f61c1838d01d90346374824b01f9027e04b829f0341026604f80a1010d01360ba8dab02e6138426f800702da013404682090446079c092837f2a7e0d5c082837301321ecc3db872b01a2089413c887b1dd5034602684e1011a05cc0ba82091b56088c1bf800709be079ca9f810506e60e649458e67056e502406880ff258e4ac204cc20906fe001c1d2404d82da05d40b984e1000e138c26f8dab01ea0134089813b0131044e10481e70226049409b81a68133048c09c81b503c606841ae809905f9048e091800707061b4414f810082771b8c0b681730ab2053c21483f30a7e41a491184768247) (ReplayFast.packedGroup 6 0x5202bc01d002900b60168214809704440868f70808b1084052800c807f023400ac045029a00541b8804b056e00fc71a8347287a015c082869900b60e5c12b82d280b7011400a804b056e01941048223052e066c25380e080af00fc03282090706001ca9f84df03cd012e03280570096041411287df0411015e2a981bd037d00fe02d800101cd00e60be8086802b029c022400d802a00e400684e70365005601c800d036600540bb8bec802b003401c81b3002a13846b64015802a216c7874015807200346b58515007e0054030805715a214ac3ae93ad0922329c35b90a10e7235c406d885119d1015e0068039031206ca01cc18b030e031c00a8061007202741b080570ed21d742be82fd01ae3d5406640578316015c0ba81cb030e031c76b80c507264e5a02bc18b02ea072c0c3824901a60054030871100ce035a01cc027018500560bf80dd001b00540068057054a01ac5d8401580ae00540068069007201b407f806107ce0a9465980990ee2017401f406d80ae0a7c00682a518f90176006865b00ae0a9c3668c1e80af0054006806900722a5402b8a6b00ba2b741f3810a80af01a40068a951b5602a200ac05700d22b9400682a51975003600a800d00ae01b46978085180203fc030829f19f603dc067408580ae01b40a780151a5e003414f82a719f6318c1cd816e80db00e4042800d00da00fc01c80f700b21ed43ae8489016901b6036809b00160034153829f02f230c204dc06d002a00341538c3e80db107c00a800d00720a7c6688177299e2f4a00ac03902fe01841c188a300ae00540358c00802b015c006829f19f622dc01f94cf054e318a006c00d058a01a402b8ae50706005404d400d80d200e4006817714d50036006803f007205fc07b8060801b00e40348ab7073e05dc535841f001a564202bc03900d64d0c02b806d054a2ec2036c05700724d0c08984e700da0a9465a4057822601ac0348add14d6015c56f806d807201a40bf806c822700e403480ff021f4d0c31d81450e1e07f429a85550265042e03080ff82fe00e2035c177007101a60c4803980720e7c063808d00d200e406382a500c200e4063808d04920e7c06180ff01ae0ddc1c1806b0a8e530c36881dd0f6a03343ae932928fe07ac1d086970b6103fe1c180390492026e45180608073026c01f831706fa001406b835923ae54fc3d981eb220a137c0ee81730071026e00e80c3000a0e7c06b835902e6072c1c080ff018a0024a9f83a503d61ed4884936d0136033207fc01d052e030a02bc4e700ad03be8808f0f09b6000a02bc0ef02c2030c12480c7058a009c0d9859b00ae0a7c3d98dad018903be077885b0ed2042c0878553018e3cfc062934d0f2200fc0ed80fe821f042c07787b510b6001406b8363269a086401f8061030206cc14b93f900120312085c0ef0f6a216c0858553071e3c3c38486b909b600fc0c68d6d0b360a5c1508d2b19ee03a462f410b81de1da442d8553071e3c3c384937b0d621ae432584db007e039c79f8cf705460edc62f40ef8eba44246fd806126da043c077875d1bf6018408591050f66044c12494c301b9044e085875d1bf601843b7885f1e1e136c0ec410f81ae044c5728185054a35c2085d10926da1d746fd80610216043c089c18301ad043e08591090eba37ec030817f01ae09243118146821737fc06a875d1bf601842a986e901de05fc00f80c71e7e031432d93a501ff0a8c08540ef8306001206ec17d0365033e01f83970016474c0a940b5a5262fe49498177019901b6030852b00da1d6caf79343013101b607b803f0b165224553806d19e901769b68219052e142c424805d007e52240c18aa681530a5c553409981fe130a042c17f00c101b6949876510aa1d6c88083810a5e0a7c06282a518fa4d0c2a9936319f61b44369882c80c304c40c58b6d0312294c02e8b7f268607b202ec05d16da062c098405d826201740308a53053e2d0c1538b1d0a7a0a9401f94cf166101860c4813080bb05dc583403f80ba00fc6a1818b03e100fe01f806d1aaa02145f0806107ce07c201fc1f11a9e00fc0bb8be0810b05dc0f8406d83e207cc9a18c9a80c301845b0403f83e205fc01f406182fe07c201fcb610a5e0d5c1c0803f1aaa0174562861725261b443b288550da61bba02ec18903e100fe0f89343193606240f940399cee072a016c02d030e00e2016c02d007d00e601c802d82fa00b201cc0390436083c03380f8807300e40ba803f81f203b407e88a280730b140be803e805b0b140bd803e804f05f40c3802d00ba08c4030817d02ea061c1c88085008a0da4013932303d200e4197834f023900e60f4823107220da401c8165016a04fa013c0270e22026202ec17d02ea061c02e804500da0a7410d406d80c20174042817d030e011414e806c80bb05d402e808502d205f408f8187008a01840a880a901b63b5c39c87690e220372054c16902be0e4c1189487298a05043ad94dd0fa6046202ec05d015201840ba821b02fa0214036c09701f2083c38880ce80bb0174030817d030e01141d3817500da072406d873924ce18fc35880ef0c96105c12982bf060d01b602e80a902ea02140be8187008a018403680db1dae1ce43b48711221203740cf81290496442a06ed1090eba51fc88f86b703c2137c224405d815201840be8187008a))) (q (q (ReplayFast.packedGroup 6 0x8e1cf801d000b138c002401d804e005400e803d004e005400e80390e2a008c2ab801f005a009401380150072196c060936a804b138c0138015003a00e401580730ce2174432480250b8201141fc82208057137c8c6804922b6009c00a804907f2002c01c806b043a090c01d81b71ad205ec0158545086241a2016c027002a018407d817b0196137c0418d69015e048407580b9005650c4a7e4023804e00e438a8015003a008c36590e3007a07dc0268fe3086a05ec020802d006a43a405986030bfe13b477180790c4d00f6013803d0029013601381f71fc6010405a8095014a432487490d71076003c93f4041818a0394245403d8d1a014200fc03f004e005401c801f017a001c0138039033e005404084df0ff6078200fc01f004e00e400a807d017900c6013805a805300fc00340058062061c00584df009a131c173803f031e041c00e800500b200f403482b7008201fc032802909a6546c19b807480d31aa407a824b012241147f081f70155019606f800b056e010497c951700fe0cfc24e8075005100f601f8007000a061c01e807f03c64d840dc403d800e034401e80e3063a067a02cc0050e2900fe0bd803e809301a4024405580aa034c5694055810a29b40328a5500b22ae400a806d15da03dc563805506422a0c9788aa92686556202ac06514aa02145368059157203dc563855306ae0e041cf888d002a02dc9fc80550d621ecc882910101de2b9c295859d02ce04d403d92dd11522aa2036c06514aa02145368059157203dc0368ac706422a0c978841f2ab501b60428a6d07020e7c00a953f0f8a035c5734059802a01640bf8a5480b3034c56980590ff62b9a02cc08514da034c5698059002900be01780e709c2005202cc0d7298500be01780d3152500be017808514c100be051885f0ede216c3ae802f153e0f1c1c186b70a9e151c43a801502fe021c298816300da1ce2017c547151e005402c8a910a9e028c42d808514c2052c0bf802f010e2a64249808d0a563b241f4879d01aa108c8ec408582ee005202cc0a310c21cc40428059010d021604280db14c1021600a85c902fe021a030c02700c1020e0038083011e040a041c2430342069411c953e807f05fc01f80848093012485f406b9f72423c05a909880d301a404c80a51f8901a67e780b52165019e35b933f00bb491c36c404189c200fc020805d030e1c546b482b70a060fdc1fc80670ce219bc72f85b501d6181c01592c709ae0cc497c406780820fe402e8d6900ce11c426f8545015e0482020c18700ba1c546b4806709fe140426c86c50d86137c2a280790c4e032c012804080cf14dc0bd803e80a301a40354021800e0084033807d00fe020c0ca821f1186212c2be910b01261a1c01f935505c22164198809b02420144a574083800e0a5c0788083043501fe01f807d00ce001c04b877f054201fc352948902a1025e01f800700fa019c01080970eb621242be910b01261a1c2c7885905c24d54198809ba6d24e6403481b70f2a00aa04bc1950aae0adc88291011bfe4dec06a864b246211ec21880dd287e0cc4ad4407f8aae08643bf8297043621f4080407d8042065c03e92f10542050203ec2970429019e0b9803e804300740104063800a06e46fc930b26da18640f181b510ae03ca01bc36502921d74884878b1b7615f4885930b006e049c09e868900fd01568198f788073001400a4007800e00e400e8086800f018c00380148073013c01c81fb00aa04b401f806701f204e407482a1023d0086010801480cf013c14b813880ab013c09c831d009e04e4162805501020014105838306aa097c1d24063809e063a02ac055002900e6173801f009e04e418b806303920df41aa823f23ae54fc3d987b5025644148848e7726da075401c812e80c70154030c1730029015602782a5027100e60dd80390175013e0c3803080933f5c04d90d0807351940a24031804e0052016c2170236025424580e5018d009e0108107004e05f4018402780720124083803f0042013c016938d0042041c01f803902fa013c024802700c20154151816928f2050202ac03f046601540d54061810e0a8c08f4049820e00fc0108027000e065410d81c30f5605f406c9479039100e60108027000e09ac02482991dae1da401c82990042009c083803f03560d74003826b009208cc3ae82fd03263d5402ac067032d013e38880a0800300040ec4043917a0182010c1070042001e0bb8043020e05d40b6803f000e01f402780ed011604da027c04302ea041c01f809f02da015414f8139009a041c00188d903c6001c07e80b10a76135434388b2805b00b404b404382ee041c01f808502ea010c8d3801f263e013c0e98063054a0df4451808680c7018c09c404382ea4c7c02140dd80e2048400a40db82e2005206bc0ef0f65034e0c58014819f065414b821a819b4cfc0e8408b8a9e022a063c3ff040503161ff8200801b104400640c38906003205ac40f001902a6206800c814f102c00640a58812003204ec4070019026e202800c81331004006409588260032046c383289d005e00b810e8087041c0214089817a2b6a030c08900c102160bd80a680db0d9404a4033806607e2035c14301da0a540c84069849e087c14d815480cb05fc00a404b93ea012c08b8fe480c3001401f405d827614d401f405b82f6) (ReplayFast.packedGroup 4 0x2caa583fd0032003c9258037019218fc002400b801645bc002863f27220ff441d85ef0da9002e005883d00263e6436586b71ed10056021803a8027005400d828726a600e4009800f017d00e6228957e8023196c008402d8072010401680a51fb900e686d90d1014e3f5a016c09d0081006e0168039008e49642c285810036128a022c029004e0f82020d0d3012a3f3a01fca5d14ae293c522868f0d7201749a6403d863a0b42002c06f000900ee8a88004802f005c0024039815a001201bc879000900d612d800480632114002402d9c4a0012015d343000900a62738004804f1384002402583120012011c4eb000900860c58004803f05dc002401d8ade001200ac533000900362b58004801300240068fd501523f6a006c00d016a4362004d0c11f86025485e40078ae20016002804f003900160138077003e00240c88027007201840e08089002a001401f800700be068415b9367291221240314005803e00240c880ed045601840e0838f004e00e404482e70062001c00281d1019a02c401b885a803f009c02b400980460e7c00e801f06b2018401081d70a8e022c05181c3001200fc42d8007248a033a010c023073e009c01c801d002a0094004803f00420202012c553073e007c1ac802700721c541c193410c9619bc30c80530051)) (q (ReplayFast.packedGroup 3 0x7342b640138bee004c17093f30c0e06c40388055005e1adc3a3803e8027475418686b700960424061803c801b009c0128005004600a4003800b001217941dc8011107a0084001801d0f9e3e9436382bf06061bfc9aa837b001a0bec8ea400d8bee019a004c0050046009c0148007001620f40128021003a003400485ef02b21f3c3638f990b2600cc23386708023001401180270052001c0058045004200940088027253e00260118045004e000c35b80088023000c93586b721c6432405a8fe2801701248c6802c800b00740068007003e008401380250002008c0148005006200d4024801108de00b2002c0170006) (ReplayFast.packedGroup 1 0x23000e00740138029000a002c41e80110012179441d800f002a0094000870507720084001801f001a0c2400986b721e1005601582ff002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43807 : (runProg 6 (evenMask 217) (s43807,get4 s43807 0) p43807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h24 h60 h63 h64 h76 h80 h103 h104 h108 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s43807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R (R Z6984 u92 92) u104 104),(R u1 Z3 1)⟩,⟨(R u24 Z995 24),Z4553,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1819,Z5275,Z1819,Z1819⟩,⟨(R u120 Z2666 120),Z6078,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3998,Z7588,(R u1 Z206 1)⟩,⟨Z1190,Z4789,Z1190,Z1190⟩,⟨Z2041,Z5424,Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R Z6358 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4206,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1404,Z5060,Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z5554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3208,Z6556,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z817 80),Z4372,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1556 29),Z5158,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z5738,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,(R (R Z6737 u68 68) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R Z7106 u64 64),(R u65 Z28 65)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4602,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5318,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2752,Z6130,Z2752,Z2752⟩⟩,⟨⟨Z263,Z4031,(R Z7725 u92 92),Z263⟩,⟨(R u24 Z1212 24),Z4813,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),Z5448,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2991,(R Z6398 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4254,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u60 Z1431 60),Z5081,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2331 45),Z5601,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3323,Z6594,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4414,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u24 Z1611 24),Z5201,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2523 49),Z5838,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3566,(R (R Z6810 u68 68) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R (R Z7387 u64 64) u75 75),(R u1 Z45 1)⟩,⟨(R u24 Z1096 24),Z4703,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1937,Z5343,Z1937,Z1937⟩,⟨Z2777,(R Z6182 u74 74),Z2777,Z2777⟩⟩,⟨⟨Z290,Z4137,Z7757,Z290⟩,⟨(R u93 Z1299 93),Z4836,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2176 108),Z5476,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3018 63),Z6438,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z525,Z4292,Z525,Z525⟩,⟨(R u93 Z1492 93),Z5104,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),Z5645,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3372,Z6656,Z3372,Z3372⟩⟩,⟨⟨Z928,Z4451,Z928,Z928⟩,⟨Z1727,Z5224,Z1727,Z1727⟩,⟨(R u113 Z2555 113),(R Z5992 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,(R Z6843 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7523 u104 104),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z4769,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),Z5377,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2867 120),(R Z6228 u74 74),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z321,Z4167,(R (R Z7816 u64 64) u104 104),Z321⟩,⟨(R (R Z1357 u74 74) u92 92),Z4862,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5523,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6520 u92 92),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z724,Z4332,Z724,Z724⟩,⟨(R u29 Z1508 29),Z5128,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5691,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3455,Z6694,Z3455,Z3455⟩⟩,⟨⟨Z970,Z4517,Z970,Z970⟩,⟨Z1760,Z5248,Z1760,Z1760⟩,⟨(R u113 Z2602 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,(R (R Z6882 u64 64) u68 68),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,Z6992,(R u1 Z12 1)⟩,⟨(R u24 Z1000 24),Z4564,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1825,Z5283,Z1825,Z1825⟩,⟨(R u49 Z2682 49),Z6086,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4008,(R Z7688 u92 92),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),Z4794,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5431,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u60 Z2947 60),Z6366,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z354,Z4212,Z354,Z354⟩,⟨(R (R Z1410 u75 75) u92 92),Z5064,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2318 109),Z5572,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6564,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4378,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5173,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),Z5755,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3521,(R (R Z6747 u64 64) u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R Z7150 u104 104),(R u65 Z32 65)⟩,⟨Z1042,Z4651,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5325,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2762 120),(R Z6138 u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z269,Z4044,(R (R Z7732 u64 64) u92 92),Z269⟩,⟨(R (R u24 Z1223 24) u56 56),Z4817,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2154,Z5455,Z2154,Z2154⟩,⟨(R Z2995 u124 124),Z6410,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4262,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1473 29),Z5088,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z5608,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,(R Z6606 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z903,Z4425,Z903,Z903⟩,⟨(R (R Z1654 u88 88) u92 92),Z5208,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2527 49),(R Z5956 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3589,(R (R Z6817 u64 64) u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R Z7493 u104 104),(R u65 Z71 65)⟩,⟨(R u24 Z1107 24),Z4753,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1947,Z5357,Z1947,Z1947⟩,⟨Z2785,(R Z6198 u74 74),Z2785,Z2785⟩⟩,⟨⟨Z294,Z4146,(R Z7768 u64 64),Z294⟩,⟨Z1310,Z4842,Z1310,Z1310⟩,⟨Z2205,Z5494,Z2205,Z2205⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6446 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4306,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5109,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z5657,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨Z932,Z4469,Z932,Z932⟩,⟨Z1734,Z5229,Z1734,Z1734⟩,⟨Z2574,(R (R Z6000 u68 68) u104 104),Z2574,Z2574⟩,⟨Z3641,(R Z6850 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z148,Z3979,(R Z7542 u104 104),Z148⟩,⟨(R Z1147 u88 88),Z4773,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2016 103),Z5385,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z6252 u75 75) u92 92),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z329,Z4172,(R Z7842 u64 64),Z329⟩,⟨Z1363,Z4870,Z1363,Z1363⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5532,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3158,(R Z6528 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z759 80),Z4344,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1528 93),Z5133,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5708,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3462,(R Z6710 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z980,Z4527,Z980,Z980⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z6036 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3696,Z6899,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7011 u104 104),(R u65 Z20 65)⟩,⟨Z1004,Z4572,Z1004,Z1004⟩,⟨Z1834,Z5298,Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z6094,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z4016,(R Z7699 u92 92),Z244⟩,⟨(R Z1199 u88 88),Z4801,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,Z5436,Z2083,Z2083⟩,⟨(R u60 Z2959 60),Z6378,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z360,Z4228,Z360,Z360⟩,⟨Z1415,Z5071,Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z5588,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3305 120),(R Z6572 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z830,Z4388,Z830,Z830⟩,⟨(R u93 Z1580 93),Z5185,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z5774,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3545,(R (R Z6798 u68 68) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R (R Z7245 u74 74) u92 92),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4656,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5330,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z6150,Z2769,Z2769⟩⟩,⟨⟨Z281,Z4124,Z7737,Z281⟩,⟨Z1254,Z4824,Z1254,Z1254⟩,⟨(R Z2159 u44 44),Z5462,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2999,(R Z6418 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z469,Z4272,Z469,Z469⟩,⟨(R u93 Z1484 93),Z5092,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z5618,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,(R Z6614 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z920,Z4432,Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5212,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z5966 u68 68) u75 75),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,(R (R Z6833 u68 68) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,Z7498,(R u1 Z90 1)⟩,⟨Z1120,Z4757,Z1120,Z1120⟩,⟨Z1956,Z5364,Z1956,Z1956⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6212 u74 74),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z298,Z4152,(R (R Z7775 u64 64) u104 104),Z298⟩,⟨Z1323,Z4849,Z1323,Z1323⟩,⟨(R u108 Z2217 108),Z5511,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z3054 60),(R Z6500 u92 92),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4318,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z5666,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3417,Z6674,Z3417,Z3417⟩⟩,⟨⟨Z941,Z4488,Z941,Z941⟩,⟨Z1749,Z5236,Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R Z6012 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3649,(R (R Z6857 u68 68) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3986,(R Z7556 u64 64),(R Z163 u12 12)⟩,⟨(R u24 Z1152 24),Z4778,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2022 103),Z5403,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6270 u75 75),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z334,Z4190,(R Z7852 u64 64),Z334⟩,⟨Z1370,Z4884,Z1370,Z1370⟩,⟨(R u45 Z2298 45),Z5537,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6536,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4349,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1532 93),Z5141,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5715,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3467,(R (R Z6720 u68 68) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z985,Z4532,Z985,Z985⟩,⟨(R u103 Z1796 103),Z5261,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),Z6050,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3715,(R Z6948 u92 92),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,Z7029,(R u65 Z24 65)⟩,⟨Z1009,Z4596,Z1009,Z1009⟩,⟨(R u108 Z1846 108),Z5314,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2734,Z6118,Z2734,Z2734⟩⟩,⟨⟨Z256,Z4025,(R (R (R Z7711 u64 64) u92 92) u104 104),Z256⟩,⟨(R u24 Z1204 24),Z4806,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2115 109),Z5443,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,Z6386,Z2979,Z2979⟩⟩,⟨⟨(R u24 Z369 24),Z4235,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u60 Z1422 60),Z5076,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2326 109),Z5593,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,Z6584,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4401,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),Z5196,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z5800,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3555,(R (R Z6805 u64 64) u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R (R Z7350 u75 75) u92 92),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4686,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,Z5335,Z1930,Z1930⟩,⟨(R u120 Z2773 120),Z6162,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z286,Z4132,(R Z7744 u104 104),Z286⟩,⟨(R u93 Z1286 93),Z4829,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2165 108),Z5468,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6430,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z479,Z4280,Z479,Z479⟩,⟨(R u93 Z1488 93),Z5097,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z5632,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3353,(R Z6624 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z924,Z4446,Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5217,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5980 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3618,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R Z7517 u92 92),(R u1 Z100 1)⟩,⟨Z1139,Z4762,Z1139,Z1139⟩,⟨Z1969,Z5371,Z1969,Z1969⟩,⟨(R u120 Z2820 120),(R Z6220 u74 74),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z305,Z4163,(R Z7806 u104 104),Z305⟩,⟨Z1342,Z4854,Z1342,Z1342⟩,⟨(R Z2241 u75 75),Z5516,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z6512 u92 92),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4324,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),Z5121,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),Z5674,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3427,Z6681,Z3427,Z3427⟩⟩,⟨⟨Z960,Z4496,Z960,Z960⟩,⟨Z1754,Z5241,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R Z6020 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3665,(R Z6871 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3992,(R Z7582 u92 92),(R Z167 u12 12)⟩,⟨Z1161,Z4785,Z1161,Z1161⟩,⟨(R (R u103 Z2026 103) u104 104),Z5419,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2921 113),(R Z6286 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4198,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1383,Z4896,Z1383,Z1383⟩,⟨(R u45 Z2305 45),Z5546,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3198,Z6548,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z811 80),Z4362,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1536 93),Z5148,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2493 49),Z5723,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3495,(R Z6725 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u24 Z990 24),Z4536,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 Z1809 103),Z5268,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2648 60),Z6062,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3733,Z6957,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R Z6986 u92 92),(R u1 Z4 1)⟩,⟨(R u24 Z996 24),Z4555,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1821,Z5278,Z1821,Z1821⟩,⟨(R u120 Z2667 120),Z6080,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4002,(R Z7589 u104 104),(R u1 Z207 1)⟩,⟨Z1191,Z4790,Z1191,Z1191⟩,⟨Z2043,Z5425,Z2043,Z2043⟩,⟨(R u113 Z2939 113),(R Z6360 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4208,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5061,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2315 109),Z5557,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,Z6558,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z818 80),Z4373,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5159,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),Z5741,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,(R Z6739 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R (R Z7120 u92 92) u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1039 u68 68) u92 92),Z4603,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1871,Z5320,Z1871,Z1871⟩,⟨Z2754,Z6132,Z2754,Z2754⟩⟩,⟨⟨Z264,Z4032,(R Z7728 u92 92),Z264⟩,⟨(R u24 Z1213 24),Z4814,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2133,Z5449,Z2133,Z2133⟩,⟨Z2992,(R Z6400 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z406,Z4256,Z406,Z406⟩,⟨(R u29 Z1468 29),Z5082,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z5602,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3326,Z6596,Z3326,Z3326⟩⟩,⟨⟨Z883,Z4416,Z883,Z883⟩,⟨(R u24 Z1617 24),Z5202,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2524 49),Z5845,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3569,(R Z6812 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z61,Z3861,(R Z7390 u75 75),Z61⟩,⟨(R u24 Z1098 24),Z4704,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1940,Z5347,Z1940,Z1940⟩,⟨Z2778,(R (R Z6192 u74 74) u92 92),Z2778,Z2778⟩⟩,⟨⟨Z291,Z4138,(R Z7758 u64 64),Z291⟩,⟨Z1304,Z4838,Z1304,Z1304⟩,⟨Z2179,Z5479,Z2179,Z2179⟩,⟨Z3041,Z6440,Z3041,Z3041⟩⟩,⟨⟨Z531,Z4294,Z531,Z531⟩,⟨(R u93 Z1493 93),Z5105,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),Z5653,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3373,Z6658,Z3373,Z3373⟩⟩,⟨⟨Z929,Z4452,Z929,Z929⟩,⟨Z1730,Z5225,Z1730,Z1730⟩,⟨(R u113 Z2556 113),(R Z5994 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,(R Z6846 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R Z7531 u104 104),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z4770,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,Z5380,Z1975,Z1975⟩,⟨(R u120 Z2868 120),(R (R Z6232 u64 64) u74 74),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4168,(R (R Z7817 u64 64) u104 104),(R Z323 u39 39)⟩,⟨(R Z1358 u74 74),Z4863,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5525,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6522 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4334,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),Z5129,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5693,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3456,Z6696,Z3456,Z3456⟩⟩,⟨⟨Z971,Z4518,Z971,Z971⟩,⟨Z1761,Z5249,Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z6030,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3689,(R (R Z6883 u64 64) u68 68),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3761,(R Z6993 u104 104),(R u1 Z13 1)⟩,⟨(R u24 Z1001 24),Z4568,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1828,Z5292,Z1828,Z1828⟩,⟨(R u49 Z2688 49),Z6088,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4012,(R Z7691 u92 92),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),Z4797,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5432,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2953,Z6368,Z2953,Z2953⟩⟩,⟨⟨(R u24 Z356 24),Z4218,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5066,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2319 109),Z5575,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6566 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4380,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1567 29),Z5176,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z5756,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3525,(R (R Z6770 u68 68) u75 75),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R (R Z7151 u64 64) u104 104),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z4652,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z5327,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2763 120),(R Z6140 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z270,Z4121,(R Z7733 u104 104),Z270⟩,⟨(R (R u24 Z1224 24) u56 56),Z4819,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2156,Z5457,Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z6412,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4264,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1475 29),Z5089,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),Z5611,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,(R Z6608 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z904,Z4426,Z904,Z904⟩,⟨Z1659,Z5209,Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R Z5958 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,(R (R Z6829 u68 68) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3874,Z7495,(R (R Z87 u68 68) u74 74)⟩,⟨(R u24 Z1108 24),Z4754,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1948,Z5358,Z1948,Z1948⟩,⟨Z2787,(R (R Z6202 u74 74) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z295,Z4147,(R Z7770 u104 104),Z295⟩,⟨Z1311,Z4843,Z1311,Z1311⟩,⟨Z2209,Z5497,Z2209,Z2209⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6448 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4308,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z5110,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5658,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3395,Z6666,Z3395,Z3395⟩⟩,⟨⟨Z933,Z4472,Z933,Z933⟩,⟨Z1735,Z5230,Z1735,Z1735⟩,⟨Z2575,(R Z6006 u68 68),Z2575,Z2575⟩,⟨Z3642,(R Z6851 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z154,Z3980,(R Z7543 u104 104),Z154⟩,⟨Z1148,Z4774,Z1148,Z1148⟩,⟨(R u103 Z2019 103),Z5388,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6254 u75 75),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u103 Z330 103),Z4182,Z7844,(R u103 Z330 103)⟩,⟨Z1364,Z4871,Z1364,Z1364⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5533,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6530 u64 64) u92 92),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z776 u75 75),Z4346,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1529 93),Z5136,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5710,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3463,(R Z6712 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z982,Z4528,Z982,Z982⟩,⟨(R Z1787 u39 39),Z5256,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6038 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,(R (R Z6916 u64 64) u74 74),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7014 u104 104),(R u65 Z21 65)⟩,⟨(R u24 Z1006 24),Z4583,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1837,Z5301,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6096,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4021,(R Z7702 u92 92),Z247⟩,⟨Z1200,Z4802,Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z5437,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2962 60),Z6380,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u24 Z363 24),Z4231,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u60 Z1417 60),Z5073,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),Z5589,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u120 Z3310 120),Z6578,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4393,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5193,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z5781,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3546,(R Z6800 u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R Z7285 u74 74),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z4666,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),Z5331,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z6152,Z2770,Z2770⟩⟩,⟨⟨Z282,Z4126,(R Z7740 u64 64),Z282⟩,⟨(R u29 Z1255 29),Z4826,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2160 u44 44),Z5464,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6420 u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z476,Z4273,Z476,Z476⟩,⟨(R u93 Z1485 93),Z5093,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z5619,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3341,(R Z6618 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z921,Z4434,Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5213,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5974 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,(R (R Z6834 u68 68) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7500 u64 64),(R u1 Z91 1)⟩,⟨Z1127,Z4758,Z1127,Z1127⟩,⟨Z1957,Z5366,Z1957,Z1957⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6214 u74 74),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z299,Z4155,(R Z7786 u64 64),Z299⟩,⟨Z1327,Z4850,Z1327,Z1327⟩,⟨(R u108 Z2218 108),Z5512,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u60 Z3056 60),(R (R Z6502 u92 92) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4319,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z5117,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5667,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3418,Z6676,Z3418,Z3418⟩⟩,⟨⟨Z942,Z4492,Z942,Z942⟩,⟨Z1750,Z5237,Z1750,Z1750⟩,⟨(R u49 Z2579 49),(R Z6014 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3651,(R (R Z6858 u68 68) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,Z3988,Z7559,Z164⟩,⟨(R u24 Z1154 24),Z4779,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2023 103),Z5406,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6274 u75 75),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4192,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1376,Z4887,Z1376,Z1376⟩,⟨(R u45 Z2299 45),Z5540,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3183 u61 61),(R Z6538 u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4350,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1533 93),Z5142,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z5718,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R Z6721 u68 68),Z3488,Z3488⟩⟩,⟨⟨Z986,Z4533,Z986,Z986⟩,⟨(R u103 Z1797 103),Z5262,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),Z6052,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3718,Z6949,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7036 u64 64),(R u65 Z25 65)⟩,⟨Z1019,Z4598,Z1019,Z1019⟩,⟨Z1847,Z5315,Z1847,Z1847⟩,⟨Z2742,Z6120,Z2742,Z2742⟩⟩,⟨⟨Z259,Z4027,(R Z7721 u92 92),Z259⟩,⟨(R u24 Z1206 24),Z4807,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2116 109),Z5444,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,Z6390,Z2982,Z2982⟩⟩,⟨⟨(R u24 Z372 24),Z4236,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1424,Z5077,Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z5596,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,Z6588,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5197,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z5802,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,(R (R Z6807 u68 68) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R (R Z7351 u75 75) u92 92),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),Z4688,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1931,Z5338,Z1931,Z1931⟩,⟨(R u120 Z2774 120),(R Z6168 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z287,Z4134,(R Z7745 u104 104),Z287⟩,⟨(R u93 Z1287 93),Z4831,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,Z5471,Z2170,Z2170⟩,⟨(R u60 Z3009 60),Z6432,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z480 u12 12),Z4286,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1489 93),Z5100,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),Z5633,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3355,(R (R Z6626 u64 64) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z925,Z4448,Z925,Z925⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5220,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z5986 u68 68) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,(R Z6839 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R Z7519 u92 92),(R u1 Z101 1)⟩,⟨Z1140,Z4763,Z1140,Z1140⟩,⟨(R Z1971 u104 104),Z5373,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6222 u74 74),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z308,Z4164,(R (R Z7807 u64 64) u104 104),Z308⟩,⟨(R (R Z1354 u74 74) u92 92),Z4857,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2269 108),Z5519,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6514 u92 92),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z696,Z4326,Z696,Z696⟩,⟨(R u29 Z1505 29),Z5122,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5675,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3451,Z6682,Z3451,Z3451⟩⟩,⟨⟨Z967,Z4508,Z967,Z967⟩,⟨Z1755,Z5242,Z1755,Z1755⟩,⟨(R u49 Z2589 49),(R Z6022 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3668,(R Z6872 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3994,(R Z7583 u92 92),(R u1 Z195 1)⟩,⟨Z1164,Z4786,Z1164,Z1164⟩,⟨(R (R u103 Z2027 103) u104 104),Z5420,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2927 113),(R Z6288 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4200,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1384,Z5057,Z1384,Z1384⟩,⟨(R u45 Z2306 45),Z5549,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3205,Z6550,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4364,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1553,Z5150,Z1553,Z1553⟩,⟨(R u49 Z2495 49),Z5732,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3496,(R Z6728 u68 68),Z3496,Z3496⟩⟩,⟨⟨Z991,Z4545,Z991,Z991⟩,⟨(R u103 Z1810 103),Z5270,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2651 u56 56),Z6066,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3735,(R Z6963 u104 104),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R Z6990 u92 92),(R u1 Z5 1)⟩,⟨Z997,Z4556,Z997,Z997⟩,⟨Z1822,Z5279,Z1822,Z1822⟩,⟨(R u120 Z2673 120),Z6082,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4005,(R Z7607 u104 104),(R u65 Z221 65)⟩,⟨Z1192,Z4792,Z1192,Z1192⟩,⟨Z2045,Z5426,Z2045,Z2045⟩,⟨Z2942,Z6362,Z2942,Z2942⟩⟩,⟨⟨Z347,Z4210,Z347,Z347⟩,⟨(R Z1408 u92 92),Z5062,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),Z5567,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6560,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4374,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1564 29),Z5160,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z5745,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R (R Z6740 u68 68) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R Z7126 u92 92),(R u65 Z30 65)⟩,⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4604,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u45 Z1880 45),Z5321,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2757 u56 56),Z6134,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z265,Z4042,(R Z7730 u92 92),Z265⟩,⟨(R u24 Z1215 24),Z4815,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2136,Z5452,Z2136,Z2136⟩,⟨(R Z2993 u124 124),(R Z6406 u92 92),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4258,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),Z5083,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z5603,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,(R Z6598 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z894,Z4422,Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5203,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z5855,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3572,(R Z6813 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R (R Z7396 u64 64) u75 75),(R u65 Z67 65)⟩,⟨(R u24 Z1099 24),Z4751,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1943,Z5350,Z1943,Z1943⟩,⟨Z2779,(R Z6194 u74 74),Z2779,Z2779⟩⟩,⟨⟨Z292,Z4140,Z7761,Z292⟩,⟨Z1307,Z4839,Z1307,Z1307⟩,⟨(R Z2187 u74 74),Z5489,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3045,Z6442,Z3045,Z3045⟩⟩,⟨⟨(R Z533 u12 12),Z4295,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1494 93),Z5106,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2381,Z5654,Z2381,Z2381⟩,⟨Z3375,Z6660,Z3375,Z3375⟩⟩,⟨⟨Z930,Z4462,Z930,Z930⟩,⟨Z1731,Z5226,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z5996 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,(R (R Z6847 u64 64) u68 68),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R Z7540 u104 104),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),Z4771,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),Z5383,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2871 120),(R Z6238 u75 75),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z324 u39 39),Z4170,Z7835,(R Z324 u39 39)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4866,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 Z2279 108),Z5526,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6524 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4336,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),Z5131,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5696,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3458,Z6704,Z3458,Z3458⟩⟩,⟨⟨Z972,Z4519,Z972,Z972⟩,⟨Z1762,Z5251,Z1762,Z1762⟩,⟨(R u113 Z2604 113),Z6032,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3690,(R Z6890 u92 92),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7000 u64 64),(R u1 Z18 1)⟩,⟨(R u24 Z1002 24),Z4569,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1830,Z5293,Z1830,Z1830⟩,⟨(R u49 Z2693 49),Z6090,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4013,(R Z7694 u92 92),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),Z4799,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5433,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u60 Z2957 60),(R Z6370 u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z357,Z4220,Z357,Z357⟩,⟨(R Z1412 u75 75),Z5067,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2320 109),Z5579,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6568 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u80 Z823 80),Z4384,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5178,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),Z5759,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R (R Z6795 u68 68) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3817,Z7165,Z35⟩,⟨(R u29 Z1057 29),Z4653,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),Z5328,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2764 120),Z6146,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z276,Z4122,Z7735,Z276⟩,⟨(R (R u24 Z1226 24) u56 56),Z4820,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R Z2157 u44 44),Z5458,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2997,Z6414,Z2997,Z2997⟩⟩,⟨⟨Z465,Z4266,Z465,Z465⟩,⟨(R u29 Z1477 29),Z5090,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z5612,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3334,(R Z6610 u104 104),Z3334,Z3334⟩⟩,⟨⟨Z906,Z4428,Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5210,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z5962 u68 68) u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,(R (R Z6830 u68 68) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7496,Z88⟩,⟨(R u24 Z1111 24),Z4755,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1949,Z5361,Z1949,Z1949⟩,⟨(R u63 Z2802 63),(R (R Z6204 u74 74) u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z296,Z4148,(R Z7771 u104 104),Z296⟩,⟨Z1321,Z4844,Z1321,Z1321⟩,⟨(R Z2210 u44 44),Z5501,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3049 u124 124),(R Z6494 u92 92),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4314,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z5113,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z5661,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3412,Z6668,Z3412,Z3412⟩⟩,⟨⟨Z934,Z4476,Z934,Z934⟩,⟨Z1736,Z5233,Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z6008 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3644,(R Z6852 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z160,Z3982,(R Z7544 u104 104),Z160⟩,⟨(R u24 Z1149 24),Z4775,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2020 103),Z5398,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6258 u75 75),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z332,Z4183,Z7846,Z332⟩,⟨Z1368,Z4874,Z1368,Z1368⟩,⟨(R (R u108 Z2289 108) u124 124),Z5535,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6532 u64 64) u92 92),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4347,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1530 93),Z5138,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 Z2473 108),Z5711,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3464,(R Z6713 u68 68),Z3464,Z3464⟩⟩,⟨⟨Z983,Z4529,Z983,Z983⟩,⟨(R Z1788 u39 39),Z5258,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),Z6046,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,(R (R Z6931 u64 64) u75 75),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R (R Z7015 u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R u24 Z1007 24),Z4584,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1839 u44 44),Z5305,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2720 113),(R Z6097 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z249,Z4023,(R (R Z7709 u92 92) u104 104),Z249⟩,⟨(R u24 Z1202 24),Z4803,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2090 45),Z5438,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2965,Z6382,Z2965,Z2965⟩⟩,⟨⟨(R u24 Z365 24),Z4232,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1418,Z5074,Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z5591,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6580,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4396,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5194,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z5796,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3547,(R Z6801 u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7291 u64 64) u74 74),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4675,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z5333,Z1924,Z1924⟩,⟨(R u120 Z2771 120),Z6154,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z283,Z4130,(R Z7742 u104 104),Z283⟩,⟨Z1278,Z4827,Z1278,Z1278⟩,⟨(R Z2162 u44 44),Z5466,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6426,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z477,Z4275,Z477,Z477⟩,⟨(R u93 Z1486 93),Z5095,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z5620,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,(R Z6620 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z922,Z4436,Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5215,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5976 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,(R (R Z6836 u68 68) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R (R Z7514 u92 92) u104 104),(R u1 Z92 1)⟩,⟨Z1128,Z4759,Z1128,Z1128⟩,⟨Z1967,Z5367,Z1967,Z1967⟩,⟨(R u120 Z2817 120),(R Z6216 u74 74),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z300,Z4156,Z7789,Z300⟩,⟨Z1330,Z4852,Z1330,Z1330⟩,⟨(R u108 Z2220 108),Z5514,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u60 Z3061 60),(R (R Z6504 u92 92) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z671,Z4320,Z671,Z671⟩,⟨(R u29 Z1502 29),Z5118,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5670,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3422,Z6678,Z3422,Z3422⟩⟩,⟨⟨Z957,Z4493,Z957,Z957⟩,⟨Z1751,Z5238,Z1751,Z1751⟩,⟨(R u49 Z2586 49),(R Z6016 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3656,(R (R Z6861 u68 68) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3989,(R Z7565 u64 64),(R Z165 u12 12)⟩,⟨(R u24 Z1155 24),Z4782,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5410,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2893,(R Z6276 u75 75),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z336 103),Z4194,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1380,Z4889,Z1380,Z1380⟩,⟨(R u45 Z2302 45),Z5542,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3195,(R Z6540 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4351,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1534 93),Z5143,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),Z5719,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z6722 u68 68),Z3489,Z3489⟩⟩,⟨⟨Z988,Z4534,Z988,Z988⟩,⟨(R u103 Z1798 103),Z5263,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2626,(R Z6058 u92 92),Z2626,Z2626⟩,⟨Z3719,Z6950,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,Z7082,(R u65 Z26 65)⟩,⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4599,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u108 Z1852 108),Z5316,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2743,(R Z6126 u92 92),Z2743,Z2743⟩⟩,⟨⟨Z261,Z4028,(R (R Z7722 u64 64) u92 92),Z261⟩,⟨(R u24 Z1207 24),Z4808,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2121 109),Z5445,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,Z6392,Z2989,Z2989⟩⟩,⟨⟨(R Z375 u16 16),Z4246,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u60 Z1426 60),Z5078,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z5598,Z2329,Z2329⟩,⟨Z3320,Z6590,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4403,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u127 127),Z5198,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2521 113),Z5805,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3560,(R Z6808 u68 68),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R (R Z7374 u75 75) u104 104),(R u1 Z43 1)⟩,⟨Z1091,Z4701,Z1091,Z1091⟩,⟨Z1934,Z5341,Z1934,Z1934⟩,⟨(R u120 Z2775 120),(R Z6178 u74 74),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z288,Z4135,(R Z7746 u104 104),Z288⟩,⟨(R u93 Z1292 93),Z4832,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2173 108),Z5474,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3011 63),Z6434,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4288,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),Z5102,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z5638,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3357,(R (R Z6628 u64 64) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z926,Z4449,Z926,Z926⟩,⟨Z1712,Z5222,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,(R (R Z6840 u68 68) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R Z7520 u92 92),(R u1 Z102 1)⟩,⟨Z1141,Z4766,Z1141,Z1141⟩,⟨(R Z1972 u104 104),Z5375,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2829 103),(R Z6224 u74 74),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z314,Z4165,(R Z7808 u104 104),Z314⟩,⟨(R Z1355 u92 92),Z4859,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2270 108),Z5521,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6516 u92 92),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4328,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1506 29),Z5125,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z5678,Z2435,Z2435⟩,⟨Z3452,Z6684,Z3452,Z3452⟩⟩,⟨⟨Z968,Z4513,Z968,Z968⟩,⟨Z1756,Z5245,Z1756,Z1756⟩,⟨(R u49 Z2590 49),(R Z6024 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3672,(R (R Z6873 u64 64) u68 68),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3996,(R Z7586 u92 92),(R u1 Z200 1)⟩,⟨Z1174,Z4787,Z1174,Z1174⟩,⟨(R (R u103 Z2028 103) u104 104),Z5421,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z6292 u64 64) u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,Z4202,Z343,Z343⟩,⟨Z1385,Z5058,Z1385,Z1385⟩,⟨(R (R u45 Z2312 45) u61 61),Z5552,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3206,Z6552,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4369,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1554 29),Z5152,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z5733,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,(R Z6729 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z992,Z4546,Z992,Z992⟩,⟨Z1815,Z5271,Z1815,Z1815⟩,⟨(R u120 Z2660 120),Z6068,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3737,(R Z6982 u92 92),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R (R Z6991 u64 64) u92 92),(R u1 Z8 1)⟩,⟨Z999,Z4563,Z999,Z999⟩,⟨Z1824,Z5280,Z1824,Z1824⟩,⟨(R Z2678 u124 124),Z6084,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4006,Z7625,(R u65 Z226 65)⟩,⟨Z1193,Z4793,Z1193,Z1193⟩,⟨Z2048,Z5429,Z2048,Z2048⟩,⟨Z2946,Z6364,Z2946,Z2946⟩⟩,⟨⟨Z353,Z4211,Z353,Z353⟩,⟨(R (R Z1409 u75 75) u92 92),Z5063,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2317 109),Z5570,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6562,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4377,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1565 29),Z5163,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z5754,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3519,(R Z6746 u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R Z7146 u104 104),(R u65 Z31 65)⟩,⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4616,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R Z1894 u39 39),Z5322,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2758 u56 56),Z6136,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z267,Z4043,(R (R Z7731 u64 64) u92 92),Z267⟩,⟨(R u24 Z1218 24),Z4816,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2146,Z5454,Z2146,Z2146⟩,⟨(R Z2994 u124 124),(R Z6408 u92 92),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4260,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1471 29),Z5086,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),Z5606,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3330,(R Z6600 u64 64),Z3330,Z3330⟩⟩,⟨⟨Z900,Z4424,Z900,Z900⟩,⟨(R u80 Z1642 80),Z5206,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2526 49),(R Z5954 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,(R Z6815 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7490 u92 92),(R u65 Z68 65)⟩,⟨Z1105,Z4752,Z1105,Z1105⟩,⟨Z1946,Z5353,Z1946,Z1946⟩,⟨Z2780,(R Z6196 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z293,Z4142,(R Z7767 u64 64),Z293⟩,⟨Z1309,Z4840,Z1309,Z1309⟩,⟨Z2189,Z5492,Z2189,Z2189⟩,⟨(R (R Z3046 u124 124) u127 127),Z6444,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4296,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),Z5108,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z5656,Z2382,Z2382⟩,⟨Z3382,Z6662,Z3382,Z3382⟩⟩,⟨⟨Z931,Z4464,Z931,Z931⟩,⟨Z1733,Z5228,Z1733,Z1733⟩,⟨(R u113 Z2558 113),(R (R Z5998 u68 68) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R (R Z6848 u68 68) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3978,(R Z7541 u104 104),(R (R Z139 u68 68) u75 75)⟩,⟨Z1146,Z4772,Z1146,Z1146⟩,⟨(R u103 Z2015 103),Z5384,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2877 120),(R Z6242 u75 75),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z325 u39 39),Z4171,(R Z7841 u64 64),(R Z325 u39 39)⟩,⟨Z1360,Z4869,Z1360,Z1360⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5527,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6526 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),Z4343,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1527 93),Z5132,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5700,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3460,(R Z6708 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z979,Z4520,Z979,Z979⟩,⟨Z1763,Z5252,Z1763,Z1763⟩,⟨(R u113 Z2605 113),(R Z6034 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3691,(R Z6893 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7001 u104 104),(R u65 Z19 65)⟩,⟨Z1003,Z4571,Z1003,Z1003⟩,⟨Z1831,Z5296,Z1831,Z1831⟩,⟨(R u49 Z2694 49),Z6092,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4014,(R (R Z7696 u64 64) u92 92),(R u65 Z239 65)⟩,⟨(R Z1198 u88 88),Z4800,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2056 u56 56),Z5434,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u60 Z2958 60),(R Z6372 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u24 Z359 24),Z4227,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1414,Z5068,Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z5587,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3304 120),(R Z6570 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 Z827 80),Z4386,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5181,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),Z5769,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,(R Z6797 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R (R Z7207 u74 74) u104 104),(R u1 Z36 1)⟩,⟨Z1065,Z4655,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5329,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,Z6148,Z2768,Z2768⟩⟩,⟨⟨Z277,Z4123,Z7736,Z277⟩,⟨(R (R u24 Z1227 24) u56 56),Z4821,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R Z2158 u44 44),Z5459,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2998 u124 124),Z6416,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z466,Z4270,Z466,Z466⟩,⟨(R (R u29 Z1483 29) u61 61),Z5091,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2338 45),Z5615,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,(R Z6612 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z907,Z4431,Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5211,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z5964 u68 68) u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,(R (R (R Z6831 u68 68) u92 92) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,Z7497,(R u1 Z89 1)⟩,⟨Z1114,Z4756,Z1114,Z1114⟩,⟨Z1950,Z5363,Z1950,Z1950⟩,⟨(R u63 Z2805 63),(R Z6210 u74 74),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z297,Z4151,(R Z7773 u104 104),Z297⟩,⟨Z1322,Z4847,Z1322,Z1322⟩,⟨(R Z2212 u44 44),Z5510,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6496 u92 92),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4316,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z5115,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5663,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3413,(R Z6672 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z936,Z4480,Z936,Z936⟩,⟨Z1737,Z5235,Z1737,Z1737⟩,⟨(R u49 Z2577 49),(R Z6010 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3647,(R (R Z6855 u64 64) u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3984,(R (R Z7545 u64 64) u104 104),(R Z162 u12 12)⟩,⟨(R u24 Z1151 24),Z4777,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2021 103),Z5401,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z6262 u75 75) u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4184,(R Z7848 u64 64),(R u103 Z333 103)⟩,⟨Z1369,Z4883,Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z5536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6534,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4348,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1531 93),Z5139,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5712,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3465,(R Z6717 u68 68),Z3465,Z3465⟩⟩,⟨⟨Z984,Z4531,Z984,Z984⟩,⟨Z1789,Z5259,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6048,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3710,Z6946,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,Z7025,(R u65 Z23 65)⟩,⟨(R u24 Z1008 24),Z4595,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1840 u44 44),Z5313,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2731,Z6114,Z2731,Z2731⟩⟩,⟨⟨Z255,Z4024,(R (R Z7710 u92 92) u104 104),Z255⟩,⟨(R u24 Z1203 24),Z4804,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),Z5441,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,Z6384,Z2978,Z2978⟩⟩,⟨⟨Z366,Z4234,Z366,Z366⟩,⟨(R u60 Z1420 60),Z5075,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2325 109),Z5592,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z6582,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4400,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),Z5195,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z5797,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3550,(R Z6803 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R (R Z7312 u75 75) u104 104),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z4676,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1928,Z5334,Z1928,Z1928⟩,⟨(R u120 Z2772 120),Z6156,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z285,Z4131,(R Z7743 u104 104),Z285⟩,⟨(R u93 Z1281 93),Z4828,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2164 108),Z5467,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6428,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z478,Z4276,Z478,Z478⟩,⟨(R u93 Z1487 93),Z5096,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z5623,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,(R Z6622 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z923,Z4442,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5216,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5978 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3616,(R (R Z6837 u68 68) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R Z7516 u92 92),(R u1 Z99 1)⟩,⟨Z1138,Z4761,Z1138,Z1138⟩,⟨Z1968,Z5368,Z1968,Z1968⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6218 u74 74),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z302,Z4162,(R Z7796 u64 64),Z302⟩,⟨Z1333,Z4853,Z1333,Z1333⟩,⟨(R u108 Z2223 108),Z5515,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u60 Z3067 60),(R Z6510 u92 92),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4322,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z5120,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5673,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3424,Z6680,Z3424,Z3424⟩⟩,⟨⟨Z959,Z4495,Z959,Z959⟩,⟨Z1753,Z5240,Z1753,Z1753⟩,⟨(R u49 Z2587 49),(R Z6018 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3661,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3990,(R (R Z7580 u92 92) u104 104),(R Z166 u12 12)⟩,⟨(R u24 Z1158 24),Z4784,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5418,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u49 Z2895 49),(R Z6278 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4196,Z340,Z340⟩,⟨Z1382,Z4892,Z1382,Z1382⟩,⟨(R u45 Z2303 45),Z5545,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3196,Z6546,Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4352,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1535 93),Z5146,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),Z5720,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,(R (R Z6723 u68 68) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z989,Z4535,Z989,Z989⟩,⟨(R u103 Z1808 103),Z5266,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R Z6060 u92 92),Z2628,Z2628⟩,⟨Z3722,(R Z6951 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,(R Z7087 u104 104),(R u65 Z27 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4601,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u108 Z1858 108),Z5317,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2751,(R Z6128 u92 92),Z2751,Z2751⟩⟩,⟨⟨Z262,Z4029,(R Z7724 u92 92),Z262⟩,⟨(R u24 Z1209 24),Z4811,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2122 109),Z5447,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6394,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z381 80),Z4248,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u60 Z1428 60),Z5079,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),Z5599,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,Z6592,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4404,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5199,Z1606,Z1606⟩,⟨Z2522,Z5809,Z2522,Z2522⟩,⟨Z3563,(R Z6809 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R (R (R Z7376 u64 64) u75 75) u104 104),(R u1 Z44 1)⟩,⟨Z1095,Z4702,Z1095,Z1095⟩,⟨Z1936,Z5342,Z1936,Z1936⟩,⟨(R u120 Z2776 120),(R Z6180 u74 74),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z289,Z4136,(R (R Z7747 u64 64) u104 104),Z289⟩,⟨(R u93 Z1293 93),Z4833,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2174 108),Z5475,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3016 63),Z6436,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z524,Z4290,Z524,Z524⟩,⟨(R u93 Z1491 93),Z5103,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z5641,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z6654,Z3359,Z3359⟩⟩,⟨⟨Z927,Z4450,Z927,Z927⟩,⟨Z1723,Z5223,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z5990 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,(R Z6842 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R (R Z7521 u64 64) u92 92),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),Z4768,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),Z5376,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2832 103),(R Z6226 u74 74),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z317,Z4166,(R Z7810 u104 104),Z317⟩,⟨(R (R Z1356 u74 74) u92 92),Z4861,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5522,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6518 u92 92),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z722 u74 74),Z4331,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u29 Z1507 29),Z5127,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5688,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3454,(R Z6688 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z969,Z4516,Z969,Z969⟩,⟨Z1759,Z5247,Z1759,Z1759⟩,⟨(R u49 Z2591 49),(R (R Z6026 u64 64) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3674,(R Z6876 u68 68),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3997,(R (R Z7587 u64 64) u92 92),(R u1 Z201 1)⟩,⟨Z1186,Z4788,Z1186,Z1186⟩,⟨(R u103 Z2029 103),Z5422,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2933 113),Z6350,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4204,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1401,Z5059,Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z5553,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3207,Z6554,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4370,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1555 29),Z5155,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z5736,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(R (R Z6730 u64 64) u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u24 Z994 24),Z4548,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1818,Z5272,Z1818,Z1818⟩,⟨(R u120 Z2661 120),(R Z6070 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3739,(R Z6983 u92 92),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43807 ok43807)
