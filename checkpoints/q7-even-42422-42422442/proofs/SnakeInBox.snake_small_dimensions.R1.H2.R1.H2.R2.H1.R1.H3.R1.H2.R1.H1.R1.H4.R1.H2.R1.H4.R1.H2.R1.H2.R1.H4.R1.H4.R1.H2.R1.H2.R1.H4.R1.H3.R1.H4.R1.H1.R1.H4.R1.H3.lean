import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s21573 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 954863187500105782) (lf 155659) (lf 155659)) (node (lf 11879702701) (lf 1062934733740933134) (lf 11879702701) (lf 11879702701)) (lf 134704470204565) (lf 13798732086116386258998)) (node (node (lf 7748434236364146507923) (lf 138550008840236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1130531060959739942) (lf 1515577) (lf 1515577)) (lf 6241820749) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 7822284264148849655836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 1044949473161969744) (lf 12953575607) (lf 12953575607)) (lf 7852564549) (lf 3391835)) (node (node (lf 860209) (lf 9371864822732938641460) (lf 860209) (lf 860209)) (node (lf 13758980235) (lf 9076770943156391444500) (lf 13758980235) (lf 13758980235)) (lf 139104127393965) (lf 14362894422))) (node (node (node (lf 7158066364012550996100) (lf 116561655914580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 1130522263658627092) (lf 31339638464533) (lf 31339638464533)) (lf 135804116164807) (lf 16577896633)) (node (node (lf 954862087049461892) (lf 138550545711156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558540946620442) (lf 972874286937866288) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1826911) (lf 3408159)) (node (node (lf 15033958556) (lf 900819991635869726) (lf 15033958556) (lf 15033958556)) (node (lf 12953559217) (lf 1071984265065775208) (lf 12953559217) (lf 12953559217)) (lf 7047274567) (lf 3309933)) (node (node (lf 59926403915789) (lf 9371900858127027437632) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 7674593222366639472676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718383) (lf 963859940924637212))) (node (node (node (lf 9597722763) (lf 1144052854756982908) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 1062934734277804054) (lf 134702591025301) (lf 134702591025301)) (lf 119311441764553) (lf 1040507)) (node (node (lf 963857191810515078) (lf 139650862661696) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224227824150015983770) (lf 1130522266074546232) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17114587295) (lf 3424567)) (node (node (lf 1026915284114751620) (lf 7527136367765052981292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 8559955859918876213260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9076870068535266164902) (lf 3449251)) (node (node (lf 8707709976289488437388) (lf 9371909871923351961676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065159822) (lf 8560226089090658467876) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 129757943038128) (lf 878297596391964716))) (node (node (node (lf 918828892453707908) (lf 13423067166) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 1062939682415673380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810587) (lf 2089087)) (node (node (lf 253979) (lf 123159664394326) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 1044942876092203076) (lf 12685058205) (lf 12685058205)) (lf 1876131) (lf 3211591)) (node (node (lf 319525) (lf 1144024268192858158) (lf 319525) (lf 319525)) (node (lf 128106595147973) (lf 6789077440436839301140) (lf 128106595147973) (lf 128106595147973)) (lf 13429788191944845590572) (lf 10940039198)) (node (node (lf 105015240155279) (lf 1130512367516958732) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309199059) (lf 9076861025044543668262) (lf 16309199059) (lf 16309199059)) (lf 16980549875) (lf 954858789453594670)))) (node (node (node (node (lf 1204357) (lf 1144014371850010678) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 738675560972320788) (lf 1466419) (lf 1466419)) (lf 9002984002601856041108) (lf 16577880279)) (node (node (lf 3557007381) (lf 112161863598126) (lf 3557007381) (lf 3557007381)) (node (lf 4362543159) (lf 1130534359494672422) (lf 4362543159) (lf 4362543159)) (lf 6241755165) (lf 3244301)) (node (node (lf 12819095695) (lf 7822338307344378200092) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 1130534362313244752) (lf 12819292335) (lf 12819292335)) (lf 15638241477) (lf 3408225)) (node (node (lf 11745468587) (lf 7896125297933001785398) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 7674584207470803320854) (lf 59928551710789) (lf 59928551710789)) (lf 1648378493627318318) (lf 16913031292))) (node (node (node (lf 11074183301) (lf 954875284275494988) (lf 11074183301) (lf 11074183301)) (node (lf 93089501971846011145191444) (lf 1130537656821645332) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 9076798002144061571270) (lf 16443580633)) (node (node (lf 3691241495) (lf 112162400469046) (lf 3691241495) (lf 3691241495)) (node (lf 1548443) (lf 1062946279485440048) (lf 1548443) (lf 1548443)) (lf 8523604055) (lf 3211559)) (node (node (lf 417827) (lf 7527136360068471586846) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1130534364192292972) (lf 581699) (lf 581699)) (lf 7986798631) (lf 3285391)) (node (node (lf 90673421238057828838834188) (lf 1144026468960944204) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027415751) (lf 7674638258362913259556) (lf 14027415751) (lf 14027415751)) (lf 16040927441) (lf 774708756708950046))) (node (node (node (lf 24740957888523) (lf 98966515908636) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857885867424759956) (lf 747687708499165220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564384969) (lf 2056427)) (node (node (lf 7896026205551422750854) (lf 15034024032) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 1130533261190987832) (lf 8389140541) (lf 8389140541)) (lf 15101321433) (lf 3359035)) (node (node (lf 3691372583) (lf 7896125292435443646508) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 7674584201973245181964) (lf 1630279) (lf 1630279)) (lf 15638257865) (lf 3416479)) (node (node (lf 61026184060967) (lf 1130481581190922252) (lf 61026184060967) (lf 61026184060967)) (node (lf 22549241932) (lf 9076734923155465437220) (lf 22549241932) (lf 22549241932)) (lf 16443662547) (lf 864785697394393132))) (node (node (node (lf 96217938911371) (lf 123155906297886) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091751) (lf 792724804284579878) (lf 105015777091751) (lf 105015777091751)) (lf 1826971) (lf 115457101795695841518534718)) (node (node (lf 1269899) (lf 139653010145376) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 1130534361507938372) (lf 16980091037) (lf 16980091037)) (lf 1990891) (lf 3178833)) (node (node (lf 7046832167) (lf 7527136372163099492404) (lf 7046832167) (lf 7046832167)) (node (lf 119311039013061) (lf 6789140490831622602772) (lf 119311039013061) (lf 119311039013061)) (lf 16980484331) (lf 11678277678)) (node (node (lf 7010555477762724118670) (lf 1130522263121756172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 9076626843361478115376) (lf 1744981) (lf 1744981)) (lf 16980549845) (lf 1144009973803499566)))) (node (node (node (node (lf 1204359) (lf 963875884313002048) (lf 1204359) (lf 1204359)) (node (lf 16308936883) (lf 792718756500865044) (lf 16308936883) (lf 16308936883)) (lf 65426915254343) (lf 17114783927)) (node (node (lf 117108525670547) (lf 139649654702126) (lf 117108525670547) (lf 117108525670547)) (node (lf 532537) (lf 828759098861748272) (lf 532537) (lf 532537)) (lf 16980386013) (lf 3424537)) (node (node (lf 15100797085) (lf 7527046288075924013086) (lf 15100797085) (lf 15100797085)) (node (lf 17114325167) (lf 1130531064315183192) (lf 17114325167) (lf 17114325167)) (lf 15906676901) (lf 3178857)) (node (node (lf 15772016811) (lf 954873085050912832) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 6789194535126662774806) (lf 59928820162573) (lf 59928820162573)) (lf 17114718439) (lf 774708756574732316))) (node (node (node (lf 10134610055) (lf 963886881576763476) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593222676) (lf 792718756635082774) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 9076798002144061472918) (lf 135256306680024)) (node (node (lf 10256777044239291965458) (lf 138550679928886) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564827) (lf 1130537658700693552) (lf 1564827) (lf 1564827)) (lf 1843423) (lf 3440943)) (node (node (lf 1466531) (lf 1135017067864358942) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1130537662861443182) (lf 1728707) (lf 1728707)) (lf 15638257863) (lf 3195253)) (node (node (lf 130304007577765) (lf 1135024767264325718) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027382927) (lf 7969822192339821985828) (lf 14027382927) (lf 14027382927)) (lf 15906709681) (lf 864780749256523806))) (node (node (node (lf 95118293049477) (lf 112160655638556) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 828752501791981604) (lf 1499191) (lf 1499191)) (lf 1008925627905638600) (lf 114852565098911132447113276)) (node (node (lf 729111) (lf 117661435084876) (lf 729111) (lf 729111)) (node (lf 4094009373) (lf 1130537659237564472) (lf 4094009373) (lf 4094009373)) (lf 843877) (lf 3408193)) (node (node (lf 127005875298439) (lf 7084360467899201519662) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 8707655913298387664908) (lf 15503794375) (lf 15503794375)) (lf 1925227) (lf 3359103)) (node (node (lf 61026049777679) (lf 738675560435449868) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 9076861023945032040484) (lf 15101206729) (lf 15101206729)) (lf 9224480056519836713138) (lf 954857689941966892))) (node (node (node (lf 10671480967) (lf 98967589650476) (lf 10671480967) (lf 10671480967)) (node (lf 105015642742935) (lf 882796796832153638) (lf 105015642742935) (lf 105015642742935)) (lf 2056395) (lf 1148555359906676926)) (node (node (lf 10478164998020038606868) (lf 9371657643955939688476) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 1044943975603830854) (lf 4362592287) (lf 4362592287)) (lf 1990819) (lf 3424597)) (node (node (lf 3825606693) (lf 9371810779537410097204) (lf 3825606693) (lf 3825606693)) (node (lf 8560262142083443769540) (lf 9076536755975767752724) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980484325) (lf 12886237248)) (node (node (lf 8781505959783715618958) (lf 1130538755796418572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 9076861042636729712710) (lf 64327135043605) (lf 64327135043605)) (lf 16443416757) (lf 918841538447507508)))) (node (node (node (node (lf 1335435) (lf 1144019869408149568) (lf 1335435) (lf 1335435)) (node (lf 8929043885775664726162) (lf 1130504671472320532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 103367511432038939215151126) (lf 140204310192311)) (node (node (lf 117110136283269) (lf 112162266251316) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 891809493645049904) (lf 12953526453) (lf 12953526453)) (lf 14832803997) (lf 3473693)) (node (node (lf 15033680028) (lf 900818892124225566) (lf 15033680028) (lf 15033680028)) (node (lf 11806208975238779568176) (lf 1130537661385048152) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9003074085041038983332) (lf 3178861)) (node (node (lf 24741897609229) (lf 7896125303430559924288) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 9002983967960930648086) (lf 114912724033677) (lf 114912724033677)) (lf 17114718383) (lf 819744752848519196))) (node (node (node (lf 13355901063) (lf 1135024764781297750) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447589) (lf 891797948437413910) (lf 103916265447589) (lf 103916265447589)) (lf 5973401685) (lf 135255501242552)) (node (node (lf 100615985488007) (lf 116561118134336) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 1130511270958104632) (lf 2056371) (lf 2056371)) (lf 17114587351) (lf 3424565)) (node (node (lf 125906229502117) (lf 9371864810638310735902) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 6051198665889813790732) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015) (lf 3211639)) (node (node (lf 8707709976289488486564) (lf 7896161338824648720460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040648847) (lf 9076626836764408348708) (lf 16040648847) (lf 16040648847)) (lf 130857723297968) (lf 1008895937332641822))) (node (node (node (lf 918820095354028164) (lf 138548935098396) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 30239992635415) (lf 1130517866685792292) (lf 30239992635415) (lf 30239992635415)) (lf 1827037) (lf 1139548161054703804)) (node (node (lf 5973155861) (lf 117661971955796) (lf 5973155861) (lf 5973155861)) (node (lf 12953559213) (lf 1130512371275055172) (lf 12953559213) (lf 12953559213)) (lf 106994141370981130044981282) (lf 3227973)) (node (node (lf 1035927981061849222) (lf 9371765740242601426990) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430036103) (lf 7674584203072756809742) (lf 14430036103) (lf 14430036103)) (lf 9224444023324234301610) (lf 3473791)) (node (node (lf 97318524510375) (lf 1130500272888872972) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206733) (lf 9076590809066900946982) (lf 15101206733) (lf 15101206733)) (lf 13724936101522781798452) (lf 810743601377476654))) (node (node (node (lf 10134659219) (lf 112161729380396) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1130517866820010022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510321749) (lf 8523620417)) (node (node (lf 12684861589) (lf 900818891990007836) (lf 12684861589) (lf 12684861589)) (node (lf 8523341879) (lf 1130534361642156102) (lf 8523341879) (lf 8523341879)) (lf 7852597349) (lf 3408215)) (node (node (lf 7046897701) (lf 1008916279774150708) (lf 7046897701) (lf 7046897701)) (node (lf 1044953874766045382) (lf 6789194534027151147028) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16980484269) (lf 1638595)) (node (node (lf 35737416622125) (lf 792718756098211854) (lf 35737416622125) (lf 35737416622125)) (lf 134704738771141) (lf 2023543) (lf 1135006073083625524))))) (node (node (node (node (node (lf 1161964990027153418) (lf 963870386754863158) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 12953460911) (lf 1071941932995690510) (lf 12953460911) (lf 12953460911)) (lf 9003002018649834406084) (lf 13798700558169410289718)) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1062940781927301158) (lf 35737953558581) (lf 35737953558581)) (lf 8389369941) (lf 3449251)) (node (node (lf 10551960982613777399822) (lf 9371810766343270563868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 1130531063778312272) (lf 12953575599) (lf 12953575599)) (lf 7852564517) (lf 3490139)) (node (node (lf 860217) (lf 7527136373262611120182) (lf 860217) (lf 860217)) (node (lf 1925323) (lf 9076861015148939018260) (lf 1925323) (lf 1925323)) (lf 9298226494919463764140) (lf 15033720928))) (node (node (node (lf 10000375941) (lf 138551888470140) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 1044920335634071572) (lf 64325255864357) (lf 64325255864357)) (lf 118211661586583) (lf 16577798361)) (node (node (lf 7822230220957683957892) (lf 139650057355316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564861) (lf 1130522265537675312) (lf 1564861) (lf 1564861)) (lf 6510338135) (lf 3440927)) (node (node (lf 303139) (lf 7527091324072197799966) (lf 303139) (lf 303139)) (node (lf 12953526449) (lf 1130534363923857512) (lf 12953526449) (lf 12953526449)) (lf 7986864231) (lf 3162479)) (node (node (lf 90671650296583557193433100) (lf 9371909865326282195008) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 7969741127546529169444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040960233) (lf 1134996726765027356))) (node (node (node (lf 11476787339) (lf 1144052856904466556) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 1130533258909286422) (lf 134702322458773) (lf 134702322458773)) (lf 14564384981) (lf 2072827)) (node (node (lf 963870386419851410) (lf 13691846732) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575925) (lf 1044936279022436408) (lf 4362575925) (lf 4362575925)) (lf 1843297) (lf 3473719)) (node (node (lf 1026919682161262724) (lf 918844286689706028) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 6125057699778824273932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908841) (lf 3187075)) (node (node (lf 1433647) (lf 9372081008709192351820) (lf 1433647) (lf 1433647)) (node (lf 1071978771065127054) (lf 8707800041680603316260) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1990771) (lf 810742501865848876))) (node (node (node (lf 1171471) (lf 112160789856286) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 1071946881670430756) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1827027) (lf 8523800687)) (node (node (lf 1286299) (lf 138552827412566) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 1130531062973005892) (lf 16980091061) (lf 16980091061)) (lf 1990887) (lf 3227975)) (node (node (lf 7046750245) (lf 7527091336166825705524) (lf 7046750245) (lf 7046750245)) (node (lf 119311039013063) (lf 7969669061156398088212) (lf 119311039013063) (lf 119311039013063)) (lf 13429720636300764741676) (lf 13087522846)) (node (node (lf 131403519221903) (lf 936833944040112140) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309215443) (lf 7969822198936891752496) (lf 16309215443) (lf 16309215443)) (lf 16443662549) (lf 954870335063883822)))) (node (node (node (node (lf 1335429) (lf 109964250579008) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 1130493676355878932) (lf 3691421747) (lf 3691421747)) (lf 9003002017000365523092) (lf 16577880247)) (node (node (lf 5704491029) (lf 117659421818926) (lf 5704491029) (lf 5704491029)) (node (lf 466999) (lf 1098969578946330662) (lf 466999) (lf 466999)) (lf 8389369885) (lf 3244303)) (node (node (lf 14966841503) (lf 9298077833243826683932) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 1130537660848177232) (lf 12819292319) (lf 12819292319)) (lf 15638241445) (lf 3514795)) (node (node (lf 11611234443) (lf 9298077847537477845046) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 7969732112650693017622) (lf 42336231399437) (lf 42336231399437)) (lf 17114718443) (lf 17046986878))) (node (node (node (lf 13221666949) (lf 1135019267223158860) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337380) (lf 1130538756333289492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8191327264458147414166) (lf 16443580601)) (node (node (lf 5838725143) (lf 116560447045686) (lf 5838725143) (lf 5838725143)) (node (lf 2056381) (lf 1130533260654116912) (lf 2056381) (lf 2056381)) (lf 6376054815) (lf 3227943)) (node (node (lf 1351843) (lf 7822284265248361283614) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1130537662727225452) (lf 1614019) (lf 1614019)) (lf 6912794663) (lf 3309935)) (node (node (lf 97318390292645) (lf 1135023667752697940) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730827) (lf 7969786163542802956324) (lf 16040730827) (lf 16040730827)) (lf 16040927409) (lf 783715955963707422))) (node (node (node (lf 42334217805837) (lf 100066027552796) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 1130494776941264932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101272277) (lf 2072701)) (node (node (lf 188437) (lf 16913072252) (lf 188437) (lf 188437)) (node (lf 4094074925) (lf 1071957876786708536) (lf 4094074925) (lf 4094074925)) (lf 15101305049) (lf 3391803)) (node (node (lf 10847144912193109418018) (lf 9298077842039919706156) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 179227241013314) (lf 6494001588452941152268) (lf 179227241013314) (lf 179227241013314)) (lf 1908965) (lf 3441021)) (node (node (lf 61026184060943) (lf 666609718919331852) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432137) (lf 8560262117887677497380) (lf 14027432137) (lf 14027432137)) (lf 16443662515) (lf 918828887084204067))) (node (node (node (lf 10671480971) (lf 138549069316126) (lf 10671480971) (lf 10671480971)) (node (lf 101717107859607) (lf 1130500274633703462) (lf 101717107859607) (lf 101717107859607)) (lf 1728715) (lf 1148555360443678942)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1130537660042870852) (lf 1564735) (lf 1564735)) (lf 1925315) (lf 3211601)) (node (node (lf 466983) (lf 7822284277342989189172) (lf 466983) (lf 466983)) (node (lf 128107132035269) (lf 7674584206371291693076) (lf 128107132035269) (lf 128107132035269)) (lf 15906726093) (lf 12080930868)) (node (node (lf 8781505959783715651750) (lf 1044920335097200652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610181) (lf 9076861030542101807152) (lf 64327403610181) (lf 64327403610181)) (lf 16980549813) (lf 819754099167117364)))) (node (node (node (node (lf 1335431) (lf 1008911880586788928) (lf 1335431) (lf 1335431)) (node (lf 12282388627) (lf 1130500273425743892) (lf 12282388627) (lf 12282388627)) (lf 48934106488855) (lf 16577781975)) (node (node (lf 99516339626117) (lf 100067638165556) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 1130504673351368752) (lf 106115288719541) (lf 106115288719541)) (lf 15101304989) (lf 3375389)) (node (node (lf 15101075615) (lf 900815593589293086) (lf 15101075615) (lf 15101075615)) (node (lf 17114325151) (lf 1062968269717995608) (lf 17114325151) (lf 17114325151)) (lf 16443547845) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 1135017070146060352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625468997) (lf 9076590800270807924758) (lf 59929625468997) (lf 59929625468997)) (lf 1958119) (lf 783715955829489692))) (node (node (node (lf 11208351879) (lf 1135023665269669972) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 828747553654112278) (lf 101716973740197) (lf 101716973740197)) (lf 9076798001593970114710) (lf 135256306679992)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 1107982275759226928) (lf 2056383) (lf 2056383)) (lf 17114603743) (lf 3457327)) (node (node (lf 1351717) (lf 7822338308443889827870) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1130538762373087342) (lf 1613893) (lf 1613893)) (lf 15638257831) (lf 3277173)) (node (node (lf 103915460010125) (lf 1144031966519083094) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730767) (lf 8560118002699601379364) (lf 16040730767) (lf 16040730767)) (lf 15906513073) (lf 918823944785068062))) (node (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 1130504672546062372) (lf 31339772698647) (lf 31339772698647)) (lf 761939) (lf 139104664527069)) (node (node (lf 5973155863) (lf 123158993305676) (lf 5973155863) (lf 5973155863)) (node (lf 8389107757) (lf 1107986673805738040) (lf 8389107757) (lf 8389107757)) (lf 876645) (lf 3547567)) (node (node (lf 819750800901554310) (lf 7527082325669036064814) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 8707691942095406694412) (lf 127008023060679) (lf 127008023060679)) (lf 7449976939) (lf 3383707)) (node (node (lf 91276186993368266130636814) (lf 747682759690207244) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712329) (lf 6789194543922755797030) (lf 1712329) (lf 1712329)) (lf 2007157) (lf 1008900885470511148))) (node (node (node (lf 11745222791) (lf 100067101294636) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 1130511269750145062) (lf 135801968320663) (lf 135801968320663)) (lf 1663131) (lf 9408965512754617893054)) (node (node (lf 10478164998020038606860) (lf 7527046286976412385308) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523358271) (lf 1130531063107223622) (lf 8523358271) (lf 8523358271)) (lf 8929278100447367282850) (lf 3490133)) (node (node (lf 401445) (lf 918844287226576948) (lf 401445) (lf 401445)) (node (lf 972891882211819716) (lf 6494001592850987663380) (lf 972891882211819716) (lf 972891882211819716)) (lf 15906676941) (lf 13087801408)) (node (node (lf 8781505959233624260750) (lf 698140415144149006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762089264516544363790356) (lf 9076861052532334362712) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664330421) (lf 954862087988478004)))) (node (node (node (node (lf 1597579) (lf 1144021520621748288) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 1130512368053829652) (lf 1482805) (lf 1482805)) (lf 135804250415303) (lf 9372058511608756486326)) (node (node (lf 810733704834072708) (lf 116560312827956) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 1130512369932877872) (lf 105565532897460) (lf 105565532897460)) (lf 16980353229) (lf 3490077)) (node (node (lf 123158188507292) (lf 7527082316872943042590) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575609) (lf 1130538760896692312) (lf 12953575609) (lf 12953575609)) (lf 1892455) (lf 3195245)) (node (node (lf 26941055082509) (lf 9298077853035035983936) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 9076861016248450646038) (lf 130305886822541) (lf 130305886822541)) (lf 1958063) (lf 864780749122306076))) (node (node (node (lf 13356032135) (lf 1144031966183538774) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447573) (lf 1130522263792844822) (lf 103916265447573) (lf 103916265447573)) (lf 6510288983) (lf 134155989614776)) (node (node (lf 118208171532423) (lf 117660629778496) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 1130512370469748792) (lf 1400987) (lf 1400987)) (lf 14967038111) (lf 3506485)) (node (node (lf 125905692565637) (lf 9371909846634584522782) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 6493920523659648335884) (lf 125907840344261) (lf 125907840344261)) (lf 16577781959) (lf 3252619)) (node (node (lf 8707655931444491223180) (lf 9298113888429124780108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159878) (lf 7674728330355460833316) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1071986469257216176) (lf 1134996726899245086))) (node (node (node (lf 918828891447050372) (lf 139648446742556) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633159703) (lf 972867689868099620) (lf 65424633159703) (lf 65424633159703)) (lf 1810643) (lf 1139548161054572732)) (node (node (lf 729145) (lf 123159530176596) (lf 729145) (lf 729145)) (node (lf 12953559197) (lf 936856485035114564) (lf 12953559197) (lf 12953559197)) (lf 1892581) (lf 3260741)) (node (node (lf 8486322024707295297670) (lf 9298023799943902789678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 9076861011850404134926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941613) (lf 3506559)) (node (node (lf 105015240155303) (lf 828747552983023628) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206729) (lf 8560118003799113007142) (lf 15101206729) (lf 15101206729)) (lf 13724936101522781667380) (lf 819750800632234030))) (node (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 972868789379727398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321741) (lf 8389402689)) (node (node (lf 8117414155484147122316) (lf 7822239228152575868956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 1130537660177088582) (lf 4228243487) (lf 4228243487)) (lf 7047258181) (lf 3424599)) (node (node (lf 860197) (lf 1144024268595511348) (lf 860197) (lf 860197)) (node (lf 1044953874766045380) (lf 7969822183543728963604) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 15906480301) (lf 13691805772)) (node (node (lf 4362477615) (lf 1130517865209397262) (lf 4362477615) (lf 4362477615)) (lf 119311307415701) (lf 69826975031351) (lf 1144013272338382900))))) (node (node (node (node (node (lf 1106053) (lf 1008906383028650038) (lf 1106053) (lf 1106053)) (node (lf 12953460909) (lf 1130534357884059662) (lf 12953460909) (lf 12953460909)) (lf 8117540287063797563540) (lf 13798732086115580952630)) (node (node (lf 1946329107) (lf 105564793733166) (lf 1946329107) (lf 1946329107)) (node (lf 3825655861) (lf 1130533259983028262) (lf 3825655861) (lf 3825655861)) (lf 6241820701) (lf 3514795)) (node (node (lf 10671546511) (lf 918844285615964188) (lf 10671546511) (lf 10671546511)) (node (lf 12953575583) (lf 1062963871671484496) (lf 12953575583) (lf 12953575583)) (lf 15906709733) (lf 3318163)) (node (node (lf 1400875) (lf 963880283634581558) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9076897043945958047764) (lf 1679437) (lf 1679437)) (lf 1957999) (lf 15033983072))) (node (node (node (lf 11074117765) (lf 139651400097918) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 1130531059751780372) (lf 64325255864341) (lf 64325255864341)) (lf 135804653068487) (lf 16577798329)) (node (node (lf 954862087519248516) (lf 105565330604086) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548467) (lf 1044931880975925296) (lf 1548467) (lf 1548467)) (lf 8523620447) (lf 3473695)) (node (node (lf 319523) (lf 9297978755151535980574) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 1130537662458789992) (lf 869299194305118384) (lf 869299194305118384)) (lf 7449927751) (lf 3211631)) (node (node (lf 90673421238059478307651620) (lf 954875284611039308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 8560036937906308562980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040960209) (lf 1135014318951071772))) (node (node (node (lf 13624270987) (lf 86871887822876) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 1071941933532561430) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709622509769) (lf 2089211)) (node (node (lf 963870385950048390) (lf 14228717652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 1130531062167699512) (lf 4362575917) (lf 4362575917)) (lf 6510288977) (lf 3506487)) (node (node (lf 8412526040113556504708) (lf 1008916279237279788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 6493992581253686394892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 197919140266084) (lf 3219847)) (node (node (lf 26941189349415) (lf 8265105231896812109908) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978770662473870) (lf 8781587017975575740452) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986913395) (lf 878300894926897196))) (node (node (node (lf 148437156880394) (lf 116558836432926) (lf 148437156880394) (lf 148437156880394)) (node (lf 93696104730989123407757334) (lf 1130537657895387172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827019) (lf 69826975227999)) (node (node (lf 1302683) (lf 139652339056726) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 1062957274601717828) (lf 12684992669) (lf 12684992669)) (lf 1892547) (lf 3260743)) (node (node (lf 3825606695) (lf 7822239241346715402292) (lf 3825606695) (lf 3825606695)) (node (lf 128107132035271) (lf 9002686729286012026900) (lf 128107132035271) (lf 128107132035271)) (lf 13429788191944845393964) (lf 11544059948)) (node (node (lf 96218744414351) (lf 1130517865075179532) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 8560118009296671146032) (lf 14430134419) (lf 14430134419)) (lf 16443662517) (lf 1008901984982138926)))) (node (node (node (node (lf 1597573) (lf 918839888039215168) (lf 1597573) (lf 1597573)) (node (lf 12282405043) (lf 747682760227078164) (lf 12282405043) (lf 12282405043)) (lf 9003002018649834291348) (lf 17114783975)) (node (node (lf 5704687637) (lf 123156980039726) (lf 5704687637) (lf 5704687637)) (node (lf 4362543157) (lf 1130537658029604902) (lf 4362543157) (lf 4362543157)) (lf 15101305045) (lf 3277079)) (node (node (lf 8191210140077751713934) (lf 9371864809538799108124) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 1130538760359821392) (lf 17114325175) (lf 17114325175)) (lf 16443613413) (lf 3162467)) (node (node (lf 15772000427) (lf 9371864823832450269238) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 6494001593950499291158) (lf 59928820162629) (lf 59928820162629)) (lf 1958123) (lf 17047249022))) (node (node (node (lf 13221798021) (lf 1135019269370642508) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 738675561106538518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076798002144061571222) (lf 16443449529)) (node (node (lf 5838921751) (lf 117659958689846) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 1071953478740197424) (lf 1564851) (lf 1564851)) (lf 8523603999) (lf 3391789)) (node (node (lf 1368227) (lf 954873082769211422) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1108015261108060268) (lf 1630403) (lf 1630403)) (lf 16040927463) (lf 3482023)) (node (node (lf 103915728511141) (lf 1144030867007455316) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966988999) (lf 8560081973902582349860) (lf 14966988999) (lf 14966988999)) (lf 16040730801) (lf 810737553727979550))) (node (node (node (lf 1206988891270258698) (lf 105563585773596) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9002857884217955877012) (lf 792723704772952100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14564368585) (lf 8389566573)) (node (node (lf 5972877333) (lf 17047289982) (lf 5972877333) (lf 5972877333)) (node (lf 4094074909) (lf 1130534360702631992) (lf 4094074909) (lf 4094074909)) (lf 15101272273) (lf 3506491)) (node (node (lf 100617059360903) (lf 9371864818334892130348) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468229559387742274) (lf 6789149493632830849036) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 15638241481) (lf 3506557)) (node (node (lf 25841409253391) (lf 698140415009931276) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206733) (lf 8781623046772594769956) (lf 15101206733) (lf 15101206733)) (lf 16577880275) (lf 918828892922937388))) (node (node (node (lf 11745222795) (lf 139648580960286) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 828753601303609382) (lf 135802102669479) (lf 135802102669479)) (lf 2056403) (lf 1148555360443678910)) (node (node (lf 10478020865789331144716) (lf 6715326497336932417564) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 1130538759554515012) (lf 4362592311) (lf 4362592311)) (lf 1925283) (lf 3244369)) (node (node (lf 7046897703) (lf 8265006135112823734324) (lf 7046897703) (lf 7046897703)) (node (lf 128107668906181) (lf 7969732111551181389844) (lf 128107668906181) (lf 128107668906181)) (lf 15906726061) (lf 13087703092)) (node (node (lf 8781442908838841073806) (lf 1130531059214909452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 8707908139066776682552) (lf 48933972254741) (lf 48933972254741)) (lf 16443547861) (lf 864790095440904244)))) (node (node (node (node (lf 1597575) (lf 1135012670153392192) (lf 1597575) (lf 1597575)) (node (lf 16308953267) (lf 828747553519894548) (lf 16308953267) (lf 16308953267)) (lf 65426915254295) (lf 16577781943)) (node (node (lf 117108525670533) (lf 105565196386356) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 882802294390292528) (lf 12416639157) (lf 12416639157)) (lf 14832804045) (lf 3391773)) (node (node (lf 15101075613) (lf 6715425577628246376478) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 1130533263338471512) (lf 1581121) (lf 1581121)) (lf 16443547813) (lf 3228009)) (node (node (lf 1417261) (lf 1144024269400817728) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7969822184643240591382) (lf 59928551661581) (lf 59928551661581)) (lf 16040911023) (lf 810737553593761820))) (node (node (node (lf 13355835527) (lf 1135023667417153620) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740181) (lf 1130504671606538262) (lf 101716973740181) (lf 101716973740181)) (lf 1777753) (lf 135256306548920)) (node (node (lf 118208171532435) (lf 13423345728) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 1130538758212337712) (lf 1466539) (lf 1466539)) (lf 15101321375) (lf 3375413)) (node (node (lf 3557138469) (lf 7896125284738862252062) (lf 3557138469) (lf 3557138469)) (node (lf 1459221259950268482) (lf 1130538762775740532) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 16577847527) (lf 3309941)) (node (node (lf 130303739076749) (lf 1144037464077221984) (lf 130303739076749) (lf 130303739076749)) (node (lf 13624729743) (lf 8707691955289546227748) (lf 13624729743) (lf 13624729743)) (lf 15638077617) (lf 954852741804097566))) (node (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 882795697320525860) (lf 65424767508519) (lf 65424767508519)) (lf 679963) (lf 139104664527037)) (node (node (lf 466965) (lf 138552156323916) (lf 466965) (lf 466965)) (node (lf 8389107741) (lf 1130538758749208632) (lf 8389107741) (lf 8389107741)) (lf 942181) (lf 3178821)) (node (node (lf 1035927981531652258) (lf 9297969756748374245422) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127007083520135) (lf 9076861010750892507148) (lf 127007083520135) (lf 127007083520135)) (lf 16040960235) (lf 3408255)) (node (node (lf 91277957943850287122169894) (lf 1130494775330652172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1843409) (lf 7969786164642314584102) (lf 1843409) (lf 1843409)) (lf 68727329169461) (lf 1135001675037114412))) (node (node (node (lf 11745353871) (lf 105564659515436) (lf 11745353871) (lf 11745353871)) (node (lf 7010591510958326464662) (lf 1130512369261789222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224371956932425629850) (lf 8523849825)) (node (node (lf 85837127663780156267462668) (lf 6715425576528734748700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 1062958374113345606) (lf 4228309039) (lf 4228309039)) (lf 1876069) (lf 3539285)) (node (node (lf 7046832165) (lf 954873084245606452) (lf 7046832165) (lf 7046832165)) (node (lf 1044949476249747652) (lf 6789149498030877360148) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15906676909) (lf 1638435)) (node (node (lf 1450033) (lf 747682759824424974) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 9076861061328427384936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134705544077493) (lf 963869287243235380)))) (node (node (node (node (lf 1335443) (lf 112163608428579) (lf 1335443) (lf 1335443)) (node (lf 64325255864371) (lf 1130517865612050452) (lf 64325255864371) (lf 64325255864371)) (lf 119311441649815) (lf 16577896681)) (node (node (lf 954848892909928580) (lf 117659824472116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516147) (lf 936845489918836784) (lf 516147) (lf 516147)) (lf 14832738461) (lf 3522845)) (node (node (lf 123158188507292) (lf 7822230222052832739358) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575601) (lf 1062977065811017832) (lf 12953575601) (lf 12953575601)) (lf 7449944167) (lf 3244397)) (node (node (lf 59926672416805) (lf 9371864829330008408128) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 6494001601647080685604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718443) (lf 918841536836894748))) (node (node (node (lf 891803995751956615) (lf 1135030262339436640) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 101716973625493) (lf 1044920335768289302) (lf 101716973625493) (lf 101716973625493)) (lf 6510288981) (lf 2056315)) (node (node (lf 118209782210711) (lf 123158187999296) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 1130517868027969592) (lf 2056363) (lf 2056363)) (lf 2089183) (lf 3359031)) (node (node (lf 810742502000967812) (lf 7527082324569524437036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 6789068428839538032652) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927) (lf 3277175)) (node (node (lf 8707709976289488486540) (lf 9371900864724097204300) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 999913480043151502) (lf 7674737337554715590692) (lf 999913480043151502) (lf 999913480043151502)) (lf 130857723101360) (lf 1144003926154002462))) (node (node (node (lf 918828892453707914) (lf 94568603549726) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93694038668630720082395158) (lf 1044925283906158628) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810635) (lf 1139548160517701820)) (node (node (lf 1261056277933637652) (lf 138552693194836) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980123837) (lf 1130517868833275972) (lf 16980123837) (lf 16980123837)) (lf 1925349) (lf 3293509)) (node (node (lf 3288653861) (lf 9371810776238875213870) (lf 3288653861) (lf 3288653861)) (node (lf 114912455614661) (lf 6124994653782087483412) (lf 114912455614661) (lf 114912455614661)) (lf 68726792233005) (lf 10940022812)) (node (node (lf 97318524477583) (lf 1130504670935449612) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 8781478932684030279718) (lf 5839167571) (lf 5839167571)) (lf 13724904574675183108148) (lf 864786796906020910))) (node (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1130522264866586662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389402717) (lf 3162371)) (node (node (lf 1302559) (lf 900825489059872796) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 1130538759688732742) (lf 8523341871) (lf 8523341871)) (lf 7852630117) (lf 3490135)) (node (node (lf 466993) (lf 7822338320538517733428) (lf 466993) (lf 466993)) (node (lf 1679563) (lf 8560117993903508357140) (lf 1679563) (lf 1679563)) (lf 139104127590605) (lf 14228414548)) (node (node (lf 4362477613) (lf 1044920335231418382) (lf 4362477613) (lf 4362477613)) (lf 134704738771093) (lf 13798732086116386390102) (lf 864791194952532022))))) (node (node (node (node (node (lf 1138821) (lf 1135007172595253302) (lf 1138821) (lf 1138821)) (node (lf 105564995961004) (lf 698140415546802196) (lf 105564995961004) (lf 105564995961004)) (lf 9003002018649834406036) (lf 17114783987)) (node (node (lf 29139004465171) (lf 13423198254) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655861) (lf 1071947981182058534) (lf 3825655861) (lf 3825655861)) (lf 8389369933) (lf 3195149)) (node (node (lf 12819095703) (lf 954873082634993692) (lf 12819095703) (lf 12819095703)) (node (lf 17114341567) (lf 1130533262801600592) (lf 17114341567) (lf 17114341567)) (lf 16443580645) (lf 3375457)) (node (node (lf 3154485291) (lf 7822338321638029361206) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 6789140491931134230550) (lf 44535388921869) (lf 44535388921869)) (lf 13503584176538450182190) (lf 16912769148))) (node (node (node (lf 13221601413) (lf 954875282128011340) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 1062934734143586324) (lf 64324987297813) (lf 64324987297813)) (lf 135804116066455) (lf 16577667257)) (node (node (lf 1237015) (lf 13423263798) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 1130531061630828592) (lf 1548459) (lf 1548459)) (lf 6510338079) (lf 3490079)) (node (node (lf 352291) (lf 9371765731446508404766) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1130538761970434152) (lf 565315) (lf 565315)) (lf 7986798663) (lf 3244399)) (node (node (lf 90673421238059478307651596) (lf 1135019269706186828) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 6789194542823244169252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040960177) (lf 1144003926019784732))) (node (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 1130538756467507222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101272279) (lf 2056435)) (node (node (lf 963870386419851398) (lf 14362935382) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575901) (lf 1062950677531951160) (lf 4362575901) (lf 4362575901)) (lf 12986944728738600517712) (lf 3522871)) (node (node (lf 1368103) (lf 7822338316140471222316) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 6789140486433576091660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908967) (lf 3391869)) (node (node (lf 26941189316623) (lf 138002668584987) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 9002947946860493013028) (lf 1712209) (lf 1712209)) (lf 16577896691) (lf 819749701120606252))) (node (node (node (lf 148437157003279) (lf 117658348077086) (lf 148437157003279) (lf 148437157003279)) (node (lf 101717107957927) (lf 1107975678689460260) (lf 101717107957927) (lf 101717107957927)) (lf 2056415) (lf 69826975227967)) (node (node (lf 1269907) (lf 138553498501216) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 1130533261996294212) (lf 16980091053) (lf 16980091053)) (lf 1892515) (lf 3293511)) (node (node (lf 401447) (lf 900825490670485556) (lf 401447) (lf 401447)) (node (lf 128107668906183) (lf 6493992585651732906004) (lf 128107668906183) (lf 128107668906183)) (lf 13429788191944442740780) (lf 13087637548)) (node (node (lf 131403384938639) (lf 972862741059141644) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 8707691961886615994416) (lf 16309182611) (lf 16309182611)) (lf 16980549861) (lf 1135002774548742190)))) (node (node (node (node (lf 1138823) (lf 954868685058244672) (lf 1138823) (lf 1138823)) (node (lf 12148170899) (lf 1130494775867523092) (lf 12148170899) (lf 12148170899)) (lf 1761367) (lf 17114783959)) (node (node (lf 46732801187861) (lf 138550143057966) (lf 46732801187861) (lf 46732801187861)) (node (lf 466997) (lf 1130538757541249062) (lf 466997) (lf 466997)) (lf 15101305037) (lf 3375385)) (node (node (lf 12953313437) (lf 9372080982320913285148) (lf 12953313437) (lf 12953313437)) (node (lf 12819226783) (lf 1044953871208480856) (lf 12819226783) (lf 12819226783)) (lf 15906676933) (lf 3195235)) (node (node (lf 11745452171) (lf 9371909859828724056118) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 6789149499130388987926) (lf 44535388872717) (lf 44535388872717)) (lf 16040943791) (lf 734173611149213724))) (node (node (node (lf 882795696851353733) (lf 1144026466477916236) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 93091568007182266614972436) (lf 747682760361295894) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 9076770979996205891734) (lf 15638143161)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 1098975076504469552) (lf 1564843) (lf 1564843)) (lf 15101321431) (lf 3457325)) (node (node (lf 1400995) (lf 963880282023968798) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1130538762238869612) (lf 1663171) (lf 1663171)) (lf 16577798375) (lf 3178869)) (node (node (lf 97318390243469) (lf 1008923977697722454) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730823) (lf 7674674287159932289060) (lf 16040730823) (lf 16040730823)) (lf 15906709713) (lf 819744752982736926))) (node (node (node (lf 1207006484530044938) (lf 13423050780) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 9002857885867424645268) (lf 1130500274499485732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101272265) (lf 68727329366077)) (node (node (lf 466967) (lf 116561923440716) (lf 466967) (lf 466967)) (node (lf 8389107765) (lf 1098979474550980664) (lf 8389107765) (lf 8389107765)) (lf 1013431976714764496) (lf 3375425)) (node (node (lf 127005875364007) (lf 9372080991117006307372) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 6789194529629104635916) (lf 14430052551) (lf 14430052551)) (lf 1908937) (lf 3539325)) (node (node (lf 61026049810471) (lf 1130485979237498892) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712333) (lf 9076770951952484466724) (lf 1712333) (lf 1712333)) (lf 16309182643) (lf 918841537910636588))) (node (node (node (lf 96217938911367) (lf 95669054717996) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 1130504672680280102) (lf 100617327796375) (lf 100617327796375)) (lf 1728667) (lf 1148555360443547838)) (node (node (lf 10478164980977407000588) (lf 7084261378811794538524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 1130517868967493702) (lf 4362592303) (lf 4362592303)) (lf 1990851) (lf 3391829)) (node (node (lf 860199) (lf 9298023803242437673012) (lf 860199) (lf 860199)) (node (lf 128107668971721) (lf 9002749779680795328532) (lf 128107668971721) (lf 128107668971721)) (lf 139104127639757) (lf 12215148598)) (node (node (lf 8781505959783715651726) (lf 1062934733606715404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610133) (lf 9076861034940148318264) (lf 64327403610133) (lf 64327403610133)) (lf 16443547829) (lf 918833290969448500)))) (node (node (node (node (lf 1204363) (lf 1135014321366990912) (lf 1204363) (lf 1204363)) (node (lf 16308920467) (lf 828743703551475732) (lf 16308920467) (lf 16308920467)) (lf 65426780905495) (lf 16577650871)) (node (node (lf 117110136348821) (lf 13423247412) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 1130511270421233712) (lf 12953526455) (lf 12953526455)) (lf 16980353237) (lf 3440925)) (node (node (lf 12886196380) (lf 7084360459103108497438) (lf 12886196380) (lf 12886196380)) (node (lf 4362543153) (lf 1130534362850115672) (lf 4362543153) (lf 4362543153)) (lf 15369543845) (lf 3309929)) (node (node (lf 26941055131685) (lf 7822338327135587500096) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 8781478923887937257494) (lf 130306155323589) (lf 130306155323589)) (lf 2089199) (lf 878300893853155356))) (node (node (node (lf 11208417415) (lf 1144030864524427348) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 1130511268676403222) (lf 134702322573461) (lf 134702322573461)) (lf 53332287348821) (lf 1108019664322756792)) (node (node (lf 118209782145171) (lf 112163071557696) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 882806692436803640) (lf 1466523) (lf 1466523)) (lf 1827031) (lf 3391797)) (node (node (lf 99517413499013) (lf 9298077834343338311710) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459221260487139394) (lf 5534689831825006821388) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040911047) (lf 3162487)) (node (node (lf 6936768500368374268044) (lf 1144052857240010876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966907023) (lf 8781478931584518651940) (lf 14966907023) (lf 14966907023)) (lf 130857723298000) (lf 963859941058854942))) (node (node (node (lf 774704907278172292) (lf 123155772080156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508503) (lf 936838892849070116) (lf 65424767508503) (lf 65424767508503)) (lf 104576584825608356753915930) (lf 1139548161054703836)) (node (node (lf 729109) (lf 139651667968076) (lf 729109) (lf 729109)) (node (lf 12953559221) (lf 891820488761327684) (lf 12953559221) (lf 12953559221)) (lf 942183) (lf 3195205)) (node (node (lf 1035923583015338118) (lf 9371756733043346669614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503909063) (lf 6789068429939049660430) (lf 15503909063) (lf 15503909063)) (lf 16040943787) (lf 3441023)) (node (node (lf 91277957943850287122169870) (lf 792718755963994124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 8560081975002093977638) (lf 14027432137) (lf 14027432137)) (lf 13724936101522781798484) (lf 1144008874291871788))) (node (node (node (lf 783713206178758790) (lf 13423181868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 936839992360697894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810525) (lf 8523849793)) (node (node (lf 10537312397) (lf 7084360458003596869660) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 1130533262130511942) (lf 4228309023) (lf 4228309023)) (lf 7315726437) (lf 3359063)) (node (node (lf 466981) (lf 963880283500363828) (lf 466981) (lf 466981)) (node (lf 1044953874296258756) (lf 9002758786880050085908) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16980484301) (lf 1638563)) (node (node (lf 3288719405) (lf 1130494775464869902) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 9076870070726705397868) (lf 117112149942421) (lf 117112149942421)) (lf 9298262528114529304756) (lf 1008905283517022260)))) (node (node (node (node (lf 1597587) (lf 112163609403468) (lf 1597587) (lf 1597587)) (node (lf 64324987412517) (lf 972862741596012564) (lf 64324987412517) (lf 64324987412517)) (lf 135804250415255) (lf 16577896665)) (node (node (lf 954862087519248530) (lf 123157382692916) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 417835) (lf 1130517867491098672) (lf 417835) (lf 417835)) (lf 16980353181) (lf 3359007)) (node (node (lf 15033958558) (lf 9371756724247253647390) (lf 15033958558) (lf 15033958558)) (node (lf 12953559225) (lf 1130533264412213352) (lf 12953559225) (lf 12953559225)) (lf 7986815079) (lf 3260781)) (node (node (lf 59926672416781) (lf 7896161332227578953792) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 6789149506826970382372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718439) (lf 954852741669879836))) (node (node (node (lf 1006739467) (lf 1144037461594194016) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 1130531059885998102) (lf 134702591025317) (lf 134702591025317)) (lf 123709622509781) (lf 1024123)) (node (node (lf 819742003734659206) (lf 138551351017536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056347) (lf 972878684984377400) (lf 2056347) (lf 2056347)) (lf 1826975) (lf 3408183)) (node (node (lf 1026919682631049378) (lf 9297969755648862617644) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377182341) (lf 7969660049559096819724) (lf 125908377182341) (lf 125908377182341)) (lf 15503777959) (lf 3309943)) (node (node (lf 8707709974640019669132) (lf 9298122895628379537484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074081079438) (lf 7969930278730879074340) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 130857454665904) (lf 783720904101576748))) (node (node (node (lf 7527046286980775231620) (lf 98966650126366) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855654) (lf 1130531060825522212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2056413) (lf 9335178535360133824700)) (node (node (lf 237595) (lf 139652204838996) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 1130522266879852612) (lf 12685058221) (lf 12685058221)) (lf 1876163) (lf 3162439)) (node (node (lf 3825524773) (lf 954873083842953262) (lf 3825524773) (lf 3825524773)) (node (lf 119310502125765) (lf 6493929535256949604372) (lf 119310502125765) (lf 119310502125765)) (lf 13429788191944845590604) (lf 13087506460)) (node (node (lf 131403519221927) (lf 882790748511567884) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 8560262118987189125158) (lf 14430150867) (lf 14430150867)) (lf 13724936101521842143284) (lf 918829992434565166))) (node (node (node (lf 12013723795) (lf 123156845821996) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1044926383417786406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321693) (lf 3187075)) (node (node (lf 10551816850382935736334) (lf 7527136358968959959068) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 1130522267685158992) (lf 8523341855) (lf 8523341855)) (lf 7315693637) (lf 3539287)) (node (node (lf 7046897713) (lf 9298077846437966217268) (lf 7046897713) (lf 7046897713)) (node (lf 15772262603) (lf 9076626827968315326484) (lf 15772262603) (lf 15772262603)) (lf 139104127590573) (lf 14362632278)) (node (node (lf 106114751783085) (lf 1130531059349127182) (lf 106114751783085) (lf 106114751783085)) (lf 121510330671253) (lf 13798732086116386390070) (lf 918834390481076278))))))
set_option maxRecDepth 524288 in
private def p21573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13462688c6c994f04b460a440d8c2e09ea204c40908b61032648c2d9036d320e30b842e98cb0cac1a24c4380ca324c3714bbb88d610a2397c32b004e1cba2a6c3fb07fa15345dd4589838616225e1c37d07811806331860092c3154c2b147378a620cb41b38c908e63077461f472f87360d0a210c42108e91cae25b84748e1f0cb429783671885176665b8bae89b32f141b0c52518d907665e081d909b20d845e1454d8a022f1a294c60709e5136627e8bc70c5218ac65341d9978207641b0c4d9175e14a45d0816706c114a63178cad177d13660be83618b622ea219ac7450e1e13620ecca5917860cd429881d9179217645d0852902d6059c5d78ba90c5e18ac5df8bc70b8a19343978bbb06c214243958c8b0b5605245e2854d0cc62582397c3eb0862175c1d6c3ad0db91cae2e2832d06b6319420785d70c061cbc302c7430e6d176665583348a9b2f145e48531065a0d6c25b86730697198c46641d98a620cb452c8625175e05ac0be8ba1175204b40ac81571946185c30581d906b6153430284f2866b2f0c5de8329066a146c299852d0a5e2e845e28bc9024a05ac2a98baf0c5e18ac5df8bc70822198c2e28738866b0d2c5df80db175e1894315833517922f1c5d08527194a10442e2864d0dc21b9c3a287050e621cfc2eb85d90c060fa41f583ef0436096c5dd8b6b171200ac641434b8652188c3178bc9175e149c0b5817d17422ea409681571946070c5e2834b0aa61caa19ac329025a14cc622815902ae2e241368269179209f437087450dae0cd465fc0d1177d0cd619480cb16d632cc19a8bbb0a1232ba19aca5914ae0cd41c283951692008c07b80a5013a301400b805e8e571b9c382872b0b1131961f48c64997b09b40ac4cb9864e0cda657c32b195d32ae65c8bbf0a6232f46558bae997b32e406d8bbe98cb0fac1f78bbb18ca2daa65dc6950d4118161c185588c03181426b8600997332e43178bae997314c4196836706b6107465bc0cf171132be0158cae996b14cc6224cb387d20fec19b8bba996304b40ac4caf86da0d12656c53319573114654c0d11711329e5df80db175d3296194852708220d32651c1df187d3286002801107fa09040504c9f99361b9a64ec4650739326e38287170a89326663686df0e2110c6193850107d60cda217c42f08c610c264bc3df085932562e3851309e51c36195870c816302c406780fd175e0c8c08b427d8a4e105c1a6427b84f60ab413e4c938e761a2a648c41d06b5323e0048005017d323600280c0849f183c30880c28497093c152824a982b00ec60a473989b217f438787450e71322e25e85970cd530761888c1c818f117c22c830d0cdd030e0638011018519b6308866c8bff147c27c85c50a8a1c443a187370bfd322609580250279321e1be83bc8e5b01e404d46af8e5a1aba022c3c30776011403b41d7830e075a1fbc3f708e901060208056990b01e40604c8380f20282640c04100ed31fe020805a82b714f40ad4c538606314a360c7410d8131f6020805898f703a4071805898f30f842e84c7798e61b8263ac71318e71d14398418b825e062c0104c71802613ca637c52b18db0ca41a547338e521cca635c02b013931a6096853909e5319e0c481e894532b441108a288de31d0437845cd89e6191c2e6847498cb00ac1a24c63864e0cd236fc7430dbd31862308473073d172632385c898bf0c9c27d83348b93172423a4c5d8be6196a338c0790139018626083130ce1017602e800700c1316e24a8339073d186632284b90c3219ba62cc0e105ee02a40804c578a9e0f5c2e0465d8c8a0c1c259866f0a6a0b74248865d0aaa312a62ac4b318a1314e0c481ff03dd314632283070ce1106620c86830d45313e24d865c989b0e0c32484bd0b3a19c415785589897190c32d865d0b8e1434279409f813e00240524c498c8a181c33784630ba11a463a086908ce70c443394c478a120d02622c12d188930c61968c30988b09ac0ac466d861a19b2621c41b06b5310607c809a987f04b4299815683cb010c0f28076987b0b6c08c4c3b823e124c08b4c39842a0b0261bc20d04ed281603c80c48ce71914339472386561c8a39ac32b025600b40104723868e0f2c1a24681892a11d2211c7430e450eb6340873487530ea41d6842308e9280e5028a0308e930d628b802d068530ce38286dc986310741b1835a83b7076c0ec82c0985b123c1be83cd073d308e1d88c2c8d3f308c34f4c2f8c8a19c2616c3af03dd30ae29e8158985304b40ad407f80fe02fa613c079017d309603a81ee98471d4c3834091812a02440104c21953a0ec454c4c1f892a101260ec645097a16843384c1b825a14fc0ad46898db21cec344471d8e761c7260cc6430cb9305e3a286d6982b14fc0ac46fd8e3a1cec36c46f78ea61bda37dc6950e111ab63a486ac8d071a0c37d46c58dfa1c2c3624c138d721d0434b466d8c8a19b23a5c6b90e821d2a3a6c18903d51a16342874c982309fc15a81f2981f04bc09882c0981b1b4434ac7490d291ade3a486b698170cbc198847498131de43bb8020980f0f7420c4c05841a062416f82c09807037c24580f08e1b144c1a2467f8cfe1c3426c46b38e5a1aca600c3df080d1d1e3a4874697ff1b3c5fec7530d3d1a9e38586a68ea31d4c3a846858d0a1a6a5fdc37f07392fe62ac82bb08e9) (ReplayFast.packedGroup 6 0x9a41604cab83022fd4285873f02862e6c11e8ca981962e0a0d9c2390365328628a8142993711642164c958a160502395c3df0e55322e24a8234836706cc09e46018a66142c6588157028618040a04c798a2e050a62ec2af0379315628b81408e7706bc0a043a78d7e09821d0c3a108ba0e9a2ddc57b0b75079e0f3873a8dd7178427946cb8b8a10c430186cb0db51ba6180832489a30e3c1e486eb0dd2305c36f84d098870d840e58c42989f14f40ab4c47832213ca200c401068d1a2625f810c809f13fc01f819f009e1a246314c458986046a61ac38d18bd2ef65de83c898630df41ce4c2b8986046260dc4910cad304627b8544980b1c4c2a24bf99876133c08f498581ee0fa404f492f8a0232e2490c921125e02a44c24921815a02ac4904bc9897e0c2c0864bc7854609fa5e2c59b077d1d063a08bb3173e05a45d34bbf86fa0e7a5dec6870db11c36200870c975f0c2460844d189a2318a5d4c0030da91d4e29b835a8e93143c1a147458c36171c31d474388c611ac1de47418e822eb40b28ba48e8305b40bf8b9c8e7b077c39dc53902ad1ca62588c868e1714fc1ad47058a620d6a1a2c32b06891a6e011869a8e0319245fc46e586561b92379c32b192909f6194827c8da7190c62e465d8cba3152078c0df01e103fe07080fe8207038408146518c7e1942079c0df01e503d606f80f481db037c07640ef81be03ba080c0e10201052e092814a869b0ca41a646698c8219a2363c6d30d8d1a76369869c8ddb1c2c37946e78e0a1b9a35cc7410d71115e3a4845685431d2415046bd8ea61af2365c7290e791a1e39d86ec8cfb1d1434340038e86000a22bc70108ad0a8636582a0800719f40014ba18c8e31e25c4c64519152dae3218c4e96b30cac6234b49806e311252cc0391861079601981e48103039c04045d18c8e17420c9c12f032519ae322866a8cdf19143374157825a055a0aac12d02a903ee07180fa828b04ac0a241438256050a09fc12b027d0506095814082a704b40a9434786560d1a2acc6490ab1196e321865a8cb3190c32c46578c86195a1adc32d06b508660988218827b04ac09e410d81ca043232fc6430cbd0d0e195834286830cac1a04067806e019a52bc4bd0849109e29d84268e7f00dc65a473180661cc230cc30d0c31018632280608e5f00ec60d4703865630d2372c39906851b7615a82af04ed07061ef8428837706ec15381c08daf11741e044d988ae0a8426c870280cb00fc03246cd8b3616fa34dc0f70136005c02b468d81fa047a345c50f0e5d18061848c048a9b1a6c15084d98e161b3219bc267058108d61be83a283b30ca41f8833701f3326c36e40b18bf218ca033c12d04e630aa021c46b086500060ec8183175e05bc5d08001008632a45df404383b2060c5d78cab1752295c52c816f1742000401d853f02b22f045c4832d01962dac07c823b013e110c226835a800307640b78ba1025a060c5d78bbd06521484021840f069a1b8c39d868b09b22dac0008bbf01a22e241358037184e04140a980fd16b2070c033400183b205bc5d0812d03062ebc6558ba9046a07640c18baf09b22dac5de85210652010c207834d0dce1c1438b800119422f1c27c8544800313645b581d903062ebc0b78ba119562ea43138bc9177a14841948043081e0d3437287290d1a1b8c39d868b0dce1c1439f87170a9a2d6430081c300ca019c000803f01522d2407b80b08c0307640c18baf02de2e843138bc9025a055c0a9853904a218045e2454d825a07740a982510c0613542a244d983b205bc5d0812d03062ebc6558ba9019608d66578b88808707645de816f174204b40c18baf19562ea4021826b006e054c26c86e30e761a2c6558ba903b205bc5d08037025a060c5d7826b02a607745ac81c3018603f40334043971232fc0ec80431712032c5b58bbd0a420ca40c18baf19422f1c27c86271792327c13e40a5825a09b429e815480872e2465f8bbd065207640c18baf02de2e842d08bc904fa1b843a286d7082e032c5b5812d19562ea42a18a5914ae153419188c706ea00ac052804302a60a6c11a81da808707640b78ba114ae29646558ba903062ebc0658b6b177a0ca42d08bc904fa1b843a286d70a9a150c20b88c706ea00ac05281590a720cac26d834704ce09a40a782c1077e010c03b8cbd897e30361be83ba82b304b40ac815704ce076a052c23b01f202922d0c12d0b411bbe3a486ee8827303418c43ff8652104a1fbc3ff07ed32be1358037188a054c29c81dd077d056e01b812d04e6056a26cc1df09b132b62908c6c995706040ec4ca999522f060968bc0982b01b4010441388260d325e0c26b182919ce2908c988b4314f465e44258b4219ca210c42508411cde01c8736876f0edc23a4427865a00e4213835a87871254203434580560d141a183ff07851c6e3a2871a87870df423a43bf877e11941e1494b8a020fc42ee47278e761c9a364c19f09fe0e544b045d98a120fec657452b8ea61b2415041d9978207642958039171217643178cbe8bb300e42ec45fd8c9a252a295cbc103b232ac5de8cad174214ac31786250c562efc5e48bc7194a10442e286e70e0a1cfc2fe8663178a059c2d58ba899830b7c1264cb78962133a656c037171232b465f4cb398860d82656c62f19572ebc2ec803702d62e822a6c54d1965)) (q (ReplayFast.packedGroup 6 0x299c1ca841712910e4601683908f8309ac64745a995ae0ec44ef43918056282407380e501aa032c5288a2d04d602fa0e5c1cb02e634740c081570a6629720e5c46108e603a40738735074a0aa415d81bd0396059c4e981570a6606044f541cb833e072c1ca88788397059c53881570a660604570400185520aec0de87cf00020aa415d81bd01ce0ac40748391039607ac09680210f9a1d9a0e5c7cd0f8216a423980e708d203a40e5812d00420cb41e247cd8f9a345c4f747cd8336067c53041cb8f9a072c0e38a868f9b11cc234846108de27d40e48a028b5303a407280768723000415482bb037a11cc07382b108c203a40728aa913ae2ab452687cd03420e941958021025a07ac53487c103a201dc4fc400185520aec0de847301ce118407480011552275c1c88a4d0f9a0e8c1d2832b004204b453481630b522a923e6ca4d0342039c07487cd072a2a5419580210ef704b40b08a688723275c554847301ce1184074812b0e6a00841d28a95072a1dea000c2a9057606f468a8d1908e611841c887cf1a3616a41d180008f9f039c07487ce8723274c0ae816913a232544f5400181ce03a40cf87cd13be0e4439a8a7702ba00023e7c1410256137c01047cd81ce03a43e687cf0041277e4f18391071a277a4f1c9e3072a2b6a68ec17302ce292268dcd1b02ea05a45244d1b94ba057453f4d1585520aec0de80e701d2345401089ef025629840cd87649a2b0aa415d81bd1a322a0c68a815d14c1346607380e9025a008426f8d1913de346c0a08a609a37066c3b34d1988c211cc19583a51a3206743e78d1b1a3a05d44f54d1d88c211cc19583a5033a1f3c68d89df071a16a44f14d1b86560e541c88adb02ea16a45704d1989be34640cf87669a3305044e847c181ce03a43e087bf0041345e0ce89d09a2b137c0a046d3892e0b8c3694d13847e04fa688c04b01e5343e2b5857309e5343625d8617017a10b2685c2e9093e33ec60c85e11a012f161e9834f00ea2f12204c47f17a1026604c85f10811342605a80bb0041341e252864101be11fc22b4d05831e07ba681c32b065e0e72680c5710ad213ca4d1c4a3094a268a1a9c54906a60dc2632c5130e1a3194029c05301f533fe23584650859010e25b804307892f0e1e78bc299fb12642f48cfb85d2196a67cc3dd08720fd2669c49f19a513a627485f683e3183c25c866e83db07c415781ec99ef183c5c44cf58c1e295a679c03506b533c60fb8187034d33be2bb839c99db16641888c2e99d714f40aa4ce98baa08b2040c3e50101339e16e8c1899cb00cc0a94ce3994e0efa670c5110281337e16884810baa1a743a78cd499bb09ac01b8c2699b700dc0a94cd98a2204fa66bc6110cdd074e0a481d28ddb0a7c11546bb8a2a144432f445584160a1c11686b50d7614ac376845507e933562ae84870ca1334e1748c1899a30a7c0cb822a999f17ac32d4ccd8aea332e2b684f2998b0b9c6624cc98c2e10b2663c6c10d4533162488bea996b14e40aa4cb3806607ba657c16117ad32ae34e86f497eb0f7c2154bf38292097a5f7c08304911b0e35986c297d715e460c4be18d6607525e8c08901e11d2e3a5822c9707087c29541a9843e06a2240c2cb0902012c04780f496ab145409f492f805204f2372c50b027d13661ee84d88c030fc449742438a2e0da437241e78066079a026c04d17c2090c0b0860100522f42300c243009a2f840b0816b02de2f445f78b5517e9090e5c182430c010d86012814084872e0c1b0824317e92cbe28b8bf2965b0c8c266811e848701340b78be0809b090c5fa804d195d172e0148b54809b01340be8bea8aaf172c10c4267897a19ba121c04d03022faa0d6c0290a2a090c0a141ab8a2e00b41a3404d809a14e45978b2d03be055c0aa800f000a16ac5fa818302f62fbc5e8826904ce06b416081ab0aae064a654c30d0cdd01e603c823d01412fde11f814297e700b46324bf1899a0c8c0904b9b86ba1b925adc4cd08a11c36015870c8dcb009c37243b7876a0eda5aac50b0cfb08f40a1460181aa2fba0d9c37f0ab105661068278809b2fdc026815917ea06cc5aa80250c0106ce0ac8bf503662fac0b3817d02e62f845f78bd10e7e00a46548b9a836705645fa800503662f840b0816b17a22fbc014867c83671cc461f8b5b038600fc6598bf103662e6c06780d119562fba0d9c73f0e6e2fbc06d8bf282b300140b78183030205ec5f08bef17d62f44014802517062d540ac8bf101962e6c1358153038607745ad803f196505660c18bef02de2f845e080cb173501365fb81b316aa01345fa81590c032f440b08177196905665978b2d0a16050c0ac8b9b0c022f840b58cc517dd180601b8600998b08f433ecb8306c3035c6554159819e032c5f7823d170501365978b2d02de060c0c0817b17c22fbc5f58bd102b2004401d803700662fc45cd8b5b019600fc1b08b830dc208f433e813d01360654075804c82b306b40ac84db0286050411981ab03b60b041348152835b06b411c813c998714fc0ab4cbf83560b020d9c1b317a205ec0b0817717ea32d65f08caf97de1cfc5cd80d1195718bc5f944dd898604820d9ccab17de06cc5f0816f02ce1372655c17d030613765f58bf5035e32520d9cb2f165a06cc6558bea836706cc0d781411912136c26e823302b2076c00781550326) (q (ReplayFast.packedGroup 6 0x32c5134a7b804a11cc071846101d2017c62a839c94ef077c4f780e9004a0f1c230847301ce1cd41ce8c7a83bf0f1c02381df140229dc541803313d6000253bc16b02ce2b1c5548973864625ca538c17b163927ae0ee80330e7a27aa533c1611505077e03183c708e6011c234839103be000c531c03b0779077e1c88063078e11cc23483c100c60f1c239846903be277c1de4a5b97ee050c11e840687232a0c0b58a0902c22b1c53085cb144e18bc1c84a55895a040a504ca8302de2c724f5c47308d20eec4efc03b1985275e368831892e7038c072811692932524534818114fd25260b3816f1549250e14c8324920b05f453648c38026005429689da903b038c07281188f9b0cb41dd47379186213c02588768b53166c0f543b985760ac407480e500ee0ee40f540038e6e16a423984690776000c00087cd0b521cdc2d1847301ce118407480e513d62c0440e8905033629740958735073e0dd440f80210052288c0b3817d019629fc4ef8ac2920b27ac580881d08e6039c071846101d205cc52e812b0e6a0e7c1ba89051286207c0108029026e288c0448972903b039c074838f13ae2b8239bc0030f9a1cdc07480e7065a2074096802102e629740148a231292032c51e494981d2039c196812d004205cc52e802914462f044a44a038bc217424fec12d13b51cde40e846908de1cdc5e0862f0b4210b44fcc54f0e09278e07180e502351cde2d4846901ca207415480e3056211846538737099e0c9408e473785620adc387873704f1276e28282b708de1554279862b0c4a174240ec81d0006059c0be8d1d14da172c3178a0d01ae29ea40ec7cd1039252606a8ac28b53000c3e685a913b60aec4a482b1076207bc0b38cc314fd276e3e685a90006252415d80e7056203a457889db03d6275c4f181cb06ed27d60be8ac293c7039c07480e5181205cc0be8a5d158600a451180cb13bf1f0451e49db8f9a16a44a48b2113d6000c07480e50e5a01dc4fe49d78e6a1c623e5c3690f95207640e800293a705cc0be8a5093a30a5412449498b4a0002418c00d09e520760b38a7e8f9b060400147cb87f20d02396c03f1885170e015872c8007000c15480e305620394192811684830cac19683768007000c55280e701ca090405f826b02de29a21b3c50f0b85090612080d1146109060018aa506ce05ec0c1816f149a2a445348029142203943e082408ef7060c0bd8a910cfa29321b3c36703962a822fec50f06d2170e1cb834286cf000c55280e701d20d9c010812b025a29340b18a6886cf2a7400189d708e61184195832d152a0e7c1c78375103d000e4eb80e701d2000c1b3802106560cb454a8a990b52134454e45a98b5e0002208caa1065a2a641958a9508d21184237862b0c4a2abc2018ab308520fac2088830888b17a432d436782561dec526400380062a8407180e501ae036c0688a11152228c4613804f852e045a001c003152a275c00085af153a013c1b384d11531013e0018a95000216bc54e89d7071e318423482b10b46188c5568c2f1566012633189a8800700ac50880490c5e170a000c001009e000c54a802d149a01240bd8177154a18bc5484241819628c2024c02b00922842001c04f13ae2aa400082a9057606f42398461066613fc1ca83a50482068452680291422000c024c0d71541000e0148a110666038c230846f000604fc28a8aaf08160fc44be80891211000e0148a11064e038c63186d5088a20744828049000511160148a1101ce038c07280cb01aa28c45488c8f01820a4c222811a848311842398333074a013c4eb8aa9072a000415482bb037a09040148a110b52170e06a8a908b53170c508823f0b5224f22e1ca11066611842378aaf0816170a120c46108e60ccc1d2804f13ae2aa41ca800105520aec0de8a4d005e1f343e582410cbe17f455747cd949a05dc54847cb872a039448880e3013e05844a18a6919ba28c405580d112921104550472183962c12027c04f05520aec0de872103022c72390c17314c2142c0b3817d027e2a0c5638533052a32c21c8c0d71625072e07180e5010b133408c404f809e072c0c089eb0a5a27ac15482bb037a059c0b9817d13a627444ed8cb10a160a5409f404f839600040428391009e06041d989fc809f06040278ae1005a1c660b98a5c8d930e5463143918b8202160b983908007021400145a981c602244794391872234740cf800105520aec0de847301ce118423780e90e6a00a428583a502fa16a4689840b02ce29c45068a8b072a170e1f889468b53059c536439182fa072c296800105520aec0de81570b52163c1c8404f872a013a2d4ca510a4b1cfc516862f01a2296a1c8c00d05520adc014850b0dca31a41c885e504910e4615b846f0b42277a0e5c0010016003415482bb037a11cc23482b108c20adc2378701039607ac0b9818102fa16a41c88a631642149456545a9856e11bc4e889eb13b6149628585330b42278a1c8c46108e60004234846f0e020aec15881cb03d605cc0c0817d07220e940f7800b001a0aa40de85250b860e542d445c3833e21e2292c52515c213fc36483950e4230cc63145258a4a0ca40cf85530a661f345288ab70a1613fc364839509e61c643e585c30cfd1f3629982b708de1cfc2d087cd0a16278e27989df9a2617423e6c469069211bc2198a55145a) (ReplayFast.packedGroup 6 0x1c66258871893cf0b2c66849058be224123e0c5130f811dd624c87748b3f128c2cf49db8a3a30424e9c2cd17a127461688948939b12c4390458785c6161a2a8c2d50aa114a625e85288a4b123c29249c58a2a344a3bdc2d319a908de25f877a80f708dc03d42b78a260ada4b9c02d18a9252e24f8cfa8e1700ec38546ed8dda068a4a4c4891a21025604a80fa920b083404b89d09187120c04582d501e120ee30586151a1d1f2e2598ca88f830d0424e8c648ef70c3c03a810c8eeb025c2f884068e73117c07d45998b32018239ac9e913ce11d2398c0bd17911c8624783cd099d106620c81008e330f54306c3c108ba133a2d0c4ab015604022cfc437180d167626083130cdd161e2f586588b03165c0304551891603ca294c59f0c1a19aa292c37d079a0e8a291c4470a070f5426744c5899a18c2239c447099d0dbe1b783c0882316045b544018b3a13ca1dcc4c3023d0eb61e7823486df320401a83ba84cb1834294426384ca0a7413143678aa6161a03dc07b0aad0d9627d80f908610ade0158400849b15ec02c41cb806a0ee20aac01518e1048e046808b109103a61ae8366819b0d74018c3970e05000600080e90062252409180e7000600ec018812301ce000c4a480330199048e0918aa502f62932091c1810e3103362398469078a00c44a48539019a2d24091818102e628f452e851101ce000c0028143047a032c5114123806228c4552817b149a14440738003000a1dec0658a10819b03340c18181152103364fa8aa48063048c06680310c46072c0be80cf1461048e31280cd824600c606680e7000600dc12688c3000600e4239846900620f12091c0cd01ce000c0918a31139a05f40b38a33145e230c01d8033148a28e439689f2824711bc0918533056e0ac413f84690a6210cc07285491241048e06680e70006001464a85050286005409582b708de055411f812282ab141406680e7000600140a1801502560aec15882b708de09e4126803302aa07bc2aa84f30bca1742126c24d120a29a2126c16702d62a42091c5d11995039e01280e6819b078c0668a4d0a4a274a066c17702e62a441b280cd05760ac40528cb30b410336158846906ca30bc556873f1462048c299812d0a0a0adc2378ab3019a18ac2918663153210cc55785d10652105c2e2850304990d96299812d13b618bc208424d8e7220ec2a884f2819b0ac4234862b15661cfc5188533057611842378349065a00ec4ef862f14ce27f400181ef154210b46118027004630840668415098a133c20189c483c734745348161149903a600085b101d1072e51980d1157d00fe016803e81d303a400041378e661772074c973026e03a41264137826e00fc01481cb161e036c56141cb8306285406b8abe826f0aa415b81cb12e60d94288803f036200a409f82490c5204dc4f5847303960d9401f800508d2078a1b2c97306ca16c412643658b6203a20efc3ad129504de09b81de849b2b0c0bd8a5081d3060c07441df958605bc5364137830605ac53f40e982ee2972073c511036a0502066ca1107da2a52043c0cd157d021604e824c807f06c4670400181c603940008b130232077c2668b0480031c840008087010a10d41bb803f14c205840bb8a830e7e2b1a043c03f14c200040ef8b0506ca29c201fc00103be2c140438b1306de2c7401f8029144e0394504818301962b1c3e08a40810f00fc0148086807f00040ef8b0501ce2c741b78b1301d2172c01f40e98002039c58e81df160a0dbc0438b1281cf04ac00081df160a039c074813715ea0cb41b18021162600e4390c0d114810e4628a8bf6826f00042a1808506921c841bb408583be2c14000836916260214043c0d7144d02160428a61005a077c582800106d22c4c07380e301b6026c11e8ac6810b077c582800106d629c2000c001010a2aa41c88037148206040b9817d163a29845438ac6810b1c845898973007f036c5634001810a27bc3988b1d00021cd457287cb14f6280401f84fb064e118423983a505760aa40718737109e1dd40df8029026e289c44b808f010e2ea465c4a7b81d2039403b81dd02de2a0a3e5c0e701d2302239ac0e901ce1cd4530873114e11c860ef87208733144c3e540858e622c745458731163a021457a832d01ce03a45338021150604ac0b18a60810b1cc458e80e301d20e640428057035e29ea042c1df160a038c0728023144e035c0428b129517009453dc17b14c10e660ef8b0514c60e6457283850e622c7427d85210f9e318a531c2bb0552038c074805900ba00940dc47cf8daa1b7c636473194c61cc4541816702c22aa45308025035e1f3a398c1df160a0aec158853302ae1cc42da8c228e6314cc6588a630e622aa40b9817d14c22b1c012850b052a050a531c1df160a16d4000473188e611a43988ca30789077e53181de94cf039c074812d007600820efc1df08d211cc1e383bc94c7077c5318a61078e11cc234817302c22aa4541803b03c71cf41e041df83be2a2c5548a6314c20f1c0f1803314cd078e239846901d2039403b81e30775077e0ef89ef078e2a2c5548a7b01d2039401a820100ed2a2e53181df13de0f1c15d82a903ea06e453dc47301c61184074805d00ae009c1ce4a7780c60ef2531ca631506077c4f783c714f606bc0b38aa894c70f1c239846914ee00cc5314a878b96)))) (q (q (ReplayFast.packedGroup 6 0xa1468b43a192e6336464483a09a6311846a080009a2f082c69881611a2d34c610582cd011208d469882289a2f0bfc0548d17046903fe5fe86bd0a5603fc0e6825c9af3082c6ae4d5f85ee357a133c30704cd35461be83cb073905566a8815509e52aa618980e30c8a0ba45544d7783e20312418c017002201da0aac155003601da2bfc3910a2a20c2172c131003a004c060827e84bf15fc2f38658815f0bdc057409585ca097a028c49905ca014404a4d1585f234526bac4bb192d35ce5aa8cd90cb135c630b80c09adf0b746a4c3011a9135b61058d2c9ad70b742224d69858608b26b3c0bd046d00f605d835900791d2e3a58d5a87c718241f184289acb174c3184d638c12184c66645cd8a7617326b0c08d19f1357e35186c1159535760c382cb054128062bd8a009597082c1438aca9ab70b3c3284d59850e08b26abc6ad0542087c0d24d558c2e110c31a4d53839a14aa696c2cd1a5a34ca6a8c019002601da130c28704c1304e60989d299d30b340448cc713a5173e1668d33182633a21f2c5cf07ca08626a7c21504ed1b5e22c86d687cf0f9c2e847458e8a18e26a6c017001201626a5c01700b134562548d14839f073c33443b38b820ecc2dc4d478976351a208c2e70821204e409883c9a930a5c1924445892e1112696c08f1a59351e2218c969a8b15dc32b4d43815603722bec265093615f26a0c55b19cd34fe16e865a8afb15f45b5c5e70cad1bae24d8b6b0cb615bc2be86ea8a6314c427949498bd2195a2a6c20b0a9a2522670cce10d2d065e0cb852a9a7b113431d41e984de07a269dc1b9004a142c0a14d39842a34de2f18ba099d3023c67445078a0e17da603c59b180d34d624589d29a670b34242808f01e127f617b89fc98f300b463c4cc78d2e1ae411440af815e12ac1308cc7020130ce1018c329a631ae43514d2f8416122c04489d31a5b304c1164d2b8bda13ca3a7c48b05aa1d3c2a84d29837a06e4650c0251941177e00c800b00b1176e30983570a8113562ef84d50bb5349e002809c9a4b0924014824686c303dc1b04d23801e001402d4d218036003402b4d1f895a0bfc0804a5585fe295237fc3d30a920d441ba469d8d3a1bfa5f7c5f117dd2f0e2cd8bc297a30394184826b03ba2f440ed4d1d80ea166c0f64ce399c607b260fc339183d31862a38c609027204c33b883e829b04bc09681ea8127024c0a64d1b87061caa68ccbe7174e06845a74d17998e097266ec24519ba050268ac5fb0cd111061ef8441092a0ce420140b3817202cc010414d83da34140a680209a270b8c6674aa9981e127c0718cd3155215540304053893a0b840294d118532048267dc6a319c31a4406e4ad786162b5a1b0ccdd06c2091266bc30d19ad337612285150491335618582768163174c0584185848e0b04099818503492fde255843917ed33462c285be94cf091c2888a6686ff0dfc1604ccb8a9e16da661c325060a0462545ca8b034d322e1e78c8a997f110c6004041804e0102659c495073932be25f8bc299532a2c0d14bd782f22f5a3a7c69d0e9d328e580827899030c1c5414c7181be1532632c46d08be1012630c53d0c6531261ee841989561062621c48518852eb66248caf175931566698120989305bc0bd8b9c8e2b1c7438a4c47890a0b1c621c08b01e12aa6321859d00c2130429a8aa898670c0c1924c25868e06ac01381b6984315e42dc49eb8a9e27aa601c2d5180530562a7863a9813151c31c4c07879e16f25ffc3e30c1217945344a61999a29842794bf787ba10625e8c46702192ea6106827496432ff411a474f8e9e1942126c24d036d01ae0358688963b116422e83c495272a4c0c18aa696272a4c0b58a6a961f12dc1dd47398d2a1542119c2df046606bc11e873893eb12644fa4b05848a17c404e4b018a7a00cc0ab4401897a14a42008c2e95eb1af43494af18d7a1a3a572c6110b392b861008189156f0c3c55b4adb8872301a56bc617017a09e2565c0a904c12b0e65a8ac2846b12b462c4043806e010a02ac055093a08d2563c54f08920f4c1a7837895871cbc67283be957f02b42fd8262956f166c612456785c62a722b2c5790b0d134e2b384d30ac92ace2fc85850cd12abe2f5894a955b15e46694aa99816312a552c59902392a8625e8bc2953b15dc5b54a998af606e254ac4bf0b3601d45e14a918c9206341604a7185be04e42f78246948b12dc5e1425f80aa2912035c07100d5073e14f81cf04bd024e0398c1480df01bc53840538126014a545c6af0d312a1e1868a83897a29fe2cb8c2e8dfb00dc0ab45638dfa158a0dac30d041a153c0da866d0c22293430c858b0b22167413b827902aa31a400f80c094231254508406b80d6008253dc2b5054e0aec51e4a7180d20082534c2110ba1077e0ef860094cf091c1248029028106d610885e51891025e16f8097093203ec0da824a94c30e0c2ac4a5d841e0082526c5ef0c65291624e80fa948311ac1dd438183d628c40f7437f86fe0e040c94a3d981e311c1604a39831e016a518c033196128be2a785be8f9b0cbc3e64a2797fe0c62119c2df046632fa511c027068d284619c839c941308cc1604a0185ca01540de473b804a1cea4fec0af095604024fac2df012e015407d49f38c16185427949ef8b1a164c27949eb87a616fa4f4c4b70781163e2c7859509e5) (ReplayFast.packedGroup 6 0x2c7c1d88a3f04fa1b8460b8cb918c60fa41ca809f01ee27b21d8c44d00f10d3639383670c5a149c38f8673164a289428085c50c020fc436a86db0dbe1ccc13e834d147e103c0ef85d70436193458f85110762050c5408009000a09ac06246738a4e13ec339854486cf18b4293871f15c636ec2a287110dbe108c13e8a3702de06045398a97169209ac01b85390b66054c5748ae70386198c1b344db83022a5a20bc7270a4e1c7c22f846d09b618b420b8ae315d636ec2a285c50e261c4463986df069a26cc1f4840b0bae19f4288864d15cd105e293841709f6263c1f485450e221b7c293834d1367103c5ad498f882e149c4c749af81f218024c7c4fb0a8a1c4c60b8dd4882f1c7c20b862d08be11b459285010b8a263c36d8733135e2314205867d0a222c7c32685d6935f0fa41f880791449263e2808601197228941f48078882f17e41a484670c8619142368433131e28fc20b84cd136226cc33a89ae931f119c2fc846d069210cc29384fb0a8a1c4c60b84cd1b82375226dc5270e3e2c4456f84fb09b628ec64f827c89b72b7c38f8b110e4e13ec0c084db1546318c2d985ad182e2c5458b871313b5136e238846708be11b40b7818114fa2a8c5a485b309b61cd658a873b0e691c9e5e08a050e3e2a4c2d68b230e3e2b142938663131e2a4c0b587271501263e56285f90692119c1598645057211b451f843304f2105c12b898e8e4f1c7c2d98b1f09fe31b437086e3182e1c9c6318367072a070c6d789ec97832814293871f09f62f040c185450e261c4460b86df084609f451a8a9302de16cc2d68c5f14de2b24566839506ce27740e18dae9783060c3318acd0b5a2a4a502c71f15c6060c55c49ff950205ac56243b18b660ec233ec0290cf927c60c18ac88e3f153c38f47cf8f9e10c239ac3950e691d4e576804d072a27c238fc5470a161924323812b0ef213ca1cec47108be0e7c073839c8d570e4438146a9829604ac28b85cd883e107654083b182ce2a9a1c8c47108be00fc6d583a283a306b46e94137865a0d243248471057e119c22f812b005a25cc28b8c791b7a1c0c5978195083e173410d8537070a0fa46e28a6f151e2a241c88961151a1c7c2e28136829704ac285853080cb189c15e82b3057209fc4ef8237165a308a01cc627164e18b459285c50a020c9c199803914b210745e087530a360ec45408b2313fe04940e88a0504a2052c35486ab066a324c2a98b1f01ce01944f64a0588be11b4502840b16b536560b58a809413370c562441f8c92191c1968a0884e7107c13943fb965e0fec6ca42738c8e191429e82730c3501e601480789bab13ec65c4243805a0af41558242819b13dc27c8b2b1616033457d4243848617f40de4dd381ae2892298c6490c8e0cb42984dd1804a06bc63f4dcf865a17326e6c16d1509372e06d8a7c9b9336545974dc789ee1b226e2ca7914e629d40668a849b7f14dc6de8dbe9b87033c51f4dc187d211426dfc3af15b936f6324864702560cac28b84f29b7713ec27c8aea9b730a646194db7847a32220f4c2b503d136d60458ce11885333e1718491199d36ce183866e9b6302a462c828719f51a061be86809b5f00940d7814109b61bf2650c23f194136b630b80be9b5706bc4b9446b88d611742014da988c6133a6d3c4950805369630b8ca69a4f00446934da381de1bec2634c9d891e32742674da185ba1962600c48d087e300265dcc03197604026cfc9d319761682610c2dd15392f26223811896030b3407849e993d20efa09fcb01179104f609e813f000a136c6584905840a30820dac2950369097e173825e88130b8448243e7859a102210bc21707cd367615d80010ab60aa40de46ed85961bb2386c2470e1a0912079c2d101e524ee25284a7094624ea6cdc467077936661fd8cb29b2f144c1a34d9587f209226c9c4a5094e21b26c8c2f10b41363e01b8c848783119c23883c0941314fc27949e993d20d6a1cdc39b14113266033842894c332644ed41398bde04e428c418d89e606345304bc980ce2f246754d8d855a0a8c1234d8b996a055c18580b90d112eee5dd83c4802f005c004805a80fb01f404e4be382562f8a6c4c49f0cbd361e226837884732eb411c8aa71b0b05bc5354a939b0a2a4a6bfc0331afd2e8e2338471077505de5d181769b0b05f40c08ac497c704bc0dc4bab88f611e44cb417797c605dc5d54d838a22160a6c0c55b000135fe6728c4f02b134ae23d8479119d2906520843297bf2cbc5ef499f887a10ec4cf490988fe11ec23c890892b30bec4ac4c4d88b234aa5eacbab02c22f525d1c17302ce2e8a5efc49d0739242e23e847f08f6242a5d9c47d08f62352003c007000a01da511c8b503f6221a1a0c50f068128262878a228d3f1a7c0804239847228225d2cba517be05ec5d94bdf83062e925d9c16f173d2e965d2817702c22f6a5d2cbb302d62e925e5cbcb02f605bc5d14bcb979605845ef4885911207e443c486f90de221252ec2e101c6303c52e82c0910b313444240558af60f3c02a4d2b88ba0eea5f9c2f517e521be0fd81fd10dd31360fb8874976f34cc65d89fc81ff0bec07080fe9293178c695457d892e25222b7c529097a15f42b78c4c8dd72edc3318bb88afb1bac2be82a30cdd35f60a48b8c9af70bec2d041d583ee07526a0c6ad034907560c381d49a2f)) (q (ReplayFast.packedGroup 6 0x19c2a18181024e2a4c03380d9030203e409381af182e060c06c84f705560ae455c86c918be09cc4ee41af8a3a154c392816f03060d34537412781f2147406c8553047a1c4c3888423024e06bc1a6c58913bd06be0b68c1701b213dc0b78a73151a1b2430089d5141e06bc6db416d8c8e190c28a81ad02d9049e0938d84847b304406c40f98a3a036427b803315b22a6c1a680f90d9227840d78ca119122bec11e860114350d360c18aba84e70e140d7805d06c232220ecc5431525036601980d915ee16bc57985b30253060454d40d98256052c06c8b1f0a2216cc2e640d9875e03642d98ae7165214742d986490c8e0aac15c812b13e205bc54289df0a7e329c5a4857f04a22f441368a43165601340948363162a105436541298a7e2d24233846d0e162cb421640d9857a0acc06c83ec824f0af415980d99846277a033c03302560e74577814b1606019c58385110362107c03cca9f02d229e2033c07900662bbc0a58b0301b22c2c033819515ba271c31e81d914f2329c01d825104da2c340938b090e7a0ec2093c51f0b8a13ec193855313b617fc38987110cce199438d8c17066a18144b08561024e04a430183890726193c26c8cb883b300cc577814b02de2c0a06cc03315de052c58186470c8604ac28a81ad083e03640b6c62d04e5036653c816d1579019e0198aef02962c0c1ce806713ca0c5c58381d901b22c2a0ecc1d901490c5e32486431b05076656e84fb072a1b2460b87130c9a07643138b0d03bf147c2a241d98ba62b7422f864308da2bfc20183eb1375019e0198aef02962c0c56e80251912050410d8515161601e411e8067143901e60198aef02960294581406789f618040ef8c1709ae3012019c34900ce0e7403c834d00662c0c29084fb06ee2c2c1de831707fe279464480a5047a076450e43ff80ce0e7403c834d00662c0c1de8b070a4213ec07c86c8877b06c41d84317832a01e4033834d00662c0c27d8b07062e2c242a983bd13ca0e542b186c8877b0d340338033160606bc1d8c181153d0c5e1a6806700662c0c1a4847108ce0c5a1bbc4fb08e2119c28a8181153e06c439d8b0713ca0e5436486d90e3a03640ca896116120c5e0e881c982de29e206cc9c5014b060c55e4033869a019c01981ad01b22872019c067069a0e7428583770b462c240d88a9f01ce279439689fb0c92191c09580a50a6600cc65884f3001a050c14a8a9f05560acc18b40a5869a019c585839d06ee168c58481b1153e01e415e82b308be11b453c81eb0392059455e85cb143a102c1f8895f0fc602921bbc06706922e8c1a68067160e142c32482bd0c8e0aac159812b0a5a13cc0068c950b562a7c0de8377062f2af419283170a9e202a1bbc34d00f2019c22f864308da172c6508a1d08162c2c1f883678c9a20d21a6c07900ce0e74324864702560ddc1b3850b0a5a13cc2d1834d071a09f21a6c5ab15560d340f3816715090d9e1bb8067073a0d9c1d880e7036227b41de89c903ce0fb60b7818114d50ec61b3837700ce0e741a4847108ce17040e883b1077a0fb46e8816f13a90fb60b789f6877b0d24238846714ed0ec61a4847108ce27b401281af18fe0ef21b3c4d100f109f62a7881e80f3019c1a4827d15c60d9c03c8ae686cf0d9c1bbc34900ce2e8a1b3c3670ab609f4571850b0c920af432382ab025614b4279800d02820ddc2d581bc86ef09f4571850b03ce29cc39d8167152d0d9e033834d869211c46cd427d80ce0e742908cad0dce1c5c0c08a970362304457341b18c92190c28881b10b0507460f383bc81b318a43158aff01b22af20bfcc691745029632486470256142c2a484f280f3168c5d1406780f21c7c05281d10e3e02945718079086a0d241bb845f0c8611b42018b2507d610c44d586d50dbe32940688b27147e019c5408167154e16cc3268b1e814b148403c80a502de06045398a970b5a16cc5748ae713b61c4436f8ca507fe2bb40338a36814b060c290871f00f210d41a483770c8e190c052817f0a2a06b4139c23f18ca17da0bfc0790a4205fc2d9818106ca2ac20bfc079086a11b422f84030e3e0d241bb817f04e60604558427384e60604555417f80f214840bf87cf165509ce32183eb0c9a26aa0bfc0790b5a14840bf8a61166105fe2908364814b2a4c2d989f1014a0d9456840a5886a11c422f8515035a1cec6328a19074a27741f68395134901e6052807909f214842a287110dbe32b403cc07904fa1c7c5888ac5164e28241398d94814b09f438f80a516222c9430f8b26814b09f405284fb1b762b7c30f8aec814b01e41a68713182e029456f8ac116321454631836702fe2a8a1b3c47108ce117c23685b30e690d362908544814b029403c827d0306187c56a40a583062b4203cc27d014a18b403c8627166901e6052862d04fa1c7c1a68b2715da14846dd85450e26305c3008cb914560fa403c871f164e14845238367019628aa1b3c62d1b7619f411e892f0a2206540268aed0c9a1514389871b182e134c65c89850ea50d3631380a584fa1c7c5888b1b0a42188458c8adf16220d34510823d125e05bc0c08a7d15460804052434d89f626ba13ec71f0692105c1bb8727082e0d9c293871f069a19f411e84f50a220ec42a287130e22305c36f8cb904fa0fa403c809f1486371c07b89ce876319f428884f5047a) (q (ReplayFast.packedGroup 6 0x184c21440318066012401885170cfa117c2368407005a1c8a018c033006200b428b8722806301240198dbd18f2086c1f4803106d60d740268ac515822b4455d84f900762b5429e816f14dd0136019803106d6060c024804c8063012431d8033006201246de851b029614b4297853300ca2aec5648ac1159a2b5453783290aa6329409286e115a213f42e2833480cb14cc0b58dca809b036c5884049806631e415582b9009201341b483fa809b019401c804d16050196024803318f20aac15c836d0bb23722026c04900720292024c039006631e411f804d161601246de80650a7a2c3427c85c50a36086c2a2871318e617741f481ab07220ec2026c049006636f403286490656191c28b8c6918f208fc28d821b005a17f41b48b2f07d201345948b3109ee19342a28c7509a9013601983690e060e1401685fd009236f4032853d0a3625cc0ca8067009a13dc4b087150a89019e01983690c8a0d2a024c0331b7a0194299803912e601241218b0280cb00e4019897300ca090c033862f1605019e01c803312e60194121807880cb00cc63c823f0c4e18bc024806506d20a0401c8dbd0666019c2a08349019a05bc09b40678c5e01242d6806580720722024c03318f20afc1598973046600e45f88b02807717146528c770bb900e601c803300ca00ec024814b0d5200fc58f4049806636f457b8af3007e14cc54d816714e900ee0198065007200ec57b803f025100ee03383c7006600ec355839106be01240d5403b825600cc28b841f0a8600ea033c06700ca00cc06c86a9153605f455d40d983b2019e03280390066145c095803f15ee2b240a5841f1b9a2c7a032c039006636f4032803f00ce2b244f8816b163e14cc542406780660f1c355839103561134024406586920f1c32480330656191c28b817f0066019406c8aa714d62c4c63785cb0dc6284c34380d707922a8c1c2806681b301940198dbd0a36059c540817d18da29bc37185cb0d0e283c1e480d7070a29f4033c36d0e0501962a180330077019463c40398072156c1e380331b7a036407386a900760de403340e7807200cc1e383910356012435580d91b7a145c09580e7029600ee296803a81cf0de420f89fe81b300e42ad83c7006636f42a1806706a20de2033c0330a2e11c422f846d0e062cbc35583a31526328433e83c2809300cc28b802d08be11b452d4039878e00cc01c836d06be01241c88d87035501260198dbd009214e401c836d18f201940198dbd009214e401c836d0839019615e82bf05662a4c0c08238809300cc01c835f007500e60198b2f089600e201dc3c7174500e601982ab165e0fe463c82b908e2156c1e387031b3209244b989f51a2100ce01c83c7006601944ef803b01b204ac0198065083e13d4024814b0072039c0338ae281cf04ac0198065083e13d46538049029600e426d8c35182e1c4c0c08a9304da077c55a4065809200cc0a5803900ca2b8c27f8067871a2ef4631406580ca05bc5394065807201241e3839d071a30d460b871302de060c537816d1822147c547862700c90126019814b01ce2c7c024816f15090126073803300ce2ca401d873d0091019e02480e7007200cc07c8a8513be16141e3806681f3039c019814b02de2c7a073c1270066052c01c83c7073a04ac07385110362107c0d7838f01f227b20d7c12b0066144420f8039078e0e740d8814b035e2b8a093c039078e0e740938ae703620122093c033029600e41e3839d0256049c58f851103621732093c033029600e41e3812706f613ec62f8c170e2600e41e3839d0092060c0d88ac90c4e077c02641278066052c01c83c7073a11c402481b1163e05bc54289df0a7e00ec39e81dd13d101260248033029604ac5538aab02de144420f8a6a809300cc0a5832d00720f1c1ce8647025606040b38b1f15020c5c29f8ccc806700e41e3839d00660124579812715ee06c4094412780662b640248af300720f1c2388467186a305c0b7871314ea07444ed8af8809300cc56c8039078e0e74095850b00922bdc27f838d18c61b6438e8127032a258411e8af8824f00cc56c803900922bdc1c684ff18c61b5428583270c92191c09586e5192a00342798533024e29d457d816b047e2aea11ec6490c8e14b413e84f2809300cc0a58ad90a1600e41e3839d0c92191c322812b01ce168c4f08af9071e09f4279852f0a92012457e41af952e05a453940f993b205a44ea40d98e7a019e0ee83c080cb2a3422f864308da100c53e83eb0c9a26ea01cc0f900ce036401986490c8e117c321846d025600e456c8af3064e13fc28580650b9605b450d840b15f618041f886d5024e0d9c27941278a3614b4297853315f22bf453a85530b8a049433f406580662aec2da817d153500e607c8067029600e4562816b150214fc0d7814b01b62b1201cc06701b2052c07c81271646154c57184ff02da2c9401c8b1108620fac36c86db0e3a1ccc326855f0ac213541ca8195043632244f6403982960d8c3138039164e28fc0328ca71502096c45341af962229645044127875e019a07cc03301f2049c56c8dbf15d1049e07c80670066049c57c81810b5a2a6a093c0f900ce0364093816d075e2cc427b81af02de2a220d7cca704a209b4599851f0b8a15141b28711162e18141b18603081e1c2a093c0f900ce0ebc0c18acc81f3) (ReplayFast.packedGroup 6 0x4c00e80e501c60e5404d8391017e034c04387ad015228cc06a8a06810f007400980e5072202fc096812b044229b45288a33142a096c1138ad3159e187c0434221825a04ac1cd8221145a094c524439b941a094c50340d3803a004c0728391017e002c071839501361ebc3cc87eb0112285450380d30156287c5e4880287230ac4072812d002600740988390872b002c00e813102562c141234393896633b21c8c2751ae209da1c7c7f9051a2052130c20b04c10e361418d6c80b307bc0a6806e801f003c00280588713338460143858c7e120c22b4141828219ba1c0cd571ab50d8e67c83630b410dde2598db286e7101c2e1840286db0f4465b436b99f604021b4c4b3092219bc0a08c2e84d31214047826886cf02ac5fb43638de21a8a12bc25704a62f6212acb9304aa2e321a5c65b08b211843378c0f0445050629a8c190aaa05021a4c6110f950cde2aa853702510cbe227854f0c61070625781c0831b129c34f84c6804f009c1cd83470a26197a006c00d03190cb60068a5c865700342b74329801a2522059c00d01650aa60068d62812700340494265801a27ba121c00d080101ae006806a80df00340374241801a28f2112c00d14f5088e006826483ff003441d41d9801a33320d8c00d0b1d06be00689f283270034684418b801a342a0bac00d1a0105a60068d0e81230034048414b801a062a0a1c00d0cb905060068c4a825300342794021801a0082093c02d024e294c53282251415049e5148223044e286207cc02d02ea05a452540f182ea057454040ef805a0af415581b70d16019a03bc02d14d60584527405b811603ba00fc6431a620b02004c0091919003602d878500ee003407c801f0241039e2fc859e803f0ba454e801e80770c040a0401b852630da00ac30303fe1d32006c015001a137c0938299028603c410284e505b2352401d8c2903c6016c3c2807700360c6c073864303b2308402c8192824f03c410282d900b61e1403b8cc3155a039a01dc0f105b2352401d84e5060606241c040f182521d7c094805b0f0a049c6108077065a0f1c6b5814b01e212943c640f18482131c384869501e21d9a0a5c43504860d8a078c2d113a203c4041814b011206c4194417185a2310a0a0c29302b104a60ec812780b60d2c3c2412585fe1682066c741019a05c40ba815d17b50336066815f17ad01e62a7863880cf0af41a4405b80760dac033403b82521e1402d811502521e14092803b089e202a01dc1290f0a016c01d812500f2113c41240798cee016c0948785024a01e40948785024a113c4114079899206ba02dc1290f0a016c24783d900f215ec195832f066d016e26f8015001a016c09385ab040a0502093c2a900b60da40948785024a13ac26f800d0036016409384cb09920d9c605858305660aac2e0862f06490dae266812486cf08141b3436982520f543c2405b80b60da43ce848b055220b21b4c05b090e122415487a480b7016c3b94367802a000c60582ab057a00b40db42a982521e1409284c909960054006801b0c863314605805f0552000c2d38c1886cb2e7c0b38ba6819b2f4c0b18be480b7016c2cb878c80b704a43c2812505e61d7c33b8789019a111c66787630f02367c3b6401f803e003400d82e9093e2abc556805a82831cf4191814086c710f4410412982520cb63bc832d06560d8a1a6ca271b21072616b81c8826f10f409b412980ee04a407c85a519a61372094c5ad0b4a04a4261800d00360d340ec82dd0b3601646618ce708c2161c16e86431ade0c6c0c9434d87a601dc1a640e781ce1e32094c3cf02510d8e2a78374869b208c33a8824825304a41a5c0e700ee1e3207cc0f9108619ec40d40f98cf203e21a4c02d037105060a08ba481b307fc06c43379a420e7a19ac0d516c50c9e23f832686670b5c4a143318112082c6748b5f02ba2d720f8c31303e10ca63f887c513a21e5a03bc32d002a0cbc00d84bd0b2e0f142c08c1d00ed06ee0468db0832713ac26f801f001a13bc00d814304320b040c9857903750c9e26386fb07cd0c5e17d8d9e857f02b46da42b9851604d41058ce8848311fc23d879c83b3334c3bc824112960ba424f81d901f6007c00683fd155e0282120c32d06560dcc2d7824084db15dc669405b80b609b407d427d85ce15e432c427385ce2faa136c445014104a624d812884d334cc65583f48487153c120423f8af2339a11ec135034508e618381f0846702a45b041df864a0ab42f8824883b3003400d8c21155a016a0e8c2e901f5072614986e883070b5c0c141b186560cc42f98497081506be32180e3093e302a0c1c20d052609220bfc20d052605be180827482db153c2e0414b811620a209bc08b1b450496092854f0ef104a6197832b19dd03362488643065e0cc40664127802a003463d80028077038c249803a824b0cb4195877907a20dc2066c0e5019903e633a881681cf19d43c440d98606319a066c4b508e9029616c8c3280f3123c681406789621f32032c2d71b7101260418c02807719142598c0a807309a419b403387360adc07d4031892234fa016c02d007200c455e804901b62bfa018c049007200b457f803318f2086c6de851712e6117c236823f0cfa2c2c2038a1d03560fbc1c8871f160613e42dd85370a6a2bbc01d8b0c805b00cc63c80310a2e00b42f88722809b))))) (q (q (q (ReplayFast.packedGroup 6 0x4b409580f1154e293c0b18a6a81e304b409580f901e2297a02bc12d02560332001c19900060c7c16b805702fa1f0a02bc2db001600640b5805702c905ae096812b0342067c0b54165825a04ac126819d06ca05945a1424d825a04ac5a581611689000e097813100060b020bbc12d025605da0ccc0010332303a0f1c1731759066e5da8be703362d4a0ccc2d702fa1daa0b5c36502d62e720bec31f025a04ac0af828f06ca05be0b08bd282bf04b4095817302fa0d92093cb451696057c5a740038016004c00c80e300ae000a076c12f02620b645f18d81058103a616c800b025e04ac00c8205049a2f8a069c12d0026007409880c119aa0312057c3a91775026e2fd80ae810f0424270800b025e0074278813101a60454089809b01d217dc0b7832306420c7404382c10c8a049c3fd87f30ff21e543d682ff095a066465d80a7015203b43f5416f8ed603a400e800b01a6045404d816f06360c7c3ae8089025a04bc098812b03c60b0403b8173141505be00e800b013609643cf819902dd0966044816f825a04ac147836516f205745ba40e9803a002c06981150136044c084812d002604c407480c10ed609643c787bb0f6e122c16183310f5e0a5c0b74331825a0a1c056833085870c8c19080ed01aa1eba12cc11301d204543c3877f0eba122c6cf82ff05ee1e2c1a4876e84a7112c246836c83830f6c51740ed825a04c40b740e98896123425783df0382133c074840481a7034c07684af088e094c0e287f284a703b40698109001600741a182c3051a094c0888259013607c41ae848d197e174c1c787a7108234bc404438f8cee1e1a1aec8330cee20da129cc3b04a603b21a1c0ed088e12bc069880f038b123428141c1888e12bc009801d17ea36b40e040e989c2002c074835d173614941a140f7983e03dc62d40ed8ed603b424980d3038a203c225811a844317ec13041c5821203b40888787044212cc1a481c48467112c4e641c5851a0b3c31f877f0ec21dbc07082f10b4202ac10586a10d462ff415086c10d9e33b412e8319038a1da2110c109039b1e1c0e3c6770f15046e258850281db04243c3811701a603b4407844b091a045c25a850281db12d433b8581106e1234225850281a70424270800b003a13c41f485f701420884119811701da034c5728787039a17540e3875c81a704241108233022e03b427084f107d217dc08d80d30ff20e3c3d1880710720b341cdc439057d034e00e8013018a002c1f480a10906034c2ea8b6507361e6405687a08737311c1c6869710061bc467c40d38f2a1fac3fa80d3087202b41c4411b82120884119811701da046c1cd85d50ed50e6e08487868237046c3fc87a3071a201a08dc11b0cee07c43fd411b823619dc0f8880882370e3433b811a81db0fa43f6879b102a03b424285d50d2e1bc467c881104b21ff406983918416173a12cc12d02620c2c05e861704fd08ce110800b003a0fa405084e109e204242fb81110ed61dc4119878684a712bc29142338baa08cc12986770f79094e0968b77002600741a480bf0f5e2d94056825b0f6e183c5c242338baa19dc3c58013003a0d2405f8b6501521dba110c08d0ed5073e246844b099d073633b87fa838f04b45bb812b16de34cc34a86d1059a0a34696829d02ba0c620ccc08b011a1e52084c109089e1dda08dc1f10f4d0426248836d0eed041e005801900ae10442ef40ed8f3634cc40740d5810e0e5407680d50fda041c60786450c8606643fd4107823603b41ca80d50fda1e54145801d0016026c18987fb0c820c3c3ec82ed058e037c09681070212071c3f9808b188e2dd45b08b570d2609646a941c7888a066633b87f88237045c06ac39501da0a2c00e8087025a04bc009813101aa0b041828303017e1eb408d87d881ab066432187f90c8a03543fd41998026007405f87ad015228d2076c0ed0eb9046e054810b82922e3a076c12f010e04c400e800b072a026c145808914320b040968b75059a037c105801301da042c08d80bf16c202a4056825b0f7a08843db411b85d604b45ba8a17061e0c4c08487e916ae07340e382a113ad042e085830506262062085c013003a02fc5b080a90f7a0c1c3d840ed81120074005839501360a2c09780870262286416082eb025a2dd40958b69142e0b3406f820b09ce13c433080ed0236042c2e78c030cea1a4c34b8bfd0a561ae411a822d0ba606643da87b90896300430d8634833304b40e78b7482370a2c00e800b072a026c0448a1702562da40968b75025e021c0988a19058203b417582cd01be082c222811b0ba6196c23b849113a61a4c5fe87510d7a14ac11a8199039f0c1418781090fba07345ab419985d604b45ba8013003a02fc3d887b916c20c0c252825b039e1eaa08dc2cd0112082c1168d2d0d6a203c5fe8305046a1ed2085c013003a205418280bf04661eea076c2eb059a0224105812f025619dc33c810b0d261ad436789d301da35a418c8477008e174c0fa819b0cb606dc3ea410b8cee0c5417582cd0112037c1058bfd0a5608d408586970d2a1ae43688d690632174c0e281990cb6124408d830f0fc906663dd830f0fcd042e166808913a634cc07684770912066408584451832209c2bd87d0821720cc3dd883d1056112c08587208443183c5bf40d5822619d43fb40d3850e0a243f640878016) (ReplayFast.packedGroup 6 0x58c00f812d00260074098812b019a0914125825705460b84314861d04ee089c0938721096a12bc0644127803e002c00c805f023a049a0b1c12b025a007c5d6801f025a04ac159862f0c52188c125827b02c6021c3fe8269100d0ace00f812d02562f5400f812d0256035c5b3816116e509a633d880483d30c340f44241803e04bc0958c91000507b640a855d10190426084822683d318643088ae505c9078654182a30889059e1638413188d04763e4879b0096203200fc11d04061dc408e859b02ce080c00f84e709c2004c2788131029a089c24983d50236021c071844f088e0b841ad8ba3077e078412041c7895e111c390416b8106101a0b3cc1d023b007c0b3816b023a1e1a0b5c01302ce007c27884e109da139c0b78155038e04b4095859702d61c645c485b10c4e2e920b3c167040a1dc20e3c167040a007c3c381c70ee105360a6881282cf007c3c381e90ee219ec33b87830f1605bc0b341e9803e1e1c191831d064207a43c582c308d229fa0f4c6750f06072e08a8199872a021a0b3c4f109c213b427381550026059c2c1816a82df0444113416b897a165c1ea8719008a2e2438785b682cf165c550411d8cf61e0a083c3df087e10b200fc109023a04bc098801f023a190c4f18c0f020e047a08ec32105ce0ba43b8820702121e0c08e85990331041e1878107040d05360b3816b103102ee096812b06ca09a40b7409387be110c64b8da50855008604982030042110c158811e8127166c0c884b7012602ec1ef844303da053465383b117e905360f684430c2e0c2464b81ef169207a415382bb057a05320c8c3df088612dc1ab804c829b064469b82410652152c31b40bb81260f7c22184b7029a185c64b842906ae072c13580bb0c920ca46aa41cb88860f7c0a68617096e10a41da83090042166c0f581cb057a1b7423a8297187505362cd84b7029a02ec15982bd03d502ee22180bb0563123408d40bb812601b403980bb0042046205dc3df088612dc07184990176024439583b7080a0e0c214804d0de505361ef8443194e013451840938042166c1ef8443096e0074009800b025a053404981ed05620acc18180bf192e10ac1da8c3b084102ee24c8091197d026633c88ea804308dc05a80bb178a359c03a830f0b360f7c22184b7076234740f98203056a04bc0c781910042026421386090c260f140948329067e11aa04cc3df088612dc214835706521744094854b067e18dc04c829a8763329c64c43a9996a33ac33542718b7e15542e0426f84e209bc1604081842602021cfc60b042a09e21cec4970bd215f42b885690cb618c41528547174204a21c7c3e10d010e3661d811a87130ba46c440cb81962dea049c3090125016e242805a83d30ab40f442ab83ce0e220bec48d02f9006e180801a844b0abc11240678556019a1b0c2e106c1024e0a68092871314e46c5400d84ca00321b6c2f7159500f6038803c844b0af4112435d8972050616e8307028231421a1c4b717850cc64ef827a863f062450042678bf2099a172c12d05c906fe17381be858704bc0988645060e0b02134c1f5025a04ac0b9836481db03b4001425b8ba60e320dfc57917c5041e173812f025615e40df8cd3020d007e18e801e824f04b4095812684b302241c44257826204ac16f824484ab04b4098861704ed0936098812b1981089e18a8227022d02161ca800b003a04c4095844b0c5a0212113c581039907461ee826881a704b414a80d304f506860fc831881f3039407c41998cf21e2a0cbc49b1a8905f6257843f099d05de5b18b99044e2e2a0b5c6751029059e33d867910810596248811a81f319141898c0e81ab0c44051c12d025e16a202bc49f03a1000e051829901f2000c151830101aa04c409582470be2045402b862902ee1df421e878280af028c14c805682c7058c0b282551721059612d825717a5058e5f48257172503ce40486751009028e001830501460c0c3d587a90f5a0c040b187ae8147028c0794163825a04ac0fb8149026a2e72079c003060e1e2a051c0a300060c0c07980f90eca04b409581f702922e7409a876a81f3000c180876e81e71efc18083030fb61f6432080e1060a004c00e80bf015203cc3508d1e81e70c0418187db050e082c16582eb0d6e0a844f3831b1721028e001830306020c1c18282eb014603cc3ea88410ff21eec40381650fcd03ce079800306060c0418382eb0c7e03e407084a702c61fec3eb88090fd20b3c0c3820b05421a8462c41638cea03ca07cc0f300060c1c18286750f7903ce043800306060c04183830505d61f4c41f87b9100a1f940b287f68147174c4a5800b0032000c151865b0936017c23b801d1ad6028c1818301060e0c14175816301e61fec40487bd0fd220bc3d388370596082c07081870902012c0478693139614aa079c01d0016028c0b387ad0fd61fbc3ca804b01f203ca0b3c6410596059c3d987b50f5e1eac3c784810416061c63841678596190407081670f3e1f844008827030e15320b3c0e10596190409581670fb61ffc3cc81870902012c047869317062ce20b3c0e105961904095820b02ca1e4c3ef8d33011e012c3498b39032e2cea0b2c20b01c219046ae86a10469058e0018301060e0c143eb87c30f521f1c3e887911a6603e659086928007000c096812b00ee05cc0b38a4a81e3)) (q (ReplayFast.packedGroup 6 0xace61982b19296021431585950b7d02860088005014101060208c308553034c2db414385ce15e40a1827c850b11e423d89b884d317840694265811a037201ac0351899096e2cd8a2e84af191c61c41ef81d6045a052c20503dd00562ad80010a0a0b64052818918a600542b6853314620064323803884ab113c60a41d985b20762126c4830baa356a122c3db02d9090e2f285ef01a5090617b80a9047f022c65d423b889e0e32111c54902a21502097c339089a04ba0ffc201063d01be109806e83f70bd413041f9840a0cca0f7c57b18ad07860a4825c83bf00ec6c7801a819b127c11f408f819a023c0fc81e103de077c10341f987aa07a20f7c08f072603320f0c1df1176023c06684b319da222c0fd81e1011e03341a488ad0222219c05480c3096633b444583a91af907860f081df022d07862c080cc83bf3204066c0cd11c904de09a83190da21adc0468230819b0334471808f0922046c22788c6819b023c33b88bb026e21f416c82051a9222b4066885503be300c3498bfd046a044c43341df81060224045889d11b20a640ef41378cee22ec09b8855091607e443382ff095a0784445820300ca0c0c44e808913a632ec34980a701522ff43a888ad14aa0a5c6a48063054a0a9c13c8ab303dd07e6089808e83c3061c17e813710aa037c16986771176190404784ad039a0f5446c88c301161a4c65d8bfd0ea214ac05380a914aa08244568063052e0c0413a82790bf219a42c28719077e113c38541378cee22ec066c115011f088c471813711ca07fc42a808f019a22ec0f080c9018e09f446c889d04b622b2066c13711ca0c1c11188e3011e097c25e80cc811f07fc42a813711ca088c471887d05a2023c45d81e10192031c46c889d115a34cc17682830d2a1b4418c81f9154a222a047c22311c60b7409b88e5088a23640ff885505a2308406480c711a2227445689d1011e082c09a8285198d07fe11188e3026e05d447241378446238c4708679117635ac46c81ff10aa04dc43e8565040a09f444e8d6f0ba60a3c6b688ac826f238433c88bb0446238c0ff8855184235ac69588d911a21294168804b13a204dc34c83c70d5e231c2a7823b1116080c366423b830e07dc67881a30ab604d42c3889c83ff238433c88bb03fe088c47180850b26238411188e3155a21f4557889d19a615a44a585e70cf222ec6b588d9094a10f40468db1115a0a5c0488b55044f0a3c09a86ea8447238433a867b11ca320445d42159abe3162066c66f0c0e03320ffc10f10cd07b601a85b683d32e242cb86070a5202ec006854b0b6d07661028d48839b112c15841cb8be2060a0e2c0e90c66152c69c8018818f184466b8463037e031c33685910b1601dc5b58018837f085450140c98c86344c2c382e30bd6116c22c85710ad20d2c06482ad0ba219ac2c88076836315f422180030ae215a43098609003106be173844483330d3c1be83cb161d021e25d80870219064e136854f07a6009c1b8418b87c60dc419d80d282eb14a4042402785d2127c013805700560adc1a3850f071105be316865a82d305241314107895e041a0b1c4b30b2e2e241ea860d099e313429d8cf282bf0b1c146841313a505561068ad681e70ba4079414d953a0ba408b414383120804694414193a62bd41304131879a1ca2097c54f07ae0dea01ac0350e09008e0118d4b013904b61cb8340825715e42de412989620f346064127824e02240468906824f23e404589748007000c1ce411d80060502084c00306b903e6001833681e7000c1b440f1800614c2006c003001903b6001832a81d3000c19440d98006373a059c0030165035600182a881a7000c13240cd8006090a035c00300d501be001806e8193000c11140c5800607fa05dc00303b1028e00181b08123000c0d740878006064a042c003031501de001817480bf000c0b4401f8006024200ec003028500660018128802704d4376400b9552047a001c01f001606fc096812b00062eb42a787768007007c001877103fa1d92005c01f0026000c16c8be30af6090427684e709c2002c278801918fa043c0aa83030145006600c812d0026007c00180d901d2043c00e80ed0636057a00ec01f00060b645f1824108ce11c407885af0b460dba00cc01f0026000c16c80190396006400f80130176000c16c832506022f8c2ad800105860a2c07988068033007c009812d00ee0c6c07640138ee2007402f808702120734005812f0026006432283110659017e00f80d50299007600e877103f61da200ec01d010a007c062814d088e02ec02f825505460664249811a818b33dc042c085003e007405d805f85220a2c3fe401d80be007c096800b003a04ac0628bad0c5e0ac408d84930139031600f812d025605345c48625175902160428013003a07a406080c5003e04b4095829501a603345d4861d1b190216042858102990216042805f096a021c005801d022205bc0cc809d05be112c3908126810b017c064814d0222021c11d84b50016007404281c501390326005801d01f208ec62040c5810e053202fc013003a058c02f814d03d203141518d76818b07a4009801d01f202fa02fc163003e04b4009801d0256021c0648295017e031425a844702221c84113805f049a18ac5d6405f803e13b4270800b0032160c02f811d0f9207b45a840c9810e) (q (ReplayFast.packedGroup 6 0x464619849f010a05bc30984b700fe0b7c16080b7191e28e20d8c86d0cea21aa02ac043183a130c08f80430606130c10181b1078e0ccc1c8805505ba0acc08c405580aa010a0d8c2030606129c01e847b09860ccc1c78391073a06c416e8119186635cc24f8cd3010a252c14082b102de18ac2d286130752316405482f70d421a8c0c686b70d8210f4130889a875322cc44988ab026a10f45e7866317990e76261820307220c0c199838f094e0c64221839718b202a417b86a10d461a5435b86c1009a27442a7809305b630cc14082610733228c33a88a084c30b2c130820b026a17e46b2822a872f22cc33a88b0872330f46a4438f807a220c4388675110206c46b7887b00d621ca1c6c84500962172035c4a700d50dce4e989d1127d0d2e2cd8ce2867f02a417b80cc847b0bd40a481d48127216c33a88588087010c56388868087010c19f80928087024c11c804283531574678404380862b1c466413f8aa227444a740ef93a2012c545408185a6157431f89d100961a4c34c874f0a561abc0d4406788920862021c13f05fa1904049834b1ad60204021823d01de061c1b9810f129624cc48d89230ba610f40334373812604fc1a5808100860d56077885111320ae4454423d807a129411e843d113206ec454406b887a06ea021c093069602046b582dd007a04fc2618617052e35bc6b9804306aa043c02e809f00d50d5608c89111236334c14781350b4e1baa021c34b0126130c07e811919a6010c042434b827e0cb633a88d4847b03844a3898712fa08d419686a0827f04fc1a5808519a6024c08780438b26010a0a8c14703a904fe09f8ac7109d04fe01e80930696020456388770096274416886990d5e08f444b406b860a185c05e8731052e01ac206815100e200bc155813f187e0e64319423d830e08f2095c27d04be09a409540818bd62ffc2c3829906aa02021b4c04b06bb04d459c435580ee16c4309863286972b1c1d4434593a22202198c28b02d10cb617e86411af108f60fb823c8213127c08442218442242a194c90b03622422111c9d31279086630b8218844335ac4844219852e01e20a8c617052e0cc4641408185ba17ac2c3856506660a641568a668087151c25b83570432010c6b781510b660112035c0bd010201aa05ac9df0169079642d804b110506fe1aa8222837b0b341c641938c8e0e3a09cc2f90271054e178834a828715940a14145807a023a09dc60b037d02be25b80ae827302b41104059861e0162082c4b10c19024e0498679158e33dc46640ef807a21e2049cac70126264c67b8675132903360448cba816b12dc1944093898606c445a834f0892064c0904067811a0b2c22a4029809621d2012c1450052009402b403d83ca07640f2803d09862b8408c80cd19ea019402ac0210631014600081bd1b3901361d488cc807b079410284c30272013401e8118809b054c0c884b708860f7c071849900a201541b480e90806101c0778749068a14241fb804d075616e201ec1e5040a0b64182832505320794102815303ca07640f281390986081416c8305064a043c2218093007a019c08280d50c4a0eca033c20505b20c141928191088612ec08783df021a019c2a5862b06ba0dcc22e80b50c4a2e8415a813a816b168c2d789e880cf06442218205072e02d403385b882730cb40f282050392130c16c81f917fe0a6415682af198629c45008c2501a62ffc02181390a8e176a196c4c3065a04640f280cd073a081416c8d490633364c18c831b0cea21ac45088dd037622c218dc86d11be228c0dd88b286330c6433a831a865b079416c82051a920c141928281021e0e740a9832d07220ea633a88ca872323ac45988df11460e4442d439d99020792049c4b703221bf404943698c92346a19fcd2b1ad62eca10cc6130a8104fe25b813f13be29020dec55b14c502de087836900ad020605b8080817f323c00780be809b0f7c2df83970a6e013209dcd3b037902d62b6821880cf03940c884b70b1a16941d780e900ce0f8c1ae80b5067e04ea1cbc5c104e2086606a80e90c6102fe6a580be8297116c22c804c816b0b641828689016a08640a54105823204146ba4153896e11242a783d3069e16fc2e083e30b2602ea021c72f19ca32d40a98ceb00850d662e4850680ff0f94214842d06b201fa0f2c1e5072b33dc12b41e584e611842b28643065a07921c6c20b011235621c4c9710cea25ba1c1c99b0cea26721b4c0a1184d0d962f7854b0c750b0e2fa82c286bb0644006434b85e60bb4493433b934225c46998902866f264447e8d3312cd09be1be83cf0775079625b814304e60b9c12f827d08b61784069800d0c26151c1ab8541163a10cc01b81e5106209bc05f418b8892062a196cae1096e09cc12f827d08b6178400680d30c26151c1ab8541086600dc05e815283330b24163890e83170f3c25b834f0a9e062c0cc432b909e2314699889685070a0c1c8413b82761462091c12310a6022444d43298e8610ca190c1f1023d0c7e10c84e31961055614a8154863710f446f4319887a2372172c45b19350b8623e847911b90b7e1ab8613085d0b0e19e8da6856f11e415b4139817600342a58138857b062410081b6857711e423d8932856f11ec4de414b82960b0212bc257013319ec04c4257918207ae33a88be807300e412b80a303d5) (ReplayFast.packedGroup 6 0x2b0c0a8c0ab02170a2c085414580ca2abc16d84091a9207d40a8814510da23ac44188df0286224407082d30aba0f743508187070a1ab41c381a682a310ec33a886b1102237409e80ab05fe049462486a50bf2198c35981510035016e010808f087624ec261805b1ad6009c0bc831b00b6130c0108d6b004e05e4047894b010a174c23d81a90dfe21820d4c2ff024a1a8435186ef0d8206a42fd813906ce226a0d4c8ab1ac2224a0bcc0850a8e334c6b58d6f052e0c0430a85a70b6618e422881bf02d70dd429f827b04ee084c060405b8042023c02d816b1106233443683970632228c2a780ab05ee0a1c4fe844d0d421a8c35b86c104c105ae16d82971a9230cc0fa88a3112223ac4418143059604d40c3855d1a821a820a2c43b08f6131c3838bfd028721b46bd889080b7023c49d8675028621ac450805b1161050e33a843b052e232c43588a11102153c05582ff026a0a3c1b58143011a113446e414397622d5431d40b9887611ec263870717fa04940d8407f801a30ac26e80b905ba130c010813f1ae601746b580ef00fe079404f812311060d74451413f860a0b746b585eb0532161c1998a670b6216cc10782110c6618ec03b84510a760dd40d58c6b049501fe21d8d6b05ba027c6b9813f00fe211c091884910960a2c09a85fb16d22dc43138b6c80ff027c03f81230d7e1be40a185fb015a04e42cf889a828721cc1b48892827f35ac04f8297027e211c0918849028304d41478b68827f027c21d8123098604fc0258b3f16722cf422881790a9e2d0209fc87710e2153c1478b7d02f62da2077c021011d02e6010808f01720794077813f02d503be0f2829701de04fe0328141027e024a0a0c6990d5e23ac441889105a606a2077c1e50126233447588831146153c2ae874f19be174c69e88de817310ec251805d0cea02e40a080650532024c0f083c715862204458888f00960a2c0a48b4c81730c1414b814500ca072404981f50cea037c0f083c711962204447854f13a2012c16881870d261a6407781430d5e156c05c81a30b6e04cc39e8ba483c311ec26387090d2a0d120a2c093052e19d4182847b01be0dcc34986970d22220445082d10112050c053828f01b9050e3208689046e223c17e81870a560824651827482570b8c2f58587052a0834533409795e2099202dc5fb0429003623d8021012e09cc13e8aad04be06bc2b285d30bc204ac4d1899f028a003426387090d2a016c19d400d878e22d4069800d06a2313202dc47b028623dc02d896a82871bbc34a83e7043104ae13e85d30aca06bc55682e708f6130c10281d90256051466183c7094610ec31584c70286241438387090b0a1d4434a86ef1a2a078447a805b12c907861f38d6111f506362ea8d60812f07840108097031a23020f0c021012e07ac0c6c10f03b20c1404781f9028205ae049843b11d60e5c45180ad04b1050623d867510b222841cb82f90bf602b40a041439146237c0e8885a812f008404b8145087609f42f081430aca097c2e98273092e15e4669847b02d607840c6890312e20c5c4ae41e1922e23bc0e8892a831b10ec23d80ab05fe04940c686a1078e1a5419b854f055105ae21d81430aca09cc24b857919a624ec0ec812b078e131c383870917fa1af437b869502d60c9c0f0416b824a0ac42fd80ad02722b6c48e412b840a04aa04bc021012e023c12b88eb03b208140d8843b08f602ac17f8125031a1a9c1e388cb0eb60e5c2a78cd11a29039e353875b1a29025e01086751856023c12b843b004224ec23d820503b2025c07384c7078e096c46640e783621c1c5fe8c591165025e01081d9040a10ec49d847b06520f1c466839710da153c05689fd04e216fc2e086a30b2615d4341800d02d60a642f280970c66039c46f416b90da228c18d8db10932113407483e102d50ca60ec843b098e1c1c5fe8327036109661438258864f31644ac85a085bf17c469e41fb815a07ea159c85313a221ea057c2f5015d0ac647689d3122908666b0890083c323c44e9891e827b2abc44740b7853e08a2057c28b03c101fe34a847b13a2016c05b86d310f5016e3778695087611ec1ee808b00b6341c1c583f280ab10ec6a140038afa000c2b885690121010e31c827904ee151c37e402180aa010c67a80210cf2235a010c02100aa22da010c0af021e01fc05782db008633d41018055127201946a48021130102be0218219078e080c61580af027908660218cf504060154261806500fe260410c810f072224e4010c98d00d600844de421999ea01944c082030652243410c8939015e00f44c682b9129908661f3869317fa129c62c83271352263421a821880ff010c032820300aa01fc08780af06520d5203fc675008601941018055098630ac07182db007a0e4461982b10c8635ac03f42b180ca24dc4c5897f00d600844dd422393a605c44be4087844623ca02ac08700aa010c67a82b10cf20aca09ec0750695021e02a8043046e2f142cd8d6700ea00f41878203021e2adc68e8d05054e021c192873f0b72017401080650682027c09e802e84cb0a1c13242b3978a2332158cac7116902de42389d310e102be14b8d49054a2b5a03fc94b093e021415886210c5a165416f80b7191e31fc0574055808633d4261811f00860c0c02a803d0986080c03283910362190c6b582dd103a)))) (q (q (ReplayFast.packedGroup 6 0x30c14c80d9015a0f3c06c8ac302150366493867512490256106829914e20c0416b80e3012a2a4404881de80ab1614073403d8b421a8c34886a10dde0d9c2fc840f0986015467c82810ba618cc31a854f08a1002e04780ed0016008406e8011032200841be83cf190200f417d84a701c20b5c14c8bff0316074c03181030d421a5406c863f0cea237c4418171030e0b4c42d82a1093a08240eb85930486017c5ef824683af0df41e784b70479036614c81d31842036446e41d397fe0f3c25b8a45190e074c06940d999023084475888117fe0df41e784b705f6018c00381030d421a9435386950d661d6c0b88859093a03642c2823c81b30a641e781d70cd207d42fc8333046e090c06c423d84de0dbc1ab805f075906ce0d9801881db002c00880ec846f16f42df854700bd03b60768675047221b2076c0210ace21aa006c05f17f5002e076800b01da08dc006823d0cf626fa11ec0c90cf22702006c00d133108de01080ed81da023a0e9c54b149a106c1b2419186fa12dc5ff83df088612540c882c300be00640698700834b061c0fb81d281db159c1ca40dd834a03b411b89550cea037211bc237184203b211bc0ed062a0694006895281db06944a886790cf6255c4aa80ed0131069611182371902069211bc141111d088e00883b882571594095407f8c3201fa06ecc8112ad00462c0801101ba021c610820f911e069633a889081bb004406e895112ba021c2b3867512b500462c080dd0022069410782219842021a107c011073107b625f89df055609ba0d2c4c30242021c13683888023160400881a5010e159c0f6810f10b507b633a810f10b10696043856704ad03663198c951b1900fe238837e802303740438567002219d445f803f011e062c465403f8cea0864440830506660b5c14c847f01d6103c06c88dd011605c434986970dee1bc402d8cf904420e5a008c5671182086444181870022023c0c588cc802323ac07582d705320c14199803f0d2e1bc434c86af03ea086444183cf05aa11fc20780d911be022c67c85d30c9a00440d288cd158604cc2a78ba481b30f3c1be84bf01ca12540c985f103da32f42b9856b0b620364319403f879e154460188c3008e020c46f84950be2322c5df803f049507b61e7837d097e03940c9820f195e07b465e42218ba6004210cc30503f1064e2c9837d0326034c02f833d1965084e1368086842319e445141eb886a18d206ec0dd062a2b9404c867904ae159c45141698ace021a06ec67b03d6026418a84c3111e22c4144825703e2167404781210bf210ec05681690d1e1b3c06e81a10106025444041698d7a05a20a0c5eb1a26252c24d814083d7026418a84c303d5083e2a7844d0be2125419c8a110c620dc42b5857301b107ae136812083c32e5c65a8b8e838b082c17a8d5d074d057e165848902be0a7c67441bf859e18fc3a38380836b0bc41a64183854a2f1a09cc50d09d2160a04ec53500310046149820d03063494338809d02fe00ec0088c4e80b712a402d4097827202b421c8096835f2f843ac41a9887236d2012c2e9093e1aec01240e781ce27f20d3c54b0aea17020bcc20b0135057e0258ca913a10266043858101320ee20a0c1410b02021a0a1c6b10d820cc20a0c099188904fe19886c3047903be14780ee827b0a1c077c13d13a502e605680ab1245026664080878016026404380b908fa270c67e82b68133026405c808701de33f40878679175503be04c80b908f2114c043800b0042130c67e8285004e0aec21d80ab05fe10642fd89870cf205e45d540b98016235c0438099155e021c33c800b0172043c45b40b9810e026424f82e90cb6174c33c800b0042130c077843b19fa009c05c817912d224a44cb82ff028502e605c891b1266248c6b081390d8e1bd205cc0ab024a0bfc09f897d0172258a09fc6a30d821a843778d610272261a04cc67500162352043c00b010e026423f867912190266043800b004219e433d89c1121a270c21d82c7013226042b286d3025626f40d4898c81330a341f386970de202644a6813503fa33a414e815e813309f40d785d31ac226f2043c00b013203bc2518c2b0016021c09f8383133a23fc2b286d3025625044cb898302e202b42fd81a70d2504fe005802109860c140fc813f0369021e07784c30242002c0da88510016235c21d800b0986050404386930d7a226409c88a8810f35ac04f82dd13a6021c4be8963040a09f404585fb198618843168b80828335ac04f82dd0016076414b8d73113202240a08878836b0cb446b40878446021a04cc47f044223fa005c00d062a130c04c81bf001606d20dfc099001a19e40da808519fa009c37f88cc836b003418a84dc813302642c0800d062a0ee20d0c2c505de068204cc099001906a614482be834f1bdc56d414585161a8c3608168828702341b1413d8112338205cc5fb1891003600685810986047c640800c8163082c057407f841a0c34308866d036a0a5452b858b0b220714228804280b702b42fd8ada801b01fc006810f00b6127c174808519a6252c67e80330dfe22d202dc07f001a043c12b400d801a01fc1dc8021011e10ec49d805b155e019414c8145018602e444188eb119a06c41cb81430a9e0b7c05582f70d42237c3a38c4901621dea05cc14505320194557867501720f1c0d88397027a) (ReplayFast.packedGroup 6 0x2cc09a8181091633a45b48bb9053e0a7434d86150c16020400f805f025d00b606c806101260bf40c38119060a028432080b505a2037c0fb802d00020a5c029866900a21d543ab81470d2a1adc150868304122b5c13a808f014e2b6c0858d6b0166122c02480f1011206fc326814080a702d406f811901b20b440308093005a000414b81f703860c140508585097e050c0478063025602cc0388053014e05fc6bf810c80e3020c04581cb0215014e60186930dee2b6c08580530019018e08c814301b202d407880a3011204d4031812f0336122405b4063897e32bc07083cf04de01c41d089f91749012602481ca805b07dc17e8187060a028432080e504a20a2c0a480c900a216140a1808f015a047455f80ed038a042c35f806301e217c435682a1195e0b5c14c8209025e157401640618232166403084c1062607c457281690b0a19bc04780010bf202b409f406f8cee02ca028c2fd035e19a2026cd330d0a093200ac13d009a047a007c18906060b64102813303720af40bb80151a9a003c028806f05820c7c0f1409781fa0324059810302422aa40498001155e33f40a180f10216025c04740a189520672008c2e9088a09b40508010823b016c3628abe819302cc07e811d0da6042c0008103021e032405a8093043203640b886930dee016c0cec143011d065660981bc823b3084000812f002603c405a820b050e0224166848916021a5c35c822d0ba609f415c80d881fb1a3405980fd0232127c68980fd0026046205cc11d017226220c0c19519b21b944978c8903022cf40cf8b78803f007c68c418197ce06045f640b7859602dc07a419b825e012c05a41938cee235a0c8c8dd11be19dc45c418d831a036c0688b86831b2e2c0678bb0831733640174185809a02ca0a1cac7001903b60a180ec82bb12bc248847282a3030c4908046823b02e40548934821312446738447052e185c6b785b10c7103fe2ad818481f710fc08d403f86020a5c16b820d03be00fc0ac40d7840605a205bc6990d2e1abc35c80b680830f3424780410a49028e14780f081371334023c04701b60cd2023cb9501ae2d82009c10f05b6040c00080f105ee082c00980b3093e02a41438d6b0216196c04685d3008e024c11a86a10d461adc360822f02c20972023c49f023a0424250808f087206ea009cc8105b6043c081800101e203fc0858499050e02a4167820b05ee024c68f809b0d421a8c04786b70d8209740c5808301f632fc02385d30bc617b4115814701e20a1c058815d02d2004c18180a302a1062e10580a905ee0a1c68f86a30d82097435086b702c208a207fc287059e18fc105808d0baa08b435a86bd06da17e40548bfd18b2347c07f84a1012610940b44185850e082c2ea874a82ef0b641028a9882e712ac055823e8003000445741698002223209ec001117904be00088d28217000446d4103800221a2078c001113d03a6000896c81b3000443f40b58002215a059c00111cd024e00088e8810f00044da4075800225e2039c001128901be0bd8173154d01a603480b280db01d408b406b85220a2c452404d800219dc2c088e880430a8c62e401f83ea066c0ce819f168d004e00086b70d5a227c009887e801b0004464400b861e02cc0a78baf00de09fa000c1850016095c0b4800b0002084444a400b990208840058c8107320006000818504260132000c001030a095a000c00d0406013408782db1a9200040c2818d036201ac1cb4001800206142618087001a2a5408f4001809a00340c2800103fe021a000c04d001a080c24c801f011e0f7c0008020803f06140438185009a0034101810f05b6352410d8499007a036421d840f01860c0c192859b079e338c2df807300da18ac317801f02ed00061a1859b180e0f3c1be85bf0ab615cc587800101e20eda026c185010e00342618a95023100f6644892f01f500360c28087001a130c1368c21024100360c2820f007a021c006808f03160132006c18504ae021c087809307ce1a4c04482cd01be0f3c006821b02160e5c14b81d9016a063404f813d03a223ac440864105fa061c295821f043a0e845b440b5830a095c043810f0126042c1cb81d9052e103c1e784bf01ca086c0818caf197a01c44fc83a101c22e9201ec185041e095c6c981b105f630ac043800d093a0f3c09782e1031a06ec046839701d200f41808297014e023c1cf840d0c2e075c0f380b4825f0614043812f00990036043843d001a12540c640e9851e0daa006c435087a10ec026818d011e0f5c220833906a6178c00680e8831b237433a88de830b32042c083b882a308043a64141859604d41478230821711fc085413d8baa04f2085c43b021504f621b81d081b302ac05680d8821702b409e4103879e064a03fc34900fd03b617a81a481c32a540f640dd8906063200ac5a3002900e61848038816f02dc0d140c5809621ca04cc1e511ad00b60168184812b0acc46740119a46015a005c21b0016130c0088065023d014e2a782de807f002466e402d805a091a008c09904362a54005c2230016004406e82d7098608341808099081e207408c8095007e0254029849d0812072416b820d05320d8466e81df018a0e8c1d283d70b6a11443e0863a81bb088c0a080990022037400583cf01c2103c0618c8105322b0c0a8839681c3050404c8c81081e)) (q (ReplayFast.packedGroup 6 0x9e006848d0be20a640e5844b197e054200dc00d004e00bc0898919001a333c00d402f801a006c2488d13001a006c00e80270d262ff44bd8d1f024a00dc4bb401b801a1a4c5fe801b006600ba00dc01b001a00be089886080371a4c5fe808f0472006c45382351199006e0068447052e185c31c802f0392006c01d853304061bf2017c61704720034013869317fa25ec68f80a7020e00ba019c9fd024a229c1a488cc804f00cc0138039001a0d24466808f00861a5c378869317fa003406e81250069009e10d8031013e0034013803903b20a5c0e384470e6e017459f80db1679010e01c800d04361a4c5fe8043000601244d881130c3224c44db8d1f014e00be2578297088e185c2168cff05ca11bc01740498072000c3498bfd001a0d244db8125009d010e001800d0d262ff40898043190226da021c931001a1234092804880731a4c35e8bfd001a229c01c80030226010c4988235136d013e0898930809303ec4d840398062213c453820b050e173c01c404382260ddc1c982390bf2023c1b681fb122500e6640800d0d262ff401989ad046a00d6089892c8067073400640318062009601288b4806304540064025801a00941a488a70062213c16380330896111c0478019118900ce006802519ee058a018c025001a124c0ba811b0092232a012c025119900be31a83590c71009e08a8126804b19dc00188ca803302b414481a8802f116c6d44011823600d438c400b871a218a001c64b0006025c248800b002200bc01840118016192c0018097199e0a6a005c00b0c96000c02f400b802e192c0018097198a333c008844f0896002c089811100d6027c0918042802f009c2bb80630b6d002e001864b012e00446628ccf004e190c00c800b022e038c174894b004a18a42df8207002e01ec0194017840e009417480e30c86015c00b85570067076c5d240198c96000c04b80110896113c0ae8cc5199e308408a809f00ba030c49081270e6e2cda008c64b0006059404b400b98420532001c0330922046c00c85770af2000c01385710ad20244019812b010a151c01c8057002e00444a581150016111c31684cd0182013a01cc12b003215e400185710ad200cc0428547002204540058091004e00e431c8447099a3214027c5bf04f6053c10340398066000c4a58491005f18b408d4003803215c42b48033005e002c00180910256013c028402f801600642d88d6f022d002e0198003092200642b88569012215e42bb812b004e12d4088830b013e0174005854f0b5e151c2d88b59099e01dc0c586290c5e085c6a7839f0cb61bf41538058801700642bb8033022204ac001809f022615e4013800b10de081c0e0812700ba1cdc59d400b80a600cc00c85770af2044402e812b0006027c2b885690122009c01785bf038204b40c584c5005e039400c85710ad2024401386430bc2195403b8039031e002a017c019025615e466c80330aee044402e8003013e0c2c25a84910ae215a404880270b66133c227816f068200bc030826b03ba0432030c2a70616060c03481f280a700cc00c81110256000c2b885690122014631c844f088e023c31985d30c7210d4427889703a22312021c05d0e6e2cf2019c0430066043c00740338232006402182970ae215a40488d6f0b6218cc2f080770ca618e4095857919b216cc18e8d6b05ba15dc0638027006600440288067010e01cc113807480a305ac22840438242252c2e98cfd003215e409580c700c2024c06c80f1021604f417982cb03fa04da00cc019198a076462a40198032306424880508033009c00c85b719a60b741ea8120803301c40298cd3004e152c2da85470032010c1038121044a124460d85590c52119426740438a96151c038801900a6009c6738da104060c7414b845d0c52187402182b50ab101c62f0813b08b6195a029ccd31ade014c09040638a8e152c0138197153a178415381b280a7009c1ea85bc804f192c0298097004e151c2d580851ade0482030c291051e03a2013c053004e0146669800e804f192c02980970b4e35bc0138cfd0241009e3258053012e169c6b7857700c201440908063004e021429b837480c7192c02980970b4e35bc2b8856901221144090849f05d2021408f816f0a7202f413d40618c96014c04b80610ae215a404882690c610186669800f00a7124408d80530b4618a460d40538896113c6628ccf00a6065c4a58c1b013e3364093873700ba2d040bd8b3880bf0f5404b405180a2014e2f085e701a501462d28cd31b42306c0904049896633b4223808f0692044416488a705120c544308a23036900de0548109114d000e2258002803f2cbc38640138026003e01b8001003e046405a80970916048418281f901e2028c1058d3519d2173c349800f02161af40b48bf3016217e405380ad1a8e023a01bc12103b2007a016c2eb05da0bd409e80d70665007e0908119016a0c1400f85f9005a00dc078829701b2028c09a8049016630846b7812f03ea057a024c48b026a022469a8ce90d2e082435c82790282029c2e981eb01dd00de14b830500ca04ac0aa8071186e0564059808f180600dc0ab848b0d2e318437885d30be233e4085402d803e03640308093000217ec0ce401f81b202d4016816901ae0194078801f0192000424582b8803f0194078808901b2037c14b8d6f0146) (q (ReplayFast.packedGroup 6 0x237a005c00b00460f4c012c013004d00660a9802311d622c443585fb05120d9c025877511b9002e1e9800300160094016801b008a00ac42c88bf116223741638019005100ae005802500460f4c016801d008a006c001802b1182216c45988df03320bb414480190506059c04788a303ea2ffc00889eb034e02ec07c814a805719dc01683d3008a006c452884d11720b5462186930dee016c014cac7011d00962a7800307a6045c00280a50092003c012802f0022161442d88591096212411a80e70ab61a84047874700820934429400b800600d4005802900060f4c04780090056045c0208037090e00cc002800f004a00444248853024603fa014c03d003600ac0148098801700d42a7800307a6002401580990016006c014400b822e002404c800b0092015401b40298cee00a4426404d8026166c024806d0dad012e33b8179114100d60118034809300142df402f801e2112000c02f0001011e11d8000802f005c0004045839e0002021c255000101060be8000807f046c000403b865e000201cc721000100d64e68000805b12d4000401d899e0002009c493000100461e9816c801f0004007801d0019003e0068011000a000c0078001089e153c122855b00260a5c0ec81390c75004e4558893009a22c2008c1cd0001003e00081cd0026004400d800301d6219446f88dd05ee02a411a84ad19761a840918695001e0252008c001022600440068025800200760028299089e0d9401740118026000c0048489002200740ca401190be228400888a2803b17544358d1711d5004e00484890026007467b808f00020ddc2fc811310be274c1058287015a1a4c67486bd02c2098a00ec01d19ee023c17b8013000212cc00484891b3e226c01281ce803b33dc04782f702e6004c67b808f000200745db88a080270c1c00283328013000401e88630012226400988b7003e214401688d7096600741bb88d505320d2467b824f1152023c05c82f7095605cc65d88cf0106026c0e7402d807a218c25682ff0012226400988b7003e214416b8299005a235400283331a920ab445480a9048232ec5f788ce8027002444c801311ae00d401c8850806b00f443180010076235c1a48035115100ee0048899002700b40204009807e00f443180010012235c1a48cf71152023c255833f10a200ec08a88b6801300f443182ff095a19dc45b80090086023a004c03d10c619dc45b8009095a0bfc00084af088e04542678851067e033400988a88087000405580cd022a2142020c67711a900f60008113116e00f401fc00311a900f62c0819280770004428803b0222218a01dc851006b000401a88d5059233dc0478289036a0e4c01281e9110900d600080f30622222401a8289000236445fe86cf0342331443c4039990216040f74037818a212a015c8d510b2012c440402587aa320434640218116016c34e80f48027029c22c845b088e3322004c3d50001001e0888000800b00040898001001a113c00285ab00020f540098001000a0f5419185ab001a0d3c0038009002a00ac0124007801a00041ea8323000a16ac0108253002a365c12a4005801a00041ea8ccb00420004006825307aa080c01b850f068e044c00284b1008a001c1af8104806f16c400083d5002a008e006844f00010086006800107aa12c408a82050406044c390837d0042169c094836f06be30b2010c48f008235441af8130803f0454000401b82260002008c4ad0481003e14c820506660ab453882d90002045401780110896132c266801f0036008401185bf006e179407c800e806f0a6416c80010896007c22384cd022a09243198d270a6a0d6c00740238c52188c2a382491a4a02ec03e8a6880430ab401085c1004618a4124401b8af630c2008c00103b20a641028333055a29c4157821905b2045401780110042073400f801b007100462bd8037002217c40d68039036d004631d86350b5e168c06a8010806f092401285e5006e030a01cc0bf0046009201bc0d5181202ea017c1c1089e09541228555005e01e201accf7011d00ce16a82d3108d00c62588000805f171c04e402d999e0002013ccb70001009601280cf008d009602380d1019500561bd800c80270de4006400f86ea0032000c013000201fc007813d0126000c037400f801e023c0138000801f003c0878103081e004c000840902162a1c04982ff06ce17e40ec803e800300bc00085f90b3a047c0178267000300bc0008013001e00b4018808f015a0054087830702060ccc2558101028a035a00ac025002a02ca018c239064100be00780250166024c33b813d021e040c0008013046a1a8c36086a50d6602a4032816905320be41458149066202bc55f86630412023c0ea81e117fe036466d8a7101a62f72012c00f155e004e009811f002604f400181848027003c16d8013005e00946a4402f821603c4007808d0026043c08182db0006352405980d70baa120c17d8363011e009e033800c804b035c0e1800f00260a5c16d80f10932076406c803d026a0034226854f00f206340ad8ba4801b0034012401b8af60f6464e400d801a044c00d8027005e35ac018832a805f00bc0138896805f006c018884f1a6a00344e98489134e34cc11989aa804f009c667800c804f009c00d8031109e232c46188c4804f00c4427801b004e020c60186d31195) (ReplayFast.packedGroup 4 0xd0002160464080468003153c01183d3000e000400480eb022e00b401c804506f2007400180171a1a023c02689df002a06ac0c884391795000600282970022010c28680008013008c1e98009004a2132004c00b0046002442d400b8006002c33b88588017008c004c013007d001e563800b0a9e000c01183d3011e001c01280310072011400e84770012229446088bf109a22e416a80208013006c024800f0b0a00a442d4007811e00242fc801f00460f4c009801d0942001c0a98003002e006433b886d004e22ca00fc3150006023c004854f00460f4c08b802d008a007c14087450a760de2004c54f0006008c1e9863905020024016800700360114047802b003f007c459885b03320e6c46f402b914a213445f88b905aa0e6a00fc67710b222c446e82c70735002601d85d30016002401183d3011e007c0188bf8803f153c00183d3003e001402480110b0a156c014874f1162039c4354029908a039c42540098016000c004808f11d622cc43688c113fa007c350873910b5002618a80230a9e18e4140803b0ba60f4c00b8003022e023c47588b310da30ec25582c918b206d400e86a103ea11943a380110ab619442438483001203dc46f4027804608541b388a30eea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21573 : (runProg 6 (evenMask 217) (s21573,get4 s21573 0) p21573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h72 h76 h80 h84 h103 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u20 (R u12 (R u4 Z149 4) 12) 20)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21573 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4486,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u120 Z1231 120),Z6150,(R u120 Z1231 120),(R u120 Z1231 120)⟩,Z2182,(R Z3022 u60 60)⟩,⟨⟨Z455,(R (R Z4811 u8 8) u72 72),Z455,Z455⟩,⟨Z1413,Z6428,Z1413,Z1413⟩,(R u45 Z2334 45),Z3326⟩,⟨⟨(R Z747 u16 16),Z5141,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z6606,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2530 49),Z3735⟩,⟨⟨(R u20 (R u4 Z1008 4) 20),Z5624,(R u20 (R u4 Z1008 4) 20),(R u20 (R u4 Z1008 4) 20)⟩,⟨(R u109 Z1906 109),Z7276,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2780,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4564 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1321,Z6208,Z1321,Z1321⟩,Z2229,(R u124 Z3082 124)⟩,⟨⟨(R Z509 u76 76),(R (R Z4836 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1483 29),Z6466,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2382,Z3462⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z5248 u36 36),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1646 80),Z6658,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u49 Z2578 49),Z3816⟩,⟨⟨Z1114,Z5737,Z1114,Z1114⟩,⟨Z1973,Z7493,Z1973,Z1973⟩,(R u103 Z2833 103),Z4166⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4730,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,Z6274,Z1349,Z1349⟩,Z2270,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z560 u76 76),(R (R Z4858 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1499 93),Z6508,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2424 109),Z3575⟩,⟨⟨(R Z932 u84 84),Z5455,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1759,Z6911,Z1759,Z1759⟩,Z2626,Z3861⟩,⟨⟨Z1147,Z5806,Z1147,Z1147⟩,⟨(R u103 Z2027 103),Z7540,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R (R u120 Z2892 120) u128 128),Z4316⟩⟩,⟨⟨⟨(R Z299 u72 72),(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,Z6382,Z1383,Z1383⟩,(R u109 Z2317 109),Z3211⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4889 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z6546,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2510 113),Z3644⟩,⟨⟨(R u20 (R u4 Z992 4) 20),(R Z5550 u36 36),(R u20 (R u4 Z992 4) 20),(R u20 (R u4 Z992 4) 20)⟩,⟨Z1847,Z7177,Z1847,Z1847⟩,(R Z2756 u56 56),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z1182,Z6068,Z1182,Z1182⟩,⟨(R u109 Z2115 109),Z7625,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z2973 124),Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,Z6178,Z1254,Z1254⟩,Z2186,(R u124 Z3028 124)⟩,⟨⟨(R u12 Z471 12),(R (R Z4817 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1419 12),Z6436,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u45 Z2338 45),Z3375⟩,⟨⟨(R u80 Z758 80),Z5158,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1590 93),Z6616,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2551 113),Z3759⟩,⟨⟨(R u93 Z1070 93),Z5674,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,Z7312,Z1930,Z1930⟩,(R (R Z2810 u39 39) u56 56),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1328,Z6224,Z1328,Z1328⟩,Z2236,(R u124 Z3092 124)⟩,⟨⟨(R u12 Z518 12),(R (R Z4840 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1487 93),Z6474,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2394 45),Z3500⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5259,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6676,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2590 49),Z3823⟩,⟨⟨Z1120,(R Z5760 u36 36),Z1120,Z1120⟩,⟨(R u103 Z2004 103),Z7504,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u120 Z2872 120),Z4194⟩⟩,⟨⟨⟨Z255,(R (R Z4755 u8 8) u72 72),Z255,Z255⟩,⟨Z1356,Z6350,Z1356,Z1356⟩,(R u124 Z2276 124),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z564,(R (R (R Z4863 u8 8) u36 36) u72 72),Z564,Z564⟩,⟨(R u29 Z1504 29),Z6516,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u80 Z2468 80),Z3589⟩,⟨⟨(R u20 Z941 20),Z5475,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1765,Z6951,Z1765,Z1765⟩,(R u120 Z2660 120),Z3875⟩,⟨⟨Z1155,Z6032,Z1155,Z1155⟩,⟨(R (R (R (R Z2053 u8 8) u36 36) u39 39) u56 56),Z7544,(R (R (R (R Z2053 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2053 u8 8) u36 36) u39 39) u56 56)⟩,(R u113 Z2927 113),Z4326⟩⟩,⟨⟨⟨Z340,(R (R Z4779 u8 8) u72 72),Z340,Z340⟩,⟨Z1391,Z6402,Z1391,Z1391⟩,(R u109 Z2321 109),Z3237⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4897 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z6556,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2515 113),Z3689⟩,⟨⟨(R u20 Z996 20),Z5599,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1855,Z7204,Z1855,Z1855⟩,(R u120 Z2762 120),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z1195,Z6076,Z1195,Z1195⟩,⟨Z2136,Z7641,Z2136,Z2136⟩,(R u124 Z2984 124),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4530,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1287 93),Z6186,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2197,(R u124 Z3032 124)⟩,⟨⟨Z492,(R (R Z4825 u8 8) u72 72),Z492,Z492⟩,⟨(R u20 (R u12 Z1430 12) 20),Z6450,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,(R u109 Z2358 109),Z3434⟩,⟨⟨(R u80 Z807 80),Z5213,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1594 93),Z6632,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2555 113),Z3793⟩,⟨⟨(R u93 Z1083 93),(R Z5710 u36 36),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z7332,Z1940,Z1940⟩,(R u120 Z2818 120),Z4130⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1333,Z6246,Z1333,Z1333⟩,Z2240,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R Z538 u3 3),(R (R Z4847 u8 8) u72 72),(R Z538 u3 3),(R Z538 u3 3)⟩,⟨(R u93 Z1491 93),Z6484,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3539⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5275 u36 36),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6692,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2604 113),Z3843⟩,⟨⟨Z1134,(R Z5777 u36 36),Z1134,Z1134⟩,⟨(R u103 Z2010 103),Z7515,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u120 Z2879 120),Z4210⟩⟩,⟨⟨⟨Z290,(R (R Z4759 u8 8) u72 72),Z290,Z290⟩,⟨Z1360,Z6358,Z1360,Z1360⟩,(R Z2290 u76 76),Z3183⟩,⟨⟨(R u12 (R u4 Z574 4) 12),(R (R Z4870 u8 8) u72 72),(R u12 (R u4 Z574 4) 12),(R u12 (R u4 Z574 4) 12)⟩,⟨(R u29 Z1508 29),Z6524,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2490 49),Z3615⟩,⟨⟨Z982,Z5510,Z982,Z982⟩,⟨(R u103 Z1797 103),Z6977,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2681,Z3880⟩,⟨⟨Z1167,Z6046,Z1167,Z1167⟩,⟨(R u103 Z2061 103),Z7559,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2942,Z4342⟩⟩,⟨⟨⟨(R u103 Z344 103),(R (R Z4800 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1403,Z6410,Z1403,Z1403⟩,(R u109 Z2325 109),(R Z3261 u128 128)⟩,⟨⟨(R Z694 u16 16),Z5072,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),Z6578,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2519 113),Z3710⟩,⟨⟨(R u20 Z1000 20),Z5607,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1865,Z7213,Z1865,Z1865⟩,(R u120 Z2771 120),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z1199,Z6096,Z1199,Z1199⟩,⟨Z2156,Z7789,Z2156,Z2156⟩,(R u124 Z2988 124),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1304,Z6192,Z1304,Z1304⟩,Z2212,Z3044⟩,⟨⟨Z505,(R (R Z4829 u8 8) u72 72),Z505,Z505⟩,⟨(R u124 Z1452 124),Z6458,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2362 109),Z3455⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z5237 u36 36),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1627 u16 16),Z6644,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2574,Z3810⟩,⟨⟨Z1101,Z5719,Z1101,Z1101⟩,⟨Z1963,Z7380,Z1963,Z1963⟩,(R u120 Z2822 120),Z4142⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4686,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,Z6258,Z1344,Z1344⟩,(R u12 Z2246 12),(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z555,(R (R Z4852 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1495 93),Z6496,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2420 109),Z3566⟩,⟨⟨Z927,Z5284,Z927,Z927⟩,⟨Z1749,Z6903,Z1749,Z1749⟩,(R u113 Z2614 113),Z3852⟩,⟨⟨Z1143,Z5796,Z1143,Z1143⟩,⟨(R u103 Z2022 103),Z7520,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R u120 Z2888 120) u128 128),Z4234⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z4766 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1374,Z6372,Z1374,Z1374⟩,(R u109 Z2313 109),(R Z3206 u128 128)⟩,⟨⟨(R u12 Z581 12),(R (R Z4883 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1528 93),Z6536,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2505 49),Z3635⟩,⟨⟨(R Z986 u84 84),Z5531,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1809 103),Z7087,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2731,Z3884⟩,⟨⟨Z1175,Z6056,Z1175,Z1175⟩,⟨(R u120 Z2070 120),Z7576,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z2968 u60 60),Z4370⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4804 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z6420,Z1409,Z1409⟩,(R u45 Z2330 45),(R u64 Z3274 64)⟩,⟨⟨(R u80 Z709 80),(R Z5117 u36 36),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1566 29),Z6588,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2524 49),Z3718⟩,⟨⟨(R u20 Z1004 20),(R Z5612 u36 36),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1869 u68 68),Z7227,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u120 Z2775 120),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z1203,Z6122,Z1203,Z1203⟩,Z2176,Z2999,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4490,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u120 Z1236 120),Z6154,(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2183,(R Z3023 u60 60)⟩,⟨⟨Z459,(R (R Z4812 u8 8) u72 72),Z459,Z459⟩,⟨Z1414,Z6430,Z1414,Z1414⟩,(R u45 Z2335 45),Z3333⟩,⟨⟨(R Z748 u16 16),Z5147,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z6608,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2531 49),Z3739⟩,⟨⟨(R u20 (R u4 Z1009 4) 20),Z5654,(R u20 (R u4 Z1009 4) 20),(R u20 (R u4 Z1009 4) 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7285,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2785,(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4584 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,Z6210,Z1322,Z1322⟩,Z2230,(R u124 Z3086 124)⟩,⟨⟨Z510,(R (R Z4837 u8 8) u72 72),Z510,Z510⟩,⟨(R u93 Z1484 93),Z6468,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2383 45),Z3463⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5249,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1649 80),Z6660,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u49 Z2586 49),Z3818⟩,⟨⟨Z1116,Z5742,Z1116,Z1116⟩,⟨Z1974,Z7494,Z1974,Z1974⟩,(R u120 Z2867 120),Z4182⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4732,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z6276,Z1353,Z1353⟩,(R u124 Z2271 124),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1501 29),Z6510,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2435,Z3577⟩,⟨⟨(R Z933 u84 84),(R Z5464 u36 36),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1761,Z6946,Z1761,Z1761⟩,Z2628,Z3866⟩,⟨⟨Z1148,Z5816,Z1148,Z1148⟩,⟨(R u103 Z2028 103),Z7541,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2893,Z4318⟩⟩,⟨⟨⟨Z300,(R (R Z4775 u8 8) u72 72),Z300,Z300⟩,⟨Z1384,Z6386,Z1384,Z1384⟩,(R u109 Z2318 109),(R u64 Z3216 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4892 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z6548,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2512 113),Z3645⟩,⟨⟨(R u20 Z993 20),Z5589,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1849,Z7181,Z1849,Z1849⟩,(R Z2757 u56 56),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1184,Z6070,Z1184,Z1184⟩,⟨(R u109 Z2121 109),Z7636,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z2975 124),Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4516 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1255 29),Z6180,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2187,(R u124 Z3029 124)⟩,⟨⟨(R u12 Z472 12),(R (R Z4820 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z6438,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,(R u45 Z2339 45),Z3385⟩,⟨⟨(R u80 Z760 80),Z5163,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1591 93),Z6620,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2552 113),Z3763⟩,⟨⟨(R u93 Z1076 93),Z5678,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,Z7313,Z1931,Z1931⟩,(R u120 Z2815 120),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1329,Z6228,Z1329,Z1329⟩,Z2237,(R u124 Z3093 124)⟩,⟨⟨(R u12 Z519 12),(R (R Z4842 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1488 93),Z6476,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2395 45),Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5261,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6680,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2591 49),Z3824⟩,⟨⟨Z1122,(R Z5772 u36 36),Z1122,Z1122⟩,⟨(R u103 Z2006 103),Z7505,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u120 Z2873 120),Z4198⟩⟩,⟨⟨⟨Z267,(R (R Z4756 u8 8) u72 72),Z267,Z267⟩,⟨Z1357,Z6352,Z1357,Z1357⟩,(R u124 Z2280 124),Z3158⟩,⟨⟨(R u12 (R u4 Z567 4) 12),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,⟨(R u29 Z1505 29),Z6518,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u80 Z2474 80),Z3591⟩,⟨⟨(R Z962 u3 3),Z5479,(R Z962 u3 3),(R Z962 u3 3)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6959,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,(R u124 (R u120 Z2665 120) 124),Z3876⟩,⟨⟨Z1158,Z6035,Z1158,Z1158⟩,⟨(R u103 Z2057 103),Z7546,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u113 Z2928 113),Z4333⟩⟩,⟨⟨⟨(R u103 Z341 103),(R (R Z4782 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1394,Z6404,Z1394,Z1394⟩,(R u109 Z2322 109),(R Z3258 u128 128)⟩,⟨⟨Z671,(R (R Z4903 u8 8) u72 72),Z671,Z671⟩,⟨Z1553,Z6560,Z1553,Z1553⟩,(R u113 Z2516 113),Z3690⟩,⟨⟨(R u20 (R u4 Z997 4) 20),Z5601,(R u20 (R u4 Z997 4) 20),(R u20 (R u4 Z997 4) 20)⟩,⟨Z1856,Z7207,Z1856,Z1856⟩,(R u120 Z2763 120),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z1196,Z6078,Z1196,Z1196⟩,⟨Z2150,Z7680,Z2150,Z2150⟩,(R u124 Z2985 124),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1292 93),Z6188,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2198,(R u124 Z3033 124)⟩,⟨⟨Z502,(R (R Z4826 u8 8) u72 72),Z502,Z502⟩,⟨Z1440,Z6452,Z1440,Z1440⟩,(R u109 Z2359 109),Z3451⟩,⟨⟨(R u80 Z813 80),(R Z5225 u36 36),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1595 93),Z6634,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2556 113),Z3794⟩,⟨⟨Z1091,(R Z5715 u36 36),Z1091,Z1091⟩,⟨Z1941,Z7341,Z1941,Z1941⟩,(R u120 (R u103 Z2819 103) 120),Z4134⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4666,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,Z6250,Z1335,Z1335⟩,Z2241,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z550,(R (R Z4848 u8 8) u72 72),Z550,Z550⟩,⟨(R u93 Z1492 93),Z6486,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2411 109),Z3540⟩,⟨⟨Z883,Z5278,Z883,Z883⟩,⟨Z1712,Z6696,Z1712,Z1712⟩,(R u113 Z2605 113),Z3847⟩,⟨⟨Z1138,(R Z5778 u36 36),Z1138,Z1138⟩,⟨(R u103 Z2013 103),Z7516,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u120 Z2882 120),Z4218⟩⟩,⟨⟨⟨Z291,(R (R Z4761 u8 8) u72 72),Z291,Z291⟩,⟨Z1368,Z6360,Z1368,Z1368⟩,(R u45 Z2298 45),Z3201⟩,⟨⟨(R u12 Z575 12),(R (R Z4871 u8 8) u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1509 29),Z6526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2491 49),Z3620⟩,⟨⟨(R Z983 u84 84),Z5512,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,Z6987,Z1799,Z1799⟩,(R u49 Z2682 49),Z3881⟩,⟨⟨Z1169,Z6050,Z1169,Z1169⟩,⟨(R u120 (R u103 Z2062 103) 120),Z7567,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,Z2946,Z4350⟩⟩,⟨⟨⟨(R u103 Z345 103),(R (R Z4801 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1406,Z6412,Z1406,Z1406⟩,(R u109 Z2326 109),Z3263⟩,⟨⟨(R Z695 u16 16),Z5093,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1557 29),Z6580,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2521 113),Z3713⟩,⟨⟨(R u20 (R u4 Z1001 4) 20),(R Z5608 u36 36),(R u20 (R u4 Z1001 4) 20),(R u20 (R u4 Z1001 4) 20)⟩,⟨(R Z1866 u68 68),Z7215,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u120 Z2772 120),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z1200,Z6106,Z1200,Z1200⟩,⟨Z2158,Z7825,Z2158,Z2158⟩,Z2991,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4552,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,Z6200,Z1307,Z1307⟩,Z2223,Z3051⟩,⟨⟨(R Z506 u76 76),(R (R Z4831 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6460,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u109 Z2363 109),Z3456⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5238,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u80 Z1638 80),Z6648,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2575,Z3811⟩,⟨⟨Z1107,Z5723,Z1107,Z1107⟩,⟨Z1969,Z7390,Z1969,Z1969⟩,(R u120 (R u103 Z2823 103) 120),Z4146⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1345,Z6268,Z1345,Z1345⟩,(R u12 Z2249 12),(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z556,(R (R Z4853 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1496 93),Z6500,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2421 109),Z3569⟩,⟨⟨Z928,Z5302,Z928,Z928⟩,⟨Z1750,Z6905,Z1750,Z1750⟩,(R u113 Z2615 113),Z3854⟩,⟨⟨Z1144,Z5800,Z1144,Z1144⟩,⟨(R u103 Z2024 103),Z7523,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u120 Z2889 120),Z4246⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4767 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1380,Z6374,Z1380,Z1380⟩,(R u109 Z2314 109),(R Z3207 u128 128)⟩,⟨⟨(R u12 (R u4 Z585 4) 12),(R (R Z4884 u8 8) u72 72),(R u12 (R u4 Z585 4) 12),(R u12 (R u4 Z585 4) 12)⟩,⟨(R u93 Z1529 93),Z6538,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2506 113),Z3637⟩,⟨⟨Z988,Z5540,Z988,Z988⟩,⟨Z1815,Z7165,Z1815,Z1815⟩,Z2734,Z3885⟩,⟨⟨Z1179,Z6058,Z1179,Z1179⟩,⟨(R u120 Z2073 120),Z7582,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z2969 u60 60),Z4374⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z4806 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z6422,Z1410,Z1410⟩,(R u45 Z2331 45),(R u64 Z3280 64)⟩,⟨⟨Z722,Z5131,Z722,Z722⟩,⟨(R u29 Z1567 29),Z6592,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2525 49),Z3719⟩,⟨⟨(R u20 (R u4 Z1005 4) 20),(R Z5616 u36 36),(R u20 (R u4 Z1005 4) 20),(R u20 (R u4 Z1005 4) 20)⟩,⟨(R Z1870 u68 68),Z7241,(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u120 Z2776 120),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u20 Z1206 20),Z6140,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2177,Z3018,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4494,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u120 Z1242 120),Z6156,(R u120 Z1242 120),(R u120 Z1242 120)⟩,Z2184,(R Z3024 u60 60)⟩,⟨⟨(R u12 Z460 12),(R (R Z4815 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u20 Z1415 20),Z6432,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u45 Z2336 45),Z3337⟩,⟨⟨(R u80 Z755 80),(R Z5148 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),Z6610,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2549 113),Z3756⟩,⟨⟨Z1042,(R Z5666 u36 36),Z1042,Z1042⟩,⟨Z1924,Z7290,Z1924,Z1924⟩,Z2787,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4588 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,Z6212,Z1323,Z1323⟩,Z2232,(R u124 Z3087 124)⟩,⟨⟨(R Z511 u76 76),(R (R Z4838 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1485 93),Z6470,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2385 45),Z3464⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5256,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u128 128),Z6664,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u49 Z2587 49),Z3820⟩,⟨⟨Z1117,(R Z5754 u36 36),Z1117,Z1117⟩,⟨Z1975,Z7495,Z1975,Z1975⟩,(R u120 Z2869 120),Z4184⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4751 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,Z6278,Z1354,Z1354⟩,Z2273,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z6512,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u64 Z2452 64),Z3578⟩,⟨⟨Z934,(R Z5468 u36 36),Z934,Z934⟩,⟨Z1762,Z6947,Z1762,Z1762⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z3868⟩,⟨⟨Z1149,Z5838,Z1149,Z1149⟩,⟨(R u103 Z2029 103),Z7542,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u49 Z2895 49),Z4320⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u8 8) u39 39),(R (R Z4777 u8 8) u72 72),(R (R (R Z323 u3 3) u8 8) u39 39),(R (R (R Z323 u3 3) u8 8) u39 39)⟩,⟨Z1385,Z6392,Z1385,Z1385⟩,(R u109 Z2319 109),Z3228⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4893 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z6550,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2513 113),Z3647⟩,⟨⟨(R u20 Z994 20),Z5591,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1850,Z7185,Z1850,Z1850⟩,(R Z2758 u56 56),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z1186,Z6072,Z1186,Z1186⟩,⟨(R u109 Z2122 109),Z7637,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z2976 124),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4518,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1281 93),Z6182,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2188,(R u124 Z3030 124)⟩,⟨⟨(R u12 Z475 12),(R (R Z4821 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1425 12),Z6440,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u109 Z2356 109),Z3427⟩,⟨⟨Z776,Z5164,Z776,Z776⟩,⟨(R u93 Z1592 93),Z6624,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2553 113),Z3765⟩,⟨⟨(R u93 Z1077 93),Z5679,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z7320,Z1936,Z1936⟩,(R u120 (R u103 Z2816 103) 120),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,Z6238,Z1330,Z1330⟩,Z2238,(R u124 Z3094 124)⟩,⟨⟨(R u12 Z522 12),(R (R Z4843 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),Z6478,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2398 45),Z3528⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5270 u36 36),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6682,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2602 113),Z3830⟩,⟨⟨Z1132,(R Z5773 u36 36),Z1132,Z1132⟩,⟨(R u103 Z2008 103),Z7506,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u120 Z2876 120),Z4202⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R Z4757 u8 8) u72 72),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨Z1358,Z6354,Z1358,Z1358⟩,(R u124 Z2282 124),(R u64 Z3169 64)⟩,⟨⟨(R u12 Z569 12),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1506 29),Z6520,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u80 Z2479 80),Z3595⟩,⟨⟨Z979,Z5480,Z979,Z979⟩,⟨(R (R Z1789 u3 3) u36 36),Z6960,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R u124 Z2668 124),Z3878⟩,⟨⟨Z1160,Z6038,Z1160,Z1160⟩,⟨(R u103 Z2058 103),Z7548,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u113 Z2933 113),Z4334⟩⟩,⟨⟨⟨(R u103 Z342 103),(R (R Z4783 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1395,Z6406,Z1395,Z1395⟩,(R u109 Z2323 109),(R Z3259 u128 128)⟩,⟨⟨(R Z692 u16 16),Z5061,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),Z6564,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2517 113),Z3691⟩,⟨⟨(R u20 Z998 20),Z5603,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1858,Z7208,Z1858,Z1858⟩,(R u120 Z2764 120),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z1197,Z6080,Z1197,Z1197⟩,⟨Z2151,Z7718,Z2151,Z2151⟩,(R u124 Z2986 124),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1293 93),Z6190,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2199,(R u124 Z3034 124)⟩,⟨⟨Z503,(R (R Z4827 u8 8) u72 72),Z503,Z503⟩,⟨(R u124 Z1443 124),Z6454,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2360 109),Z3452⟩,⟨⟨(R u80 Z819 80),Z5235,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1606,Z6636,Z1606,Z1606⟩,(R u113 Z2557 113),Z3795⟩,⟨⟨Z1095,(R Z5716 u36 36),Z1095,Z1095⟩,⟨Z1943,Z7346,Z1943,Z1943⟩,(R u120 Z2820 120),Z4138⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1336,Z6252,Z1336,Z1336⟩,Z2242,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z551,(R (R (R Z4849 u8 8) u36 36) u72 72),Z551,Z551⟩,⟨(R u93 Z1493 93),Z6488,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2412 109),Z3563⟩,⟨⟨(R u20 Z894 20),Z5279,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1735 u2 2) u36 36),Z6704,(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,(R u113 Z2612 113),Z3848⟩,⟨⟨Z1140,(R Z5782 u36 36),Z1140,Z1140⟩,⟨(R u103 Z2016 103),Z7517,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u120 Z2885 120),Z4226⟩⟩,⟨⟨⟨Z293,(R (R Z4762 u8 8) u72 72),Z293,Z293⟩,⟨Z1369,Z6362,Z1369,Z1369⟩,(R u45 Z2308 45),Z3202⟩,⟨⟨(R u12 (R u4 Z579 4) 12),(R (R Z4874 u8 8) u72 72),(R u12 (R u4 Z579 4) 12),(R u12 (R u4 Z579 4) 12)⟩,⟨(R u29 Z1510 29),Z6528,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2492 49),Z3632⟩,⟨⟨(R Z984 u84 84),Z5519,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1801,Z7029,Z1801,Z1801⟩,(R u113 Z2708 113),Z3882⟩,⟨⟨Z1170,Z6052,Z1170,Z1170⟩,⟨(R u120 (R u103 Z2064 103) 120),Z7571,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,Z2965,Z4362⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R Z4802 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1407,Z6416,Z1407,Z1407⟩,(R u109 Z2328 109),(R u64 Z3267 64)⟩,⟨⟨Z696,Z5115,Z696,Z696⟩,⟨(R u29 Z1564 29),Z6582,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2522,Z3715⟩,⟨⟨(R u20 Z1002 20),(R Z5610 u36 36),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1867 u68 68),Z7216,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u120 Z2773 120),(R (R (R Z4009 u8 8) u36 36) u72 72)⟩,⟨⟨Z1201,Z6118,Z1201,Z1201⟩,⟨Z2159,Z7835,Z2159,Z2159⟩,Z2992,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4553 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1311,Z6204,Z1311,Z1311⟩,Z2224,(R u124 Z3080 124)⟩,⟨⟨(R Z507 u76 76),(R (R Z4832 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1473 29),Z6462,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2364 109),Z3458⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5240,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1640 80),Z6654,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u49 Z2576 49),Z3813⟩,⟨⟨Z1108,Z5724,Z1108,Z1108⟩,⟨Z1971,Z7489,Z1971,Z1971⟩,(R u103 Z2827 103),Z4156⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4702,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1347,Z6270,Z1347,Z1347⟩,(R u12 Z2255 12),Z3105⟩,⟨⟨Z557,(R (R Z4854 u8 8) u72 72),Z557,Z557⟩,⟨(R u93 Z1497 93),Z6504,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3572⟩,⟨⟨(R Z930 u84 84),Z5434,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1755,Z6906,Z1755,Z1755⟩,(R u113 Z2616 113),Z3855⟩,⟨⟨Z1145,Z5801,Z1145,Z1145⟩,⟨(R u103 Z2025 103),Z7531,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R (R u120 Z2890 120) u128 128),Z4250⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z4769 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1381,Z6378,Z1381,Z1381⟩,(R u109 Z2315 109),(R Z3208 u128 128)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4887 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1530 93),Z6540,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2507 113),Z3639⟩,⟨⟨(R u20 Z990 20),Z5541,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1845,Z7175,Z1845,Z1845⟩,Z2754,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z1180,Z6060,Z1180,Z1180⟩,⟨(R u45 Z2084 45),Z7584,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2970 u60 60),Z4378⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z4807 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z6424,Z1411,Z1411⟩,(R u45 Z2332 45),Z3317⟩,⟨⟨Z724,(R Z5138 u36 36),Z724,Z724⟩,⟨(R u29 Z1568 29),Z6596,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2527 49),Z3722⟩,⟨⟨(R u20 (R u4 Z1006 4) 20),Z5618,(R u20 (R u4 Z1006 4) 20),(R u20 (R u4 Z1006 4) 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7242,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2777,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u20 Z1212 20),Z6146,(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2178,(R Z3020 u60 60),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6170,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,Z2185,(R u124 Z3026 124)⟩,⟨⟨Z465,(R (R (R Z4816 u8 8) u36 36) u72 72),Z465,Z465⟩,⟨(R u12 Z1416 12),Z6434,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u45 Z2337 45),Z3373⟩,⟨⟨(R u80 Z756 80),(R Z5150 u36 36),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1583 93),Z6612,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2550 113),Z3758⟩,⟨⟨(R u29 Z1044 29),Z5673,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1928,Z7309,Z1928,Z1928⟩,(R Z2809 u56 56),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4594,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,Z6214,Z1327,Z1327⟩,Z2235,(R u124 Z3088 124)⟩,⟨⟨Z512,(R (R (R Z4839 u8 8) u36 36) u72 72),Z512,Z512⟩,⟨(R u93 Z1486 93),Z6472,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2386 45),Z3465⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5257,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6668,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2589 49),Z3821⟩,⟨⟨Z1119,(R Z5759 u36 36),Z1119,Z1119⟩,⟨Z1976,Z7501,Z1976,Z1976⟩,(R u120 Z2870 120),Z4186⟩⟩,⟨⟨⟨Z247,(R (R Z4753 u8 8) u72 72),Z247,Z247⟩,⟨Z1355,Z6288,Z1355,Z1355⟩,(R u124 Z2274 124),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1503 29),Z6514,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2457 u16 16),Z3579⟩,⟨⟨Z936,Z5474,Z936,Z936⟩,⟨Z1763,Z6948,Z1763,Z1763⟩,(R u124 (R u120 Z2659 120) 124),Z3874⟩,⟨⟨Z1154,Z5922,Z1154,Z1154⟩,⟨Z2030,Z7543,Z2030,Z2030⟩,(R u113 Z2921 113),Z4322⟩⟩,⟨⟨⟨(R (R (R Z325 u3 3) u8 8) u39 39),(R (R Z4778 u8 8) u72 72),(R (R (R Z325 u3 3) u8 8) u39 39),(R (R (R Z325 u3 3) u8 8) u39 39)⟩,⟨Z1388,Z6394,Z1388,Z1388⟩,(R u109 Z2320 109),Z3229⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4896 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z6552,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2514 113),Z3649⟩,⟨⟨(R u20 (R u4 Z995 4) 20),(R Z5598 u36 36),(R u20 (R u4 Z995 4) 20),(R u20 (R u4 Z995 4) 20)⟩,⟨Z1852,Z7203,Z1852,Z1852⟩,(R Z2760 u56 56),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z1193,Z6074,Z1193,Z1193⟩,⟨(R u109 Z2128 109),Z7638,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z2983 124),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4526,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1286 93),Z6184,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2189,(R u124 Z3031 124)⟩,⟨⟨Z478,(R (R Z4824 u8 8) u72 72),Z478,Z478⟩,⟨(R u20 (R u12 Z1427 12) 20),Z6444,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,(R u109 Z2357 109),Z3432⟩,⟨⟨(R u80 Z806 80),Z5192,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1593 93),Z6630,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2554 113),Z3767⟩,⟨⟨(R u93 Z1082 93),Z5697,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z7321,Z1937,Z1937⟩,(R u120 Z2817 120),Z4122⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4618,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1331,Z6242,Z1331,Z1331⟩,Z2239,(R u124 Z3098 124)⟩,⟨⟨Z531,(R (R Z4844 u8 8) u72 72),Z531,Z531⟩,⟨(R u93 Z1490 93),Z6482,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2409 109),Z3531⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5271 u36 36),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6684,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2603 113),Z3842⟩,⟨⟨Z1133,(R Z5774 u36 36),Z1133,Z1133⟩,⟨(R u103 Z2009 103),Z7514,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u120 Z2878 120),Z4206⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨Z1359,Z6356,Z1359,Z1359⟩,(R u124 Z2285 124),Z3176⟩,⟨⟨(R u12 (R u4 Z573 4) 12),(R (R Z4869 u8 8) u72 72),(R u12 (R u4 Z573 4) 12),(R u12 (R u4 Z573 4) 12)⟩,⟨(R u29 Z1507 29),Z6522,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2482 u128 128),Z3614⟩,⟨⟨Z980,Z5508,Z980,Z980⟩,⟨(R u103 Z1796 103),Z6971,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u124 (R u120 Z2671 120) 124),Z3879⟩,⟨⟨Z1161,Z6040,Z1161,Z1161⟩,⟨(R u120 (R u103 Z2059 103) 120),Z7550,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u113 Z2939 113),Z4336⟩⟩,⟨⟨⟨Z343,(R (R Z4799 u8 8) u72 72),Z343,Z343⟩,⟨Z1400,Z6408,Z1400,Z1400⟩,(R u109 Z2324 109),(R Z3260 u128 128)⟩,⟨⟨(R Z693 u16 16),Z5062,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),Z6572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2518 113),Z3708⟩,⟨⟨(R u20 (R u4 Z999 4) 20),Z5606,(R u20 (R u4 Z999 4) 20),(R u20 (R u4 Z999 4) 20)⟩,⟨Z1861,Z7212,Z1861,Z1861⟩,Z2768,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z1198,Z6082,Z1198,Z1198⟩,⟨Z2152,Z7725,Z2152,Z2152⟩,(R u124 Z2987 124),Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4548,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1299 93),Z6191,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2209,(R u124 Z3035 124)⟩,⟨⟨Z504,(R (R (R Z4828 u8 8) u36 36) u72 72),Z504,Z504⟩,⟨(R u124 Z1446 124),Z6456,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2361 109),Z3454⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5236,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u64 Z1624 64),Z6640,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u113 Z2558 113),Z3799⟩,⟨⟨Z1096,Z5718,Z1096,Z1096⟩,⟨Z1962,Z7349,Z1962,Z1962⟩,(R u120 (R u103 Z2821 103) 120),Z4140⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4670,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,Z6256,Z1343,Z1343⟩,Z2243,(R u124 Z3102 124)⟩,⟨⟨Z554,(R (R Z4850 u8 8) u72 72),Z554,Z554⟩,⟨(R u93 Z1494 93),Z6494,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3564⟩,⟨⟨Z926,Z5283,Z926,Z926⟩,⟨(R (R Z1736 u2 2) u36 36),Z6901,(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,(R u113 Z2613 113),Z3850⟩,⟨⟨Z1142,(R Z5788 u36 36),Z1142,Z1142⟩,⟨(R u103 Z2021 103),Z7518,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R u120 Z2887 120) u128 128),Z4230⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4763 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1370,Z6370,Z1370,Z1370⟩,(R u45 Z2312 45),(R Z3205 u128 128)⟩,⟨⟨(R u12 (R u4 Z580 4) 12),(R (R Z4875 u8 8) u72 72),(R u12 (R u4 Z580 4) 12),(R u12 (R u4 Z580 4) 12)⟩,⟨(R u93 Z1527 93),Z6534,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2496 49),Z3633⟩,⟨⟨(R Z985 u84 84),Z5520,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1808 103),Z7042,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2720 113),Z3883⟩,⟨⟨Z1172,Z6054,Z1172,Z1172⟩,⟨(R u120 Z2068 120),Z7572,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z2967 u60 60),Z4366⟩⟩,⟨⟨⟨(R Z347 u72 72),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1408,Z6418,Z1408,Z1408⟩,Z2329,(R u64 Z3268 64)⟩,⟨⟨(R u80 Z708 80),Z5116,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),Z6584,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2523 49),Z3716⟩,⟨⟨(R u20 (R u4 Z1003 4) 20),(R Z5611 u36 36),(R u20 (R u4 Z1003 4) 20),(R u20 (R u4 Z1003 4) 20)⟩,⟨(R Z1868 u68 68),Z7224,(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R u120 Z2774 120),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R u20 Z1202 20),Z6120,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2171,Z7844,Z2171,Z2171⟩,Z2997,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4556 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1316,Z6206,Z1316,Z1316⟩,Z2225,(R u124 Z3081 124)⟩,⟨⟨(R Z508 u76 76),(R (R Z4833 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1477 29),Z6464,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2365 109),Z3460⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5246,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u80 Z1644 80),Z6656,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u49 Z2577 49),Z3814⟩,⟨⟨Z1111,Z5732,Z1111,Z1111⟩,⟨Z1972,Z7490,Z1972,Z1972⟩,(R u103 Z2830 103),Z4162⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4706,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,Z6272,Z1348,Z1348⟩,Z2269,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z559 u76 76),(R (R Z4857 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1498 93),Z6506,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3574⟩,⟨⟨(R Z931 u84 84),Z5441,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1758,Z6910,Z1758,Z1758⟩,(R u113 Z2617 113),Z3856⟩,⟨⟨Z1146,Z5805,Z1146,Z1146⟩,⟨(R u103 Z2026 103),Z7539,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R (R u120 Z2891 120) u128 128),Z4314⟩⟩,⟨⟨⟨Z298,(R (R Z4771 u8 8) u72 72),Z298,Z298⟩,⟨Z1382,Z6380,Z1382,Z1382⟩,(R u109 Z2316 109),Z3209⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4888 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z6544,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2509 113),Z3642⟩,⟨⟨(R u20 Z991 20),(R Z5544 u36 36),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1846,Z7176,Z1846,Z1846⟩,(R Z2755 u56 56),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z1181,Z6062,Z1181,Z1181⟩,⟨(R u109 Z2110 109),Z7612,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2972 u60 60),Z4386⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z4808 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z6426,Z1412,Z1412⟩,(R u45 Z2333 45),Z3318⟩,⟨⟨(R Z745 u16 16),Z5139,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),Z6604,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2528 49),Z3724⟩,⟨⟨(R u20 Z1007 20),Z5623,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z1905 109),Z7246,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2778,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z1229,Z6148,Z1229,Z1229⟩,Z2180,(R Z3021 u60 60),Z4478⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21573 ok21573)
