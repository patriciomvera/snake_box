import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33331 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056427) (lf 8781713147352444665944) (lf 57349)) (node (lf 53328528793629) (lf 89620801896478) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341879) (lf 783713201815928862) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 1062963871671484496) (lf 2056403) (lf 2056403))) (node (node (lf 1188989885655097350) (lf 3522845) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1044936279761125512) (lf 1080981565829988419) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490495625) (lf 864791192469504054) (lf 13490495625) (lf 13490495625)) (node (lf 1925283) (lf 9076734907762302648328) (lf 1925283) (lf 1925283))) (node (node (lf 46732801187861) (lf 3342673) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369155862660497452) (lf 131952938975276) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 44535523156041) (lf 85221546655756) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630630956) (lf 828743699054985236) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 18143619751945) (lf 11677319203) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 1032270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 1107967979960582166) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 1062977062656868384) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1335443) (lf 1040497) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 95665967710243) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 8264952087519248678956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101304989) (lf 1108015258624950299) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155085) (lf 3211559) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 109961363914776) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 9298239982621621616704) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 792710503452639244) (lf 15638241445) (lf 15638241445))) (node (node (lf 6641530511650192507012) (lf 3490139) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 105565196386356) (lf 3557187603) (lf 3557187603)) (node (lf 131956429430984) (lf 1071941932861472780) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298240007367613317292) (lf 9076861015148939018260) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 119307280507017) (lf 16107462768) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526453) (lf 7084252369413516525592) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603545) (lf 138005219033120) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852433461) (lf 9002947946860493013028) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 3227907) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 1135007172595253302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 954857687458938924) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523603999) (lf 8707502788712033533960) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828892453707914) (lf 3522869) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 1080981566769725526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577798375) (lf 8707836057283482812428) (lf 16577798375) (lf 16577798375))) (node (node (lf 84023517438318590189256710) (lf 3195245) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 123157516910646) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 1044920335231418382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796782) (lf 9076734915458884042774) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269899) (lf 89620399243288) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 6715425574329711493144) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 972868789379727398) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805995245751) (lf 8707746009480191049784) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 10134560903) (lf 10134560903)) (node (lf 12416508041) (lf 1080976068271767619) (lf 12416508041) (lf 12416508041)) (node (lf 15436791942) (lf 963865983540903982) (lf 15436791942) (lf 15436791942)) (node (lf 123709823844560) (lf 1044909887320227848) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 783713206178758790) (lf 3178821) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015105872015) (lf 116558836432926) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 792718755695558664) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110461640) (lf 1107963581577822222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 123158724870216) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 1062934734143586324) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 1107982273275625504) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302559) (lf 1080949679992627228) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 1134990677303214104) (lf 8389107741) (lf 8389107741)) (node (lf 761931) (lf 882806692436803640) (lf 761931) (lf 761931)) (node (lf 7986683961) (lf 8707836088069808390212) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 155655) (lf 139104664527069) (lf 9076861061328427384936) (lf 155655)) (node (lf 35736342732825) (lf 900814488306475052) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575607) (lf 900806795349000222) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 1044953871208480856) (lf 1810525) (lf 1810525))) (node (node (lf 10268778629) (lf 3473695) (lf 10268778629) (lf 10268778629)) (node (lf 11745468587) (lf 123156242088032) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 1080963974583681078) (lf 15638143177) (lf 15638143177)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235091) (lf 3473749) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 100067235512366) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 1130500272888872972) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 1107966880112705556) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48929945329673) (lf 12215148598) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655861) (lf 14228111444) (lf 3825655861) (lf 3825655861)) (node (lf 14564384919) (lf 101165472088096) (lf 14564384919) (lf 14564384919)) (node (lf 1085498367650955440) (lf 1108016358136594464) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1409359877) (lf 1024113) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 900818886352986164) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115624272048) (lf 7527091331768779194412) (lf 106115624272048) (lf 106115624272048)) (node (lf 16980353229) (lf 1099009161364930670) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887652997285959254020) (lf 3375405) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304007577771) (lf 117657945423896) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291179273090748661770) (lf 9298077857433082495048) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 1098955282677235724) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957683957892) (lf 3408225) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308953267) (lf 116560312827956) (lf 16308953267) (lf 16308953267)) (node (lf 7718215763) (lf 698140415144149006) (lf 7718215763) (lf 7718215763)) (node (lf 69826572574799) (lf 1062931982679539734) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119309428007061) (lf 1335422) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495992472) (lf 6715326495137909162008) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401673) (lf 882795697320525860) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461525) (lf 9002803832771928522790) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 1135012667535679552) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 819750794927980590) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 6789068426640514777096) (lf 1843297) (lf 1843297))) (node (node (lf 25840603750411) (lf 3506487) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026184060943) (lf 123155772080156) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323595) (lf 127553751703656) (lf 130306155323595) (lf 130306155323595)) (node (lf 1958119) (lf 9076861010750892507148) (lf 1958119) (lf 1958119))) (node (node (lf 87421443301523) (lf 3244399) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 109964048269376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 1098963530759962638) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407344877742) (lf 9076843001849941131286) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 51129505521677) (lf 783715955829489692) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466539) (lf 9298023787849274884120) (lf 1466539) (lf 1466539)) (node (lf 123709622509721) (lf 1098969578946330662) (lf 123709622509721) (lf 123709622509721)) (node (lf 135805928128694) (lf 8781695115361749106744) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11208351879) (lf 3522835) (lf 11208351879) (lf 11208351879)) (node (lf 11879620745) (lf 116553870327875) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 7084369478396991160372) (lf 44535120437257) (lf 44535120437257)) (node (lf 827427) (lf 8707601867903835865096) (lf 827427) (lf 827427))) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 138549069316126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 972862740790706184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 8707745986390446866446) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551422750854) (lf 3473791) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 13690847308) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 85222217744406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584161841) (lf 936856480001851424) (lf 7584161841) (lf 7584161841))) (node (node (lf 52228882882575) (lf 774708756708950046) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980123837) (lf 8855446045267516456984) (lf 16980123837) (lf 16980123837)) (node (lf 680011) (lf 1062950677531951160) (lf 680011) (lf 680011)) (node (lf 7852597337) (lf 8781713136357328388164) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1138821) (lf 1139548160517701820) (lf 9076897092324469669996) (lf 1138821)) (node (lf 10625612834976808796184) (lf 1008900885470511148) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819292319) (lf 1134993975972691998) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 1098997066737025112) (lf 8389369941) (lf 8389369941))) (node (node (lf 1138699) (lf 3326241) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 138546921832515) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 8855355995265201438784) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 639588115048153100) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339658901) (lf 3424599) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 11677581358) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078755400) (lf 936833944040112140) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057627309) (lf 7969822183543728963604) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 48932092911641) (lf 13690830883) (lf 48932092911641) (lf 48932092911641)) (node (lf 3825639449) (lf 14362329174) (lf 3825639449) (lf 3825639449)) (node (lf 16577716439) (lf 118757658394656) (lf 16577716439) (lf 16577716439)) (node (lf 16577896691) (lf 9002803831672416895012) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483134469) (lf 925793) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 1080962874132160564) (lf 12148121765) (lf 12148121765)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 6510338135) (lf 1130538762775740532) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049483) (lf 3506479) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577741) (lf 10201579544) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 954873080621727816) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944167) (lf 8707610877302113878028) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238247673875) (lf 3309923) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339638464533) (lf 138550545711156) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 747682759824424974) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 9002758787979561713686) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 972878684850667656) (lf 810737553325326360) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1007677) (lf 711652312464211992) (lf 1007677) (lf 1007677)) (node (lf 6510288981) (lf 1044925283906158628) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513849524) (lf 8707836071577133973542) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1105927) (lf 3178761) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 963880277192015939) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276696404100) (lf 8855301942174068244526) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 106389051217826615441096736) (lf 6789077433839769534472) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 9961593105863866925062) (lf 3391803) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91277957943850287122169870) (lf 94568603549726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871693) (lf 698136016694919176) (lf 130305886871693) (lf 130305886871693)) (node (lf 1892519) (lf 747675606019473422) (lf 1892519) (lf 1892519))) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 117660629778496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 738675560972320788) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211049) (lf 936838887815544864) (lf 7584211049) (lf 7584211049))) (node (node (lf 85837127663780156267462668) (lf 900805692213452828) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 8855337958876459368472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311307448473) (lf 936845489918836784) (lf 119311307448473) (lf 119311307448473)) (node (lf 7986913385) (lf 9003083065844430651448) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1368199) (lf 3375385) (lf 1368199) (lf 1368199)) (node (lf 15637717129) (lf 8456355907) (lf 15637717129) (lf 15637717129)) (node (lf 57730333810761) (lf 7527172400960118521908) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892581) (lf 7674728314962298044424) (lf 1892581) (lf 1892581))) (node (node (lf 14161207443) (lf 3391821) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 100067101294636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61029271347279) (lf 1130533257969762312) (lf 61029271347279) (lf 61029271347279)) (node (lf 15772246187) (lf 9076861011850404134926) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301653) (lf 10939990040) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 131955086458956) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 882790749182656534) (lf 1761367) (lf 1761367)) (node (lf 132507192107217) (lf 1071964470836232224) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86441664369572064459407374) (lf 819744752982736926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 7527046286976412385308) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 1044942876092203076) (lf 1810635) (lf 1810635)) (node (lf 860217) (lf 8707836094666878156880) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1204359) (lf 1040509) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 918829992434565166) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 7822203208151649861676) (lf 4362543153) (lf 4362543153)) (node (lf 8389369885) (lf 1099005862830047336) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624254603) (lf 3260709) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 95667712540696) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 963875881829974080) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 9002677717688710758412) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626117) (lf 3359067) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174817457) (lf 131953073193006) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898653896) (lf 1130522263121756172) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007368016167084) (lf 8707800032884510294036) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84122774184073) (lf 14227767363) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 138554572243056) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777753) (lf 130852286480416) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 7969930278730879074340) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 900819985864613942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128261) (lf 9298059827641410191404) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604055) (lf 8707493781512778776584) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3326257) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 98966515908636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 9298239987019668127816) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 7969876222341210996748) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650327059) (lf 3228009) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593337364) (lf 112162400469046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 882783600545136654) (lf 48933972254741) (lf 48933972254741)) (node (lf 110621361578709332299202606) (lf 8560172038198548529174) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253979) (lf 963853888912908312) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 774702707247513624) (lf 1548467) (lf 1548467)) (node (lf 5973385241) (lf 1107975678689460260) (lf 5973385241) (lf 5973385241)) (node (lf 8523800663) (lf 8707746005082144538672) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 1543626759) (lf 1543626759)) (node (lf 15637733541) (lf 112155421147203) (lf 15637733541) (lf 15637733541)) (node (lf 15436792008) (lf 9298059828740921819182) (lf 15436792008) (lf 15436792008)) (node (lf 1013431976714764496) (lf 828737101985218568) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86871016292486) (lf 3350935) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403519221927) (lf 105563719991326) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301325) (lf 1130485978969063432) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257865) (lf 1044913185855111182) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171532435) (lf 3416479) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 12885934144) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 882790749048438804) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584210993) (lf 1071947978161569824) (lf 7584210993) (lf 7584210993))) (node (node (lf 990878240020267148) (lf 954852741669879836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 8855355973274968883224) (lf 4094074925) (lf 4094074925)) (node (lf 977398781112287384) (lf 1071953478740197424) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 974937) (lf 8560226106682844512324) (lf 974937) (lf 974937)))) (node (node (node (lf 1188963496369373188) (lf 3391773) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637880969) (lf 1135023665269669972) (lf 15637880969) (lf 15637880969)) (node (lf 12101532535098593321028) (lf 9298239976024551850036) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1925351) (lf 9076680864566774104072) (lf 1925351) (lf 1925351))) (node (node (lf 29139004497941) (lf 3359055) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 11543363628) (lf 62126769446959) (lf 62126769446959)) (node (lf 12322848423588720623630) (lf 1107970729612066824) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727060930605) (lf 675621310113693716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 48930482233367) (lf 10940039198) (lf 48930482233367) (lf 48930482233367)) (node (lf 7010591510958326464662) (lf 14362001486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1130531059885998102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507191877809) (lf 1107999865461932064) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 999903581552459918) (lf 963857187447791646) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 7527172387765978988572) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 1098986071620747332) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 9076861048134287851600) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 90117) (lf 2072701) (lf 9076861052532334362712) (lf 90117)) (node (lf 35736342749209) (lf 86869874860062) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 819742002056183838) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 1071971070926241872) (lf 1728667) (lf 1728667))) (node (node (lf 1188989885655097348) (lf 3359007) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1044936280432230536) (lf 1135024762163740739) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14564335817) (lf 7896107283534492270646) (lf 14564335817) (lf 14564335817)) (node (lf 1990819) (lf 8560262102494514708488) (lf 1990819) (lf 1990819))) (node (node (lf 83418980732527781374738436) (lf 3375445) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369155863667154990) (lf 138550008840236) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53331750412365) (lf 738675560435449868) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 972858889278324756) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 31338296188949) (lf 11678277678) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967054551) (lf 90170355646496) (lf 14967054551) (lf 14967054551)) (node (lf 1085498367919587504) (lf 1071984262045827104) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 729663413244969092) (lf 1040481) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1466531) (lf 95668451393582) (lf 1466531) (lf 1466531)) (node (lf 869299194305118384) (lf 8855247897879028072492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832804045) (lf 1108015261108060268) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 3227943) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538124849165) (lf 112160387203096) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 1135012667670364224) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 972854491231813644) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822122132367603810436) (lf 3539291) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7717969971) (lf 109963242962996) (lf 7717969971) (lf 7717969971)) (node (lf 1080987069898653896) (lf 1098963530625744908) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1957999) (lf 828744798566613014) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007063) (lf 16107044931) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703129) (lf 7379400274593406222360) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348809) (lf 747687708499165220) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329169461) (lf 9076734923155465437220) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 100066497904694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 1135001672554086444) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321431) (lf 9002650693891923230728) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980775231620) (lf 3359031) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189316623) (lf 10469621788) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 1135030259856408672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908967) (lf 9076770938758344933388) (lf 1908967) (lf 1908967))) (node (node (lf 84023517546408279848181778) (lf 3244397) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702591025301) (lf 131953610063926) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 1062934733740933134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 8707836062781040951318) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1286173) (lf 734173611149213724) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 7084360455804573614104) (lf 1564843) (lf 1564843)) (node (lf 119311441764553) (lf 1044926383417786406) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805189939383) (lf 8560262128882793775160) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 11208302727) (lf 11208302727)) (node (lf 15637880999) (lf 1135019264605519939) (lf 15637880999) (lf 15637880999)) (node (lf 1646665) (lf 1080959575597367342) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 1062924286098145288) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 3195205) (lf 1204243) (lf 1204243)) (node (lf 131404458746023) (lf 117658348077086) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 828747552714588168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 7674584203072756809742) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900690) (lf 3383707) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 131954818023496) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 1071941933398343700) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194641) (lf 882806686598234144) (lf 7584194641) (lf 7584194641))) (node (node (lf 18144022421519) (lf 1134992876326379548) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953559221) (lf 83571340066840) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 936849887965347896) (lf 778323) (lf 778323)) (node (lf 958569) (lf 9076770969544670511172) (lf 958569) (lf 958569))))) (node (node (node (node (lf 155659) (lf 1139548161054703836) (lf 9076870068527682142312) (lf 155659)) (node (lf 53328528777241) (lf 918828892922937388) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 963857190132301854) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 1062968269717995608) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490004101) (lf 3490079) (lf 13490004101) (lf 13490004101)) (node (lf 11745452171) (lf 1135039055815114819) (lf 11745452171) (lf 11745452171)) (node (lf 14564270217) (lf 8855337980866691924032) (lf 14564270217) (lf 14564270217)) (node (lf 7852597349) (lf 9076842994153359736840) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626131) (lf 3539285) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 105564793733166) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 828747552983023628) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091621) (lf 7674584206371291693076) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 48932092846101) (lf 12886237248) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 123159664394326) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 107756703186971) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085497268139327664) (lf 1108019656671526944) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 2483101701) (lf 1024097) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599370608674) (lf 954862087988478004) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115490054320) (lf 7379562415175108132908) (lf 106115490054320) (lf 106115490054320)) (node (lf 14832738461) (lf 1108016360619688046) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797112474035109892) (lf 3440941) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 95119232770189) (lf 123155503644696) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 1135017065582280776) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 1107962482066194444) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230220957885309060) (lf 3514795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8929043885775664726162) (lf 117659824472116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 85221680873486) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 1107967979624333334) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119309428007049) (lf 1032259) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 7084261376612771282968) (lf 516157) (lf 516157)) (node (lf 48934106505241) (lf 936838892849070116) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104664330421) (lf 9076590809066900946982) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 12282290311) (lf 105561572532288) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276964864197) (lf 7896026214343152943150) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6510288977) (lf 7969660047360073564168) (lf 6510288977) (lf 6510288977))) (node (node (lf 25840603750407) (lf 3522871) (lf 25840603750407) (lf 25840603750407)) (node (lf 25841409253391) (lf 131951865233436) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 129752774959212) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911015) (lf 7969669057857863204878) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 112163071557696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771155) (lf 1107970730014720014) (lf 134704738771155) (lf 134704738771155)) (node (lf 1974385) (lf 9076861016248450646038) (lf 1974385) (lf 1974385))) (node (node (lf 85837127537679366701088780) (lf 810737553593761820) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1466523) (lf 864774699795087384) (lf 1466523) (lf 1466523)) (node (lf 119311441666201) (lf 1107976778201088038) (lf 119311441666201) (lf 119311441666201)) (node (lf 1112522164304265398) (lf 9003056044246666379320) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1171591) (lf 3277077) (lf 1171591) (lf 1171591)) (node (lf 15637815461) (lf 117653516173379) (lf 15637815461) (lf 15637815461)) (node (lf 57730333745221) (lf 7822284277342989189172) (lf 57730333745221) (lf 57730333745221)) (node (lf 876647) (lf 8707610875103090622472) (lf 876647) (lf 876647))) (node (node (lf 12013707411) (lf 3457353) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 10604232734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 1044920334828765192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 8707836058382994440206) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 116561923440716) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 738675561106538518) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129454063665) (lf 972885277557686304) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86441664234464075638292494) (lf 783715955963707422) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685058221) (lf 1134990677437808664) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 1071957876786708536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7852597305) (lf 9003074065242245660740) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652056) (lf 1080958479508570156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 6641611587432091074604) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 1062977065811017832) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3178789) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 85772107743256) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 954868679756595264) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 8707502790911056789516) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525703317) (lf 3473751) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460909) (lf 116559910174766) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 972854491231772684) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590605) (lf 9002839851673342902292) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48932092846089) (lf 13691543628) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 131956428636256) (lf 4362543129) (lf 4362543129)) (node (lf 14967038103) (lf 127553751547936) (lf 14967038103) (lf 14967038103)) (node (lf 16443662547) (lf 7674674287159932289060) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630618117) (lf 925761) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 1135006073083625524) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 7822320301741961707564) (lf 1613893) (lf 1613893)) (node (lf 8523620447) (lf 5460866824533992112136) (lf 8523620447) (lf 8523620447))) (node (node (lf 112710479093899) (lf 3178801) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739076749) (lf 86871887822876) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9298122893429356281928) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986815079) (lf 7969786150348663422988) (lf 7986815079) (lf 7986815079))) (node (node (lf 30238650343447) (lf 3539303) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864357) (lf 12080627764) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972369477) (lf 792718756098211854) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438094895) (lf 9002803823975835500566) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972878684850651272) (lf 900803493190197272) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516147) (lf 7379472332187444281368) (lf 516147) (lf 516147)) (node (lf 53332287332377) (lf 1062939682415673380) (lf 53332287332377) (lf 53332287332377)) (node (lf 1103514964915290292) (lf 8707908129171172032550) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 1006706695) (lf 1006706695)) (node (lf 11879637157) (lf 1135017065582231619) (lf 11879637157) (lf 11879637157)) (node (lf 1026937276964839556) (lf 864786794422992942) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123710025179345) (lf 7969669054559328321544) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 96217938911371) (lf 3473723) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943849737030778894) (lf 95668115193886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301381) (lf 1130481580922486792) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 792711602964267022) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834823) (lf 3449251) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 747682760227078164) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856913489) (lf 1062939679260966944) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103914386137229) (lf 918820090991370268) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575925) (lf 9298059816646293913624) (lf 4362575925) (lf 4362575925)) (node (lf 123709622395033) (lf 972874286937866288) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986913369) (lf 9076870042139403075640) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1122313) (lf 3408153) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 963886874261880899) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852041) (lf 7822320306140008218676) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925349) (lf 7969876220142187741192) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 3440973) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 105564659515436) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 1071941932593037320) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 9003083042754686468110) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48929945346069) (lf 10201096216) (lf 48929945346069) (lf 48929945346069)) (node (lf 100617327796375) (lf 138552156323916) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 1130511268676403222) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107185) (lf 1107993268392067104) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 855771350710796430) (lf 819741998096760862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 7379508363183486566428) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 1062957274601717828) (lf 2056413) (lf 2056413)) (node (lf 729145) (lf 8707908152260916215888) (lf 729145) (lf 729145))))) (node (node (node (node (lf 1335431) (lf 8523849841) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 918829986596020270) (lf 319523) (lf 319523)) (node (lf 4362543137) (lf 7379508371979579588652) (lf 4362543137) (lf 4362543137)) (node (lf 15101305045) (lf 1108013062084804712) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476787339) (lf 3309861) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 98966247473176) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668971721) (lf 8855446067257749012544) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 9076464693983683182604) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670533) (lf 3391835) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564880044) (lf 138550143057966) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123159329734856) (lf 1044920335097200652) (lf 123159329734856) (lf 123159329734856)) (node (lf 8855504637150434525356) (lf 8707836061681529323540) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101715094462613) (lf 14362001475) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 16107159664) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 134150821412896) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852679253) (lf 8560226089090658467876) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 963870381587324982) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 7822338316140471222316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054815) (lf 7231763262812585050120) (lf 6376054815) (lf 6376054815))) (node (node (lf 774704907278172292) (lf 3375413) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 100066027552796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 1135017065716875336) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798631) (lf 8560172032700990390284) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650327047) (lf 3309929) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702322573461) (lf 12214452278) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995510293) (lf 1130511268139532302) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192090799) (lf 8707745990788493377558) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286299) (lf 1080947480969371672) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 6715398552731947221016) (lf 1548459) (lf 1548459)) (node (lf 53332287234073) (lf 792724804284579878) (lf 53332287234073) (lf 53332287234073)) (node (lf 8523800631) (lf 9076861030542101807152) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 2617368583) (lf 2617368583)) (node (lf 12416589991) (lf 954875276826345539) (lf 12416589991) (lf 12416589991)) (node (lf 14362935430) (lf 900815591442022446) (lf 14362935430) (lf 14362935430)) (node (lf 123709958095064) (lf 882780298318970888) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95667109314694) (lf 3375425) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403519221903) (lf 109961766567966) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 85221278220296) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145189) (lf 1062927584633028622) (lf 16175145189) (lf 16175145189))) (node (node (lf 118208171532423) (lf 3473789) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 112163608428616) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 936833944576983060) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 1107976775717404704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 990895282651873428) (lf 954848888547205148) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074909) (lf 918817895323631640) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627771322520) (lf 1098975076504469552) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 974905) (lf 8707800059272789360708) (lf 974905) (lf 974905)))) (node (node (node (lf 9740205143286557491204) (lf 3440925) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 1135023662652096579) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 1080962875072053300) (lf 14027399365) (lf 14027399365)) (node (lf 1990887) (lf 7969930263337716285448) (lf 1990887) (lf 1990887))) (node (node (lf 46731190542357) (lf 3408207) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 116559775957036) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644900102929465358) (lf 698136016963354636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 6789077440436839301140) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 10603749406) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 15033172046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856315822102) (lf 1062934734277804054) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 132507057856721) (lf 1044953867785797664) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140077751713934) (lf 1080950779504255006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 7822320292945868685340) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 1107993270875504708) (lf 2056415) (lf 2056415)) (node (lf 1007731) (lf 8707908156658962727000) (lf 1007731) (lf 1007731)))))) (node (node (node (node (node (lf 155653) (lf 8389566573) (lf 9076897081329353392216) (lf 155653)) (node (lf 53328528793625) (lf 783720904101576748) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341871) (lf 864777998329970718) (lf 8523341871) (lf 8523341871)) (node (lf 1663131) (lf 1098992668690514000) (lf 1663131) (lf 1663131))) (node (node (lf 10268778631) (lf 3408159) (lf 10268778631) (lf 10268778631)) (node (lf 1044936280432214152) (lf 117656200593475) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15638077641) (lf 900819989488533558) (lf 15638077641) (lf 15638077641)) (node (lf 1089999768121016482) (lf 8707836055084459556872) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 83418980840614172431630340) (lf 3391829) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1369155863667154988) (lf 11543756844) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843434573) (lf 747682759690207244) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 1062930883167911956) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 48930482233365) (lf 11677491246) (lf 48930482233365) (lf 48930482233365)) (node (lf 1515577) (lf 131955623329876) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 91269867290656) (lf 122610110881943) (lf 122610110881943)) (node (lf 8892402629997261095088) (lf 1108013059601661984) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1089541) (lf 1040449) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 95665967882286) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 9297969755648862617644) (lf 106115624304824) (lf 106115624304824)) (node (lf 16980353237) (lf 1108015258960576620) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217674763) (lf 3260711) (lf 42334217674763) (lf 42334217674763)) (node (lf 59926403915789) (lf 10201186328) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 1062926485121400844) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957885309074) (lf 3318163) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 112162266251316) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1107970729880502284) (lf 1728595) (lf 1728595)) (node (lf 62129856929839) (lf 936831191234117654) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 101715094446217) (lf 16912769148) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 8855139800492854706200) (lf 12416622745) (lf 12416622745)) (node (lf 6510288983) (lf 792723704772952100) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576213) (lf 8707908128071660404772) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 900825483422752832) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 7822230230848925761582) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321375) (lf 5534689829625983565832) (lf 15101321375) (lf 15101321375))) (node (node (lf 918828892453707908) (lf 3408183) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61026184060967) (lf 116558702215196) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 1135039055949430896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257831) (lf 8707908114877520871436) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517546404981246148614) (lf 3309933) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 138550679928886) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974708232082422267924) (lf 1071941932995690510) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 131957436268718) (lf 9076770944255903072278) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 18143888187405) (lf 711654507528044572) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564827) (lf 7379508360984463310872) (lf 1564827) (lf 1564827)) (node (lf 119311441764505) (lf 1062940781927301158) (lf 119311441764505) (lf 119311441764505)) (node (lf 135805928259798) (lf 9002983986652628320312) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 15637733513) (lf 112161125810252) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852101) (lf 954858786970566702) (lf 48933703852101) (lf 48933703852101)) (node (lf 876645) (lf 1107960283042938888) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 123155906297886) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 882790748243132424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133265261412394) (lf 8781442890692871716878) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 138551887888456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 1098963531162615828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 972878680487821344) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 52229017165839) (lf 89620667678748) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559213) (lf 7896161310237346398232) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 972878684984377400) (lf 778315) (lf 778315)) (node (lf 958553) (lf 8707908145663846449220) (lf 958553) (lf 958553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054703804) (lf 9076897090125446414440) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 94568939372588) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 9298239963929923944478) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 1130533263338471512) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490135177) (lf 3522847) (lf 13490135177) (lf 13490135177)) (node (lf 15772016811) (lf 131949851967555) (lf 15772016811) (lf 15772016811)) (node (lf 15638012041) (lf 9298059838636526469184) (lf 15638012041) (lf 15638012041)) (node (lf 7047258181) (lf 9003074032256896827400) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670547) (lf 3359063) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 109962840309806) (lf 12953460911) (lf 12953460911)) (node (lf 12396716465226540220488) (lf 882790748511567884) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104396091597) (lf 9002749779680795328532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 31338296188937) (lf 12885450816) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825655833) (lf 131955757547606) (lf 3825655833) (lf 3825655833)) (node (lf 16577650899) (lf 107762541953056) (lf 16577650899) (lf 16577650899)) (node (lf 1990771) (lf 7674593222366639472676) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630585349) (lf 1024065) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 963869282075697204) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 7527136367765052981292) (lf 565315) (lf 565315)) (node (lf 16980353181) (lf 1130538762373087342) (lf 16980353181) (lf 16980353181))) (node (node (lf 9887797121270128132100) (lf 3457325) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390243469) (lf 131951596797976) (lf 97318390243469) (lf 97318390243469)) (node (lf 128656552321162) (lf 8855392028460266979400) (lf 128656552321162) (lf 128656552321162)) (node (lf 15369543845) (lf 7674584201973245181964) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 3162467) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 137998239006734) (lf 14430134419) (lf 14430134419)) (node (lf 62129856700463) (lf 7674584207470803320854) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 972861642219094152) (lf 734172511369134104) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499763) (lf 7379409281792660979736) (lf 499763) (lf 499763)) (node (lf 5973401625) (lf 1130517866685792292) (lf 5973401625) (lf 5973401625)) (node (lf 1135041812513980628) (lf 8707745999584586399782) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 918844280247222339) (lf 15503646887) (lf 15503646887)) (node (lf 954875284611965060) (lf 819750798149206062) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 53332287299617) (lf 8707529810309797806088) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 43433863667727) (lf 3277113) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 138548935098396) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871749) (lf 698134917183275016) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023655) (lf 9002686725987477143566) (lf 2023655) (lf 2023655))) (node (node (lf 87421443301511) (lf 3482023) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 12885540928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530389) (lf 698140415546802196) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946281) (lf 9076870023447705403414) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85837127663781805736280084) (lf 810733699330375708) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1400987) (lf 7527172385566955733016) (lf 1400987) (lf 1400987)) (node (lf 123709622493385) (lf 828759098861748272) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805122822326) (lf 9076843020541638803512) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11208417415) (lf 3162391) (lf 11208417415) (lf 11208417415)) (node (lf 12416491657) (lf 131948912164931) (lf 12416491657) (lf 12416491657)) (node (lf 48933166948361) (lf 9298023803242437673012) (lf 48933166948361) (lf 48933166948361)) (node (lf 843843) (lf 7969822176946659196936) (lf 843843) (lf 843843))) (node (node (lf 14161191059) (lf 3244363) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 95669054717996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 1130531058946473992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 8781623034677966864398) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143619768341) (lf 3539327) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 117661435084876) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 747682760361295894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7583965233) (lf 1044942872669356064) (lf 7583965233) (lf 7583965233))) (node (node (lf 86441664369572614550798358) (lf 810737553727979550) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685058205) (lf 7084261378811794538524) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 936856485035114564) (lf 1827037) (lf 1827037)) (node (lf 7852466233) (lf 9076861041537218084932) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1335429) (lf 8523800687) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225560) (lf 819750800632234030) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 7379481350381815316524) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 1130533264412213352) (lf 8389369933) (lf 8389369933))) (node (node (lf 9597722763) (lf 3195173) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 86871619387416) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 9298113881832055013440) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 8781289767206029213708) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235077) (lf 3490135) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686381) (lf 117659421818926) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 972862741059141644) (lf 132506252353741) (lf 132506252353741)) (node (lf 130307497500845) (lf 9002893894868871446548) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84628054252200188107210772) (lf 13690830915) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11511056563710617616408) (lf 138553498501216) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16577650839) (lf 138004279394336) (lf 16577650839) (lf 16577650839)) (node (lf 16443662515) (lf 7674728330355460833316) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483200005) (lf 794689) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 98966986276916) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 7896107278036934131756) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 7969624018563054534664) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049477) (lf 3244337) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 94568469331996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 963880279876485192) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 8560081960708442816524) (lf 7047274535) (lf 7047274535))) (node (node (lf 47830836387863) (lf 3178857) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864341) (lf 105565330604086) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 828747553117241358) (lf 46734814781461) (lf 46734814781461)) (node (lf 110620845065368920025317422) (lf 9076590800270807924758) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 918817891968114712) (lf 1269787) (lf 1269787)) (node (lf 94905178124558540946620442) (lf 7527046284777389129752) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973385289) (lf 1071946881670430756) (lf 5973385289) (lf 5973385289)) (node (lf 1135041811574325428) (lf 9076861025044543668262) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 1543577607) (lf 1543577607)) (node (lf 12416508069) (lf 109959619084355) (lf 12416508069) (lf 12416508069)) (node (lf 15503909065) (lf 7527172397661583638574) (lf 15503909065) (lf 15503909065)) (node (lf 123709890961617) (lf 8707538817509052563464) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96217938911367) (lf 3506491) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 98966650126366) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 698139315229851656) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161865) (lf 828740400520101902) (lf 7584161865) (lf 7584161865))) (node (node (lf 118207768879239) (lf 3187075) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772796951) (lf 131954281152576) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007239381) (lf 792718756500865044) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856913457) (lf 1107975676205760544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 121506572181645) (lf 89620667285532) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575917) (lf 900803496814116888) (lf 4362575917) (lf 4362575917)) (node (lf 8265118743802991411352) (lf 1044931880975925296) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 7986913337) (lf 9076897063737167347768) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 40133852209159) (lf 3424537) (lf 40133852209159) (lf 40133852209159)) (node (lf 15637881009) (lf 1008922875703066708) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874249) (lf 9298059832039456702516) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990885) (lf 8560172030501967134728) (lf 1990885) (lf 1990885))) (node (node (lf 15944596496403) (lf 3457357) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737416622125) (lf 109962706092076) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197556239) (lf 1098963530357309448) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 9076870019049658892302) (lf 1941613) (lf 1941613))) (node (node (lf 18143619768329) (lf 10940022812) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 13691240524) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856315822162) (lf 936833944711200790) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132507192074449) (lf 1044949469739221024) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999886538786652302) (lf 900806791725080606) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091037) (lf 8855301932278463594524) (lf 16980091037) (lf 16980091037)) (node (lf 1810587) (lf 1130533261996294212) (lf 1810587) (lf 1810587)) (node (lf 7047159865) (lf 9076843033735778336848) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1204363) (lf 8523849825) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 963865983540813870) (lf 1351843) (lf 1351843)) (node (lf 4362477601) (lf 7527082324569524437036) (lf 4362477601) (lf 4362477601)) (node (lf 15101305037) (lf 1071986464089030764) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624270987) (lf 3326245) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 100065759117336) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013001) (lf 9298167925027583557696) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 9076473701182937939980) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136348821) (lf 3440987) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 11677974574) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 1130531059214909452) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368015970476) (lf 9002983966861419020308) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 119307280507029) (lf 15033172035) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719513) (lf 16912466044) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106603593) (lf 138005084799008) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566549) (lf 8707800041680603316260) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 1008906383028650038) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604047) (lf 7969633025762309292040) (lf 8523604047) (lf 8523604047))) (node (node (lf 918820095354028164) (lf 3391797) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 8855446073854818779212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13208400242012188368934) (lf 8707745985290935238668) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 47832447049751) (lf 3342697) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 116560447045686) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 936833944174329870) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 9076680872263355498518) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302683) (lf 1134996726496591896) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 7527055291976643887128) (lf 1548443) (lf 1548443)) (node (lf 6510288921) (lf 882796796832153638) (lf 6510288921) (lf 6510288921)) (node (lf 7986667575) (lf 9076870037741356564528) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 2617434119) (lf 2617434119)) (node (lf 11879637129) (lf 963882476215304259) (lf 11879637129) (lf 11879637129)) (node (lf 15436677254) (lf 8855355985369596788782) (lf 15436677254) (lf 15436677254)) (node (lf 123709958095056) (lf 936823494652723208) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95668115988618) (lf 3408193) (lf 95668115988618) (lf 95668115988618)) (node (lf 96218744414351) (lf 112160789856286) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 738675560167014408) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241481) (lf 1071934784021987342) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782210711) (lf 3506557) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 13422411848) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771093) (lf 972862741596012564) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194665) (lf 1062946276330831904) (lf 7584194665) (lf 7584194665))) (node (node (lf 990895282651873420) (lf 963856087936163868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 963853888912998424) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 1107982273275625499) (lf 778333) (lf 778333)) (node (lf 7986815065) (lf 9076734940747651481668) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1188989884648439812) (lf 3473693) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044936280432230564) (lf 116559172321364) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14564270277) (lf 1135006070600597556) (lf 14564270277) (lf 14564270277)) (node (lf 1892515) (lf 8560226073697495678984) (lf 1892515) (lf 1892515))) (node (node (lf 46732801155093) (lf 3457359) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381430828) (lf 117659287601196) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12322920488879339945998) (lf 698139315498287116) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68726792233005) (lf 7969669061156398088212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945346057) (lf 11544059948) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 16107044942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 1071941933532561430) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507057856689) (lf 1062968266563715104) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18144022470681) (lf 1134996726899245086) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228309039) (lf 918820091125661724) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 972891879123910736) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 9003056061838852423768) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 90119) (lf 114852565098911132447113276) (lf 9003074085033454960744) (lf 90119)) (node (lf 53330676293663) (lf 810742495423397932) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 9298059819944828796958) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 1107999867945271376) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13490004103) (lf 3440927) (lf 13490004103) (lf 13490004103)) (node (lf 3154485291) (lf 1135030262339436640) (lf 3154485291) (lf 3154485291)) (node (lf 14027399305) (lf 8855401025763917086774) (lf 14027399305) (lf 14027399305)) (node (lf 1876069) (lf 9076770936559321677832) (lf 1876069) (lf 1876069))) (node (node (lf 86321931657363) (lf 3424597) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 98967723868206) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434569) (lf 792718755963994124) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639757) (lf 1098959680723746836) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759285257) (lf 12080930868) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 138552693194836) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577667287) (lf 96767425511456) (lf 16577667287) (lf 16577667287)) (node (lf 1085498367919390896) (lf 1108015258624950304) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 872488965) (lf 8523751521) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 819754099167117364) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624304816) (lf 810742499382820908) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832803997) (lf 1130538762238869612) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3309863) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 116558433779736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 8855355999663247949896) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 1071933684510359564) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230218758660702340) (lf 3375457) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 12080234548) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 698139315632504846) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 972859988789952534) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 119307280490633) (lf 16912449603) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526425) (lf 702645113209454616) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 828752501791981604) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664576181) (lf 9076861023945032040484) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 963875879145463872) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 7379517380278345973806) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 666607513789169672) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3424567) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 117658213859356) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 96767426125872) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 8781695091172493295628) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546408279848181766) (lf 3162479) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6936804533563976614036) (lf 12214845494) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 1130534357884059662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131957436235950) (lf 8707908120375079010326) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 51129505521685) (lf 774704902311346204) (lf 51129505521685) (lf 51129505521685)) (node (lf 2056383) (lf 7084369463003828371480) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 1071947981182058534) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805928259766) (lf 9076770962947600744504) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10134610055) (lf 3244303) (lf 10134610055) (lf 10134610055)) (node (lf 12416589989) (lf 112158642372675) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874309) (lf 963865986225324078) (lf 57729796874309) (lf 57729796874309)) (node (lf 827459) (lf 7674584199774221926408) (lf 827459) (lf 827459))) (node (node (lf 82814444134824463330082835) (lf 3293509) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010555477762724118670) (lf 131951999451166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 936833943771676680) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 9076590795872761413646) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551489900678) (lf 3441023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 13422805064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 1130537656821645332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161873) (lf 1107986671322202144) (lf 7584161873) (lf 7584161873))) (node (node (lf 34636696838159) (lf 85770363232284) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559197) (lf 954846692342661144) (lf 12953559197) (lf 12953559197)) (node (lf 778267) (lf 1044936279022436408) (lf 778267) (lf 778267)) (node (lf 958521) (lf 9076843027138708570180) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1106053) (lf 1139548161054572732) (lf 9076870070726705397868) (lf 1106053)) (node (lf 53330676293657) (lf 963864884029186092) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292335) (lf 1080950780444147742) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 1071975468972752984) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803497552822404) (lf 3244321) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8633859947400709554314) (lf 138549404876924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 900825487046672448) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 9076861008551869251592) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321931657349) (lf 3408215) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686383) (lf 112161863598126) (lf 16174686383) (lf 16174686383)) (node (lf 12396716473473078771784) (lf 1130511268005314572) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091565) (lf 9002803822876323872788) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 48930482233353) (lf 13422362691) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362543157) (lf 138552827412566) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 114359611818016) (lf 14430134423) (lf 14430134423)) (node (lf 111830139851395719213236274) (lf 7674638258362913259556) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1409392645) (lf 8389533793) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 1008905283517022260) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 1108019656671526939) (lf 1826911) (lf 1826911))) (node (node (lf 9887797121271134789636) (lf 3457327) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 130304007577765) (lf 138548666662936) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 9298113886230101524552) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 9002749775282748817420) (lf 1892455) (lf 1892455))) (node (node (lf 17044108140563) (lf 3195235) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638579237) (lf 131953475846196) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771796639890) (lf 738675560569667598) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69826438324271) (lf 9076536757075279380502) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 972878684850667668) (lf 734173610880778264) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499755) (lf 7526983234382605828120) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 972867689868099620) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980596) (lf 8707800042780114944038) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 954873077803057219) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649892996) (lf 7822284274044454305838) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510288929) (lf 675614713043927048) (lf 6510288929) (lf 6510288929))) (node (node (lf 9961448981879698046982) (lf 3359035) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 10470015004) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781927) (lf 9076473702282449567758) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985504407) (lf 3506547) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 116561118134336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 85222083526676) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856946225) (lf 792723697592205344) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 85837127663781805736280076) (lf 819740898585133084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2056347) (lf 7822320290746845429784) (lf 2056347) (lf 2056347)) (node (lf 123709622493337) (lf 882802294390292528) (lf 123709622493337) (lf 123709622493337)) (node (lf 974965) (lf 9076861034940148318264) (lf 974965) (lf 974965)))) (node (node (node (lf 1237127) (lf 3277079) (lf 1237127) (lf 1237127)) (node (lf 15637880997) (lf 138546787237955) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 864790092957876276) (lf 57729259970569) (lf 57729259970569)) (node (lf 106994141370981130044981282) (lf 9076626821371245559816) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013723795) (lf 3375437) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 98967589650476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806795) (lf 1062934733338279944) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943787) (lf 8781695092272004923406) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 3342721) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 123158993305676) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 792718756635082774) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107241) (lf 1062957271447273504) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86441664369572614550798350) (lf 810734798842003486) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091061) (lf 711654511487467548) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 972885282054144068) (lf 1810643) (lf 1810643)) (node (lf 860249) (lf 8560262142076933308496) (lf 860249) (lf 860249))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 1138823) (lf 1138823)) (node (lf 10625756967207516209176) (lf 900815593925050414) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35737953509409) (lf 7527055302971760164908) (lf 35737953509409) (lf 35737953509409)) (node (lf 6241755165) (lf 1071984265065775208) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476770955) (lf 3227941) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 94568200896536) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 954868682575216704) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 9076437672385918910476) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136316053) (lf 3539287) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 123156980039726) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 972854493581082636) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127393965) (lf 9076680871163843870740) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84628054252200188107210760) (lf 639043) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115288719541) (lf 15033417824) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 129752774836256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 8707745998485074772004) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630683653) (lf 14167666970339222224960) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 900819991971561526) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 8855337969871575646252) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376054863) (lf 8559919828922833928200) (lf 6376054863) (lf 6376054863))) (node (node (lf 112710479093893) (lf 3309873) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 95667980976156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 9298167929425630068808) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 9002803818478277361676) (lf 7986864231) (lf 7986864231))) (node (node (lf 47832447000599) (lf 3211625) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 109963377180726) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 882790748645785614) (lf 64327403610181) (lf 64327403610181)) (node (lf 110621361578709332567638062) (lf 9076626829067826954262) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 237595) (lf 954852741401444376) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 8855211858086892765208) (lf 1564861) (lf 1564861)) (node (lf 48933972287513) (lf 1098968479434702884) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986896951) (lf 9002839867066505691184) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617319431) (lf 3260681) (lf 2617319431) (lf 2617319431)) (node (lf 11208532105) (lf 112161125417036) (lf 11208532105) (lf 11208532105)) (node (lf 14430052487) (lf 900815588220796974) (lf 14430052487) (lf 14430052487)) (node (lf 1013431976714764496) (lf 9076473698983914684424) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 783713206178758790) (lf 3522875) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 100066161770526) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 698140414741495816) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040712) (lf 882783596853854222) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930775) (lf 138551351017536) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237781) (lf 828747553519894548) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584211025) (lf 792724797103849504) (lf 7584211025) (lf 7584211025))) (node (node (lf 846763051944411276) (lf 85767142006812) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575901) (lf 918817892102406168) (lf 4362575901) (lf 4362575901)) (node (lf 1008925627905638552) (lf 1062946279485440048) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 974953) (lf 7969930296323065118788) (lf 974953) (lf 974953)))) (node (node (node (lf 40133852209157) (lf 3375389) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637815433) (lf 1080980466318344259) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745161) (lf 900818889976905780) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 8707745983091911983112) (lf 1876131) (lf 1876131))) (node (node (lf 46731190509587) (lf 3539277) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695688749) (lf 112161729380396) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920488879407095882) (lf 1130537656016338952) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 68727060930637) (lf 9076897040647423164430) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 31338296188951) (lf 10469531676) (lf 31338296188951) (lf 31338296188951)) (node (lf 135801968320663) (lf 14227767374) (lf 135801968320663) (lf 135801968320663)) (node (lf 12617996333166656897046) (lf 1044920335768289302) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 132507192074417) (lf 1062963868517138464) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 999903581552459926) (lf 918821190502998046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 864776898818342940) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 1071964473856475204) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 9003074071839315427408) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335435) (lf 8523849793) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 1135002771931029550) (lf 1368227) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 7822230229749414133804) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16980386013) (lf 1099008061853302892) (lf 16980386013) (lf 16980386013))) (node (node (lf 7453250302387237781643) (lf 3162407) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350157) (lf 105563317338136) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035209) (lf 1008911878103760960) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 738667307118886924) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136283269) (lf 3473755) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 1062934733606715404) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298226494919463764140) (lf 8707908119275567382548) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094462601) (lf 16107044899) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 5829873772398985314328) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 135250333057056) (lf 5973401685) (lf 5973401685)) (node (lf 8389566517) (lf 8781587017975575740452) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1080963973643788342) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 9298077842039919706156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6375989279) (lf 8559928836122088685576) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828891447050372) (lf 3424565) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 109961632350236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 1135039055815114830) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 8560262104693537964044) (lf 16040927463) (lf 16040927463))) (node (node (lf 84022336846697872777953286) (lf 3539307) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 117659958689846) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 972862741193359374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436268774) (lf 8707800033984021921814) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1269907) (lf 1134990677303123992) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 783709906502271000) (lf 2056381) (lf 2056381)) (node (lf 5973286937) (lf 936839992360697894) (lf 5973286937) (lf 5973286937)) (node (lf 69826975031351) (lf 9076897059339120836656) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 9597689991) (lf 9597689991)) (node (lf 15637815463) (lf 1008918477656555596) (lf 15637815463) (lf 15637815463)) (node (lf 126458200129670) (lf 954858784151945262) (lf 126458200129670) (lf 126458200129670)) (node (lf 123709958062288) (lf 972852292208558088) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 95668115988614) (lf 3547567) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403384971431) (lf 10603839518) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 747682759421771784) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145161) (lf 1098956382188863502) (lf 16175145161) (lf 16175145161))) (node (node (lf 6715326495144419672198) (lf 3539325) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258023) (lf 116561655005256) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 1044920335634071572) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722695761) (lf 1071953475719790624) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8117414155484147122316) (lf 1008895937198424092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 1080947480969461784) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 1107982275759226928) (lf 761939) (lf 761939)) (node (lf 7986815033) (lf 8560262135479863541828) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 9740205143286557491204) (lf 3490077) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044931881714614408) (lf 116556688949315) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638012101) (lf 7822284278442500816950) (lf 15638012101) (lf 15638012101)) (node (lf 1990891) (lf 8707800026287440527368) (lf 1990891) (lf 1990891))) (node (node (lf 46731190509573) (lf 3244369) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124835161333678124) (lf 123156845821996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 698140415009931276) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630988) (lf 8707538824106122330132) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 48932092846103) (lf 11543273516) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 16912449614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384979) (lf 1130537656955863062) (lf 14564384979) (lf 14564384979)) (node (lf 132507057660081) (lf 1108004263508508704) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 35736342749213) (lf 1134993975838007326) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228309023) (lf 7527046288075924013086) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 1044949473161969744) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 9076843038133824847960) (lf 2056435) (lf 2056435)))))))
set_option maxRecDepth 524288 in
private def p33331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ae012802d005245aa8b6c08100fa05bc012802d22d73c2c7ca855b0d3e45a624a8450a1bf086c0bd835921be02028b3c2c3047d459616080e0a2c7003c35491618ab211428afc55b024545763f18fa0a2b7003c00c91598aba0d0c09351578fae3e8a3a0c5f909c5161633f87408b0316142c08606a2ab0b1411f515384361ad433751518cfe1eb229bc42d0d2a14dc21f50cd890243328a7c07120ed45362958596a2971e443548684a29314e421f50cf8d521564867514782ea3d428a2c3632271450e01580271d59450603f913f924a21621c0c6cd00ca117a1bfc37f07820e0289ec03b21f544ee02c81e3028142e610c90b8a273086c894513784360b0c11f9135819e44ce451886792a2219a898c58908bd44be009800f02bd44b60078160a257086c11f90dd00fd44a635a805d0481449e10d80e502e20d641208145224b2294891c94b10dd0d46035845c869b0d441dc834ca243186c88fc6430cb1447608986270ad1446e2c384589ecb124434f86e08f6b059c78081891ec9059e0c381931e05058e0b3801902c51ec607481208e431ed433a87b08e3b1c84339871c915b25344564c958f3e1e8464a511983b203a48165117850e0b4288ac6ad0471444e2a88606a2231b9c3a0510f8f221eba0fcc3bd076e19140fc42518822104c128510d8d5a08e4085811d004602cc229510b881e0de2884c6830045441e0748160a20b1ccc27d88f112b223ea881c40d0849440646c893c845b086401882a5045943fe0748126a1fb025406d50fb812a02fa87cc09500451f363c887b28f931f2433d87cca1ef1034213503d837a40f430350f5843e1b3c12844c5881613125e4cbc910322f2a330c3bb07860c4c213465f8cc217b432f496d92da235e1da88df11ad43ce1b38967118f254c46341dd83760772878c6450cb143be0e081bb017943b604a80d8a1d7405c1d38120a1d30d6c12050e7881610827eac01b0d093f1e227801109593f0e7e187eb0fd23f1a7e1cfd50fea40123eac7d50fa63f0a872c3bd079a0ad2871c21f0d961a12870c21b02ea0d8c03c90df848243763a2885081e303c42c0852ea1b7436c598879d1651436e3cf87a1170d436603e8895912a435e4ab8852916b254445a50d58dae08fc869c745126922ce4aa88b2a1a3006400e80d8920f254c48350cf892e43360208450a1972d5456581ff15cd10f6216843ca19317d430284e4a18f086411650c580c2023a77dc18102ea063477d50c3952a07fc54f50c1a182335c0b68cd4a18306040ba8d4ca17f1afc37047938ffe1e4a85ec42d0d1a119c21e50bb90c2225a3c9c7930c0d42e6198868f006a08ba85bc7ab101d031607481228183030400880c4829f10440a750b583720ffc09981eca16706e420180cd03dd1ea63d487a50d0907de0de81f6898b0a2418482ec898313042f084c4a16315e4408c847110d10ae314881082571ff440788110f221a8c3424125824a004c095442988560edc21450af8096113241fc853107b003441f883ca15b1bb425650ab8132132c05f50a980de42a243ac95310e942a62ca86cd08c1429e34f844aa14b1a3c116455f8b0e117a2a7c54f0abe181a851c32907a142860258126a13f0a4418d41df8376077a84ec0e902c923364a588cca13708740268022a13314ac303509788fe42224a3c955128d351e6a38d450c0d4256356804d089d239e49288e6a127255c44a50918f221f2a847c32d075142362c4848308b5422e24290898d861172843c5890906117a44ec049068a049a422c8451139027e0e0809ea10b027406c41df8c0e0efc0ef50838d92420636882e8a0ff4134699507d8466008a836c3bb05d9220e8368882a0f713e4812c849111123f681288fca0f31b9c39f50778da2117283ac21f04a141ce074815ea0e3144c32c487f8c4221fa837c3f103b541b64b18926822b046c08680228213042408a802283b7189c0ed5065874e4192835c6d108c141a610f86d104a1419e30e851309c941961f28424a0c72394430c95110c141861f48426a0af06ec82b48f992c623e2435c94b10d5250e4a8894291831e443d6484d909a230282fc61f20bb0fbc82dc7fd102141664ab88e2921b258c4864849909223f248ac92b1229211e42389109193245449588c8a09706ec825505787ce077282ac8e7124a226a829c3e5207d02e631580b8a0a322fc4a9887aa09718b4825504f91c6255c49b504d837a070406c504b87ea0772821c30d2085412614482e8a08f19c43e350458cf619fc39f495d8ce219cc39f484b90962572821c3a708414106110822307a140fe14482ba91bb237443cc95910f140f607881f6917b256445e503b863e0ce281cc59f0a4e150a81bc5270af140d6037845ca06706dc30c81cca0630fb40889012a05f2d740668ada909f213c4868578a05b07740ec83ed024d40ae18f8366a053045c0d9414f837a053c0fb50278d3a1b82496c6a908a11d1e449874592aa227a06fc7450cf21d1a06ec0dd002e037a41dc83b125a19ba812c94d12d1408e1688969115f2534457502181d2008a80fc1bd03f14076295856891b7236c80dc963110540664b5888b9256222a4b0c96312c1405e1d0901587c610821f5c3eb056d02e60dd80b910ff0fc40ee484b909621fa0edc1bb0226076a809c1bb03b51bce37983cd0c0d) (ReplayFast.packedGroup 6 0x475c120805706e3096c7c64241800a455c120858d1e5a01bc8eb8e6706e2465c8ed42418b1a3cb403791d71cce0014429885923be255c4928f8d11c6229c10d86b504820d4c84e8f0b00523ab4037909d1e16001436691cb212211f47d08f950d1614f421fc42d087d1636733858d228e476a2c6c00510a6216c42c895711b22494497893d114e477c7c6821b0d6a451411f91391f460d4c36690910f963e843c6868b0dae16347cf82cf0e4a3b8c8a9806b085a470422f51dfa3ae3e6c12d8f8ea3bb1d4436b51db8102399a8ecc21b048146ae10d86b523550aa637582a8a32f42748cb458d800a1b1c2c651d7800a1fc47c94f9b9f3647563f78004a3a701548e886ff05a94746014818900fd455610d9154a39f01bc22d51cd8aea24462f5891112a624728e3c58722ad470e3e88fa0a38311f47ca51b18d6a459a8aec68d0d621d5436b4f9b9f363e62880c7d11f453e76016807c9d5b3ab47d14f9b85e60014369827f00e21b447568fa31ea3161c2304ead8fae00126d6c85b22021b5a6d5d10110b5227e3dd8bd48b1b42448ae44cd8ec21b5a16ac0e502e60512002cf9b0d860b542318005237a399a002cf9b0d860b54231889f000a46c402b8f511f361b0c16a84631b5a36ac1b18fa3238e3e64236817d1f2a1a7c2c982750e963e3c8e0800f00d611442278ee30c460b0c2668459099f16442c644cd899e133475691431f3a01e415088590602249445b51998d86462e231845ca2d701bc8c540059f363d4413a80051f1d15362a68606800b3e6c36182d508c6470c7d1916b1f32001444fd0351e5900168d8821b00ae1aec12088a5129621bc44f895510a215cc0be8004a2d746c410d805723863e8c35d8241113e25544288f9b1ea245ac8e6806f1e5a01e40b5816f1e16456c8cc51cda362086c02b91c31f461aec1208f9b23163cb48a38f9b22d6227c4aa88512362015c03c51c385aa118c7cd86c32362015c10d91cb1e5a471c7cc91c100d63b8c161823d113e22944aa894b10a221bc8e151cb80de165422f51c385aa46c402b8f9b0d86118c0be91c2a38f3e6c36191c705a946c67cd86c305aa118c8d88f8ca24f017489351c98c4615a28e2c6c323793d467cd86c305aa118c7a891bd80ca11727a8d1bd1f1a399c02b8f9b238201bc79691c50d3e3e5401691c91f461aec8708f50a3930b547cd869f1f2a11b47cc86c3238f118c88d51c59f26399c8e0806f1e5a05ec8de8f8d06b2015c10d8f9b0d860b5423186e104f61ddc7cf86b90482227c45289551296214443791c388b215c4002c145000a01e28e0c2d508c642247cd51bd9f361b0c16a8463236301c422e494192ae2502431c95510c525264a88948a34f0a8434884bb234d46764598300a2fb0b041805179843646c28b4c69f22d145c644f895510a201e28b6d1b91e1545a62ad9168919f258c46783b48dff21bc4a5885685ab3e6c16a917100d63b8c0328e6700de3cb40388f8d00a2003c8de916d1f3205f416191bf233a02041b1885310b23e8c4ab89251282238c45388b722ce19ac33186b922fa3e7c7ca847f089e164c257874b0ede0c0c7ce882d0dfd45b68de84890d8645b442c8925114e459c35d911b1f4545c6037806500e2399c028806b1dc63e347c98f2d02f60d648df8f8f21be1ae47cf877722e245e22c9c6c30b2545c67c986c309121b8434e9170a37f086c161808121ba08f2377c6ef0e8546f613a8f8ea2cf086c8b351bb8d361b9c3b7871aa33b1a7c34e8f95233a3e828dcc1a7007a023a2b7c6c3091a11722b5c56b0bde15ba8d7c3e505690b5616a8e671f3609e48d751b78c8a19728dac16d1ea146ce31381d8a36308fc18188b39166227a8d7cf93235e09dc7c78f931ea2105c2148b48a35f12848bc51ad806e14e4072843f028a2384436c95510d919a6334866323570d641205183808e460a8d4c55d0f6543a610d90e8a34f1b8c38151a581ca05128d0c0432041462e36184892261462633e8022a30b1a6c023847f2307137c22744dd89ba133c30345938d3e464a2c6c58d0c0d157e36084890abd0b567cd859323050aa616a82a901360a3a8bdc1570361164e2c9917523123e622c9c663234245d47cc866922f63e3402b859310a621644ab892511c6229c120823f06a6462c8c28f930b2a437c79651a38ede44428d0cf9d0d22425c7ca519f8bf219728cec17d00aa00b429b919ba1ae01ea8ccc7cf1f41465e78581811ea1465600e80c2a3073e6c8ba8f99230646228c5d18b05821b0c13a8f8f058a44447cf50e98d7643a2041c6e70e35020604080010105460e8ba8f990d8645ec7c680570b26214c4ab88e30fe63e4c8be9182a32711fc3705191885a00b421f518b8ede1df48c58f9ea13b066c84e518f8ede1afc3a1518d8ede1d0a8c5c2c51f1d45f6216917c8b271b0c6d68dab010201f40be8189004a00b48a18f2d1e163e5423f869f08a2113c22f852b0ac2133c2c98606a2fb00b421f85370a7245f47d083431e1545ee8bd82631f2546263ec8fa2a30f21e444251858d86117c3e5847f0f223e548bf8fa0a3073e5423f845ca1af435c471518183a604a28bfc02d0a6d45f6016843f0a6e14c47d0869d0f9945ee8ba91798fe63e628bbc21b0d760d8c12051758d8645ce244845ca2d3012c8b451718fce3e828b7c4190605)) (q (ReplayFast.packedGroup 6 0x4bc41c402fa3ea3eec0508f4b200600bc032808f007e00f47d382b91e420a6c0b98a96805f47d47dd80c71e96400c0178f21034a3e1c7e7841703c602a42148ad88b470f0c15d40a983e607d4898840d0c8e2d245a985a316a100be8fa8fbb01263d2c02c80a101ca00bc7858f87038a09b47d382b904320a6c4bf80a924272184006521183c63e1a8f3c481090e479a907c22f1f4d48367a5913786fe44da905c7f120114826880900ea40f45a47f65205a3ca4022901c0650add48068358fb4a3df47bc7905127a24e3d2a8ffc4af0a3947f64358898a3f71fbc80151f98fea40228fac27723ea40228fbc55d024d47d613991f38fe23f3a8f8c0390d1e1b5c49b9059212610f486384af052244f28f7c7f5034a3f3a8f6c7f5200547ae02f84871ff21dac7dd8753201e47a616d90fca3cf3fe47f690031de2434c7dd827323cb1fd47e7509d807210fc11785312139434e35a90d2a3c7118c23e84831fda3fe43a9910c89db23141b344e789ce17c427651cb806e472a827c2e50d9641d22abd04f216d15362ab854c827f03940b8813ea3c314c41968124a3bf0e74210428f8dd60a3a8edc2c90e690a3e04b828ea0c71a440498033054202b4831843ca3af039489d51d5896a42f28e5c5390875471e30f880a86d30da40b251c380ba46aa8e0c3430ac946d63648460a367186c2b350d3a2321dac86951b18ece443285bc033216d46b634a843ea34f156c22851978d1a24928c1c3b7070545b634f844ea2b70b0c4ac4ba983c62ea28acc3e72025455e20681f2a23714e488d515398c204f46245149968604f45c651478cc610f289bc359166d44c632281f4a257158c496512980ca116a892c06512a9027e255809ea24312dc21e504fa09e4432869d0d32219446e886868d006e24dc82c843ea233016c8d851158d6a08fa886c68d0dad4386364845ea16f12dc85e50b38d4a113a852c7970d0925764ae90bea123191480f508d8d7e41e2816c62103b1258e30e865c92b30344899823e92af1b4422f49558d86117a4a9c0c9107925460b991ac929f0154870494d80b644da49fc057225524ce0dd911892630874886492b837640b2492c6b52121133634484cc8b0b1b1c2c246f390021bca491c1a922b1248602991b0923f1d3c8d3491d80ae459a334c05d0cd11f563e887d4923708648524167831a059a46fc7fd216d07360db81cc83df06e40f748078fee201a115c219045508a610c8228845f086411741cf836e073a0e8c1b703a1072e0db81ca887710b421d4441885a11020f8c1b903e107b60dc81ec83d706e40f542438436090a11ec21b047908fe10d823e902f1fe440b48d988d6446a073c8df01cd232e46f88ca911b237c446488191be2202468c92b11a122e646c88b891232364448485b91b2216a421c925108523d64a688f491d7253447548bf92a622fa434c95910d121064ac884091e3256447848d392c6234a461c963118512a64a884a891ff254447f488f92a2223a42fc95710bd20e64aa88388f1f253c3c746e5927e1b9235ec9330d7919be498866e8bd7248c2f54919923a17aa476c91f0bd5234e48c85ea91a324842f54869923617aa254c8ed09510ed646983b4908323441da40e790d2039a006c841001920e641c800c9087210c00647198cfe1c62843c1bb236541a636484589f4706a48ad4f998b824482128c21f04a13e4e10e9114845b1a4c116442b8ffa10aa7c7c63f21653e36037908c9e5b01bc843487f837621fa3cbc7ff0f2d0a3e110828e83af06ec0eb41d98376076211cc21d0471203e3fe880e901b1ff4406480b8ffa202a195c223065507d60de81f483f706f40fd41f3837a07ca409c7fd1025252e36691ca85530884154486f80e241a21b8c4d7089d0afe56787bb157505260ae824501b9018e0a48022800b0dc4002806123aa3e64245858908b500161b8886f00c61b4422e800512963e4c1b8848b1f1d0ae615c83bb057d3c2e07981ae92970dc4130886e91c7120422e486f9e5a3e348eb886f11c523562f583b511aa248216ac05d04360b548929128925f11ac497486f86e20194245886f236a45b2437c37100ba0e047d183630356001489c88a5129621bc898814501c60394785803d22b2470a898c371091601942b8845aa23700dc497511380ca4406364845c8703122c2c38380a1ab1a948c148d59256235284ec32d024d424610d82c50eaa43527d0d0d30dad3e6e3b486d69f2b027406d4f8f8fea3e62733c01101b50dc673380050482118c23b8f9906e2014402b80551f1a3cb4368913086e3399c002824108de3e5423b8f9908c60dc42ad804b08a219c43548fa108b2161c88043719cce001412084771f32118c1b8893d8b12473a1b8ce671e1600a449e8005048211dc7cc84631f363e3c79680e502de42442b885871f460dc40a2886f1296229489c914f1f1942460028e67048211dc7cc84631dc63e8c84880711f1a45c48a2509184823e7e231845a9dc71b3488d493d9f26399c1208463000a11bc7ca8477127a3e62756c929120b2564482493d800a1fac3ef8fa11f46458c2c386cd08bd24be216868d2291237646e841e84830904471d1d51f311b3e367836f21212166037906a8f970b5c87e472580e241aa2c2c5850f8916362b0911286e30d8c1b84241800a471c7cd8f8f1cce) (ReplayFast.packedGroup 6 0x1224801450fa24e3eec807802f1d1e3bc42878fcf0e4e1d1439c82631f691c9e2878fcf0e4e00bc74791271f76014c428885d00fa01e48b78ec90126485490f8f20a42b45bc7648463005e3a3c90b92151fd9485e393869f009609bc2278fa7095e0a6c056516f88c600bc747921f1e42010c90b8fed22d2400c239869f22dd485e0178e8f242b11b4801916b24291c9e0178e8f005609bc7d3450f805e3a3c8938fbb201e4904764850f004a00ac01680291f4e3fb479086a122d2400c0c9872710a20204231847322df0dc47fc4727805e3a3c3a287391f6a19ae03890968a1f00bc74791271f76403c1648053243a214c42890930e8a251c39c8fb50d8a48dc28787270cd61d2c12c8fa7204e1cdc80847398d72247239bc33324911c9e8938fbb201e0b240178e8f00a648744288855116a45bc28787450e4e459c90b8fb48a1f00bc7478053224e3eec90e900f246e215447f8463090a12247fc90030eb6192c287466b8e6e19ac39c5237a46e403a920c02f1d1e449c7dd900f0592014c0138093243a214443180d1246f13cc91b84851ff148760178e8f00f2064c0bd921ca46f00bc74791271f76014c807924f1e9642240bd807100f23ed442886b90e8a2472893d00f005e3a3c8fe92371d92009c13a825f1f9e3ed435c924108c6449c77882cf047e229c89f807902f63d2c927c06f2111449e231802f1d1e01ac4aa92470ae23fe423484731fda400c8b4916b224e3c82920d00f04be3ed40178e8f246e3b248fe92411ff248a49238ef0a49b12bc925c6990879491e3619220a4531ae40139228a483403c12f8fb504d63e9c0178e8f246e3b24013924724564902924c697045d491e231802f1d1e48dc764802723fa01f44299059248a11fc7f652458d324482921d16b03654906778923f8d860d428fec02f1d1e015c12f8fb4820b47f4082523d9f6a48ee35c823ea473400c0c78f86a46f09d47e79235201e097c7da86b9005e3a3c02b826b1f4e09d47e79239047e481416082cf1e9648dc7785239805e3a3c0159170a46f019c87e5235805e3a3c919c18d1f0d48c63f99002a45f187c82d522d914e44fc03e522b8d72015c914c2cf244f01f486e823ea44b11b4801522383023e1a910c48506a1487e0178e8f02de062490ecf4b22d6400a90dd08b21123fe424484b72396400a90cc02f1d1e098c8b58fcf0326400a90bc071211148567338f4aa3eb11fc2274e6782ea3e1a017ce67007600bc90a8fcf03560194245808e9ccf00bc24592151f9e09847da91f51f76485c7a5805d04f2402435a826d1f4e3b24018829b1236224c3a291671de2017c11f82c1005e06ac733808ea42f3b2490a8fcf005e47d47dd826d04f209847d390091f6a1a3c14d86b52422225c84988b5126e485c7fc876b0dae0c0423182c5201e162483452179f1a00ba862c1a121894856905802f09424712908c0310536431a904c037066208ba902c05d06b24762900c589225147e62f68596a3df19c422e51eba12624dc36b51e78da2238a273c4ff1fda08947dd8ec90572139c14d84b71769479601c869901520cc4785c8e9108a08ba44cc29b11c1040e0e28ab4815314e421f402f805e018480191f51f7602a40128041007e00f401d8fed1f4e3c8476485390536040c14d889910d711ac470410388c62382054c02f2006040c778806123ea3eec4358fb50152118c240848d090e3fb48048ff90d1a1ad43b586d70aae24dc7649059012a47c446c8fa71e4208748104899a1124022435c0610da211741308fcf091a47e2081c02f2006031c054848d201221ac08140a980c2023c0cf8fcf015247e22dac05b05861ad48bc417f8eaa4822054c061211100be8fa8fbb1e9600bc764803b01523bc402c806502fe4024246826512aa023c7da857102d609e41618fcf06b208f445291232422051a0bfd00302fe1ad4081c1031f6905fe03280a902fe15c4900857110d644a20bfc0651e9602a47788059005e3b2401d900323ea3eec2da8fb5058608fc45088a520b2448c435808f02d622647f68f0b02fd475e89d8f869e1706948958fc2913323648f7486b88c6479a2dac10320050d3626b8ff882ff3e1c8eb8f20820709848f240a9805e3b2480180a902063ed413082652409040e231834d1f4e12042468fed201247ac35a91f08153400c7a5802f1d920d347d3805f007647d47dd87f31f9e098413c8fb52012017434780a9124a4822054c17f08e23fb47fc83710ce20d42017cf4b200600bc77880a902060d3613682712409040e02f80a123ea3eec7d382b900620a6c57a817f1fda0104047816b069a3f3c13c81a520123e1c790891b038a16d4072889910d6040a1a6c16b00820d3489587ed20210d361c28fa71e4203941988aef04520d3444c86a910d61144298810491c31a648639055087d05fe232846b1ff2422c80440a9a00602342318f4b23ea3eec0548fb502fe3f3c13682791f4e4024018829b0d1e1ad448d9093126e1b5c243876b1ff105fe1c2817f06b20dfc54e40a9814247d47858fba805f02847a5900323ea3eec049802f0152078404688e11f6a3c2e13082571f9e3e9c15c817f129b0a6c54b48e1a3ea3eec4a686b5091a4022054c02f011a00bc0498f4b00b20284240848d090e3fb48048ff909ce10b401984b7216e264456e8aa311c2))) (q (q (ReplayFast.packedGroup 6 0x1a3c91b5133804e41ae029807c9f3f403c0e990090ea241ac8018f9f227e24ec068900f03a64024358910d0dae3fb4343868b009a4584808506b9f3e21443a2900f03a640240178e8f22663ed402b82e120d544ce0e990090fea44ca7cfc2ab1e9603440008ec9201e074c80486b1005e3a3c7cf80512343015c7da808123423fe43a985571fda48e48edc58908fa255a8d0c6d1005e3a3c79692389f3f03440178e8f00024682733c02700f90aae068802f1d1e0004764802700aa399c1558fa7005e3a3c02a80d100023b2480781d320121ac4429913f20b224ec7cf8ff91b5a42dc343868b1fda404402691db1f9e1fd48019161a3c645828edc2ab1f4e00bc747900f00aa21443a291da9f3f21443a282ab1f4e00bc7478055201e074c8048f9f20061fd47e791db84ce09547dd82e11f6941ae7dd87f504ce3f3a7cfd13f12760aac7d3906b0e963e7a835c0d1201e074c80486b10dae4434343868b1fda404424785591f8f01342284f9fa27e24ec068900f03a640243588751221a2d8c2478fec9ccf399c03f4dad804e1ac43a988599b5a01f2155c1d320121a3c0178e8f00aa03440008ec9004e403c358906b00f903460e9900910b23d2c0688fa70d1e0aaa068c02f1d1e21647a5805500023b2423181d3201211d47fc8477200611bc7f680271c4e388c3569095009a131c2698451020a156c790816f00f2116c428874501a121660e99009005e3a3c23a8ff908ee3e3480142ab80023b240178e8f004e015415587cb9cce01e2155c02f1d1e074c804846f1fda11dc80184751ff2118c0008ec9004e389c711885310a2424c3a2822f01a23e7c1558105098e117433886791f8d0aae2698553089642bc3548f21066e4042068c1d32012403c038806b1f6a034477841058b0615fc303400183a640240178e8f0002118c23a847708de3fe48018fed008e135c9289095089a1a1c33886a91f4e14c42ad8f2d202200ac7908f4b066e05bc0728105045d000680781d320121ac40178e8f05563e9c34788590002015c7da87cb04b63eec3aa86d722b724ec89f80808f9700bc0e982ab050a00bc747800100a63bc402b8fb500a21f2a000c85903a640241558fa70d1e000480786b1005e3a3c835807e926312bc21e485983a640241558fa70d1e403c3588859126241ae89f893b23b921660178e8f00aa015c7a58fb51f0e063c801858910b124c60008785805e01f474742ab800200bc74787851de2014c03e87851de2403c0e990090d62214489f82ab128e24ec7dd8755221a1b5c7f686650d0e476c92884f31ff11e163c28f21008a087400081d3201200bc747809500d6008c07190ed03c2456c835807f10a21d1443689310ae205640a08f4aa0d700bc747805500ae3d2c7da815920d5456e01792231d1d1e160178e8f008a08743c28ef100d6025401180e91e960154000807d10a221b43a280e303a6402487680db126207841608571028244540bd8fb5226709547e7493180d6036c23082c10da249223c2c045000224c43c28fba926300bc7478053201e074c80486b10eaa0b2403e8855227e22d449d8301221a1b5c1488fed0d163e4c1a290108f0b00bc7478053000201f4155c02f1d1e014c0e99009201e21443a282531f6a034616791148003074c804900f005e3a3c0008025000600ac01680291f4e3fb479086ad24a23fe43a982ab12623bc43c282531f6a0b3c068913322291e1680781d320123fe43a986b1005e3a3c7dd87850592456c5b180d11f6a11f44338255200621547e7925583260202498c6ad24a202540358931055a1e145be4931926202ea155c02f1d1e00b47f6802b1f4e1ab49288ff900523c8480784f31de2025403580db21360b040748f4b24aa00bc74780291e4200b47f6802b1f4e1ab49288ff9201e13cc778809500d6426c07580db21da104c0e990090ea600943588e271c461b5c34590110ac60d14390823907e60aac1e85255805e3a3c0168fed0002074c804893512761d1489f911501023ed40be86d124a7400c23e845ca4a311ec8935249a22a3ed2920c7e9200548f62ad90aea46f1ac48ee52178d3202a290ac699087a431c257829121f5481e34f8491224d468603e80271d9145be025912aa24f011c1b8450f91ea23b20e9c50f005e3a3c9238ff903a6000402a80571e963ed48b59219200611cc040885310ba41648498fed064e491c7fc802f1d1e45ac8018473043e01ac922916f1d923c8404a91a083a7403c8938fbb005e3a3c0e98f210052487c03c88510e8a0b847da88532126143c42e8fed064e45be34c920922ab098c7e7485d80d6425a0e9c50f248e3fe4035802f1d1e21740e9802d212e3fb242ec02f1d1e11cc23492072005074e8938fbb201e143c9238ff900d600bc747807d10a6214442a90590e8a22d447f82e11f6a087c42e8ec9012a010c0e9802301d23d2a42ed08908fe3fb4922832784b23e9a128c69f23e9074e096900f224e3eec1708fb5043e143c03586c3012a010c0e9907500460c9c131837d04a20382393c1450ae21182170c6b922a9074e02191271f76403c28792471ff21d6c7138e2305820c041818291082a1c9c7c384171f9e074c170923c83a7074c021809500d6410401180eb020e042c1e882dd07060ea2393c095248e3fe403580c3095e14447c390890c9a) (ReplayFast.packedGroup 6 0x1ddc9055155866208a2171cf21005e3a3c14c8fcf030e027c7da80291de2014c16182e300f240244288745047a0d647a58485249d1af600087790eea3eec1719008864f0c6c1358291218e3e9a14ccf21053240248fd829920120b8c7dd809f1f6a1ad40178e8f00523bc4029832700fa214489f886d12761af47fc8fc70d1e099c7d34fc78ece1b5a4a6c6ad1f8d1bbe2c484608d7b00040178e8f0d92120c79684591e9615c4072816f23ad0c9e0178e8f0052014c000846308ea3fe43648f2d08b23d2c2b880e502de01e4428886d23ad0b8e04f8fb5005e3a3c0148ef100a6000488c88a7227e01e403e816f031211d47a590031ff21b247964299a43e0a6216fc7751ec90a660178e8f00523bc40298079013e3ed40178e8f04de3e9c00086bf00523bc4029885310a2215482c90930e8a22d447f82751f760b0c8b3814b0cc64044908869d1d920b7c801829908c611cc37087751ff10b7e00086bf09121b843a591e2853300bc747802901523fb42c99251008e1d2c7fc91f5095e192c28841d381523fb204fc6bd2012027c8aa414b8d2e0cdc03c8895045d027e04f86bd20120a640178e8f1de2074c7dd80010d96014c1938fa700564874429885520b2424c447873720221bbc7a5817b05be052c7f6832d06621a64790822705c60492377c02f1d1e48cc03686bd201200bc74781d31f760c9c7d3802b1de2014c90e885321261cdc808869d20b2027c14c80010d96087c0a5832d06623c8407486e108c61bbc76482b912991bbe37780431fda427634c909c8f2b191c80f43278d7a0964804409f8d7a402414c8ef100021b2c0b5809f1fda098c7e7832705bf1a7c0a5833106663c848088563009611fc228409f8d7a40240178e8f1de2014c04f901122aa00bc747802d243a214c8498737064d027e0178e8f005a3bc402981d31f7605ac00086cb05321af480482df00f6214c84982591f4e1a64908809f1d910b8e0e18f8703c6105c108409f8d7a402491b802f1d1e00b4778805302d6000436582990d7a402416f807b10aa223c429909320b210f425786bd201209647d390c70522027c06042df8d3a118c3704227805e3a3c01685310aba489421f409f83a63eec35e9009013e3d2c0b58ef103863e1c0f18211082e455204fc16b0d7a402414c802f1d1e3bc40e98fbb00021b2c10f80531c4e388c03682631f9e027c83a825905820b8c16f8fa7005601e4429885520b2424c45a873720221a740a5832d06623c840ce80e91f0e400c20b82fd044e0a6c76486ef1fda11b421f853123020f44195c79506551bbe02185630046114c0598128829700bc747802b00a601e442990930e6e404434e814b045d027e35e900902d60a6477880010d96027c193802f1d1e014c015807910a6424c1bac22f0d0e052e34c91931fd9027e1b98375053200043658e271c46027c1e882df0ddd027e0a5802f1d1e1af480482631f9e05ac77880532446027c7f6802d00f2214c82c92391e420cc41935239805e3a3c016819d200611b421f92378d320c9a04fc3bb065a1af480482631f9e01b410f869f04b23e9c199833120223c840258563013d488e1dd832d02961af480482631f9e01b40178e8f1de2074c7dd821f00a614c49118fed0d3e09647d383311e42012c04fd1810046027c22952238a620cb40a5802f1d1e098c7e7816b005a01e4429909304b23e9c19886991e42484476491818086460235ec02f1d1e074c7dd8ef100021b2c02980712316488c7f6802d00fa214c4289059212621b435e846108ba15c42419003125e14dc7909011246e48e407180e91e9605f48eb52398d1a00bc747802d087e14c444e8fa711ae42740218ec8a46f488c7f6868d00021b2c038918b005e3a3c0168ef100a6074c7dd807d10a6416421f86bd08ba120c80184610ae224bc790829910a2218c43692370b6205ac0178e8f00a601f442a888f10a6424c3fa8fcf04aa066c7d38f4b1f0e246c0f182fb042948de00086cb005e3a3c02985b90fea3f3c556819b073e3d2c7c390752276078c160800b019d1af60178e8f24463fb401680010d9601c48c5868d1de2014c0e98fbb00fa214c82c843d095e10fc29890930da60a647138e231ff21dac25b8ec908c2117435e84a30b9604142e385891e962fa40b7923703aa3c825f4cbdf0a062fa291bc02f1d1e05bc0bd8f211f9e049412a832d241d48c64878574a447000436580710fde494a8f6c047089905fe0bf876b08f63fe28d3c47d234d0a6677881d31f760b1c14c48d78d1e4842372c6ad009a114a163c0010d9601c416346bd813242b2163c6d30fde1e2c801848308b90a663a5802f1d1e08ec02980010e46388471290090dbe1dd436d825904c63fe47d38fcf043200ac20c921d10a6215489f9059212622d439b830506064044149829b05320b1c76491ed1fda10b42348699087e08bc21e8531065a0cbc25887b311ae1e3437286bd0cdd47b602384510ab248c28f1c303083a3e1a8eec4610b1247b28d0c5cb23f5403e45a83009f3f1a3c42c41d383a6097c80442ab805601f20e9c25b23e5034633f86730f6500067cf82ab1e9603440008ec9201e074c80486b1005e3a3c49d913f22663bc403391a1005e3a3c0008ec901a224ec89f8e66a2c31a3c358875523d648427cfd00f01a2074c8048f9f1f4e)) (q (ReplayFast.packedGroup 6 0x85a1cac1d3001600bc7478ef100a60b347f6802d00fa214c0ce900312a605ac1088fcf10a21d14849809f1f6a000411e91bf0fea0b04193cfbb20121ddc19341f39f9e002c0178e8f1de2014c1668fed005a01f4428886d0e8a027c7da8f4b06b2437c8d586af201215447e7809f1f6a3d2c1ac802f1d1e05ec10a8ef11f0e07cc5d442159f9e00bc747809f1f6a0e547c3818d0d2a08547a58359153908561ca802f1d1e3f3c7c3818d0d2a0bf454e81e103a603a40058ef100a60b347f6802d00fa2154447806f02ca1624801864f0716085234ac02f1d1e3f3c7c3818d00163bc402982cd1fda00b403e88510e8a027c7da800106a6103c8ec91bf0d6a3eec804877701bd0e567e7800b005e3a3c7788053059a3fb4016807d10a221b43a2809f1f6a0e547a5835921be46ac35790090aa33e1c0b581e30362051c244857108b10e560b58fcf001600bc7478ef100a60b347f6802d00fa2154447885320b2074c074819d1f0e400c29b901112a61ec4113864f05c6106c10b432f8cfe1eca171c1d30386389c09442119f9e002c0178e8f1de2014c1668fed005a01f442a888f03a610547c3818d0aa20fdc204840d05c6070c108821703c63d2c17e819d0c9e400a17ec1d301d201bc0af42e3805e3a3c20a800b1de2014c1668fed005a01f442b88cd10a641640e9809f1f6a0b8c17e90110d2a14dc21f9003033a3d2c3d0839485fb1054005802f1d1e3bc402982cd1fda00b403e8855116a074c04f8fb50f620cbc7d380490d5608e4148831305f90cbe3d8800b005e3a3c7788053059a3fb4016807d10a641644a9843f087a183c0e9822705c6063442a888f2126388471290c7045e0f6419787cb0422085c31a81e31e9603a40ce81292006010c2998ec909660a5c46a47cb85221ec40178e8f059a3fb4016800b1de2014c03e885320b2254c21e84af03a6089c71380a70252465476447b192a6002c0178e8f1de2014c1668fed005a01f442990930f96074a2a8c02f1d1e3f3c7c3818d082a002c7788053059a3fb4016807d10aa223c429909320b2074c2a887b101d2192410b81c305c6067480185372022254c1138e2702521f2e19687ca9c4f00bc74782cd1fda00b40058ef100a601f44299059087a424c0e9804900863e9c76480a7218d22a682587208f6300bc7478fcf1f0e063420a800b1de2014c1668fed005a01f442a888f0f620b8c0e183e7042210841868a99019a2a923d8c1d30aa200bc7478fcf00163bc402982cd1fda00b403e885320b206748018953087e22a43d84953801600bc7478ef100a60b347f6802d00fa21443a2809f1f6a198c34c868d22ce3e9c804826b1f7522a60178e8f059a3fb4016800b1de2014c03e885320b214dc808909303a616c41c48b2d0f9708bc1a28fa68f6316c42cf8b4102ae2e2a2a8cf871f9e027c7da8ef11e960dfc0f9835903c62b5a171c00b005e3a3c7788053059a3fb4016807d10a6424c82c81d305c601247d38699087e478411742e3801600bc7478ef100a60b347f6802d00fa215c4668853212641640e9809f1f6a0b8c19683951e9603a4062909d0a623e9c21f83450d2a40421cac17b06b20e52171c00b005e3a3c7788053059a3fb4016807d10a21d14429905903a6027c7da81250f6214c47a58669087d002e000802f1d1e0b347f6846f20121afc23184590ae211b4801916b1e96027c7da8ef100a60b8c428886310da3e1c0ba81e32276051c0058359019e3f3c16182751f750dd6067834d827220f2171c2cd1fda00bc747846d200611bc804916b1e9600b477880530f950b360e9809f1f6a00bc7478ef100a6388471282e31d920dd480191690ab640242a88fa700560b2c03e846308ea0d3485742cb8d1e00ac35a805310a621448498745123608bc490911523b20c7c1ec82cb059a233c45482a68aa3074c025837520061ab48d3437586ea074c025847f22561f9480842e383a6012c17190090aa244ac808924105c640240e9804b0aa244ac808868b013e3ed435a802f1d1e3bc4049802700a600042ad8451089a19c433986ad095e3e9c4a98853114201f411f891d08ea0b047dd8ff90ef21d0a4a9c02f1d1e009c42f909301561cdc11781c31f9e165e1968561835204922a8c55108fa400a2a8c2e306eb1fbc80442e38d3e074c8b480010d7e012c23f84510aa20b8c2fc908908b201bc2cb42e383a61a7c025847f08a215848fa80010d7e02847138e2309d216343ba84590c86148214cc02908da02a20e9cf21005e3a3c14c8fcf030e027c7da80291de2014c03c88510e8a074c8b38fbb05c6464c14042e3805e3a3c0148053030e01e48c088532126000435f826b1f4e0cc41ba41d39de200bc7478053013e3ed4790802905323f3c0c382e31ff201e409f8f4b10a6416433186b5201245ac801847323ae074a09fc85110da1d14429821b240a0d64072866d047a254c09f51d7a3ae40240178e8f1e42027c14c8fcf030e11fc55092431f9e48347da51d7805e3a3c790802905323f3c7788053030e01e4429909321723e9c356804d0fd61fd480890030d7b156423e845085c70b8c7dd8f210d7a00bc74782991f9e061c0148ef100a601e48eb91931f4d475e4299093005e3a3c0148001066242e411790090d321afc7b28feca32709ac90542fd9f760b0c17e51818002) (q (ReplayFast.packedGroup 6 0x13ea4b6c0f90399256e8c381cc92a719e437048fd91fa205a4a8c11d202524e640c8cb891a323444b548cd920e14fa45bc96d102d22a62058426913b102c176454b8a96181a447c62122b11b7632186dc90af143c25e47cb87b2183c05387b1820207423c2c61b0cb51b762e0865a8d5740940f84695898623d443e4667922a25aa327c6cd2379172e6068819181d154625686068a6f256c47a84c289cf10241cb9014876b091417343958c42415a1b5c62103b90d86204839d08490d7634c9210864f2a9454c80cd15290b8e2469124858f1a7434f8fea8547014c03c417f830e48240a4c895010100be074819d008647da005c043025206ec0ea860680030004005802f03e502460339020805f024423f802f1fd9050686c9210805f00bc747802d0122118c0a080010d7e002c0358489090a1e1423090031ff2214c428857120b2424c3a2886d0a6e40440a48fa704de3f3c91a817f1e960a8c76484b7243610ec790853100920d140748721209604a2151c09104b23ed410e802f1d1e00b40a0800b008a025401180e902b23c8407080a90582198c11f417f812209bc7e782591f6a08740178e8f005a10b40a0800b0cd20d644a8843d028a3c8425b80e3009243e47644149805e3a3c016900308c614dc80880910dbe1b740008699045e10fc1968531208a1eca0a0c00101221afc005802f1d1e014402a805723fa3d2c7da921905ca096443781f3090a11fc7d3846105463fe40ab809509cd0246000802f1d1e40240a48fa70122014402a80571e963ed412a86cb23ba3f3a048c1491f4e40240058001005e3a3c364806b03e6462c0bf8f2100521e14429905905c63fe40488fbb04ce47a47e78ec90fea42dc801847d1fd90246804817f1e420b8c7fc80010d92002c035918b005e3a3c0148785227e24ec429905908c207cc179876b012211f42c485cb0b8e3fb47a5868d087a44340b78be90d6a0b1c7da4091a01205fc79082e31ff21dac0a48fa700021b24005806b231600bc74780290f0a44fc49d8855116a2144436874510a611842b881f32006128c0c487e90fea01348088fcf04aa0d047da8f9304361ad488a91d905221b5c1608353060a199c20a83a9064e3d2c0728141107a078404880e0864f054406e42e380021b24005806b231607cc0178e8f08f6120c171417fa01247cc19381491f4e012480480010d92002c035918b005e3a3c12a8267067e3ed47dd86b502fe24d449c893b0e8a22d489f91d906a60ea420a87690f0a00b41ae417fa01205247d382551f6a1ad41338fbb064e0004364800b00d6462c0178e8f06c244fc1b5817f1f3a3fb21b5d00900021b24005806b231607cc0a48fa7005e3a3c88686d71fda1a2c23e90112006158c44e80e9010205f47a54361a01205247d382551f6a1ad41338fbb067e0c9c02480010d92002c035918b114e22dc8ec8353075210543b4910d06bb3fb47c9829106090c9e80480010d92002c0358461234207ca17ec069209d0b8e7f681d320050b6e347802b10a621448498745123608bc88a83d9050e089a166c02b21b2235a0a4c2250016000401786c900d611840a48ec9012a47a4142827f209e0b94151836b01c2191c0fb42a3a09e0b940ae80e08293402400086c9001601ac8c5802f1d1e00ac112814905e6235c142827f1136413c89f836d00fa01547a5414980021b24005806b231600bc747802b1f76052444d913f010248d47e7825b1f6a0a4e02b807c829300040058fbb05b64024364806b23161a3c0178e8f005608bc19682931f6a096c7e7873706624044790814910ae46043a1867f0ce646a492a90028293096c7e7800b000201ac827835305b61b242308571005e3a3c0a480dd22463d2c0f0805502f6051a149d009005e3a3c015891b052e0a8c347822f0002002c06387231c42389402b922d044f1ad402b911523b20c7c1fe82d1115e0ed2109c6b50d1e1dac36b4211808602fa0f9c06b2201074e01491d121ae24ba04fc53d2359002e0f9800b005e3a3c7788053059a3fb4016807d10a21d1404f8fb503a63e9c1378267201224847dd41d3805e3a3c1668fed005a002c778805300fa214c82c81f303a608440d490030a6e254c21e843f1f0e066c7a581e302d60e1484980f3013e3ed47108e25218e08bc1ec8213201209d47dd8293237e0d741b088cf042b22ec19c421390aa223c16585b1014e084a108c1f3001600bc7478ef100a60b347f6802d00fa21443a2885320b2074c04f8fb51c42389410891671f760854804868d087e14c4113812504ce3e9c3f182cb20220284454422783e6002c0178e8f1de2014c1668fed005a01f4429909303a60cb419f920e842b027c7da802f1d1e3bc4029800b059a3fb4016807d10a21d1410891671f7609d40f9421183e6002c0178e8f1de2014c1668fed005a01f4429909320b2074c04f8fb50cc61ad421e9009095e09bc7d390c7052209d47dd92111d92010c84e801d017d07ce005802f1d1e3bc402982cd1fda00b403e88510e8a214c849809f1f6a000410881f306a6476411e86630d6a0b04161832683e708540f9822705fa407c17e81d301d2191c0378164844f074c0f98fcf02d606747c39003072a002c0178e8f1de2014c1668fed005a01f442a888f10a6416429b901112a610fc0e980e9044e1ec417185b10716) (ReplayFast.packedGroup 6 0xef41e682bb0376349c55a81c51a550d264a483bd079a0aec50584cd128a49742fa85fd0c0a180c37980251a06333434990c711261d141a48d050d6f015c17043498dc61d3c6818693004a431c44b89430e06424c49b889b227e224c4368219002a0ef41e5926d1a361b141318d0b140e3434935842d0d6e20ec3c686850d3a1b6c69183490666308a35bc6b71a4a157c9238d1519f6064c1514a079a16340c10c8015077a0f2c025869f19fa0d1c34283310f1a281c609883b0e62309a936c6b10dae118c23784771a1a345402591db12ae21bc67e8cff0ae20d4c92dc05502de46924a4c3bd079a0aec50584cd128a49744a48d030d261d3c01290c7112e22d49328c1719f525262fa86051416010427583bd079a0aec26689450e9e49740e081bd129208b444b8943116a247c60b915b81ae34da60bc2c90601252602081c1037a36a425d8c170592035c6974945a4ba36d43498d21004a08b444b889b10c244fc47389450082012c6798d630c0a17f42fa8603038206f44a482a301c2351a4a4c1811b31251669080250c0a06ec2fa81bd09d637dc25d8c1717e22ffc21e8441128a33cc01e80891ac603ec5da49458c0a17f42fa860308d211bc0568e031c2e03249238d46899b282c1de83cd057618140df81bb0bea070484d804909d613346fb8d211ac612ec1508bf1038a3662266c5f50c0a07040df909b09d6282c1de83cd05761d3c024803f038206fc84d8025046e2524150894519ca35642668dbd11670b1435c8057060222cc11f44cd838206fc84d825504b237846f881870d62496c8ad84cca4b70f141e5846308ea11dc6f68def10de255c3688f2d0b0e0df24a2c2a1037612ec348891f182e2fc460e8945058a239c21e84410202354c66a825908de357a4a4c74f0dc6012401f81c1037e426c0128d0d199a33f434889491a0a096468d86b124b525260e081bd058a1ae402b823f1142228c4539059129244fc14c87351a2a038467d82a309e605bc6888f8d19fd4976936925d1a3d49b614d82a11b65499e93382c90586371a933c6050bfa17d43018d31058a351a932c1c1037a0382505c3bd079a0aec30281bf0bea07049338dd71a0e49b450584eb0046087c33e92649417369415281bf0382282c25c84bb1ba2373c011821f0cee113c249849104fd49b60df81c124d949a66de82c31a6d499e93381bf038249a414e82a11a0649b610e8022941706fc0e08a0b004549ae93584b9096a3432935cd11097637b2934c3bd079a0aec0df81c112fa008a933c1bf0382347c011821d1b660a6c1de83cd057625f2932c45d24c7120423f827ea4c3087c01151eba3d6246a92fc1bf03822814011525d853a340a92dc1c1037e426c6868025007e01246668cfd08de1b5c49d913f24b2061c12a8d0aa4b307040de82a301b233ea0f5c13503d5237e31283ef11bd495e05381cea4a7189c04e80950c0e0efc0ee5249a096010c8fd524382b2056c01152418a56170c2b352398e161c14342415d8822191c0ae81f6a46f19ec33887b2a46b1ee42ba84f91092244a0a8c64702a207da912c30f2449482e2e2920aa4672af41008ad881071dc40415225848a0baa911c6e90959415e29385a10a8514de30a853720ad47ee31691faa43b0f5417a921ca09f18b41fa880e896318b482741118c5a0442125c39f049609ea177c5e909621502175c2ef07860baa90fc113210d487614382a68d571aac90dd20d16914866122837ea41f188432e520d904a2d9a905c1130acd40be3dc902ea3fb18848184111822247ee1fa90129f0f0fd482584db0855323e7c38c8d1032323a355c6ab23c746b48f151f78f3e1e8465751f3918622ea811c7332046205a8f4c40b05d1478e1d3842906322d8a821c40b208547861f48360a3bf0fa482d50158c82101c3df9014a3bb0f8c1d184248f970f743e587a31102257c82b51d7901e416c8dfc6a3065f0cbc38d4ee5819a3b92355c6ab235b20845b351ab905232ea839c36d00da41ca8d0c3e308491aae56d86ab2341406640c8bd2a02b04f440b901903e11aae5508adb23562d8c3558eef96ca3bb640c8b668d570f9c8958b0d0c422d7406680dd2026203c82d901516ce1c343bf877b0ee21ccc5ad8eef0d561fbc3298eeca3572d841028aa0a35322c416851a1954207f455f48b1911622c2425c3e306c1074682b884b03a11b7630d86dca32b0914174519387ce10928c0c319085144ee1868426a257102c1888426a24b16c42a150f9850e0bdc153509d89fe408282bc6fd0c2a201a827c3f520b541161fa81daa05f149c2cf8578a043190c32e50158cba197c321855d0bb1093e127910aa02310248ef50099032301a801c31308513fe61d184289aff0fcc6bf4fed8d8a1b827f5c5f909d13f3e3528450909b21344854fbb8c3e203a43fc62110fe404c02180b1020e008a7dac8c7110d3e9e2e4865e9f0f20b45b24f4b9042323a790c88112153bc631f80cd03e122a61f2830911513b2640c8b6499071eec6414e8f8c86172432d4e27894e13ea712c51d0cbd38863ce879f18e535fe30f8cf78e1e416a607ccf702ea35fa355cb670c82101c32e842716ba13fc2058409094e2c3459b902f0e6604cc3554c0da04a13ea5f4c409084d053e322814e916f1fe43df831f116d2ea6366845891fb23f427b46ab8d56))))) (q (q (q (ReplayFast.packedGroup 6 0xa1447391990879304e25d8691182605ac0d4819b1ba635bc2368055233610f2609c4bb0d2206ec0928531088223a4422822c869306ec5f8803d1aaa040e0e28d868147282c1de83cd0576028c68f834919de00fc92e810297ff12dc57b4103807a35840dd81031b2d25160de86a08f1b41346a146a18d56365a1a4d04d01460ef41e682bb14160d246f980251a3e25146d980490d42384c237868d1ac2350c029913303a6214c428913f1c1641643a2893b216e44647008dc50f1a3e6a503c48322011e363598e230b0e120c4ab46a1a33237cc4a28db31ac21a84429885120b21d143c68a070abe000412c826f1b8a43a46f44a079ac237cc0dd85f50c06382c2b391cb0a7212dc70084851866029c5fd478d80ae09646e246a18d421afc3c68e0a928b281c4a28e12940f0d7444d913f08de44cc03e91611a86015c70e926505ca37124a2c35d1136239c89f9199226649146a192471c010d26012804d0082012c92e8db319de35841a486a11c161afc6bd894500f2015c8ed8dc4928b06fc0de816b125f16240b0478da2d635ea35fc05502de01e2350c18901020a8c23984771a8638049238e128693347c429885110aa424c3a288b5218e235c8aa86631c2637a42c982630e963714180805722ce0b049328d4281eb024c05640a381460ef41e682bb14160d2435080f5054218142fa86bf086612ec27581bd17fe06ec5f883bd078a336c0ff842718591afe1de83cd0576282c1a480a30d4203d415081bb19ca012c66a810319b51a8607a82a10376010401e86a11ab2040c6c646a18bea181402084eb05421e3207ac0250c0a0ef42fa83cb199a010401f803d09d6343492e8d0319fa03d468d86a10d7e49ac0448279176a342c1a3839118391afe35f849f0eea409a350ccfd1a0634341de85f50796180c691834f0ada251207ac91b1136239c8ea892f1a22345424e910081470d24505802501461b245038d1b0d12304c92e8d030d4203d444d845d227e118c23d848324b2343468a85b911c1304e3b086c9004a06fc0e0909b0092343467e8c130d9211742418d15125e0624474885b24b1304e686846f0d1234448ea88e920b2216c49b80810dae062435984611a2a161c6924a078692028c3648a0b004a06fc0e0908b1a221d94350909b1a1a49ac3488469087a239447f851108ba12243258d148d43028c6888765141600941de83cd057606ec92e8d030d2603d444b889b116a44fc18283010582499467d82a3156a082468040f5a4ba431c68140a38692282c1de83cd057603d405180250c0a17d4364845d08c611ec24184eb0d424134150878d1a6d1a860298c131be21a84161911521ba44ca350c0531be236f46f78689028236a412a87f51bc1028e07a82a1141600941de83cd057618142fa84e90d4212e49358dff009a1d84002821911ae224c44b889b116a44fc18082c124ca34f402980a305451a8630285f509d20a841de83cd05762bda07ac34914161a8484586050bea13a43499211113644fc44b8861112608641508025077a0f3415d8c2308c6281c03c80a3804a06ec57b8ab512fe12e493580a3009620e407a8d5a940f001c02980ad0972281a611c6932422226c89f889710c20a840a09133000e02b425c926b1a7a11fc0f94c1f8f3a30fa503c1f31a790b7e35f82de8d430d2435f82a1141600941de83cd057618140df85f50c06070460f8a0721360124350823704de13ac6118c25097649ac6f08dbd1ab21dd40c3805700f221443a290e91bf61e443d986e10936159a612c3bd0bea416c6124c2983762fc42fa8603020203e461d8bb50ba2159a612c1bb17e230742fa8603187e309408080f918762ed42b385cf105630f2612cc1d078a0f2c6ab87af07121e441bd8c28984717d430284eb077a06ec30188130ada308c60e8bf1187e30ec3d181011ac9308e25d926b1bc237e46ac8775066a308c37b8c24940f0a8401283bd079a0aec2fa8da300ae281c4098db722b61afc03986050bea49c43ba92731eca13aa939cc3f1eca1e7c3ce804f183a047c61d52718c0a17d42748805187d281e150869d22b6281c35f87751eca1b846d484630d2249be21e926da1ae01f28adc6bf097612e46d482df0009418e29e8c3a983f0d2412c8c1f1b5707040de82e501c1307e60f83490542282c0128d2f140e024c3ba8dab10a6217c05684bb1b5212448ff4dab804a36ac1514c1f84b2098c6d34c138976418a503c3bd079a0aec30285f509d2001425c8af6929307146c949458a7a0cdc60f478d89762bda1a4c3cd078a0d2482682ec8e9f0db489744cd837e06f40b5818702de369c6b5836d02bd0d2650583bd079a0aec266925d128a1d3c4a4878d19ba0d244598da2869313344a4878d069233741de83cd0576282c4a2874f24ba1b4483a8a0704c6369c6098855116a0c1420b8d82982700948ad807d010201540c98c12a2b7497401286050bea118c6d582a300f234bc02a8d6b248e255c0ab84e9000a12e45da4dab832605ec609cdaf22d635aa503c02519ba1b441428db106da35ac02a8a0700fa01e4237816f1b52012c6a84a078d621a243a78855227e22d449d8c170dae34bc48fc46306a120ee6d5807c8f1b0d241de83cd0576282c266894524ba1d3c1168897128622d460b891f038206f48ad925d1416012c0e081bd01c2) (ReplayFast.packedGroup 6 0x20a29ecd251b720b348b0805700a638ac6e58dab1a950d261a2812882931b9c8714109837e06ec2fa86030246470409041038d4a1252027c04f02061fbc6ea404f820637540a48597021200946e98d07000e0f341de85f5009e118c29e8ce108de11d46e78dd1009a012c26a82b51b4a35542258559142208bc44d913f069219e4407871e8a7b00f46aa8d87038a41346998089037606f40518d6f02da078c5cf40a3837e06f4497404f820637540a48597004a374c6838605037617d40278041007e00f40518dcf1b4a35546e884e5216e12dc4748845045e42e46e681ab0a7a03e40458bf88a7b022c5e6404f820637540a48597021200946e98ce10a7a01f43f8804f1b99165e346868f1b9e01346d2404f90a6424c82c80250fae377c2b087cd1b9e013c0248d55013e376c3c883410f65013e01281bb1b4a013c2cb822e8f9b0094026804b1b4a3554117832d066e1f346ed4561a12641640128531087e373c0268da5142208ba29ec1bf037a015c02a8dbb1ade16240b4837706da377c3ef8dcc8213052401280151ba6040c6ea8d07000e07040de86870ce21a9435386a31b9e36946ed853d19c2013c23785610a62042421f88e910b6211439b8dcd00fa015c02a893e8ac33754670846f1b4a06ec52f889b045e1cdc19685611b99297e89f88e7248a374403e80551e5a35ba29ecddb1b4a373c1de85f50796180c01e8d550ada0d3c29e8337165105260e081bf1ba6008c0a4832f0206462c10e821f04fe028e0de849d0145125e0df81c12211125626a844e8293040c6ea8d07000e0f340df83bd03823744011821d043e19dc34082b51b4a36ec018868f0d6a052424a84970dae24dc849822f142211f47e74a118ab615646aa83371bb5125e33b846308ea114467085590702376c3e88dde892b001c0818dd5038206fc01186770d020ef41e6821d056a087c6dd86b502921b5410e821f04fe06f424b80a28293374468386050bea373c27284670aae1d2c38d4103838206fc0a48103004511060c9807e8207052419780070882374c50584411ba60ef41e6821d056a1a0410f8149000e1a6c6838605078a17d46e881031b9e139425b871b0ede37641748a1914ca1ccc52b4103843a36941de81bb079645a424a8d5508a215646ed834f066e040c4e54441843a0ef41e682b50d02087c0a4832f000e1a6c22086df0e36121493190c893bf214403e44418d361104250c77b0dc1110610e83bd079a0ad434d8d070dc237442cc81bb0bfa17d432b864b13be284454480a71032297c3868a86865f06fc0e09188829305246e78025000e1a6c1e683bd0942374c197876f0dce2fc4670803f007a0ad46d28d550e361a6429c84af088223a44228279241237325f8c32f000e1a6c373876f0942052484580731ba6373c6838dd1219230ec5f8432f8942374c0a48dcf1a0e3094670846d065e374425b8c3b1aaa062460f91ca987711b401281bd0092369492288e910b6020403e816b032605f402b8dcd127f35bc8398dba865f05246e784a11ba63094670846d004a001c34d83cd077a1dec49f8049056a369434c8c3b10a64164849917f087a10fc1178ddb095e14c4196832e9877374c040818f1b0d24fe003877b0292373c2508dd3184a33842368dd9004a1a6c6aa804f0312020442990590532472c33184af04b208cc6dd871b127e19e416792211a6530962508dd30292373c2fa8603007a35542b3853904ca37641e683c51b760ba49328d33059e2c4a250c6c30292373c01280071a0e128401e804919c236946128c2d94163742612c469248a23a48b5885b1ade015403e4bf1809e12e6119871a8943355401284a1007e338424484b904b236ea505c69b0ef6126c37044a18292001c34d804f09421b840a4804f1b9e001c683877b1ba2432425b8da51aaa0ef41e582791b9a0d1c1988b2482930094003869b077a0f2c0268041009633846aa8149092a1b0c25c8dbb0dc2098c6e6834714161564390870d214d282e3f38dda8973015c8b589550abe35bc2b88ddf02de039435f83630dfe05120a4c47f0d86010467081490ef63d920a4cdd31ba211cc08fc1bd01471aac6c340079416028c6eb8d07023e373c0a4804d1b4a0a940258d5500823384012822d112e226c430913f17e237546128dd1097211d4056800700f930966d2822d113644fc6708c2506933cb41a44c258da209fa5f8c04d1a0e012c0208ce1004a36946eb822d113644fc6aa916b06931afc6b74149808233846e9814908c611dc1a44149808233840258d551ba606240268da5029208b208fc0a31a0e375c50586910976047c1528da5007e01246708d5517e2374c2368c2383120a6460fc8e9183b216c0404bf1807e33840128bf1087a23a442d80491aaa00fc67081bf037a02040b5816f125e35ba5f8c46308de0d268448dd4823f17d4302843309d6028c6838dd70976282c1de83cd0576047c01f804919c235541a48dcd030e2ed45f88c13846e30725f8cd5503762fc421985f50c0630a40808c31187611bc2b385c512aa37521a4c3491aaa10cc1a08c1d04de30a46ea846f18610d266aa84330bea180c6ed856d20c5047e2fa8605086613ac0518d071bae12ec5058025077a0f3415d8da5069233840278c231826047c1a18c3b1026307c6ed4c239b4a12ec348822d1136)) (q (ReplayFast.packedGroup 6 0x17d4301848308f6159c0278d1b08c611ec6f884831c1214e444c8db1031206ec040885310aa416445a91cb1832029c5624c19838206fc10e80231c2e013c61e92651a820b241198c18987b385c02782c1187922660138898987b1d64180453d837e06ec024833f03520482247c48f0a7930ee6f8909b04fd0bee1de83cd05f60ad410e81bf038241f261bc2e924c9147e013802d1a190bee52f80070a3e0bec3bd869b079a0f1461b8fed05d130de61b83bd078a109a61bc0070ef60be402742fb800e30dc3bd804f0c0a0f341e29067209a0bb461d82f985f60be457982f716a90be617a82f916010bee57682fb163130ee02783cd078a0bb4003877b077a30ec9338263084130ee58b895390622c6217dc2fb1615147e4a9849b0bfa001c3bd85f50cb6147a4a9c0070ef61a6c4a9871a986f1dec34d84d50e3619e47b240ada17602b219ac33518891d1e3a3823e984b00ac0138d0294bf001c39fc7710e7d28963b89110944341341734a138fe6338a41fc1bd142508de11b883f127f118c880483f846e06fc0e0883f127e426c508ca1108de11d46f64a1199ce119c672493f907e08dc02781c1037a24fc6668cf319ba1d5414d88d7112e22d460b830122ca334249fc1bf038211dc23784751bda37f468891431c0600143aa829b11ae225c44d88b5227e0c041628dbf043e476c0118d7500961afc6ad483f846e118c41f86d3150d20fe11b8463037e070484d883f19ca11ac6748ee30fae33e2497c0a715d920fe0e081bf21360874231804f079a0f1423b846f1bde34346fb8027004601246ac84b905da34dc049805305923b8c7c68dfb1ae2205435f80e5144a288441f44b9879a0f140e081bd01c242041a84237942224bc02787ef046e12e40e081bf213608740118049127e357452f8bd897e335146b18d7d124203940b78dc7028a0d4c83a4bd99c1e45746f74bcd80a6015469f8f2d1a5128460038a110e7d2ede3a289208e7f1b9c364873e974b281c6f747cd8d4a1f3225cc237009e24bc3f786d309722e9462d8dae974b120c543d07704fd299624784d50a7b156422544b99a2a281c49f4237809e24bc3f78007046e3454688876b14ca340c347802b150e44fc49d86d70d5e1acc7a8853c846f18142fa81c1037e2f3484d84e5000e1a9c10e8a11004608dc37384b88ba30b0493242378c0a17d40e081bf179a426c272804f125e28443f786d317e21dac11b8def094612dc6534237809e1fbc4978bcd17e21dac0e081bf043a008c02486050bea426c27282251422001c0dd8c371ab237dc61e86b10dae1a2c6fc8c3b10a641646128ba50d4e08dc119871b0cfe19e43d985d10b8a117a5d2cbd9174a08cc0538bb6984b05ac0b78c249877009c04086bf02d630760518d7097e307040df909b1bfa380c6f68755186d2f36027892f0fde307446b916118b6226c5e6913f0ed62fc47014c1d809e1fbc6d780050ed630746da86b10aae36a423e8c3e983b013c002876b0fde36bc4978a1117e2214c82c90b71b5211f45b14bf986da0a12544d04d1a6d28464978007009e1fbc5088a890da618140df81bb0bea180c0e08c3b1bfa316c6d7821d2136008c6f784e50946012485b84b70ace35744748bf9194a03ec60e4c5b859a458402b80531c1e37046d58d3e987f06f43558d8298771b4c5088007009e24bc3f78a8918761e2261ec027126e24ec82c913f01021afc0b58c258146309261bc027187a24dc49d9059227e30dc85b80810d7e05ac0518d74987b457488686af0d663d447154c3b8e962f3401381bf03821b9c3648bf110a644fc82c893b18760874353909b186e1a1461e90b7221a027c3598e050f22381a61ec7d70fc637ec3c88df8987700143eb90b70a7a36a42c3847d08bd30de0df81c1043a426c01180491ab642dc6ac4c25837e07046b58d75213642dc6b84bf1804e0204899807d02d6015c02a80a31ada36ac6944bcd8536235c16688971136014c02a88b5227e0c0404082c102d6028c9328d2895131d2c68a8d1114ca340c347802b150e214c89f9059212624ec11782131a0a087c54486d71a1a1ac4359847d1a4214f42c390e095131d2c1968d0300561a3c1de85f5087e457488685310f42348435786b31a461b9c29e812b0e412a1e92c807d02d601545434a65837e070410e86a72136008c6868025009233f453292590d7e05ac543c0a319fd2996429913f20b224ec04f915d221a348c69086b30d6a1b9c6928d050f22438a508c0070ee21d2c027892f0fde06fc0e08a111a2a383c35891611b5e087484d80231bde01248868d5d14bf24ec89f808103023642508c0070ee224fe8268483009e0f341de83c507960bb458692670da241d44ab8f2d0b0e0df412a839b056a2d2417a8af4925f1fbc02783cd078a33a449f8cf3125e41342418cd105da0b2462d88151dc633e2497c93f19e6013c3aa892f19ca333467390b7096e239447f850d09e62842509c6ab19b528468268cd0927f33344978ce50fde33a4027893f140e339a49fc769216e416449b910d0d5e1acc7a88cf8925f1fbc6748ccd009e001c1e681bf077a070484d82b519ba0a6c34788d722c2424c67989370dce24bc3a586d70d661ad43f187f119f2337c67a8ce30d9f161c367492f8d4a06fc0e0871b09aa339c3b58c371426111401147cd89aa) (ReplayFast.packedGroup 6 0x22c62246ef837e0704011464b91ae403c44b44f19a220a6c00242fb85f63432224c41d083236221abc3571a0108de8268236853f12040f94237877a0f3414f82b5046e01ec0278007078a0b9c278844924ce14d429d829b0ba2235c44d88e70c9642dc934464b92fa14222e8cd410586370a29dcda3058634ba29ac6e7231d112627883c5079a0b9c1de829f056a01ec0dd84490cfa28144e480a71432238c8644449846e0f141e682e700f606fc0e08449004514260df81c10082008a278c3c5079a0b9c11b807b009e341467d82c3037e070422484ef9306008a224c6050bea01042728b0f162214040458b0c88770a6c5ff442396b62afc0538af486af0a6c6c14355879a0f1461b42fb853636a214fc07b037e070414ac21d007e008a11bd04d1b7e344403d804f079a06fc1de83c503820b9c69e82c31306008c01f82b5187a00120c6c69b0ede42fa057d04d1a8d01ee17d8237009e001c1e681bf077a07042e8821f004600940c68d1b19d637fc2118e170eb601ec352909b00960ad46d88d5f053602bc2578295053e38240c4808110a6215484988b522aa0c046f382c110de0d4c1b6836f1aee386c2b991d2853f07040df821f0046012c6af91db08fa35dc4ab844b02de17145d94295895e07040df821f0046012c6af909b1b620ef41e5846308e614244ab844b1c1215642e08e19069e0cdc61040af9a3607040df909b1b620a6c10f80230096357c6ff8025052a11cc70491db1aee02bc35f42959a3607040df909b1b620a6c10f80230096357c01282951aee476c7048189010202be429885f129202ba14ac6d10c961afc1a9885520ea22d48be407b809e08dc17d818d1bfe108c70b875b19d6332468d81c1037e174410f8023004a1b440da8df108d212dc2228db10092357c224829f052a1bbc6bb805502de192c03d885310aa416447f8255087614346f3853b0a6a13c4277835706aa2352377c1c1037e087c01180251a3637fc2228db10092357c25b84690da209546f381870102214c82c91cb0dde3822325c05501ca05bc03d885110da1c9a224c04f046e17440c68d1b19d60bec6ff8df108d212dc0e081bf043e008c01284451b6211240248d5f0c0a17d42728c311852304a224c1c1037e087c83e4423809e0bec11b818d19d637fc68d81c1037e174410f8023004a18140dd85f5084613946f884b7088a36c40248d5f12922b02222c4691875108e00386e7046e063468d81c1037e174410f80230da2013c1e683bd0bea1a9484d90e3056a36c410c829b08461c7c09583cb0c06386c3cb87a9089611f43ec8e088847012c6af8ceb1a3600940dd84af088a11240f98d4115f62ad44bf8053012603d407b9212831b174417d8007079a0ef434d818d0dce1dbc12c82b50e36164c864418d8ba2098c8cc818c860b0c146f784691bf90c1623684731bd9063684486df009e0bec5099089091218142fa909709ca0ef42fe83c50846195c62a818d1bc637ac6f08de5096e1d6c3258cbc831b0c140408193031a3642182c1bb10aa22d45fa8e030eb20c125fac76d10aa22d40dd830588322fd464880a7060931562fa85fd0cae34446908d0b1a2a1d6c20c864b1935284e8448489142633a2622c6ab1a01305640c8c3894bf35740c98d568ba317448cc82fb0ba218140df85f50382297c60a909b09ca311260ac0070ba2297c3b786e705f61a6c30283cd077a17d415a889909ca1c6a52fca5f19be0bec6738ccd0ba2013c1e681bf077a0f140e082e919e60b143ad8c55213611fc15a8cdd0536305262acce7199a18142fa84e519ca12dc62a86df18b9297e02782fb0ba2001c34d8605079a06fc1de85f50382297c682805719fa3594272851f00fa21443a282e118b634826b2ccfd14be341402b804f037e070484d8d65184a348403e90dd05c133f652f8d0505f6344402785d1037e070423484731a1a345484d8d6522d245ac6128d2119fa33fc0b78d0294bf17448cc8a5e9acb174444c80069a4736fc2348dbc9a07015c8b882e0994f380c2348df6988b001c34d83cd037e0ef40e08c5a94bf013c17d85d1000e1a6c30283cd037e0ef42fa81c114be13946228c5b8dce1dbc38d82b5043a41f2622c027037e070460c821d00460124622805700fa214c42890590e8a0b847018df71ac612dc8e591751c1d311660c81c1037e08740118049004e1b0c6df8dbd1aa612dc61f885320b2472c8b98dc0987f020435f81891ada45ac6e04c19804e30646df8dbd1b4630ee1ae905524893066013805700fa214c42890930e8a0b846da835d1bed297e84b85d091331dbc2c945d185f608dc02781bf0382346c6758dff1b8630ec02b8027096e11a403e885310a241643a2843d0cc6247411f85d11a810bee11b804f14be0bec68d8e1719d6009c44c8c3f1b86015c17088a1114e424c89f807d08c612e46a08c19065e012c0248df106ba36c261fc1bf0382087c3688023009601246f88db106ba226c89f8c191a8212e42318483010238240c78d929833462c8994899846e0bec675804f1a36297c70b83cd037e0ef41e281c1113212e41768d410592306484d82b51b6230f614d8aec9833013c11b82fb19d6297c44c84b91a36350470b8d5f1be2306483b8dc2983310b40498053004e086c91482e108da2284704883d1f1a03946bb48999abe))) (q (q (ReplayFast.packedGroup 6 0x7040de806b060e035a16dc2530116347c27f83cd077a0bcc16bc2b7055b18140dd85f50382030405d804709c5094e0458d1f09fe18140df85f503820114129805105ae0b6c6e2808b1a3e011427f8605037617d40e0806500d601bc6778d431af610846f984e3005a030c1568dd70586434c03e8e1310a21d1411e835904de37a2210c06f00d6019467780511a8635ec16b82db1b8a022c68f80450842384c35a90df1bd2099c6eb82c312421dac45188a7116a44fc180807d052200a47c98445867e3582210cd7b1a8637141e683c5079611fc135826f1bae0b9c6f4837905860d6462342d785b6371416b8051084233bc23a846908e62fd47098df31c1635ec03591691a863584014826f0d7e04fc6f4442180ca0b5a16dc07105af022c68f81c1008a13fc2fa8605037e094e84d84e321dd022e050808b1a86094c21082d71b89094e16d825319de13fc30285f5014213a42318469212a37ca210c2db0116350c05084211c2601ac13580068843094c677802700ae01f4429905905b6022c6a181bf038242dc6f9806b21350b6e1298cef004e022c66581b51b66108470984750d1e11146e280571b5a01f416682da888b022c6a180a105af01a400382d709c910866d984211be6111434f825319de13fc30285f5014213a42fe83cb0c06118c239866d089e429c70586f3001e0054361855f0ab24292222c1bd08fe1a82210c25319de009c2348445248a375c474825f10b60a4c6e24253811628146a140e58d721d4c2338556811713fc30285f5014213a40df81c101ca33bc12984f31c3a1b24032842108ba37cc25b808b1326008a210c065008214242408677089d094e0728cef00ca039467784ff0c0a17d405084e9037e06ec0e084211be612dc52b8252884302841e681bf077a06ec0e085092136275452b82bd014e2832129cbfd0046365c01e81c51ac1039605080e504a601c4027425381ca014c3bb8e1d04a6097c6d984211c251dde3bb8de901ca009c05081bf037619b4129825f226636cc70988530d1e4164849822f248a1cdc85c832d1be6387c6b0804b0ac604a23bbc25b01cb37140298093014220e470e866d22664374072466d89fe18142fa84e908ea11a47098df30d3e47d40078007058f1ddc2c940e58126014c6e289591af6086c013913310a6214482c909302720b0c6eb8bff23b244e43368e13107a039413a8d611bd20b1c1358db2858f13fc30285f5014213a492287371be60b1c02591f497ff009c1ac8de904ea384c1338db30ece28624accdc5004e014c5fa913310a6214482c8bff0e8a47641a9895897ff198c35a86bb1c26388c4a5847f224237ca5fac47508e6384c8b58e0a92b3014c27f81bf0bfa17d40de806f02d2057c2c48595000243a46f48d9710c719641d382fa90730b3c35c84f312b104e610d88630e8a08fc11e80cf0cda04e441c4bb38ba6172422c4a1988ea1ad47cf4a1785862c3a0f7c64103dd13960e081bd00d2038217dc1bb037a0bec0dd81bd09c9284e57281fd1591281602f904c92f3239c5a98949904a2e5a473c823106a2d6242fcdd11c060b846df470988de11dc6f7443b819a2b0a210c4750d1e36b21c0c4f31a410d5e58e881f16350bee17d8ab3040e2b2217dc20d03fe2b9214ac1bf0376457a11ac2c5233a0b8203dc04f00f608d211bc1bd01b908d60358cd080f7013c0378cd719c201c466f82c3078a031c1e682e700f508ce1318ce280f706f466d81e315a5013e03d8233011a022c02783cd037e0ef40dd81c1037a008c10e897912ea25c415a81fd06ae25f2119c007079a0ef417d8237056a08d41198709043a0cbc24b8684846f01ec0df81c1052a01ec02783bd03760f140de8381046e108414d8797007a02246a881c515662a4c101843a8f2f0cbc22e47278d361282210c1bf037607040de897d15a22ad401181fd01122a5a11bc00700f608dc24a8d8d009e0bec1c084af0066360c14d835d112e218407a84208ddf00e434c872706b910868268d2a870334041c083cd078a44043cb4381800e01ec11b804f077a0f149328cfb07020b241618d211a0a1dc4130842105f10e060df81bb038206f455b8ad3130607f4011808915310bee003807b046e013c1e683bd037606f417d803f007a022415a91ef01061bbc42f92650702348467d82c915322adc0fe8ad2870306ec0de88e705362b441c08a9691cf06ec6da8d2f1aa20b240e28ab690bf08dc00383bd079a01ec17d803f056a47bc04183c50f2d1bbe11b8007077a0f3403d82fb007e0ad48f78083009e0f146808d990dde1e5e25c82ec8ddf00fc6c1829b24ca34ac1648aec89cb48cc5a9438183fa2ad217dc1bf03820bec33b802285f706fc0e08023000e01ec11b8495009e0f341de81bb078a087410f8681056a1c6c041877b05d24994933925f142e288c4e48a1905f6029c68d8d2108d6205468a83811a49125635280410926125221dc427157908de03d8237043e10ec02783cd037e0ef40e0826104ae0ad42788023000a378c1de83cb007a356c1a3833115dd10ee30285f500f608dc10f850909ca013c1e681bf077a06ec1e581c10dde09941308257056a008c01e808b01120d1c211843b08ce0bec6ac8ab5152e03e4577443b9be210ec6d84727a0aa10f2377c07b046e087c2848d0d037a099468d84670dde) (ReplayFast.packedGroup 6 0x6ec0e08320869f0a44061434989b6137c6f642d78376070469b82d71a5d0c86012802d0056373c6d282d789be0b1e15980c285771a3421e41d3809e01cc03881d304fd086623d810283d337542378dce83cf1ae4170823f059e34ca0e9c3c5009e01ac1e6807105ce01bc0288073000e0a0c0f4829703ce074c6ec8dcf1b7634cc6ea8d0708de48a20e9c21903a635146a08d31232e34da0e9c1d310a244fc3a2893b055a248439c8e16855b370c6e3915d1b79079e23d81e6852f1b9c36487710e850866003846303ce147c10c829708de1c246de8d710a7a24846ac88a7227e1afa14bc2190a3e346c6bb8dc30ba237c4049846d052d08666a0846f1a6d07a6039804f00e20a0c1e2806b079a0b9c0378051001e07a410c82ad1a8211d469e42ad88c601cc00382ad08ea284423b8d751a2236fc7e78dfd004e024c161855b0272356c42886be855b346c6bb8dc30ba237fc013809308e60a5e09c8e0910a214f435f8d5e843301ac037807100a2086468d8d771a82370c2e8834e84330144038806f00d60a540de821924ce2b4c5868b1108ae2c5414b8d311a52351467d8135004e340a14bc1d309e621445db8dc6852b34f46ba8d111b7e074c013809305860b5a10cc01b000e1b9c35386c90d0a01ac037807100a21dac10c8d311a5233ec35a802700fa214489f87451276451436b8d4b0d161e446a4421980de01c42fe85f5037a074c429885120b21d1488c8d051ada42dc6de8d850d56078c0ba847d10c62a520e9c0812266074a0f4c04f00d601c4037801b000e36ec6998dd51a0e35bc6e886b5004e11d491591331bb2214c428913f0dce1b2482c8745127642dc8a28dcf1bbe452c6ed868b1f8d079e26a909483cb158c3f48db683a734040ba8cfe838b41dc66f40e79aaa14e46e740ab89b643ba052d1531801022e8618a9280930ef42fa871d0e361a8c407400b837e07043408022800f001c0458e010016121c677400b815637cc0248db30072001c231808b1c02120c70581c5001601fc0c78d96801707140e98d61009236cc0458e01000e121470984831c1602ac6f9869900720864216846319960f3c30281bf036a06ec2fe8603037a214c82c9093087e10f4117891b0a62183c299832d07b204a4005800f1a3e0a5c25980a7014a20f4190904d1a862acc0f380e70bd607946cb41e783ce07a446a41d38116380400384851c26120c70580ab1be6118c0e981c580a2014c3c64049815637cc0038463011638040e2803f009233bc6b08483090a382c7098189183e23620e2c007011638040e284851c250716003808b1c020a54677849d1c1609b40e24295815637cc346821d000e118c0458e01037e06ec0e0802d0906008c705805100de074c6bd8d6102fa01fc4299059087e45fc29883491c3d07163fa8de88157022c700847b000f001c055806b1a8502ae00380ab00de35ea055c2c71be6001c007808b1c0207140558cef0056009c6d98d1f0d5a0dc20e2c4211b8a0b1c6f9800700a2022c70085fd0bea0ab468f80931b2e078c0e2808519de0aec222885102720b3c70e86c90ef214845d9865a838b022c70082c71be60ab468f81bb037a2acc0e28d61000e003c14a8a9502f2382a222c2c71be6001c028800f091d0aee0458e01058e37cc1568d1f0126031c2108dc5000e014400783cd077a0f146eb82e705760b0c1298aed027237a492e88511f261afc222448f80f21afc0b5817d1ac20a54705442180e2001a1a7c0272266024c16bc13910a10b1e0de86a1015633bc016846d1c16001c0378d7b001e14246e28ee31b2e0af600086bb129d094e161817b06b20a8c86e823c81570194003c3bd03760f2c1298e13058e347c00380ab1be60af44a2846f19de00f401f82731ac236cc6cb8de9068e07141988ab8857b41340df81c12202008c6a1821f1b8a0f341e282bc81571e340e081bf0156008c10f8dc5079a0f140639101057b387417882cf130502ae1638d1f038206fc84d8db3006201040258cef1ac20af4257904d1a86024c0298d970302071403c80ab10c2215215ec04b1ac2010467783cd058e0ef40e081bf21360af46d98d1f04a6384c0dd83cb084611dc70582d70d52387c1a7833705b72ae457780a716490b5e0e081bf213636cc0258d61058e347c0458e01077a06ec1e5848f1c3e0d3c19b8d97038a2ae2163c2531c26022c70081bd055a37cc163803b19de11bc35042c784a6384c0458e012202387435882ad1be61a340df81bb03820cbc05d850900460d441488dc5043a350c6d9805b059e00e421042ad808e135c87742538116422c700408b855a022c68f804704a61204032879684a7022c68f82ad008e0b6c6a182531b66332c0da8cef0056014c16b85091b8a13a403e922b059638741638e1289d313a46f482ad0116347c02385091b8a33bc16d8d4300a6094c6d9802b08ea11cc5fa8e131c1635ec34f91a702f6358409f807889d30b5c677855708ea13a22abc2ad0116347c02385091b8a33bc16b82db1a86014c1298db30056332c0da807d059613a216bc2530116347c27f83cd077a0b5a284c1bf0382087c038802289d309d470942ad89fe17d430284e31be60b6c6a182531b66022c68f82ad21de0a4401d8cef08d2014c272c6990072436486344218e8e431a16dc08b1a3e13fc16d8dd7055a)) (q (ReplayFast.packedGroup 6 0x2bc8e88d03029621446fb8df90e8a1b9c34287911bf61aec48e8a8881470124007908b0092003c0278045014607940f48047004a038413182410312020442990590fe6378490b8da6848337bc6d78de502ff1a640bf42278d324822109c213153603ec55c4213820203f454940e18092003c02780a303ca084c02181e91aba03841318d5681c3003c0278045008635440238d590d32356c0128049000e064c040885310aa416484988b52496431c25782912376003c02780431ac61d6c1e683c501c20bb469382c909e61b7c63140e1838206f407082c11a9e105c1814213808607a40de86ab04c6353c0de86ab008a360c02382131bc2379434c8c2284270ef402283cb00860d1c0398331030e06cc5e241e9801e45d20f2c0a30092003c02780450086011c01281bd1b7a354c6d18699187e214c82c80a91b8212243558d8483a71b0c34d877b036b121437040af831202bc6f740a3801e4664024c073000e074c024846321aa028c50882ad001e011454340af82d605bc60e40a38092074c003846321aa07a46f884691bfe02ac2368e0908d237fc0168463079a0f140078043127e357c70b84b91a820bb402980a300f2340c4288dc310da1b444ab886f1e5a15c41a991a51aed028e0b5816f014635da024c04903ca370c02b81d31baa02bc6f8802d000e06ec0e08213001e01ac0da8d4100fa36c44298851056641643a280c322ce12bc8a342138092074c0df81c1042636c410e80450045084e22281e58092074c0578df1037a142402180451abe36c434c817f03ca379c02a8d770e9e05ac0d180811c12214c82c829883cb01240e980af1be214240228db10d3200b40dd807d09ca214c1489059087a12bc06041b5815e37c434c802d0376070403e84e510a60a4482c8931018502be003804709be43ba024c1d300e6001c0dd81c1036a0124012802d005600a42848349067e030c1bb82b3048101260da81d3000e012405781e506e202bc00383490a1236ac0238043008a34dc6f68d591b52014c5d2807d0312214c0a59093044e37e20f2c1d3009207942848047008601146e78df70eaa0b2a0f2c1d3036a01240578007037e0704109909b06ee00147018dd11b7e1a3c0f242139b7a413402b821300f90dde35292508427373c9338212815f001c1a4800f21dd01260da81d3000e0124057800f00a201ac0558dd1073e36fa057c049036a001c057837185ae36fc02b837106ee41341cfcd3d245a24821bbc00705af0f341e282d686e3001c1e683c51ba20b5e5108296815f01243468433036a074c03980af1ba20ab4022827e855b02ac00340afa09a499c057805300fa084e428913f0e8a24ec88a82ac815f34c405781e580ae2492024c1d30a12011402180710d1a06d4003837703ca35546a88d5b22ba136c6b186e71b561dc4693805309ca0a4402441e58a12074c02180450d1a0ddc03881b5000e06ec109885310a24164849874510da0f3c21f809f11b2079416b800512360dbe14880c085af001c5038daf1c22089e48d86a30522020a0f2c0710a1201143468371008601cc1e681bb078a4134176886f050a0e7c1b681e51b4a37446e9822f090604045d141e58da20794038843322ba2f647018bf1090615c44ab42138a12010c022868d06ee1b44038807d0102014c0c4818103ca36ac057915d1b0d07960298bcd1a7902be30285fd0bea180c05741b583a6079416b800f008e010c02281b504261dac1138dab05961a341bb915d221a36d46b186b302fe38ac6f5836f21ea0b0421088e511d222d442d884506060204117841502d6423a210d15d013e236471486cf17b10dde00781bd126e24ec82c9093227e10fc03e808100aa05ac1b88d4d0e9e028c52f437186e21332165c1bd1b5235643478df70d621b5c49b893b212644fc85c80810d7e37840b5874f1ae1089e3b58047008a010c00382cb1b52356469b868f00a601f4429913f212624ec11786d7066e1acc3588df91bf6089c6fb42cb8ed60114021800703760ddc85e84af01820a442108853227e424c49d891b22ba44346a886b3013e0b2a210c07d0102014c69381811a550dde0de88e920b2216c49b807d01024434029805502d61acc6948d4b06ee44ba1b8c0fd045d0b2e6da8db91b6e089e37387910d46438a109c2d70b2e074c0228da5008e373c0f280431aaa13fc0398007037a361c35581810946020442990592126158404f822f1bb60cb435187b30f221f5c6ef41b583a60b5c021800f03ca06d403e808100ae01540b58d531ada028c0c48dc0836b074c16b80450086011c00a81e5014244fc49d83710426015c0da4213a27e24ec4299059000e36ec6de82ad1aa61dac37386c9013e44346e486b30d46372c3c88684836b1a3c4299093045e246c1ec913f127621443a281b50426286488a8cc70ea60a1c165822686e336a46d28da30d1a1dac35a86d685af07940e98007037e07042848421095e137c24784b300fa214c42890590e8a0dc485e8da91b7a0874490802300d60b5a259c1bf0382014402b8023043a368a247c509088b01cc112827e884343bc0e941e583a601cc00381bb03820094016802b0052142419f86a509be435422980c308fa0acc6d781e51aa10cfe6d48d590d4e0acc11c833f05050f3e25782bb06910dc625784db09be374485e8dce8643) (q (ReplayFast.packedGroup 6 0x1a640574103800e038402490ef038206ec05d87150dc1027e04f8065091603843cb40e7811e06ac13e409f8006001c0dd807b19c2039c2318483091211f46738ceb19ca1dac34681030a120094021804519aa337404f8cf50d46042449b915d0dae33cc35986e721c61e4467c4109a0b2424c85e8051095e0dba081c47d19ca12246758ce10906339c3b5846319be1ad4869910d19a224d4035874502061b2411b84610582162411f805d19ad040e035835481cf039c001807b000e435467081bb020633ac50884db015603040078025008a0a4450384b919ba246c6798cd1112e1d54120410380f61a6c361810300921b82081c00f2111039e001883e81c3003c01d804e815f00e408140a39b4a373c01c8108813f027c19b8f0a80a300e434c90c6809306ec0e080bb00171c4405e40038016118c05780a30092001c1e683c50d861424001804f00a201bc03582e70a6a499c0da84591622039c070811f1c0611cc707411f878a0f34173804f00a20f2c0f388a7227e047c1bc8b09052a13cc6ba83591bc50a5669483591a69047e027805104de43946128aed00f213c42df84f31a7d03869338b1101ce26044c281bd15a60f141e5858707062c7458480e11142228c4538867227e047c3948295046a09bc61284f100f213cc0998d28823f18142fe85f50c0634846a38d7d004e047a14acb110d721ca4224917881cf36fc69884f31b8d000e00584630092000c02890888007002c231800721aa028c28480490d8602bc34d83cd037e06ec1e283cb038206f4001924700d607cc6918305194e008c17482c522d6157c35c89eb13920e0c5118a150dc21d2c3dd917903fe367a001c0070146142402483cd078a0b9c29a80a30a12002c231800721aa0124001924f0529000e0038003005a039c6de8ded1a6e20e46fb4295814614240579267078a0f34173800b08c6001c86a83cb036a348c1828ca71a063b8c1c1829508d234dc6b88dfb09e60d8c62442959aea05d46c741b58016118c00380490d861c9a005c00700921a6c005877b0d8606d2120c2c9201d002e14c904d01461424005805700a634c2005c3c5014614241e682e7015e07040df82990046087400582410092001c8c286c3231a0a5214cc2410092001c8c280a30a1202bc1e681bb078a0704028806f00d60b9c29a9267052a0acc13780c3095e0a64016807d10a6214482c8745128e10f442f8663047e34c46e386650eda13cc39a42999ae236f46fb8de10d72437a14ac299052a37b442f802d24590a660dd81c11b6a37dc01584e500fa0a4442980c320b2493214ac1bb03821d6c14a8291018612bc14c82e11146229c47f913f0a1a01f4279802d1a6d0a666d18dbd005649b49254295846a368c2728dbc848302bc051800700921a6c1e683c5009e0a54120850900d647d414c82e721ca46ec9338c1916220e0467d4299814602bc02782950482014400380490d360f341e2850900de01ac8fa82e70a3e01f4429826f0532341467f8cfb04a6342a14cc3cb078a0de40de82991b7a35b4698842d096e024c4c88add069a2ce214cc2c7053235c41568d28858f378469a82ad896e285a14cc3c507960e141ac825306f234dc25b8b38852b0144284806f00d60a52120d0c9009e02bc051800700920f341e282410a1201ac1738b0d1132499a120d0c908fe0122106c1bb03820acc05d40e7805600b40dd81c101ce147c6d484db058d066e03490ec831b06ec0e080bd0e2e02ea08fc09306e9042600381bb038202f405d84af05220acc6d28699020710f482a90c681cf124408140af8146001c07380af1ba611cc2368dd10432373a057c0e708c602bc0358d33014614246dd805700921b0c003818d1bb204246838093107230b2084c6c3230a373c2348c2c81cf02bc0358d33014614246dd80570092001c0738dd3091206346ec92291a0e0c8491540e7815e01ac69983c5014614241e682e71b76015c02486c3000e0424683922901cd0426057806f1ade05f41e280a30a120f3403582e71b76015c02486c3000e0c8403f88510e8a079c073d1a31bb102be05185091b76015c02486c3000e06fc0dd81c1009e008c1909185043a373c6d28699015e0ab41068dd3023e039c6b7817d00fe214c82c90932496431c257834e81cf0874039827b1ba637442fe85f50c0604240cd856701ce361c32c864d14e904266e981bf0bea06f40b08109248235540738189136d047e02480070d86013c8c28dcf015e047a106cdbb078a0f2c2af916b0912377c1c18d6f06c628da057c69b08c611a42508dd081470124003800f009e011c0518dcf015e11a42368dd11ba61b0c50540af801e013c02180a31aaa01146d280471b9e009402480af04c637348f282071ba601548b58d6e815f028c00780250092001c6dd80af1bb248ac83f40af8d8602ba103c227030e450444d41e9837a43b20f2c20d040e2e7a0a5c201174102be3b790788147003c0278049000e028c0e9917500ae1b0c0228043008e009400a800f000e1a6c18280af0296354403e84e510a6214414890590e8a492c17084af2376358a0a5c047060a015c0228025000e01f4429885120b21d14170814b053210f46d78e0f095e139414891ba8297011400386630d3208fc6da82c123450386170823f0d7638aa057c30500ae001c6ac8da91bde) (ReplayFast.packedGroup 6 0x440c82591fb084e0e6c075830d06260a3a3bbc409073610923a9c3db0d6607323a7c01f0036035a3a3c38706cd0f162d683c48c0b414419741518802050c3df813721e5051e0a887c8823f0fcc08f41438c721812004c1470012050a359c1010d651ce6189840d07ca109a274c59909d11cd6386880a8e4f04d40ca47178c4a203a38ac40b22751c4608087a106710fb63618684846f43e41f682368e131e4491b87c68ac3158443d46f386320e6c21446cf87fa1cac31c88b686e70dcc17341cd87b6184c08081cc86d30ffc1b446c18ce21eba35fc13d0c760d9c7da81ec8d770c4487346b3a0a20ce2250c61907c212840a446a7803e005405e46a188160c44830469787de105a176c00f0245066e176819b05d119b600b800f017d1996320840703d907be20381ee8cb30f8c1cb84248c9b102c8ee406d80da0baa311c24905d518163df881685bb0b7488545e18c4642622afc00f01b50dbe2af881906dd17463c890470f59170e295856d0ad2170c86a45978a5a181a1afc35f1081158e443856190ea06522afcc9d104a330a2abc28709e114f607991fa895318ec2d084a88a7718f4811453992d6205a147c28f07a114ce1f682a68a3f019c0af45098c261422286c4b505ad0b46202872b05a1142607d85b90a8d13ce36687c689e31cb41da44ef8f7a149c2cf813d0af1128644084a089d304b40ca44cd920a150a25cc09d06e907063de85270c760702127c613049d0d0e8fd8343209d12ce30983d7049f03ec0e6415382a6093a0fdc3a12005056e323815b03f512ae1f090328953149c0e044a192be201a005c00b056912660fb8067203d125e7ab8ed3059e3d7a248c2c51f11123e01d808e89131b043e34457918621da229c90510e511261899016888b168481b444182660d9a21fc6412169108611883150571105e386842a829b068c0fb40d58bda3faa031c14d00c5034e06a80d287db22b443e43cfa03e02541ba43cda48607da1e5c4ab06e90f1609b819481a7034c01143bd83ee40f40b243b59f1e100c8d44211a02608440ee439f8dbe1e0a1c0c1dd2026010c87d4377846209fa1bac1f7203e019c06d4371808e114a1b7c82d193d0b1e1f682c686d304f431d81ec86ab0fb4809428584620a1209fc05d027d094e02b8252869f06ec92942ef8bc20bba1a6c05708810d263059124867f00e4435433b88ce434a04fc697013d0cde295920a83d718ec0f5433580521afa197c3db12d902a60189244806f00dc05440ef81de0da2195c05b22cd0c863fd878e860b10bc25442fb87ba08da0a4c3e102910b5e01c924a859711b48bf42c78c4e2542159c04b234d0ab603791da8533103484842959f861f443ef87dd1f89076e1f381da82131a9c08440eb867603aa125c3e9245d09060388956846f185c92b42338c2e237492b420d8c8a173c32d41e983ba492405f41e78c2203ec1f081cc839f187428a8656838b0fc443f41c1a16207b20dac63b026a07b20c6c40f0769052630c81ce823f1c5c2154109808a0acc11c41038d460522075c0eb0655038602b9114815712648e240a580721a6421f40a383fa0814564409f866e08ba043c6a514c90126007845c804b3e8411f4003800e0f341e28003013e012403d8ce119d2021c668802519ce028c361918519ca11940558cdf05ce0b0c07080a518ad038627991a319e50296001804919c2021c66880ab19be0b0c1e283cd05ce028c04f8007037e0f2c0e081bd01c2040c10e826f004601bc22b8cd706f20292081c003013e01240518007078a021c1e680ab05ce33846688cdf058600940708ce7037a040c03784570a6a335c6008c6122a633cc09a86df04961d6c5ef4103878a0f3417381bf038213ba070cce119a2337c16183c5079a0b9c03d918519ca33a42fa8603008633542b3853918bd02ae04f8003009233a40128ce7014601ec003918519ca119428482590086337466a91e50465028e04f8003009233a40128ce719d611c4670876b010e334403d800703760704051850919be0b0c869911919ca228c26f88b501860a4418040a399d2339c675847119c201ec007804719ca128c86981c4804b021c04f8003009233a403d8007079a06ec1e284db014602ac17382ed0a120ddc0128043008a339449f8cd519ba030429c829111c102ae043809f0006012400380ab01c21dec36282592222098c03d8cd119c233cc1648ce3240e33943628ce9077a17d41e586030a121214021902719aa159c1a38cf50a720cd2070c0ab0006012404f8ce919c201ec0038ceb01c233cc3aa86b10a120ddc0218ce519aa11ac88d40e18156001c3658a248157028c0018049010e334404f8ce9000e337c02d8cdf00f633841bb82d719ca33cc05581d319d502ae346846b1249028e024800300f6001c00780aa810f01ac001804903d201ea024c0e1037e07040439261010e013c0de90ed010e013c0708007041a040c23190ef09be028c0e083cd037e0f1417380490a7613ba024c10308c6001c0708087009e02ac10690ef095e137c0e081bb01760a440518049037e02bc2468df11bda008c3b589a0810f021c081c10300ca013a081c0e1020601941974103800e03840e081bb017643bc38a820d031a02ac04f85fd0bea040c0328497011e142413e83a5074e19643d782fb1b36364c3f48d90815f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42440fb809501211c7e363905b0dce04aa081c1030dce1e9438f4c9f82de327a663c06b08b5330e88c90dd05452f36029802700f118d61058bcc8b6318d42d886508dd31ba404c84ac8a1b11a428642b1856243ea65ec45d0cf212b2128d08b001e0942471c06511c5329e2ad90a0993f00ac02a807e815302a486b8e668557015c1554c9d8056038448d82c1213d0096167805b0049326e3b0869100720a748f54c91807a01840cc808e98c747dc7108c7498c314ac2e08564839703ec0e541d187c2029c0e8422b853a08aa325c29b0c95317e62f8f231cb205bc7804c5f9df639240b68e5098bb004c8964c5b920e23ca46ec0c711b905360a6910298af102c184904898ab3d6c7c482cf1dc131367738fab059e3ef246ec8dd092d312e2068a22989310245114c4786322fa2622c3dd049d30fe20381b481df03bc1e84c3d87d21dda61dc3bf084d0bbe29380fb05de234a61bc3e321ed30c6827855d23f530b62e483610f910a161898284846f0f7411b4c29826a3b2a612c70d0961308e07c81949843184c60fc7a1207107a631683f50962105c0f44c1d87e61c3c4064c1987e633da0f4c70f03d1304e0e68f210a850ed614380cd0769302e3128c018e1e477a5ffc70f09610d2e1f1834a8d7f0c7c1c487bd0d7d0d2e192839706952ff628b865e8bfb17f432d4bf595361aaa5f8c30920a51e56206879497db19145f2c6210cb52f6614e8050979b03ec7814bb7882607da349c87b120e15022c8c6930b212eae33886790e352e96029847500f92e7e02a8b9e97431a3c36b4b9f805605ec03f422b8d26250484987010456200c19687ae95930f9c8954a9b8c8a196a0a3c14f028d1bbe25b86ee80671a4401945b58d2616d2173c61f05cd295e2fd85f30cb9200635a876b10011d36162874c94270b14070474d80ae489a019c03314ad028e0518a1315551c0e371874d0e052a2601691d4950f0d1408444f38ffe13ca532c68d08de464252fc7d10001200652f86d687db20043ff83ec94bf015c41d4a57897610f251bcc4b0f723132445c48b24011f1633887c485cf0fa4407407b8a2e14543ba80c105ce01ec8898e3680f70b9c28a80c10ef2145c445807b199e1b248808459002e42b447b87ef1c69222e28b91128b6b0a7486342e78a2a03043ba87790a2e0b9c75a8d071a121b248808459002e42b447b87ef1d650b9e28a80c10eea145c17386c92202116400b800f0c8642b44458d1d1a3623dc75f846d0b6a3aea47bc6550209222e2378477111619542e0844d1a1e3434082488b8c863ae468c8d150b6b1134227858d083b1aa450842e79116145406087750ee21de428b84ff0e962bd45ae8b5b157e129c20e86fd16ca187c82d824b076e0eec5a482f5161a07cc173441d8c2e3b1475884c303e623dc74988810b6a107417d488b8a2e453a37cc6f917321bf45b846f98df61be45b940258d6a009229cc641080a3e3c399888b0a710dce1e48372944b03ec2b0824e94470f9418b84268aaf03342ab4a218c8a21ae20681f690c304cc85a83870ac5164614e886a865716445d440f5865603d443088a29433017c04742ed80320bb24adc61907c2256a50bc3e910192856305863120ae3ab432843cd881a0f32508c61b0b824072255c4ab230e07b2506c32f230e06d2505c3e9082d138e2ac84e2940b1b0c22c49d590462b3a4e4c0cd181913c606684f09327101c0f8457b8f7215ea277c63b09dd251e1018946912b0ffc44a499187ce440a4c0c61b0419027e01a809e92db00ac002496b8c7a48d24afc61f23ad04e601c921480b3016409c48b7880222da119c3dd046522662c4889892b339cc2338e8292af007409149518c6618d43188c0a929f18cc31a8aea928f0fec0da489980de117a1b8c4df06e116be2d78898928b007400980be8b7708742dd48138c5a204a49fc3e321cd028e32480a2926311bc7eb489991322a8247fc2c511fd16ee11082b68b5f16ec2d78aa6924318b4825809503d1247635191510e3d23fe35c917891cb1a7c22845558f7a3d12051c0a3152a082c55940a381460804549454b95d6081455844e38c52138a107cad115660bec56e41e58aaa152a0a5c1e5029607945d5820b17d9079610781e4829708140a548838d4a112a1b8c6a506e116962de85a48b63220c0f645a58b4a16c45f248d991b22b62470c67b0a5d237616482c31eb11eb633d86710f59236656882f515a523561c58a9c913316cc5af4537871a2cd21efc6fd07be14da094c019001e04a244ac63b027a07c211bc0a70df608da43fd1f3067121be1c28424875b06544388873118621e41b383ad049d1d4e3d0875290db16b4313c1350ac606d2220c3ff08810cde3138336840f00b4103486b80fe2254863474f8e9e1a12433c06702c1218e05a810f03ad157e008855e90bf004400780d8908b09f413d808d0dc11afe1ff86be8f630f6c30987b090830e9c80141d98c56043c0ec46cf850e1b3a41fc3a123410f3632383cc828710040a141d9816e076241cc66d091d0f2e2fc83ca900f03f482b47f38fe610fa220c887118e11023fdc3a723011fce44388c70f7611023efc28707b221023eec3e721ed110618f83870881127624e91b88f2f0e9c214478f917a0ce23c6c011003a049a147d1fb2492049a075c4b1209e0fd43fe81bb081a) (ReplayFast.packedGroup 6 0x424c3a289370a5e4574795846b11163dfa0a0c291053a0a6c0008eab09b644f2056c0591cca00e403280ad1ef20cec2b78f84815b016473280ad1d56016c16180c708660194179823b090e12642478f8905d60b8458688a1212616d402880010522136c58780c1086a2c4c19b9128815b016c34c80591cca0a6c1ae8093112602b43a284b705c23de407ac4991f11016601580f51ee608d47c286c3028211b42348f7f1ef23cb49238f2b1dc2074c02c8eaa828308d47c280f51ee61a64015805702823aac0e98ee1248e3de41558ccf09ca3e2425784b5052246ec000423581ea3dcc34c802b00ae1ad42378c9b09b22494400800105823e2414b8f7881eb00ac02b80f51f0a1a3c11a82e122323e2477081f308c611ec4008f78846b00ac45087452126268446b85b508c63aac86a800081eb00ac02b847f01ea08d477082c320d6214c42890930e8a16d411f80010cc643549088eaa846b07cc1558f8881eb08d47bf847301ea3de211ac47f0d3e1b0c01582b311323c24795833502de214c68190931f12164c2da876f0001074e1618699046a16d4028800105220b7c26c8f852376074c7c48f7908d20aaa26cc05708de03843a289a085bf12bc26d8ccf1ef108d616180571b3e3684449889b0e8a44fc1709119047e41ac7c48f850d5e118c23684691efe3de43ba88cf08b2041447b84d90a31016601c82c306ba024c02c889281eb491c77084850156481c7328eab00560a6c07a82df1f1103d602d86b9046a03d43a591fe934300ac4ef4279934a0184862808f1efe09e40cc89a11ecd269613c8f2b047644dc7b349a1a3ca3c2235bc06505e6089411d80ab09023e14047868f124a09f40cf805d1e550aae15590dd0d6d264e3f58f6693131fd47bf49878fde3dfa4bec27312e31fd47b3496b831205f47848ccd1e55257e7b38f610852106464548dd801e116a467c099099642b245dc30b207d204e1fa8812916f1a7434d880a900b113c22884d3098e152430345d58c0e041432985d48027004c00781648af718e42bd41c187fe07020e5c6130395074630b81d08fe7040461047038d121c0a1b9c3c106e5155e17b85568f4b33cc3d244b3841212ca39ac61b18c11ba6320899289a313443744499890e444a1dec49907791c5e2d4896a8d9f0fa44af462987b21b3a2fec639116d179e1ff87f2878b0e341e2453b880a14ea0a0c0310281107e204906087e710ac1f9841e815b00c405690c6892f237424b8edd058a3b42297c05d05c23e248a28f828857268441089a8883f1c3c2dd43878a5e15421b3c5f50bf90d962938c1286b733bc7528a791d3e0a7475042f585ea107a0e0c13d03810ce60968576854318a439a42238b72289210ac67d0cee087c00a801b043a023c370827e832308540c889b6842b272c4ec8a2a803f007c09dc3a10851035e40c82a105ce290200fc9a91032007a027c67d0cee1a0c3e387af1f7e087c7d4801b00420d8c1ad8f331f6e0e9c0af401f8446013c2058409081a0fdc00d8021003e27a44fe89ed140227c44f58287063e0f6406b815f135e0e1c09d87bb042a22ec19c80f301f247ec4e142158ff2258446188cf06ca179c67a413b881a10244f8838714021fe418f83f70cfa1a0c3e387bb1bba3d8479a88cf02da085206bc3a70cfa19dc10f821d0855007e4d4804f08122624341804f081219f43e381b90c821c5c205801b003e103406b87f907ee105410f898712fa1eec1c4831f0fbe25944628821102e0d9c1b28723027623fc6264717809e102c4c1442ba30221121e8c733019a4052150c8231479088e31a804f0f320b9c1db8223101e18944118a350f4229f2111c799145e1e8438b8a7481871e7c51a87bb144d02ee3dd8a40809f30ec00a82210036088c00f80bb07d233cc1e88003009e1bd421580c2817719dc341897112fa26c41f183e70f5e005410e801f017620144d240bb81760a824d8c221044626c41e842a194660a941508f9094673abc14e8eb692eb28cc3cf8ce692e3000c82083e707c610a433b801500421a0c10e801f017625d44c3897d074e43ac4b887af0c6a03e474c8f0d05363c3a4d8c0150036007c0dd80bb009d18d64d2879f130d16ce2d98634832306444d849ad8efe197a0c8c1011359060e0c18e4482cf059c0c2818f032239220b3c1671cda060c725416782ce06047884cff99fe34040ba81811df9340667f8e4b02da394a67fc185031e05e4722400b87ca0054110821d003e0c5c00585ba93b303e44ec4cfd8f7e1d1a67dc7990671272e07d80fd139533e630f81cf0a2a1c347f54cf78c3e2a6a67ac2c5102d33ce0dd87fd07ea4102677ca791ea60a6c7ae4a79854a0a847a74a3394661e8453c4379876e0de2673c79d14551d1e18f87468a0b141471346f9972e1eec5a042a98df22bdc58086f7160502f600b800f017903be20686450932288414c81bd0ffa0fa41259061084a0aa40774ce3827a0e243de83ff205507062cf81c099c31fdc308886899bf102c186901699bb0f9c310836b2026288466682988b37166c29386511d5a150a048c645212202440fb4cd78c3e196a2b1c56303d933561f7880e939327247c74c138c26040460944a9826a12a2667c02d08d2015c9374ccd812a010c0484ccb88da4952664d01f076e07723d2c61f0c8a0fd4809836b2492)) (q (ReplayFast.packedGroup 6 0x1b0c3c090270fce3e2a03cc0291ee61b14132825904c639947aa8f67005a027c231846d08d23dfc7bc916b248e3cac770817b0546214c849873700f2409c7c5409f80523dcc1328e65005a098c7b3825f1ec209647aa80ed10a6215482c9093116a0b5c2da8051095e000414891bb1f121d6420c809f090a01e44af409f84be3d8412c8f5500523dcc1ae8eab01563c241328e651ef2027c164830281db02ac78480291ee60994732802d04c63d9c12f8f6104b23d5410f906b173e3b847959247199a3de43778eaa815700a47b982651cca00b41318f6704b23d540c38227113644fc1518ee1248e3de4234817e813f00a47b98469008604e4770407980523dcc3c0877b1ec22f64000402b84ee09c47b080591ea900a60148e650156120403c8f84805300a404f8f8522d200ac7aa826f1efe3d9c23f916f0fda3e2a015c029013e3e148b48f7f08fe493c795817d247e00a404f8f850cd63d6c02c8f6108fe45bc7c5802b01da3de40d2827506663d9a076c029013e3e143358f5b00b23d8402b847f22de3e2c01591691efe11cc03f885321261cdc0a0409f80f211f44c34079805245bc7c587eb005245bc7c580791eaa25342ad810280f3039c7b3802922de3e2c08180591ec209cc10c80290096367c6d081a90ab642bc7e78001013e03b403c42198052367c6d0914f1eb601647b082731cca11dc23a8f7f1ef206a42ad8079215e03b607684c709a61752081c7e91efd027e73280570d6a00ac014916f1f161a2c7bc875f10b101e6025855b194e42bc091833d09ae134c0ee402980523d9c03c87f11f0900d649e8f2a805300a47b080791f0a06bc0148f610326040c0238eab04523d5401a82191cca015c73380791f0a1a3c429913f212624ec04f86d7044b1d9c7bc410380f23e1408187e31f15040e08186a90d79086601482731ec100d61148f5500523d8401a82731cc900d623180791f0a08ec081805708ea3de401a8011001e011c5038eab013e224c3a2823f0582036c62a409f82063c2404f822d1f16021c00040358206367c6d08219000200d414882a51d56449c26b867123da19b48558553020a117a01ac219000201e47c28f09006a08ec08180291ec2367c6d0891b1126225c3a28943047e0b0411a8f8918aa1c0c11284af0ce2113a11ac7790d921d0c22c86730b062012114c02904ce3d820e9c7e31f0906be35a819384b63d6a081cf7f00f201363f78f84805301e47c28029009a433c7c581031eaa09b44c9404d80f200a40818f5504da064c7c2402982063d540268ee100f23e147848d9f1b42399401481d3035e118c23a8477129a42547bc8f7f0aa6131c0828cc6835f3d6c7328f85035e089411486c91f1106be7328f5b00ae3e147bc88010d1201f400088510e8a284c0708f8905821b240d742298d6a1d32112c47b06a1074e0818f5500f23e1412a813f8fe23d9a081c04d1dc201e47c28f09006a040c09f800103a624dc84988d712363aac148804709be43ea0e9c0591eb63e14368891f03a61b4417281af8dce1d2209fce6500b23d6c7c28035044a0bcc3b085b51136424c89f89370da2247c5d08c9f0d623cac7c48bf905f9040e02c8f5b00d2479a026c13f009a1204732404d827e118c0268f5500b23d6c03c8f851e1200d4029906b059a06bc429913f1d560004849893b0d4a137c1b8891b013e0a447c5810303a73e243588755174104fe026813f1ea906be03c8f85009a3d5478480350b6a226c89f80591eb641ac19a84771e560ab47bf413f80b2039a026c0c71e1201340148e6504ae04fa026c04d1cca095c0268e65018e04fe7ad82c300f23e1417988e30d920bac1368f67027e2624240893c827f3d9c7ad80791f0a3c24795837f02e20d643f58bbb1f16433c0d7404d8d5a013403c8f851e12367c6d0813f030e05bc0c48f671e563dfc12a8f5b2232229c89f8ba505263de423188050b06473a09fccc31eb604fc23e8255032725c47bf413f9986039e8a78f5a80f33c2442e8ee100f23d840558e65005219ac7ad80591eaa425c0378f2b04a6064a03cc2291e1221740e98ee10052014c13a825f1ece3d6c0738079027e08ae8b58f2a83a7074c114c2771cc9074e7bf885d1e1201cc014818904ea09ac12f8f6703663d5419881a51ef211cc23f8aa0834b3d6c7708053240e3aac03c885310a2424c3a28229045e08b41488663000208fc3e68c54832709bc7b3414184ea3d9a073c193030e3dfc8b48f08815b06647844059815a3dcc02c8e65034a3b8414f8f8902823de40558f850082120403282f3044a08ec07386b708e23dfa0d2c0591cca02b47b980ab1f0a05047bc876b09020b0c88c864b11463aac45a90d506020a74000414180b239940568f7301563e143478499092a3e2400082c50eaa0a7437181411dc2446445088a3128222d4380882d05fd050602c8e6509323e240568f73092a000437180ab1f0a1d54020848100ca0bcc112823b06a209f4073808f225219ec33881a5033e43342278f2b0a5614bc8e4822b114102b605681411ef102b60568ee100b239940e98f8903e6118c24686ef1f0a3aac35a876b23e1074e0568ee100b2399435c875b03a61bbc755803b23e23e14246827883a70164732806508c6119c8448f84828302b4770803900b2399492384991f0a3e240a0891b1126) (ReplayFast.packedGroup 6 0x1a0c3e380bb004900ee28a865c8073145432f403788560c6401ac98b006720944d4402b8f121b9c3c540298b8e447a012c02b1f0a04fc0158f8500523dcc012846f1cca119c7bc84991f1201942358f7f08c61a340d58273091e3d84755875504da3d5490880590536225c7ad88b50da2305c1a88ee0804b00ac7c2813f005200dc01a8f611ee63994016803b107600ac0148025006a3d8401c8f791ee646c47c24025804a120c0194035807e3d6c01b8e6500523dcc0168035127644fc8358ee100d20094015804509461b440284045804a120c7bf8035126e00a47b980371cca00b449d913f20d63b84849803f1eb6087c0408ccb12d63d9c755825506ba3d5201ac053000201147bf803f1eb600ac7c280291ee645747c486cb00e200ac7c280291ee600942418f79006e3994016804d00fa214c82c90b71d56367c6d0846109a204143f887e31ece3e2c02d8809006a3d52029c0451efe00fc7ad802b1f0a00a47b9915d1f121b2c01b8e65005a009424180711ef22a24474885b00a301f4026c05508c21624795404580563e140148f7322ba3e2401f8f5b006e399402280010fea3d9c026805300aa3b84795836d05f901360158f850fea3d9c01f8f5b006e39940148f73009a09547aa404d805a0a742c885b9067d01160158029006e00942cc873f094500fe0148f73006e3994016802500563e1434688011ef2120c4c34037804a122c019cf7f00560132012c02b1f0a04fc03f807900523dcc0158f850d1a00fc0128e65006e416404f80010dae24d43a28033005a0aec2578a650a62424c0228f55193601441178f6105221bf4196825b1972148c7ad86cf1939011603c80291ee600ac7c2868d007e009473280a51f1600dc82c86d7127644fc5328531005a0d04041403380523dcc01b9059013e00040198eab00fe01e401f802b1f0a0094732802d057612bc34686d7126a1d140228f610ef21fc47b3803b04b60c5418780ed015319b487e404580fe01e40148f7300563e14346803f0dae24ec89f803720b2027c00080331d5602947c580251cca00b415d84af14ca14c464d906b1eaa3b84022835121f61eb46bf851a813f02947c5807f00f200fc0158f8500523dcc0128e65005a1a3439f809f1f123aac3f88f6701521dfc7b0916110b23d5402b82551eb502a601f8b62814b00ac0e9409f80563e1404f8f5500b604fa04fc0291ee600ac7c2868d007e01e436b893b227e0094732802d006e41645328531212608bc1968083a46e0d448358ee080f300ac03c8f8480ff00fc0158f8500523dcc0128e65005a00dc82c82bb14ca14c4849868d1ef212dc8ea8eab00021fbc3f887e31efe3d9c7c5805b1eaa08bc196923711323cac02a885900f31ad4073405b8682042201fc02b1f0a08940128e65006e424c0158f8500523dcc0169059057612bc0158f850fc61da43ae87511f163d840008f890d46020c0148f7305220abc0288f548077015c0c94037806e3d8449b88a100523dcc0128e6500563e143f88f67007244343ae87670ea200047bc8f89052e00ac7c282c105b203847ad4039805606bc7c24037926e214c0148f73004a3994016802b1f0a45748358f8903e63b82012c0251eb600ac7c28261027d00d682c909305ae029402884af0a620a4448e4025804a3d541348f61006e00d4770403780523dcc0158f850d1a0cec02d8f79124a03d201ac065004a3d541348f61007e00ac7c280291ee61a340f98f89124a457402e89371e5641644458f7f006e02b4047402580563e1402c8f61004a2284139897d1ece3dfc8e18034804b019402c8f6100523dcc01c802b1f0a1a346cf8da120b2424c15d80a5123608bc257829100f224d43a2802500fe000438e8bab08be027c7bc90b71d5600ec05f80c1013247ec0ea897d020a3dfa04fc23b09320d44770805b01d901fe012802b1f0a00a47b980392126246c82c82bb0df62d8a012c02b1f0a00a47b980392126246c148905905760094000807f0dfa2d92012c74b00b23d840158f850d6a00a47b9868d0ee61dfc7c48f7901ca009475591f11dc101fe25780291ee6000425d8eab0962030203cc32d052214c4257802b1f0a1ad40148f73221a1d2c37d87a1000246fc7c5402b80fe399403c802b1eb501fe03f8f67013e09bc7aa409f80f23d6c03f8f6700b209d47b0407f80f23d6c02b80291ee600b404f80a9114e44fc1a6807f1efe05ec115409f813e3d540148f73005a01e47ad846d08d23dfc7bc916b248e09ac0558f2a815301e47ad805700523dcc016926d013e3d5403c8f5b00ae00a47b9802d02063cac8b5806f1efe422c1658f791f1604e43318691047e02a4000413980523dcc21e8037096a12dc7848001150e3aaa081c09f1eaa01e47ad805700523dcc0168359240a19a411e86b9087a0b047c48535000212d47bc826b248e02ae7b082531dc102a616080791eb609ac29a84911ec1027e03c8f5b00ae00a47b9802d013e081c78480ab10a6214482c909300a21cdc14880a91ef2491c7c5869d052200a47b982d7095e1d1403c80ed010600040198eab0cda422a076cf5b1f12315491d40a980523dcc16b84af00f23d6c02c8f6100ae00b4054850d1d56000402191bb05623e249158ee0815701e47ad805700523dcc7ce809f80f23d6c02c8f6100523dcc23184691ef2))) (q (q (ReplayFast.packedGroup 6 0x57c30c8a83141603b20afc1fd080e19040db87f9086210bc2f5815f110204cc1978a3b145a08f62048658835f06dc30b8261047a097c1f281af04ce00ec0db861704c208f412f83e5035e29cc30d864504ae196a133c03b01ca294430b81b70ff210c421789f90c8221a453588fb0a0213e427b80c7019a1c8c2628a1c835f098401d80e504b206942d485ad025a26cc51086ab035e0d8451c425f80760394507825f1411098601d822901ca2914523825f8b52096211ec617036e00ec11e825f0c8a288466b812d027206963fc8431085e18e448881a484bf029c30b81b70ff20394218842f04be18e412c85eb0b52220435582fa84bf185c0db87f9007603942168431085e29444fc864111da23d45358501097d08f630b81b70ff200ec218842f0b32095c12c8a7313f2173c32089b90bd607f411e42598ff210c421786390f72473212bc5990c2e06dc510812d04ae07163fc86390389095e01d8a730b9e0756077813990322a0a01dc03b04b2185c0db81390b9217042cc842d086210bc4cc897304ae03ec4bd854103fa240c4858881049e0ec40ea89aa84b300ec09c85c90b8216642168431132a26644b9861301f61504485888104ae25ec0fe81e7188a269c08f897e84af04e411585891441094e4f0850713ad00ee129803b09fe190c4b1899484a700ec27f8643241e00ec07289d10a02275a01dc03b12ee08ac09c85c10b3210b4218842f0c420e548ac80a101e6266430784bf18b6150201dc253121223ac4bb89950c4204e42cc864301ca10b44c784790daa00ec4d1425392ee04e42e08999045618848ac80f30272166421684310a82034c308879905ce269a11fc643007503d6216843101e9040e31f8102846b10b4218842f0c2a08d211ec88105f508ee1b182d48273190c5f28139135508ae114898c8273190c114813919ae206452441398ff2190c115813901ca10b4218842f132a263c4bb89970a02335c0db863d134e02bc47688fb11ea13dc25e84bf0e661bd437e80a1130a2fc44bf42358dee215a116c1b713ad045608a89e30c2e298a115c643044d08a641289aa838b10c40e242278c3a196a112c5071345088654185ab14a5087e023892c843b116422d8671001e113a10cc44f0e690856226844b001e47ba103c0af246107b633984ac83ab190446941d38c7a29aa0d7c353035d064e22588830d52202a032c065011d039e46e844c81cb03940c9883301cd039632f80e70b3217342e980e5085a10c44cc89730c2603ec34984b281cb03944bd801512ed06be3e487bf0049039e4d5898d035e068c07341c5815e243c2bb41af81ca25ea0d5c61f0cb9068e1f4861f081a288432284250cb6068c2e380ee81cb03944d541a588621ee42be40e59042039432f81938a2e268a0c8c82114d905fe28784be828318ec0dc8431085e1684670814082cb10c43df857c82bf06e4218842f0bd622340f640298a2e00a20a0c90f01ad04fe30e90708273182432d41158c3218544e94103885e13dc4d187291355039e40c89a681cb174c072897281c3184407040e58b9a171c2cc80e7120a039431d80d7122e22344a38103022a04e42168a4b05ce1e64069850901e6223c4f341398c76035c48b888d128e04d448281b9086210bc3fc866510d207f4307898d104204ae21682e70f32034c079888f13a6282c4f041158b9a2662081c5c70b9a039c48280e50c76040c53d881914fd040e0dc8431085e33844d340e58b3210b42188a7301ca2a0c07ac79d0c2214fa072c0e50c1e184c52e89dd07ea03d4523841710662a02073c5cd0b8e166448780e70bba035c539860f0c22297454180f5148e209454240f594162a14076c8211501039e2e685c701ce18fc31d8a6a81cf243c2cc81b9086210bc06b8a7301c22a0c072890311a61fe454240e58b3210b4218854101e603ec8fd89dc81c310b4218842f0fee1e74466891881af10c409a857681a715142ef854681870dbc41a836f1056208c65140bb865e115c3a340af885e10c443440ad8bbe17743dc857481571c1c01940a587160e341c48bc2813f1354441409187ea2482041c08301222e8c0808bce812303e407e8bfa81072fcc5e280fb18e5002e0058ccc8103002c38f407f8016024203ec00b19b901e600583cc80c7002c1f6405d8016018a02dc00b01a50166005924280a7002c91c404f8016045201fc00b038900de00587a8806b002c095403380161a12011c00b0045008602e9176803f1ccc1da401b83c62a5200ac645241d002e0058035006e19dc341801f07e601641d3839b07421ebc3ee88a9002a006c010815f0d0619dc01b86810cfa1d3c3d7821f130618d4027803f006626f440c89c0806726a40998032807f3b341618f30806720644fe401581ae290a005c00b006a00dc00f83e50b761bd402980a107e619f43418be908520e8401f87c7004a005406184a0802b20644f2400b806e00cc00583f3003e262a005c033006e19dc00a822100360084341821d1316007c02983e500160a4415b86a709c212bc26f805b074e0e6c1d0821502421ebc23180790ad615b42e185cd0bee059443580a280f319dc34187af002a0084090821d032225d478680af1e29016e019898b00b300dc2144053806e088410e91af003d01461f787b2809b0a1c16840458f76009201fca8f0cfa) (ReplayFast.packedGroup 6 0xfa412580ef0dea2b8c203864110422e345058b6d01c22b1c1ee80a705f621dc43e901b12c222b40f780ed050e0a9c17982c917d2039440b40e1972220845c68819171e04e40778ae307d22b240708b79162a1024399842705e60ed20a0c72d019a3e3c812850482732e44095c8231715045631985030207129c7c780cd0e663032080c4412169038659f80e1172103be322840d07d203bc0a68cd681eb187428a91b681db1a8458a40e58f762cfa070c7c90089035e354844a816f03e41c8903a816702cc05b8022815f1a7434d8812815b191c3ca840d209647ec00581f68077013c8434039807600e44ce403b904626aa01cc9ab045600e421684310ff200ec31c80ad036e184c08a890301c202bc2ce81c501ae150429f812d0f7e03cc0808799144227cc1a589ee815f18e43fc80af121e08ac01c80e513ea288409681c502ca168451c814f1365038601d86390ff200e40568613036e02bc442811510ee08ac07281e1080e051c07086ab13660da40e68a39109628a2070c0ad007600e430981b70b3a0962056c977045601f44bd822b01c218748ac80f3015a00ec01c80e5085a10c40dc8115120615042ce898e81c302b401d863901c208ac01c80e501da03d40818a4d13a61674310807d02be27dc0a089b4820702b401d8639045600e4072842d0862040c0dc812b11de23cc48689070272188403e915913ea03cc2ce8540827308ac01c80e5086227444e2859d06722882095c0e1045610b421784bd097e1bdc37e80a1072a27844e38c4b1389040e056803b0c721fe4070822b085a10bc08a823511de12f425f86f50dfa02841ca89e1138e0f9418b85a3144503d6115842d085e298c4f1839500fa02844ff84bf0372045447740ed807618e43fc80e1045600e429880e5085a10c4217861f04961bd444180ed0b3216745fa8a4d1b16215a076c22b05ce1e6412586f50c7200e42168431085e14fc4818909121a045447a8577037212f40968a2113ed02b601d80ed007218443078639045610bc056874b01ea040c4e98a6300fa2b2409589f71436240c066873311f213f2081c22b007218440568a0b134d03d65378a0b14b102b60c8803b0c720384115842f015a240c47c84f909ee031c3948299020627ea056c03b01da00e4308860f0c720384115842f015a244c42484f70e5204ac54540ed8072184430780e50b32167432f8a5313a23e1c52640ad815a00ee3fc80e1045600e401d842d01ea2774076862100fa45641f389f901e604e4307861114ba2a0c7c3841705ce29ac32f81030f32166447d890501a504e601d822b00fa27e40dc862122b203cc1ca80a101c200e42168431085e02bc48c88ed11f6241c47a8541097e166452e865f0a2a040c53540f58ff203841158039007610bc0db861301ea02bc47d8a6b09f213dc06387230e521ccc5408a1d081644ac188906c81eb00ec0e940e18072038430889a701c200e4309860f0456039407a89d104a6282c4e940f584560b9c3cc83e909fe0384304865f0b3226ac01c860f00760394216915901e6034c481890d01ea02b452e40f5882e263c112899681c313fc01d80e50cbe16640708a5114aa03d432e8645034a27d207ac0e50c3e206452940e189fe197c2cc822b007204e432e862f0c8a03d45388a030a0e14040dc8a8d14ce282c0708a9081eb13fc09c865d0c8a18bc32f8599007214c401d80e501ea17640af81af036e09620d7c9c5034b06e412c415f845600e4216843122b20f9c07983610a82240c48681150aea06e43df89f281eb1fe41158039007610c42178a6b13f2141c28081b91502297448c8a0b120e03d454141398076187c0d281390c3a13fc32f8599034a18840af8258834b18744cb850114cd057e0db89d30a0208b208ac431085e1fe431c88d2807300e44d540d78862081a01cc0390076266a01cc22b02be0e540508115007203b4072842d0862035c52787b90b5215d44878819104223c453d8a770496309437a8a5b14d2140426040d79032076c01d80e5034a27fc4df82210f72208420380d71516211c564896714de287c3998816834b0e54618865f1f0e197c072803b0a3a35fc336845a82bf045401c822b01da00ec072843113b627444ee89c50b521ee42ba89171032232c4f183e911be27346718777139d045601c822b007601f44ed8819130203bc4f140ed807618e432089dd00fa27e201cc22b01da00e43dc8639035e070c0db8431036a16a412c8575108e259c0af811513ee101c40b882114c21a8450d873314b1057e0768819034a057a0dac0e5103206bc5268a53034b03b401c87b90c7200ec0728431141606948f087c9004a1aac2d48575122e232c4108a7713f628fc46f8ce3146106960d285a90b5a26ca0d2c7b90c7210c42ba8917111a20844fd89bb080e051a0afc0390f7218e4072843114a629ec4ff85a9080e15d448b8821111a2a2c28a865f0b9e26fc0a3c1fd036903b601c87b9035e06dc01d8a21025a069430c80ed028e03bc4d341478c321034510842d028e00940e481c70b9e067453d8a5b1d363c5c26f824a81db182414c80c70c8a0394218842f21e2335c27f8a530e2e29ba01cc1af00762974539861d007227e4106803b035e2974539803b0452291c01c81d513f100e601d80ed104200e454040ed807608a452385cf1372)) (q (ReplayFast.packedGroup 6 0x11b473e4221998e082e364914f05d5081641988211795080654980a7152d07ee5568829155d07ae17e8bbe822b0454197414b82960cba0c5c5df109d00de01b8200829703e41c88560806f20d401b413991b60f541fc82f4806f00dc149411581f2158207ec1370f7e1112075c8c9088903163998150806f0a14062803701d6239a01bc037040a09f201bc11512a203144118139066e045411085bd050a031401b8c6f11be09ac64b904f0f3214f40c540378c1a0e4401b8c9701fa0d342298340806f413c25887050c1a00dc13581350ca216c449384032036314c0f580c7067504e608a82850296237c07083f504fa2e240e081388297045414283f501c209f459986bf0273311c5a340c5818a082c4ea40c5822a031441180e10b4e0454142864905a2030409c88df0bae345c6898acf0b4e18c4306830110ee21ec43c8907125219441778b8882732b3c2d386310c1a0cc443c892904f21942062c0c5050a1c3c25881390416312c12c4139822a04e41428c190c4a30743cc870f0962052c4118bf7192e03ec13582cc829704541428c190c4a169460e87990e1e12c441181fb16662e241b28ace8273088418b8138818b0a1460c86250e1e12c408a86490b4a175c16c833302960cdc09a8f2718ba03144118bf70b66325a199cc190c4a045432485d70b4a208c13e870f09620ccc08a81351892058c79340ed826e03b21aec137026a2b5a1acc39116410d363d0880686972bcc17d8abc86030bec18081cb11be31021a4c1370f7a15e21a0c5a7040a1c9a19fd24921fe47ea19ec7bd18050a36138828d09590cee187873d0c4504564738293022a0c44205906105090ce655980a715a10a3614682e8866f208c41a8c048667082c1028bee86630cbc17d8c2685af0e5c16b4267894a095e3cf83de822b0454473828504ce02b412b4267822a208c2a54115822a1834100c82316e904564118b75104609e44738823050a04541988acf11ce02b44a782010ca2249c80d82668663029c17d887d10f621e447a890712522ac410086510bca178c26186f523be285c3128799171203ec1a44115822a2c12180c14905f6310a17fc133071a158a17ec14117c50bde17d80a70a650b965ea843517cd0b861c88c2285bf24bc55b42d1959e029c582418b8c620b420b3c167031502de1ed80b6809b0bdc02642cb88020b2a16cc11501c10b5e184893e85ab0e8439042d18c16166a166c5a714290b2e09b8cfc858b07f450641a5887210dc0d242af96fa2c443958b80828f1ccc5874041808209fa08ac8e71152239c08a814718160a12152cb1d15d603345c042018b7a2ac20a3c8e7022a0c5c1528ff911ce0a941f28115062e40441008285028e208c5c48b33159e07545a342a591ce07ec08a88e707ca080414281470e1e307416282a501a21d24157426784ce2c7215bc2951ff90a4e411829284cf2e047c78aea822b239c1f283130596080415b8115023e099a149c831173504561498953059a209c5be811516e10b365cd8b8115d605045ba40af815e1b82165d0f701b909b6136866105690b1682d880d0c4a48da161c5ed0e810aee33a904680cb14ac0328041007a159a0bdc17b1c8d01e62af840d0c8e06f40fb8079013a16020c5c7b51c8e39640c58e5e856f1e5447342b1817a123a015c78900561d22157c315073d0ab623b846b1ce10aae037914c854b19242ed82a4854f06fc2cb42a5824a16bc781821384262b1455380f916510a8e5858f8f16990a7e46a8a9e853b0e4c29b429787e2404a138c6ed04c3027425640a584e202941304271814a09c2118c231062a0faa138c393071e2f02130cbc7072231a20accc9518da1e7463540b58bde47e2058c7c30f823f5202cc0b1016a016200ec01d0a5a154202dc6470826407c0fb815900b50806130827104fa08044ea427d90462baa138c26104e20a5c14e883104f90a760a3854b103a2abc1028ae8852f2104138429390622b9a142c82310562e7213ecae7040a2ab213ccb750a062e02138c835105620c45ab8bff16a909ae2818b4c84cf099c5ce882f1735099e40e88271731098639c88e684bf193c8a6425990462fda12bc9d50416094e4118ab08493092413f42358032003c093422da09e46fc258422b833a44c2114cf870cbd089620987a48443208c64c420d881e4652103ccc10f76321a0eac31f07121d4a0e9c6750e3107261db83ce838f10d425f41c5802a174c28e41b787e2218a0d2c191034906d663387bb146d06be1c68f3680731ffc851400d807200320d2c0390cdd064601c884282cb00e441e415f990632d20a6d1ed215e40b2095c619065d03b61fe874681cb0e8414240e1972203840af812b01de0392070c14d0272038418b8b8d10422e42070cafd02be0fa40708ae302720bcc1b08b3f172220843dd8b8d0d422c545bc8287019a14ea070cb9101da2b8c0708aa904062d4418c8139827205365a88825172104e621483a7027205345c7816508520d0c595906108122cfc18f840b162a2e4403e8ae3080e06e43fc8aa902661eec3a38821118a2e343ef814715f9059609c80e1158e057c077842915c607f41d38aa882bf2e3c0a6c8191721051e3168c00828318fc0a040e182722e4440c8b8f01c235fc076c821171903865c88afd01c203964128b5081c32e4440c8b8f0272) (q (ReplayFast.packedGroup 6 0x20945a9404d806e2e5c2028639208a2e0c8fd80f316f61ccc3dc87a1102e25944b38969120a211c457903907f6183c0968b6f22ae02e450580c715fe01345c9433d904a2baa0ecc1d9105a10e40ed845315c2076421c81db08a615c41f383610f920cb4401872101ba1e8c21e833d1ded114e21c83e706c2076c0ec85710f920cb440187210762114c5c48b1316ee0f4459e445381ba1e8c21e8ef687631ee41d8443d90320a9221cc1d910322d6221bc03710322e5a200c81916390cde40c882917350a164148b5483b30a1420081d8850b0a1421881d8850b10dc19b81d9184a35fc822904b23f612c405080f30dea20945ba8b05171248743078284886f00dc4a481d8886320945ce442f90662e62200c82516390cde0ec8217904a20cc5cd41d9842e1fec0ec4253806e2e52116c037162d04f609e87bf1d9d076610b832d04a608b42008b1b065a076410b8253045a10041f3836115d20cdc1919015168910060ed857105ce08a42e9923708b10cde3958733197d094e0ec821704a60f9c5748b99163606e41b08b450c522104581425390820202116c21703b20f9c01b8b1715ca0d845a083d116f5085e0ec8217045a30945ab422d81720be418d80dd15b2037c5858b4d07fa3b9210bc1d916ae411456c8407037218e45a78b0b16960cdc5a641d9842e2d645ce862b22b2041c0ec80b907ce282c14982e723c208a4200892307ee10a41798b81160a2bac58e8b9b045a2d1a10bcb9d006e2d641f3836103b6070c827842f0e9620dc4b78891065a1c2401b816b042e094a217c4b1209e076c1968841237d0a4e01b8b96850b22ac4838c1e84a70ec40124201970a08045a140378526239c3fd828504a6282c01b432386462c6a0c5c391031510b63dc87bd1901017602e81f4885717a427b43498b5a0d220beccff02f9100e31f89c887f718e481742ad8b320ab20dfc3fb080500de0b58036803b06fc00e441787762272201c4070806314a168c2d116e910061d3842484af129c12b43fd855e1ccc3948b1883d70c7c1c481ea867b1ee419e43f38efe12c2036c06700d90fc6123828086970d2c5a543ef8ed6192a1f6c3dd144905ee868886682e305c40bd43eba26a090a1efc34323010f5609e8554864703345bf43218f3614a43db832306410f3633d86c0876b157c50c43b18f7a2d1a0dac7c9004a28dc3de81b4873f07f4095438f863e0ff43ef84ec8717100c7784371855a0dc21bfc3b923050ab61bf82ad04b10dfe232847108e639d21bccf7d1cc60624782417d9e063be40be8e4686e3256473d436f8096113a0b0c06f02c103f607e8667028500ce363803286d3003c09043058a4e2444277400d860a003207ec63901f90d9620387b9095108ce1c9823283f70f6414381fa86030a1c3dc853a85eb082c22e413787720de2075c63905961efc09b80ea82071904081418b81f206540c5811484d7101c09e87bf21e6050a0c5c18b10e1040685a810110c222143e9826a85cb04cc1c6822284d722f405b41eb8fe621340f5422d819a1cb444a88b1222d08062778811112907ee39985fc827304e47c741eb87b61c420bfc3db0f621e8435940d38f623c843f940818c5a40c4822822c805307ac555826b0052034c0408ab1060201e614c86430ffa1a8430f807881a702041b281fa80532a8c0148ab101020d043218301154a1a846bf824b035603741938a99018208043b887331d2900a604083410dba190c310839515922f94014865d01421664355814d09fe05fc06941c7808635fc12582e7128a1dfc491842882ff2a545538aa5064e2a6431f84a7220a071a069c0dd111e03cc1ca80a10c4206ec17a8be317ce0a9417281b90c7e129c0e3860f1a7234ec0bf88f30a4a241c30380d309a21e741258bea86cb190c0d5820519ad0d3632e82058b8e1472040caa31562206404080ef155d02061a68341040a186c55786a107d235fc55880dd018208040708aa5064e2a643dc87331d2e020474a434d956220641a08205155e0e546bf8c310cda197c28b845a840b2a8c1028819156108161a08ab1155e1a840778205154e038454a8aa5153206e42038337894e1ccc19b43419562208455643378c1e1fe43dc852711a2205a102c6390c7a2f720e3c60f094e14040e341eb83d62aac1028d7f06630c04558420584d62aac0f5820515621a8418042f790322f82102caa315620cc4102407980f2335a102c20506020c6454a840d20c1081654b8301066e092c37a8a99050e101c3208a93153a0bec1ee87bb10ee0bdc80d8961040a07ba19bc30106670fa4623433180fa2a541ca894515620cc454c8aa5153a1eec29c4331872a223c02183e70812464c2138397024e0bf4180c819155d0bf62588c3113590bd603e8bb085df186c2b442d98dea1a52166c3bb05160842135c26b153d09f642f8a1884b7209412d42798f4e014a135c82515610886110845884b720b45f54237894e033427c42058592205a0f5caab03f6081455682371152187c3fe81eb0c8a0a6407780790cb507ae0f58278846f2ab413c826b0c3e0fa412582e70d461c6c37386eb04b620845df8ba7046e2ee213cc82117b509ae1f4871484b701f412d81eb177a2ebc5eb8557176907ae0f58821176107ae41081ea84b7102c21384250702096c1784205840a2ab212ccfd91fde) (ReplayFast.packedGroup 6 0x49a01ac035019700dc5aa4035806a038400680cb0b5a0e445cd840702d60784068886d187a07f45a187c902c62b2c61883d481a303cc07c91fb1595032e5cd83e9170a03ac3bb8b42806b091c321803503fa032a01ac2470c8600d4065cacb17ca06ac7c38204806b00341238b9b0bce2d0c114840907220f6c12382e70c3e0fa419685310ea6088c0689237063a04b401a839b06f900361238b2f17361904203800d006e2d540658b43045a2e6417387ab01ee2e1456581c101c203fc55680fb033903fe32185c919ad03de123800d01962d0c01b8b5505ce2cbc3d58b8503820384321861f1736101c3209031111e2f9455680f30389032e01b8b55047a2cba01bc8251735003659781e1048e003420a8203043d00365cd824716aa003417380c8801b2d54123800d0c862e6c40c8b990c3e335c0d585c9155a07f45658f87006d032640c8b98801b2e6c07087b90f32101c3208b2f03c208f45a191490f9208b45cc87ab170a08041fd890f108e245448289670642205c0068aad02c607f41c68acb06863cda006c59f0a4e2cbc11e8b43173619043fc81b9048e267c8fe91dd1596102c3098b1920720c1429f83d10192032c398872f01fe03dc0d2800c845b20645cd42298dba2e1210fd0cb23fa2ab20fdc61f19a9061e1e88b7c830720cc7a5415187ae08245124143861a050c4108b1c82870c3418c8b1881fb317c07e81831c9d03f60c38efb1df103b68608d4f19b605bc6b440ad87ce18b4407888f06d6010c4a2828f1246008c32d864301c101361f3804d0e2a08b2026c04d01da087c03e822501fa0c6405640fd84b20e240dc829304d61fe41c7813308520e9c0ec40ed886e094c3168c01015b091c410829280fb01f407680ad056d03b603e80e1004607640a882ad01c201f41618259045a07ec3df8733028603f44b38229118e0b1c076804c858701f41494151881a0f9c3ee842506220ab4070802300fa0e140ec825903f60a4c123872901fa0544114831f058e013215bc2931032094a156c3e70eed0a5634f86a50f150a2e19a86ff24b50a162648580849b0c9420483970f8609341bd40378c860d32014c037005109ae01b86f884b300dc5a04247806e2e4a115c0370a2108a601b8b82844b00dc572421f806e2bfa0fdc03716f5076601b8aaa839700dc65b41c9806e2d820e2c59905fd06d62e686e4810320645ab4039810200e20d4c93d1e49069e31b881712ce25a44238849085615d209fc5c70c8604fa0cec5b905fd01fe3229091069e01fa0acc1fd03950446310835481ab1c3415082c3043e0352087c10f0221044e31080231d1e0382088c2b7052a3f2c3f0900c821f1e643ea82951ffe1fb47e64109813202fa083c4d723d902ce1b882ad016609642348fde816711d449840a9806e2c5c5cb8ae50a722dea011c023002a1934054802323fa030a054c111004700540ac80a9021e2b2401180b3103220a463d40b398f2208463e40a98152008c59040a9804602a202ec72904d5008e00a805d004502be3f18ffe807f174c5fe402382b218842b88023007e044c2e7906f243e260432f865b0bee159c88e84d70d52011c3368945089e05a424981ac807f00fc042c085103206d2042cb59105a2e7201fc159007e008c00a8803044a47ec8278d7f01e61e64042882515b22cd40d483d915e502165ac83d3033a06a45a3403f82b20054040803f007102064168284807f412c82784b1246e04248fd8107209e412c01f8081045202cc2e98fa3204e069c1f8403fa09e12c435191fb020e492401f8307010a091c422827f124602bc242865e8047008c40c882d16b1008e00a81590046054e0a981b5904a2d5a0a9c431194500e601c8821104a328201ccca310663312011c40f0c4206ec1fa904523f6492482784b1020e1a8c3d9832900720a2414582cd004608a47d1815283530c7c1c4887f19c5043e4478107021e102c0ed8ac904960b9c8c988a9237e248c114419d973a08945754159802a25e402ec3e72085014e31681bb209e12c491b84d100a5005602e91fd002a2c1c02e91fd002a056440c8b3282b3056402e807d23fa00545988ad51666478458f83d1164d056602e91fd002a2c84054c8251665017600a8437006e01340888b94809b00dc5964015802a05640e281d900fa06dc0898c65104a313a00ac05d009a1e8c2988159038a18840ec807d029e1914401832d0ae21c840da81b706362fb400a819d035244c40fb83b70702145417c80a908363eda0acc22b0ae2076402681c5029e01f402e8803065a1f2421681c9036e044c3908159192e31fc6178c931c5e07ea0e4c1d9038a053c03e8571009a10b43e4805d0c421914401832d0a621e8c39081b706363efc0e482f8885f44c40fb83b707010c6e310807d0c8a0c6c0e4cbed033a44c40fb83b7002a14541c041b78c42191481681c9202501760ec81c50c8a00fc0db801700d60172115c82d00990716026880303b2030c1d389908153314c4108c5080a71e4c029404d806e07640268b1700fa2c744128b0a809b076402686450c4202a40e2843107ea47ec6128d7f19ae0e0411541c5815201340ec81c5002a3e1c21741c5809a07640e28bec81530764026807d0c8a2d5c8fd904b16b220845f6801509622d540ce8f870e1e02a40fa404d806e07645ca8b97009a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b40a0c1e716bd04b605891e3002a2afc5e98caf049e03ec62283af075630e40968b37033a18fc655412d85ae316427382f3062e32e42788caa824308f4090815e8163072409680b100f22b6a058c1c9025a0b9c3cc887b120e21dc80d91e3002a2afc05888df032a2f54658822901f6184c2a185e3216a05020cac12d016221dc80d91e3104208f459b843f0052282c5e840b1825a0fa405888772036478c5e28c77087e2cdc4108c47165d050611e8b36825b2d9c09681cb016221dc80d881918ea301c11e8140825b072c43d8875039219140ca865d0cbe186c0964195839202c40e5887b10ea073409686dd16ce057c11e881918e904b62cc81c9144204b48f18015157e17640ae858b166e00941c687bb032a03ec65841cd839221dc0588a21025a1914486865b0c3607345b3815f01c20fec11e8c72839b0724322865b0c360a640e6924706a207563d680ae839b07240ae86450cb6186c11385d1039a312c28e41cd802a108c0608ea30fca3aa20e5d1e3154102c6058826a82ef208401b41218dba0722058ceed0242072419691e3002a05dc041812501621c840c1cc631e0d02c619681c904960b9c38592370f660ca40e4824b0e161c14204914f016211720bbc1210666072430d8015157e21ec43a88772036478c5e980f9072205dc3228a2109d2196a0bbccbb180e478c5e981c9187e0732090c183166e0c7c00a8abf07b60cb443d88bf0392478c1c481d50242020c0bb8cae8243060c59b81c9065a21ec45f887510ee230c8f18015157e186c0e5802901f202dc1e2879905ce32cc32185c10e6a284411182190d3e048433980af09e600720e5ca0b0a2a03d47cc8c0719c632ca0c1cb37039221ec45f88771186478c00a8abf03aa1e7c05b8029179e145407a8f99175a338c070401f96ce072c49c4015803e0f9c0c1836103b62f5480c801f03b62f5400a8a0b10422f420edc1db1dda2d9c00f81830812072444780f300fa1aac1f3840705260384437886c85272d9c0e480150c56190c11f8045104232e20edc01f00fa2b6a0c1c015003e072403e86ab02be190c0228183201230220c1c015003e072403e86ab02be190c02282270b8217242cc8b37111e03cc1ff818319762f54658879d0c220e3409982ff032a178c266887283072cdc1ff8015003e072403e86ab02be190c02282270b92166444780f30c820bfc80c40459f0e06aa00fd20d002a060c6458c25191d005600a86ab00fa486a00ad20d16920f9c135912b161a072413583e72256011400a801f16cd005631083f305fa197c81080e1002a176200fc07d04d6011418b8adb05e62d7400f8c14808b01f456d829307ce07242138409166e18845b381db008a1b740af41db83b6206465441db83b6129c1e8873308064274070429384d60f9c8958b0c84d746b45b14045a09e0fd4213842908120d0c59b87090089072e41091aa828310fc59b40af82821f943e780ae8283050480687d91ff905063eb87ef2009032660d8d7f165d003676481cb039203240f086ab15ea22a46bf8b0d001a05045ae41db903232aa0e5c1c9019220944108c8f185635fc64540c9839220645b28825095e078435581cb110a03240148b4923c203fc0af40c983c21aac61f80c88397072425781e10d5621e417d8abf1032072c0ed888f05ce157436e8e2502be0bf420f41db904a2d220e5c1cb080e078435582c718ea2094646888f03b603cc014839110da073636e8cb2838331c40e68ca4810703cc447808282ef33ec173417188b219ec33c817082e70ce456e417188b6005c00c838681fb05cc01440ef98be03f40bb817081d717e432d40798c8a06f430f87fd144203bc67b824b00f219740e084c901d5082610182091565094e227841d0899057e3e4802502be1ee43de8c84809b25e4149804d1032094c1f48821188e00da026c8211032013202fc621205a404c247805f03f107662e481ac809b013401b89790ff60762112c3a3230101364bc804d04a502a630280b6809b00dc02683e9044a1034051c319084d01360b5803703c225e412980a901460f7c02640a98d42078413580a885bb02742a642c39f1e03e44ad42b787920b720a1c1430851082e10591bc855b420c22e428f904220a4608428582ea393212cc1250a9a1e12123c6750f8908b63fe80388433088c10c42298b7232c2111c7350096284210fc0a715f508161d0834684032b3440c8ace838b00dc419882116b1070632a8580836b1c84092821321b63c4a055c713015502c6037838301622ea20d2c48b225106267948e6302de3c120bec1b5212905ce67f817d02e605bc0c48f2682e7397c0b98e4e83470334606838a830f17c48cf4127872221b207bc0f903fa12aa075c6450356068c28e4037806e2e6c123800d15ce08b45cc857101de20945aa403781c2091c1168b990c3e1ff40068ae70c8a06f401b8b551442068c8ef81ab19ae0a1428e40cb8196091c1168b990c3e003454d8ae68197091c0068ae7045a2e642e080ef0195032636e80e0801b091c01a8aad019203ac00680e101960fa407b8715163103de0658b9b006a2ab48f081871685003601a8aad048e190c2e4865b001a091c30d80cb006a2ab407f8b99170a18745b887cb10822c02064cacb00462e6c07080ff019100d601a80eb845a2e62068c52b0a5a) (ReplayFast.packedGroup 6 0x2f32183c2fd1d0a39dc1498e8885fb0bf47f082271fc90bf614c829d1ff50bee135824d1fc10a160b390af0165081e17d8206831319cc22384ac82db0624142818102da3952142c2851dfd09e613c8e5c856b398417e8e5e816b01342e48157073202d40d841d5a112075422e42898c42013212ac0290682282c198419b8612102c14483e518ae066c12a82b4860b145c026425b84b62f22180d2470eea0baa17fc0bb010639ca17ec2931cb50be63d6810e8047008c070409981320be213ccf7505323da20f3c27903cd0bee3de87b919110be626584ac81b70254876805b01b50bde28a804c85e7190c2f042cb8ce246f2162c5d300990a3606e80db00ce28820d3c00f08a105e63f88fd2824f07f409340d381a63d140ba8e8681a700940c781791cad0206574881915d500fe01f804d16b2020406982f71032069c5ab40d3810a013401f808101a62a7c2e781a799f20712069c081034e2af4026864301c22d643dc864515b218bc09a85ad03fa062c46f8b20810300fc02685f90142071428a8081169e021438682a109c6197a040c1c5007e013432180e116b20bcc54f8023157a20640698b570d2e2c8201fc03f0102071201fc1c51696069c55e8617009a190c0708b590f722d34253864515b21fe40dc862f007e2d3c293859f239900fe042804d034e2af430b828d153e173c32180e116b21ee46bf8af3014e00fc114832b1d850a36026864515b22d64203864301c20b1459081a991be02120d3cb591032412c5ab40819696013432180e1169a191456c81a7169e020432985cf0b9a2a7c1468135035207f455e8c310109069e026864301c20bcc54f8085004635fc0604081809a190c0708b590f72191456c8407169a17b40408023153e04d42d682af09fe0b1c590857b034e206448b87230e662d5c4658b0b05fa0b2c0ff819b081e2cd2040c04d16b203046bf808085ef2d3c02685990c8603842938b590ff2191456c81b9169a18bc3dc82f3153e008c55e8613103215d45ab890f120a21a43f984a716422d2c34b81c485e7013432180e116b21ee4293864515b2101c3fc81b9169a18bc09a84a903fa20842228abd006e243c48b8847111a259c3748817010a13d461288690c1e2d2a019c79100650b9601f804c85c33a3c05ac64f01690b5e40c8ae8859b03fc39041c183822b82157c65f0099067e0cf82ad809a0a7e05a8e8e81d717c4075422b832a00da03bc4630455003603b800c853b11b4006429988de0032149c46b00190a36280800c84d711a4006424f88ce003203ac07500190936239800c847f16ac00642298b520032113c4770019088e23a800c841311c400641db8c76076a0d1c63f034508160fe82e480ff046c03f41ff85120b320fdc3e30409079e0fd804c838f282c0e341db83720c120e7c09d0519073600c836883970c8c57441c988ca003208ac63f01ed0406927914c817716dc00640a983fa03e41ff81330152177408040a9872202a408a87d30175014682d80511015070656281ff169d065e56781ff16b105ae0cb8036806b05ac01a40ad9e7a00342348e56806b02b405c83e72256208401a40ad81c21efc05c807d06a6058c09e81350c421f2441088190b5a0e3401b83231e8a3cdc60c8c25068630c4056413d80fa0d4c0b180e1017204d409e81c101c201f401b8ac901ba1f241d88ece838322544438847111221241a9863b039207043a583e70e2a065a0e4c63b026a13fc32f8b810a0e00342e683b1088a2e220e0cb8109f617a41a4413d9042038403e835302c61f2409e80371592037205ccab110422ac405c802900fa188454a8037159208fc54c8aa507a2038205ccab1104202e40e08be2817300dc54e80290c4208fc070807d15920c9c05c83e70812109c1798a9715620c0454c41c180522f7c50582f680e31b44038864308c106b61c98358833b082456c81fd1579065e1fe82af0e5a2c720b3c1b302ce00a207ec1ad01f9065636a800c830748dc22e415f8b5a0e4c0cb40b38166128c006415b8a1600320acc61f00990056258801481ef0ffc09980f6829316b417041418826420c156822106a2056a096c3b101c104ae0e7804c8243191402640f58b8e0132065c2990099032620980b1a1220132055c29d053d020e21a800c803f16fc006d20d001a2d2200ad05d024900360e4800d0d5601e4777400d8392003403c801501ea007a00ac1c9001a01e45b28083001a02c400a8abf0292108c62588290195020e04180b1002a2afc0a081c9001a288432291e30052089c2ec815d0b162cdc44f80248107020c0e4800d00f2103405891e3002a2afc5e98caf188a112461c40838392003403c91e3002a1c84041812503050036090800d141609aa006cadb001a07240e5812102560b9c12580ab0162005455f91bf03821d2c30b82fb065e0322095c1210392047c14881cb015602c400a8abf0256070430b832f18ee2084064412b8242047c56d800d96ce00345ad412781f2049a090c1cb0162005455f812102562d92090cb230157048456d91e3025a2a845b384070c82072417387a7049602c400a8abf02be03ec622815906ca067459b8195023e02ac1268c34832b139c00a83130845057e0e480b1002a2afc0ca8ca505f630cc6bf815e832b282c0afc821195904b60908adb23c62a8400a8abf0162)) (q (ReplayFast.packedGroup 6 0xe740d8839d06c210a412e813681ff013436e80ff07320b3207fc0ff0b9245ea07fc5c902ae0b82079c33700bb20640e1803506321fec02e80f3081a312c80b80f70426436c0e840f390321fec02e802907c22bac5a3820517110176014804d006a185c02e8aeb014207f47cc80e102c604d42d6814b01c204d45a38b33025a1f241c683a11e6d0176026861b063219142068c4b236e109c80b86dd01ee13fc1df83bd014e099c599403596ea00d45928115169604ec56081b915ba013440c882116e600dc46f8d7f06322dac57b84e707ba2ce41028225005100d601a8115169500d602e8029006a06e456e8b750bce03ca01ac1b915ba013402e802903fa2b043108b75006a208481080a1006d00d60dc8add009a017401481fd15822dd401a80f396722064204819b16e501760dc8add009a03cc5b585cf16ea03fc070881916e6478432f8b3901420c7c1c48b6900ba00da07fc04d16ea03fc09e40f3838e2ce48f0839d01e62dca0e3c1c716e620645ba41c7809a03fc08980e103d62b020dccb75022a2d2c0268079027b20645b94115904a2dd207cc0ff009903de07c80f715e503e607c80e1022a2c0c582813d03370fa41938426828f1b74026413d960a1034568804d0c8620644108b03006e02840d540f981ee2bcc07c8aef160a0e8419440f981f22a5c58288210ff600da07cc0f91606045640c8b0481f301341738079160a2b4407c8821156a00dc6128395111e02849249181128a248c32f40f987b6013407c881915a201e458140f7904a2c12079d181066d03962e482e08143013428a87fb0052078407b80f301420e54564813b054a039401a86430dba014c0f740e59676033458440a181ee03cc063804d0a2a1fec01480e503fa028418c843b156e22a4895807b082d03de02685150ff600a407281fd01420c6427f8409047a288c213906107ce2b345608ac31572095c55a40f3809a14543fd802901ca07f427f80f3159e2b045618abb0c82101c253813303e2222442484fb0e662adc350820081e703cc072804d0a2a1fec014831903c20c1427f83e7072a223c564813b084e010c0e380dd07ee03dc36e90db0e4208d487f8ecd091e05d472140f78052038431d813503e204f44448b3b16722c24424823681e7013428a87fb005203940fe81e1060a02ec0798ac917ca037432180e102c630a2079c04d0a2a1fec01480e503fa13fc5678ac115862aec3208407094e04cc83d81f0817708fc05d80e10c861b745f28ac481cb0c6421483a1014203dc02680f300f614540608319060a04542139061077603948a782e881cb078406e80e51d21045605080f7009a03cc03d851501823a9c18c8ea10ff600a40f084ff0816102406e81471d220a9416481b90bce2c1a079c0f7009a14543fd802906320c1431083e7111e04ec1088429084e03cc3c6838507ee1b7419580e081ef013428a8d7f189204541f28319085244ac1d080f6822b0784564813b01ba02dc36e90db0e423b7c072c1ef054902de3e4832081430c6405080e503b602da072c04d01420e5428a87fb00520c6427f80b707ca045407281fd084e2b3c5608ac3156e1024253873304da2aea072c115009a0e5407b84210ef6039208ac3e503c21aec45d8771033503de0268d7f0a2a1fec01484ff18920a1c07b8b8116662b3c5ce8115168d0a1e1618ac081ef19040dc828702062b0c59380f716fd0a1e55b8b1b01ee2c1a0f7c819064506e659d8103161102de026851501420e5416887fb00520c64199832f15822bdc0fe83dd03de221443c88bd03720b6c1cf806105ce0fa43cc8c47016e2ce20dcc1ef111222bc4428b69080e1fe40dc84e719be2ce45878147050e14e41af82d2865f0ccc026851501420e5416886410ff600a427f833903fa185c05381ef15f2221444484a710f2212419784fb15de1ccc66f8aec8673013428a80a1072a0b4420386410ff600a418c84290de60e8455d82db02661eec22081f08667013428a80a1072a0b443fd802901420e541a083330d420ce21a0c319085202841ca86f307420b6c1a08af101522ad21a0c0a70876206455b86a100c10ce640c806196e62b340538b028027018400942378c7608da151c2a3230e0d2a161cb69164a2c3c1618b7286672da40668b0e86630674014432b847e189a192c7750ef63fa2136c1330345076e1f2826d0851034e8fd878d03d1009606980248277013419291fd00522dd45c0813b111e04745c4860f094e01f45758621047a2d1c09981db0c86408432d84ff0b8e068c28e8ac91639076e07081630f9204b46c081da864b0c945648176864b08f409d832b00fa0cc402691fd0052188440c8b7315d22d1401a8133204213fc1924331970220645bf832b86860ca62148327863205da09dccdf02d60c6409d414796d2051c5ba4325894e068c2008b1a864304b4012408f8c421914217406597da0132009c61b011e004c2e0806484cb09dc13282e8863b1b8402686db006e20a434d869d238e1b6c01b828d90422e7204ac61d051a027404a84ea8637186c02643178eb223fa189c4cf17510c4679f8f7702ea39fa128c36f0b1a06263388189002e11720c5cf7d1cc6089c14e8f8104a23dba0a4ce5b049e3982093c26b1ed903e60fe81350c7616b409380f9072205240c583b310e61f3c3c74309a1ba) (ReplayFast.packedGroup 6 0x493c02b8fdb001a0bea02bc0570a3a1d2c3c083251f7222cc18b8291083219b47e08ebd04de0a6c7cb4049843a07ac06782530022003c22e8cbd0ce2112c2a78218806338546fa869f00c500360e38165005100260028e771d121a7c36180090092113a004c1610d3e33c40038a05211207ac007845103ba0a7c2638184800b001c0028e7719e2002474282091cfe0034746916f1c9a01d40b084c700aa453c0008e6b006215c40f586070b1e08ec72a40758d52035c2278011001e087465e82d280ab05842638312806303848e785731ca9003600487e91d0900260048589001a48f40b680e6801b00240ee894d1cd21a3c2c48e550b0e00042bf81eb19e2001c26e8e39229e00c473580211142424c117832d0fa23a348b181828013069c2ac82431d1900161118009000a003402a821d000e06440d3855b1e3205bc49e8f3e80ab001411180070b1201540c8831080ab48f40b6400d8012089c0028075001a088c7f8809303d6383400380b900aa033e12890ae8173089c1118ff105ee08aa049c2411f621ad48e7821d198e41a47a184d71dd6400476082cf0126033a02ac0b91e3500161118227000a3fc402a82411f62473c5d4821d198e3d0c00084d71dd600841848ec080ab089c11180051fe2383400381eb00aa0c6c2958607098e06242278011001e32f202ac215229e3ec40838ec103d615c4706800702c2131c30384cf0b1e00047a18363004222944539123227e496c5e68f1b1dd6012c0a58350800b088c00380e70322086c14a857103ba161c2c4894d00023cfc002896d229e01543478faf06c6008445088a52126448c117925b028a0cb478c80e3194d0a5600380e70322069c2ac8ff704873b8c52f41a788b6069c22c421b838e076c11b845b034f19c40d340e78052076c0e380e6832306040f084c704fe07e42bf801988b6116400c88e08013088c36982fd1fb63dbc0c8893d1e76086c01482f7229e3b8c01b8fad00021d441b180211fd222940f9906922463ba42b881e30011086e79d86d305fa088c7ed8f6f030207846fa81c7198e3b8c0fb90691dd200047f481e3102a2baa0c8c93d02cb3cec7b781751ced04c63b48036825f0bdc18e40cf819e04bc09883ea819f086c0c88165114e21941218133019d09fe18d81e10a9207e2136d14f237a09fa0ccc2b503320a641138f6a84bf1b0c18e41f98c0e06e403fc3bf00fd065e14a844e829f008c096814f032d00ee0fc82dd0075007600e8011125507de0de820503ee01ac66384131f2a04120cec2291ffd066615a8f7b053a3db2045c19d0115065e3dc81968177071c13682ae811307ac0e381990176023404482cb089d067e0f581c7033102ee901808d0c9e02ea0ccc161037102ee0e3819f03d6071c0cc808d04ba02ea0ccc08d038e07ac29582a10332097a136c26d02c21472177c5ef03710b9e57080a103810b8629582a0832f065c57542db8b2a043a169c1eb0a9d0b3636682f8817746f432782f8809b02ec0264095812a0132047c08f00990b2682f804c8587471c0264013802601320ecc1d90099044e089804c854346cc026429f85e60132022c045009901c6038804c827f04fc026428f85de0132143cfbb009903ae075804c84eb0d9c026425384a6013210cc2190099096612c804c80bf017c026407980f201320bec17d0099061e0c3804c84db3a3c0264111822201320dbc1b7009905360a6804c835706ac026426797ca013212eccd7009901ee03d804c84b7223c026425794420132127c2e70099092e47b804c847f2604026423797660132116c24b009908966bf804c84230e54026414f829e0132102d131009907e6816804c83e33e6402641ef83f201320f5c64300990786329804c83bb170402641db8b9e01320e8c5cd0099071e2e4804c8387197402641b98cb601320c2c6570099060632a804c82c318740264115822a0584740824f1d15058614c826b1fe9052e3388450822b3f9c73c82231fb9029e0538abc81730de40c281811d09028e02685f30bf6196c03fc04d022a17cc3fe807f1d1e173c39080b9045a30b41b090db025a38c203fc04d00fe17040cd83c7084e028c186877701be05ac3e4812d1c5901fe03f81150ffa0494390821321b6359a08ac3c70ffa04540518084822b0f1c41f822c81731ff405c810d8632021205cc3c70ffa109c042407f809a01fc8fe80b90ffa021403f8115021a0f1c212842704e60c6413a822b1b2a35e40ba8cec822b01343fe83050a2604ec01c410d809a01fc8fe85f3202607741e387fd0016424408685c7060a058c11e8038821b013403f82c723fa16242ec407f809a17cc80983c70c02044c0a5807f021a170405c81610229066e3fe8084817301343fe80b8822b01340a585cd0b8203842f990130ab60f1c300807f0ffa0214212842704e60c6413a8115026a33646b982991af1052e02685f303ba404c021811321fe08d424e804d0ffa052c05cc0b904b5052e3fe87210295056e52b804c8297436c0a540a5875202943e483b106ba3cda072c0e50069052e6078d9c827b2554007916c822b0a3c2e540ffa1561602072c15b006d030e0418034816b04dc07f8157016a171436e851b0a420a8408a80c2816b055c072804d0b92044c747829f03b202d43e1812908b903960ab80e5009904de7d3804c822b))) (q (q (ReplayFast.packedGroup 6 0x1ac18782ea8013003c0f08021060a0604021800705ee00a402380ed03f200348428008808f003c182893c80430034007818100fe0c1418786030bfe0414110400f801e000c021800d05ee0c140038047009200843c0830b00ae453c8e7806f0b1e11740f5867900960a2402990fb013202fc3038097078e0bc2029c28903ae077c1db83bb04c20bc2025c08b033100860068043008e012400382f700da008406c90d10a3e026c20782e906da059a010c047001a0124036802080930c1439e9034808f010c17b80fc80430c1417a400f90be003c006830500130c3c17a40038006002401081eb04cd008618282f70439002617b8305029a01fc0f0923d0a920082001c04305ee0c1400486f50efe42cc04f80030022011c911827e808f012c00382f7060a03f462e81eb04ea06e42f980488013001c045830505ee4254006830f008e481c15c8008808f0034187830500860bdc84a824904d9010e0068007060a09f4187820a801b011c06e800705ee00a418284ff006a003402180a1037e080c5858b4d16b218fc25380cd0e6613ec0d1884902ea25a40428817044a12c482587d710721dec71f4043808e2b4c57582f700860cf456c404395be001c0148319027608441f38429084e2b541c2840915ae0c7c06280e103d6051c02982d6801b0bdc01a8047051206ec0038029060a00345698adf00c62b6418c813b04220f9c12d8429084e2b545758043070a10243998ad7063e031407081eb028e03440fc814d15c2233c0418f7080c70cf4006c2f7006a001c01480a100c6003403d8b0517022c741c9813880f70bdc01a80a1104a018e0598b58801b0894006404785ee018c01a804700f6028415280af0646207c059c4ff1616040c5a640af844a2094151407b808e0bdc01a800700522b4c559807b15b20fe4057822501ee236411940af80f6033c031407b808e020417b80351566185c56f84a709fe0894116817305b2083a023c2f7006a018c00384ff066202845698adf094e0a9404084050e6618f40ac8225045a011c0b9807b0ef63b1c3eb88fc80c7037417b800700c60cc40508ad315be02045758159044a011c399817300f63a52031c0dd05ee018c18c80a115a602bc0b98225010102be182914f05ee125c0598e9080c7037417b8305000e34b469580491dae02bc74880bd0562422c03182991db102be1828d2b05ee34b40248ed7006a453c25d8edb0ee21dfc24b8b0b05be08941ab406399a2334c17b83050092117422d908b1c7619e471f80990526092c71e4031835a06d2003c2e5000e00c450280af0062018c5d482f7043a44a40cc87fb029e08a47ff8fe305323a1a057c03101c1029e01a80a715e5018e00382ae806307ac0e3812b05ca00c40a3844b01ae429c05a81c7057602ba018c1c703d6097404482e5038e00c4031815512960752031c1c702260ab40ec81b10d9a018c22e40b98086036a059c0bd2201024e12e808480c70e940944031838e0c6c295856505ca02d40f5803102021e442444031838e07ac12e81c705c2045c18d852b0aca0f3417280b503d646f422e80570166005c15582f709e6443c0f684ce8047089445b8075101608e43be827a800f001c17b8092800f001c06387fb010a071c0708023029e00c2011c2c503b605640c987fd038e038401181e1127a2ea40fb8171029e00d40e080831bf500660e382c51409001e06382c503b6071c11b821b08b6281400c80b90cf2005c03181e103020bdc0034093858a076c0b080930185038e1db905b010901ee17b817300f503561128084819f072c4168ad8818f071c0d24031858a071c10d803081871fec04240b9858a071c10d8a05004d024e06a81c280eb079c164402784f2009c0a440639b26363414c81a519b5015e02b80631c120a746f84063844e0a646f7405799d633a41498ce480ab05ac7a64047941630040604031940a2ea408a402d959e07f4575402784f2088c0934021863606ec84382970c0e011c084401b86321e22002c71d05520012004c35b01ed001e25681f8800b00142198007060e00247448ee30fae0002004c93d05323d1c7c0802d229e3b8c15e8fb2800f28140f586c306a2493c0028007040a051c004801b03720a240b0818b006a147404182e6803728140a3924f0d860d441029089002e07ac0c0857f063a07e417b84ad006a19fc339808300a22b84006c0a101090026502814703d615c49279089229e1b0c00282af03863b8c11b81590512058400082ed001209ac7d78f3f1e320d8c14540099cc6001473f81c91d0a45ac72a86c3001239040f9831d021a1e1a004c0c703c608140618ae0800b003400280310012006c02b914f1f66001c02a821b127a3b8c7a3800106c6008445088a52126448c031857103d615fc0ee925b09ba253478f8ec51f4a0acc01386870ce208bc22e832d0469018e02a8ee30002453c7d9893d1e8e0084453913f034e156c19a8f1e80ab453c7d98161000e3fec1268ff3098e01540008063239e03842b98f4680c7001c2b881eb0c0e163c7a3836300422294891925b0fa63c7c8b7900680af006c00680050062001c5029089001e239414f84c703e1006e0028fe50d86003409780051fca1b0c1a88ee9249e3cec0048fdb05f608dc1028f6f02ca006a006c00500620024003914f00923f947d68a052112) (ReplayFast.packedGroup 6 0x17dc00c828e802307ac09085ed0bee00642b3400b88f60aba000c001002e0082000c00502c61f240058000801f2084016400b86320c3406f805480031f24002816300223d0479a800b095e00040128a0520d2003a012cf351e8200043a5841500ee1b7c480800f117200ac1608302800300dc3b5875b0eca3d247a6908d0001004600281630f923cd401080030072004424f849b004900e60018f3504be000c008c1311e91002e00281630f92002c79a8f411e921dac01b800f006a0384010802b05822b240088e9d096e0fbc79e8f2f0b5a05f47a2402b8d9200aa008c0bd2369002e3e4800502c63d040088f410dbe0c6400582e30159004607286d9006e00140b180210f9200443b687631e6a00041869110806303dc15f83ed167a1eec5c4402f82a220945c44021800a095200ec161157603cc5a2401b800a2ac41c68b46803301bc883401786ba038200ac0030389004601b80e1025a0d743ab8f4c801f000c00d400d97523b8c0f581848017090484a8197027a0102004c00703890016003800d03b60b14008800904ae10340658121037a005c1d3842520ca0efc00281610796181c2af80f10cea074c2288094800b001c004840d20ca005c00682c504ae06840024009801200641d3800d058a001c005831d0d8a003a005c00d00120e9c00c81db002e08f486d87210022001c06f816b002a1fc47e840098032005c008800d03b600240038585048e230406e816b047a436c0058ef280330024096801900120e9c00880070039006600880dd001200343e4812d002e00441628007003225740b5800b1de900660048020802f0e9c008800d058a002400391e10032005c017401980320032017c00923c200861d38011000e1f2406f816b0029005e00b801d8f92037c0b58178802f065410340159f921f6c805401185820e9c0a1400d8012003400a812d0f92038400380370f2e09dc0468010802b47840038037002720a41464011832a0672006c3a700121c9400681b3036203a403790a908c2003c0b48079047e0b32007c40906f60ee41b0400d801a1214157400d8d86001c18e4009800e02ec0048485026d002e15281cb103600da004c089074e067c00381c7001e00240058455036216540ab81550366043c1a2800c801f051c0e381b101f21c8416d400d99be41d4140400b8a3a0a12004c00711be00241d180388013076c46f8117000e40a401c91dd08520f0413481fa800700240c0800f00060484182893d03ed0026001800900220c6461b40098006048412e800f0016001c17b8029001206f40dc80eb04b20c6c390821321b63c1c0c78f1c8017000c032800b0006003403e8289024203241028cc9036e00bc8278084801b000c03e82f7001a0244042400d80fa0352005c0030512048417b8305000e0b1c088810b023224ac00a85d900b6005c1e78205011e0f0c05c806900250026001800900ca0c1400180090242002c0db893d176d002e00e8007060a000c004800f00fa0a2409081bd05ee002c08d855f0bb22edc187800d0b01002e00e8007060a000c004800f051204840de800b03ed004e0018315000e0c1400982310ef60dda005c28900ce002c01d8932803b0c140018009040a24f400a4017801e0a240de805901fd005603280028027017c01e8c9114320812004c305000e00243bf8319002a09cc134830f076a004c003830505ee000c090802904ba06e40fa80b103de0c6c64883c1068e00c2009c0030242001c17b8029060a06040fa80b103de32441e0841120b60d1c0098030802b002418c80030efe0c1400b807f0302007400a8084803b0c6400385d9061e021409081bd20b60b0c1db81ef0972079200ac00302ba07740c083190efe001c17b8029060a0b0c1648015246e0ea444c80ee802f0c1400382f70052007c004831905ee005c00e80a7104a0b4200ec3150011005e00482f71c6a0c54060400f877e028a004c009001e004600181210125003e0018121060a003c0c08003037a004403f8105060a331a008c30505ee000c0048181001a0484007c93d03e900360908007013a09c49118783001a038c1ba400d84c21bc433c86730cfe027491182710826073c106826504c602ac3e38e6f010a04b40ee80508013000c09082f7060a10a4065840d084e0eec1df800d001202741388375244647a41318782801b103421383bf0776405c62580c1019604840de8007037203ac18d8259042600340a0855e801b00d40148a19089a392c71982ff043e0132004c003081a095c09081bd000e06042c086f30779000e006800301421a840404003800600240754003801e00240018043001a0c14003801100ae012c144819b0c0e07ac00b400f8012003a008c305229e1e04180400f8bee0bba004c021001e001c00e818103c201fc004800d060a176409282a70246217c023400f800e0074007800905ee0c140108cbd0022255a023c33b00ea0212010c00d060a008200ec00f0302078403f8009001a001c17b8029037607fc00e8147023a013c2a680e1220e0c3c04e818d014900760078007060a17640dd818103c201fc17b8305000e11741258679197a026400e4021828e005e1878220801f005c00781e90109003e004800705da06a40e640098086003400382f700520c1400781e10302008402380ed03f2002400b90ad229e)) (q (ReplayFast.packedGroup 4 0xc0038353001e46041d083850386056c0c385f505120c6c0b0825905aa00a486d82131e0e00540fe805d15d22e1c5988c4b063e01840bf40158012002c00181c305120802008c0fb0759003e042800b8012000c0d54009802e00dc005800900420484007800907ce00443bb8014802f004400486f3002b00240f5812107620002005c00b006e00240f586f3016d00460f580e0801b30f4009400b802600240f58c3d016d0026004803f104a00fc01281c500222ac400c81eb01c204d400581210bda251c4438875105a0e4c0af8027002a01cc62e817b061e003400b824506760a0c5ce873b048e00cc011402580222ac400c81eb01c204d4005812102c61f24012802787263c8a012cc81085a06ba00cc203007d005e122830f081e07ac090921906f605ec1b94015824203741528ed48023005401f400d83d604841879225041a05ec15b400b80221664006800b070a07ac070803f002a20945588acf026a00ba00ac1210679003600581c5010a0d0c069400b802a0abc00581eb0349002e2f6801103c207440068017001600440e881e103d604840388a0506fe0214618828701161564013401783520ea2008c015055d002e0f5800b002e004422191ce8017002c00bc1d11279002e008812103d6317400b86a90016113a00bc1eb0242) (q (ReplayFast.packedGroup 3 0x1e4575800d000a00a45a38133000200dc00d824f045a00d412e81ab028e021c07a8b89032a020c0088b33246e02a418e8acf000e3ce2008c00d00160014014813b005a0e847b1400b80162d62006c003042e004400a8003001a00da008c003006e003c00b801100f2004a008c009000a2ac45a3838d000204fc00f8aeb02660ffc0a38b8900322e7408f8045159e00b401880108033000c19b4017801e2d6200ac0030389003e00181768017000c10b4001825a0002003c113067d000e0038015001e000c4168b3480070024003800f0016000c0e182890039003e379800e802b002c0038b450de6054a003c0090016) (ReplayFast.packedGroup 0 0x7800b00322e741f487770012000c0058019173a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33331 : (runProg 6 (evenMask 217) (s33331,get4 s33331 0) p33331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h99 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s33331 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3151 93) 109),Z7823,(R u1 Z3 1)⟩,⟨Z781,(R Z4250 u127 127),Z781,Z781⟩,⟨(R u29 Z1566 29),(R Z5227 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2323 109),Z6610,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3458,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1039 84),Z4679,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u99 Z1848 99),(R Z5662 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2517 113),Z6861,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z478,Z3696,Z478,Z478⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4809 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2031,(R Z6042 u80 80),Z2031,Z2031⟩,⟨Z2756,(R Z7191 u80 80),Z2756,Z2756⟩⟩,⟨⟨Z576,(R (R Z3993 u8 8) u72 72),Z576,Z576⟩,⟨Z1411,(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),Z1411,Z1411⟩,⟨Z2219,Z6287,Z2219,Z2219⟩,⟨Z2885,(R Z7474 u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u60 Z3269 60) 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4417 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1653 u80 80),Z5438,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2359 109),Z6681,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z247,Z3500,Z247,Z247⟩,⟨Z1111,(R (R Z4741 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1864,Z5748,Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R Z6934 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z506,Z3739,Z506,Z506⟩,⟨(R u29 Z1260 29),(R (R Z4827 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6086,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2786,Z7285,Z2786,Z2786⟩⟩,⟨⟨Z600,(R (R Z4034 u8 8) u72 72),Z600,Z600⟩,⟨(R u84 Z1450 84),Z4910,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2246,(R Z6344 u80 80),Z2246,Z2246⟩,⟨(R u60 Z2962 60),Z7543,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z4506,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1737,(R Z5493 u127 127),Z1737,Z1737⟩,⟨(R u45 Z2398 45),Z6743,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3570,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1148,(R (R Z4759 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1947,(R Z5859 u127 127),Z1947,Z1947⟩,⟨(R u113 Z2603 113),Z7017,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z534,Z3811,Z534,Z534⟩,⟨Z1348,(R (R Z4844 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2158,Z6146,Z2158,Z2158⟩,⟨(R Z2835 u127 127),Z7375,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4118 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z4979,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,Z6422,Z2269,Z2269⟩,⟨Z3041,Z7692,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1023 84),Z4607,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z5560 u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6787 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3632,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1191,(R (R Z4777 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1970,Z5982,Z1970,Z1970⟩,⟨(R Z2675 u124 124),(R Z7080 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,⟨Z1377,(R (R Z4863 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2180,Z6214,Z2180,Z2180⟩,⟨Z2853,(R Z7432 u80 80),Z2853,Z2853⟩⟩,⟨⟨Z724,Z4175,Z724,Z724⟩,⟨(R u29 Z1510 29),(R Z5034 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2299 45),Z6494,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3062 60),Z7749,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3201,Z7835,(R u1 Z9 1)⟩,⟨Z789,Z4331,Z789,Z789⟩,⟨(R u93 Z1580 93),(R Z5276 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,Z6630,Z2329,Z2329⟩⟩,⟨⟨(R u84 Z181 84),Z3464,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1070 93),(R Z4706 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1852 99),(R Z5704 u127 127),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2523 49),Z6869,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z489,Z3712,Z489,Z489⟩,⟨Z1229,(R (R Z4814 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2041,Z6056,Z2041,Z2041⟩,⟨Z2770,(R Z7200 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z580,(R (R Z4002 u8 8) u72 72),Z580,Z580⟩,⟨(R u60 Z1417 60),(R (R (R Z4888 u8 8) u72 72) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u99 Z2224 99),(R Z6306 u80 80),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z2891 u128 128),(R Z7484 u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u60 Z3275 60) 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z904 u20 20),Z4431,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5445,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2363 109),Z6690,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3527,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1125,(R (R Z4745 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,⟨(R u113 Z2556 113),(R Z6943 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z510,Z3759,Z510,Z510⟩,⟨(R u93 Z1293 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2089 45),Z6106,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2795,(R Z7302 u80 80),Z2795,Z2795⟩⟩,⟨⟨Z607,(R (R (R Z4046 u8 8) u72 72) u127 127),Z607,Z607⟩,⟨(R Z1462 u124 124),Z4925,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2250 60),Z6362,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2989,Z7575,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z969 84),Z4547,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1756,(R Z5524 u103 103),Z1756,Z1756⟩,⟨Z2435,Z6753,Z2435,Z2435⟩⟩,⟨⟨Z314,Z3578,Z314,Z314⟩,⟨Z1158,(R (R Z4763 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1953,Z5931,Z1953,Z1953⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7029,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z539,Z3821,Z539,Z539⟩,⟨Z1355,(R (R Z4849 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2164,Z6158,Z2164,Z2164⟩,⟨(R (R Z2839 u103 103) u127 127),Z7386,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z686,Z4134,Z686,Z686⟩,⟨(R u93 Z1493 93),Z5010,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2275,Z6438,Z2275,Z2275⟩,⟨(R (R Z3048 u124 124) u127 127),Z7719,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3410,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1027 84),(R Z4623 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1831,Z5587,Z1831,Z1831⟩,⟨(R u49 Z2494 49),Z6801,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1196,(R (R Z4782 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1974,Z6002,Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z7132,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z564,Z3884,Z564,Z564⟩,⟨Z1389,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1389,Z1389⟩,⟨Z2185,(R Z6234 u80 80),Z2185,Z2185⟩,⟨(R u64 Z2858 64),(R Z7445 u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z742,Z4194,Z742,Z742⟩,⟨(R u93 Z1530 93),Z5047,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2306 45),Z6514,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3066 60),Z7759,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3208 u128 128),Z7846,(R u65 Z20 65)⟩,⟨(R Z798 u8 8),Z4350,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u93 Z1591 93),(R Z5312 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),Z6642,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z194,Z3475,Z194,Z194⟩,⟨Z1095,(R Z4731 u127 127),Z1095,Z1095⟩,⟨Z1856,Z5721,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6886 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z497,Z3719,Z497,Z497⟩,⟨Z1236,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1236,Z1236⟩,⟨(R Z2056 u8 8),Z6070,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2776,Z7241,Z2776,Z2776⟩⟩,⟨⟨Z584,(R (R Z4013 u8 8) u72 72),Z584,Z584⟩,⟨(R u60 Z1429 60),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u99 Z2232 99),(R Z6322 u80 80),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u113 Z2921 113),Z7509,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R u60 Z3281 60) 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z920 84),Z4455,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2383 45),Z6704,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z281,Z3542,Z281,Z281⟩,⟨Z1137,(R (R (R Z4750 u8 8) u72 72) u127 127),Z1137,Z1137⟩,⟨Z1925,(R Z5773 u127 127),Z1925,Z1925⟩,⟨(R u49 Z2576 49),Z6966,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z515,Z3773,Z515,Z515⟩,⟨Z1321,(R (R Z4836 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨Z2805,Z7329,Z2805,Z2805⟩⟩,⟨⟨(R Z616 u80 80),Z4070,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1472 29),(R Z4936 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2254 60),Z6378,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2995 u124 124),Z7613,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3351,Z88,Z88⟩,⟨Z988,Z4567,Z988,Z988⟩,⟨(R Z1762 u97 97),Z5538,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2457,Z6768,Z2457,Z2457⟩⟩,⟨⟨(R Z323 u8 8),Z3591,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1172,(R (R Z4769 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1960,Z5958,Z1960,Z1960⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7069 u80 80),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z545,Z3854,Z545,Z545⟩,⟨Z1359,(R (R Z4853 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2171,Z6178,Z2171,Z2171⟩,⟨(R u64 Z2845 64),(R Z7403 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z696,Z4151,Z696,Z696⟩,⟨(R u93 Z1499 93),Z5017,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2283,Z6462,Z2283,Z2283⟩,⟨(R u60 Z3054 60),Z7727,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3432,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1031 84),(R (R Z4647 u103 103) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1835,Z5608,Z1835,Z1835⟩,⟨(R u113 Z2506 113),Z6840,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3672,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1200,(R (R Z4801 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1985,Z6012,Z1985,Z1985⟩,⟨(R u113 Z2726 113),Z7165,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z568,(R (R Z3974 u8 8) u72 72),Z568,Z568⟩,⟨Z1396,(R (R Z4872 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2189,Z6254,Z2189,Z2189⟩,⟨Z2869,(R Z7449 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z750,Z4206,Z750,Z750⟩,⟨(R u93 Z1534 93),Z5093,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z6546,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7798,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3265 60) 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4386,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),Z5424,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2339 45),Z6662,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1106,(R (R Z4737 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1860,(R Z5742 u127 127),Z1860,Z1860⟩,⟨(R u49 Z2532 49),Z6914,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z502,Z3733,Z502,Z502⟩,⟨(R u84 Z1245 84),(R (R Z4822 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2077 u103 103),Z6076,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2782,Z7267,Z2782,Z2782⟩⟩,⟨⟨Z593,(R (R Z4023 u8 8) u72 72),Z593,Z593⟩,⟨Z1442,(R (R Z4899 u8 8) u72 72),Z1442,Z1442⟩,⟨Z2242,(R Z6334 u80 80),Z2242,Z2242⟩,⟨Z2946,Z7539,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z4475,Z934,Z934⟩,⟨Z1730,Z5471,Z1730,Z1730⟩,⟨(R u45 Z2394 45),Z6726,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3551,Z293,Z293⟩,⟨Z1144,(R (R Z4755 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1940,Z5784,Z1940,Z1940⟩,⟨(R u49 Z2588 49),Z6994,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z524,Z3795,Z524,Z524⟩,⟨Z1330,(R (R Z4840 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2151,Z6131,Z2151,Z2151⟩,⟨Z2812,Z7356,Z2812,Z2812⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4099,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R Z4965 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2258 60),Z6394,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3005 60),Z7647,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1019 84),(R Z4591 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5549,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R Z2483 u80 80),(R Z6782 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3613,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1181,(R (R Z4773 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1965,Z5968,Z1965,Z1965⟩,⟨(R u84 Z2664 84),(R Z7076 u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z551,Z3875,Z551,Z551⟩,⟨Z1368,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1368,Z1368⟩,⟨Z2176,Z6194,Z2176,Z2176⟩,⟨(R u64 Z2849 64),(R Z7419 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4162,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),Z5025,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2292 u124 124),Z6478,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7742,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3452,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1035 84),Z4666,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1839 u35 35),Z5648,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2511 113),Z6846,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z471,Z3680,Z471,Z471⟩,⟨Z1210,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1210,Z1210⟩,⟨(R Z1999 u35 35),Z6022,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2749,(R Z7173 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z572,(R (R Z3982 u8 8) u72 72),Z572,Z572⟩,⟨Z1407,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1407,Z1407⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,⟨Z2876,(R Z7466 u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z774 u80 80),Z4231,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),Z5148,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z6558,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7810,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3158,Z7825,(R u1 Z4 1)⟩,⟨Z783,(R Z4251 u127 127),Z783,Z783⟩,⟨(R u29 Z1567 29),(R Z5257 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2324 109),Z6614,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3460,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1040 84),Z4687,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u99 Z1849 99),Z5666,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 Z2519 113),Z6863,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z481,Z3707,Z481,Z481⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4811 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2032,Z6046,Z2032,Z2032⟩,⟨Z2757,(R Z7195 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z577,(R (R Z3994 u8 8) u72 72),Z577,Z577⟩,⟨Z1412,(R (R Z4884 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u99 Z2220 99),(R Z6294 u80 80),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z2888 u128 128),(R Z7475 u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u64 (R u60 Z3270 60) 64),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4418 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u128 128),Z5439,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2360 109),Z6682,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z3501,Z256,Z256⟩,⟨Z1112,(R (R Z4742 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1870,(R Z5752 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2553 113),(R Z6939 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z507,Z3741,Z507,Z507⟩,⟨(R u29 Z1267 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2082 u72 72),Z6090,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2787,(R Z7296 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z601,(R (R Z4035 u8 8) u72 72),Z601,Z601⟩,⟨Z1451,Z4911,Z1451,Z1451⟩,⟨Z2247,Z6350,Z2247,Z2247⟩,⟨Z2965,Z7544,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,(R Z4510 u127 127),Z962,Z962⟩,⟨Z1749,(R Z5508 u127 127),Z1749,Z1749⟩,⟨(R u109 Z2409 109),Z6745,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z298,Z3572,Z298,Z298⟩,⟨Z1154,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1154,Z1154⟩,⟨Z1948,(R Z5868 u127 127),Z1948,Z1948⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7020,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z535,Z3813,Z535,Z535⟩,⟨Z1349,(R (R Z4845 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2159,Z6150,Z2159,Z2159⟩,⟨(R Z2836 u103 103),Z7378,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,⟨(R u93 Z1490 93),Z4980,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2270,Z6426,Z2270,Z2270⟩,⟨Z3045,Z7712,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1024 84),Z4615,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1818,(R Z5562 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2490 49),(R Z6788 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z406,Z3633,Z406,Z406⟩,⟨Z1192,(R (R Z4778 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1971,Z5986,Z1971,Z1971⟩,⟨(R u49 Z2682 49),Z7087,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z561,Z3881,Z561,Z561⟩,⟨Z1380,(R (R Z4864 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2182,Z6218,Z2182,Z2182⟩,⟨(R u64 Z2854 64),(R Z7434 u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z729,Z4183,Z729,Z729⟩,⟨(R u93 Z1527 93),(R (R Z5035 u103 103) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z6502,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7752,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3205 u128 128),Z7838,(R u1 Z12 1)⟩,⟨Z790,Z4334,Z790,Z790⟩,⟨(R u93 Z1581 93),(R Z5302 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),Z6634,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3465,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1082 93),Z4715,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1853 99),Z5713,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2524 49),Z6872,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z491,Z3715,Z491,Z491⟩,⟨Z1231,(R (R Z4815 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2042,Z6058,Z2042,Z2042⟩,⟨Z2771,Z7207,Z2771,Z2771⟩⟩,⟨⟨Z581,(R (R Z4006 u8 8) u72 72),Z581,Z581⟩,⟨(R u60 Z1420 60),(R (R Z4889 u8 8) u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2225,(R Z6309 u80 80),Z2225,Z2225⟩,⟨(R Z2892 u128 128),(R Z7486 u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 (R u60 Z3276 60) 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z905 u20 20),Z4442,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5454,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2364 109),Z6694,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3530,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1127,(R (R Z4746 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R Z5766 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2557 113),(R Z6944 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z511,Z3763,Z511,Z511⟩,⟨Z1304,(R (R Z4832 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u109 Z2110 109),(R Z6110 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,(R Z7305 u80 80),Z2796,Z2796⟩⟩,⟨⟨Z611,(R (R (R Z4047 u8 8) u72 72) u127 127),Z611,Z611⟩,⟨(R u29 Z1468 29),Z4926,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2251,Z6370,Z2251,Z2251⟩,⟨Z2991,Z7576,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z970 84),(R Z4551 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1759 u97 97),Z5526,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u64 Z2452 64),Z6757,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z317,Z3579,Z317,Z317⟩,⟨Z1160,(R (R Z4764 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1954,Z5935,Z1954,Z1954⟩,⟨(R u113 Z2614 113),Z7061,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z541,Z3823,Z541,Z541⟩,⟨Z1356,(R (R Z4850 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2165,Z6162,Z2165,Z2165⟩,⟨Z2840,Z7390,Z2840,Z2840⟩⟩,⟨⟨Z693,Z4138,Z693,Z693⟩,⟨(R u93 Z1494 93),(R Z5011 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2277,Z6442,Z2277,Z2277⟩,⟨(R Z3049 u124 124),Z7720,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3417,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1028 84),(R Z4627 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1832,Z5601,Z1832,Z1832⟩,⟨(R u49 Z2495 49),Z6813,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3656,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1197,(R (R (R Z4783 u8 8) u72 72) u127 127),Z1197,Z1197⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7153,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,⟨Z1391,(R (R Z4869 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2186,Z6238,Z2186,Z2186⟩,⟨Z2859,(R Z7446 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z746,Z4198,Z746,Z746⟩,⟨(R u93 Z1531 93),(R Z5056 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z6518,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3067 60),Z7760,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z799 u8 8),Z4354,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u93 Z1593 93),Z5418,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2336 45),Z6654,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3488,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R (R Z4733 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1857,(R Z5725 u103 103),Z1857,Z1857⟩,⟨(R u49 Z2529 49),Z6896,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z498,Z3721,Z498,Z498⟩,⟨(R u84 Z1238 84),(R (R Z4819 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2067,Z6073,Z2067,Z2067⟩,⟨Z2777,Z7245,Z2777,Z2777⟩⟩,⟨⟨Z585,(R (R Z4014 u8 8) u72 72),Z585,Z585⟩,⟨(R u60 Z1432 60),(R (R Z4894 u8 8) u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u99 Z2233 99),(R Z6326 u80 80),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u113 Z2927 113),Z7514,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u60 Z3282 60) 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z921 84),Z4462,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1712,Z5466,Z1712,Z1712⟩,⟨(R u45 Z2385 45),Z6714,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z282,Z3545,Z282,Z282⟩,⟨Z1140,(R (R Z4751 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨(R u49 Z2577 49),Z6975,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z518,Z3792,Z518,Z518⟩,⟨Z1322,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1322,Z1322⟩,⟨Z2138,Z6122,Z2138,Z2138⟩,⟨Z2807,Z7340,Z2807,Z2807⟩⟩,⟨⟨(R Z617 u80 80),Z4083,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),Z4956,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2255,Z6382,Z2255,Z2255⟩,⟨(R Z2996 u124 124),Z7618,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1016 84),Z4583,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1763 u97 97),(R Z5541 u127 127),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2466,Z6772,Z2466,Z2466⟩⟩,⟨⟨Z340,Z3594,Z340,Z340⟩,⟨Z1174,(R (R Z4770 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1961,Z5960,Z1961,Z1961⟩,⟨Z2628,(R Z7070 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z546,Z3861,Z546,Z546⟩,⟨Z1360,(R (R Z4854 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2173,Z6182,Z2173,Z2173⟩,⟨Z2846,(R Z7406 u80 80),Z2846,Z2846⟩⟩,⟨⟨Z714,Z4155,Z714,Z714⟩,⟨(R u29 Z1501 29),Z5019,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2286,Z6466,Z2286,Z2286⟩,⟨(R u60 Z3055 60),Z7728,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨Z141,Z3433,Z141,Z141⟩,⟨(R u84 Z1032 84),Z4651,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1836,Z5610,Z1836,Z1836⟩,⟨(R u113 Z2507 113),Z6841,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z459,Z3674,Z459,Z459⟩,⟨Z1201,(R (R Z4802 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1987,Z6014,Z1987,Z1987⟩,⟨Z2731,Z7167,Z2731,Z2731⟩⟩,⟨⟨Z569,(R (R Z3975 u8 8) u72 72),Z569,Z569⟩,⟨Z1400,(R (R Z4874 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2199,Z6256,Z2199,Z2199⟩,⟨Z2870,(R Z7451 u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z771 u80 80),Z4207,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1535 93),Z5117,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z6550,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7803,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3266 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4387,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1625 64),Z5433,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2356 109),Z6666,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R (R Z4738 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1861,Z5743,Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z6915,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z503,Z3735,Z503,Z503⟩,⟨(R Z1251 u72 72),(R (R Z4824 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6078,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2783,Z7273,Z2783,Z2783⟩⟩,⟨⟨Z594,(R (R Z4027 u8 8) u72 72),Z594,Z594⟩,⟨(R u84 Z1444 84),(R (R (R Z4900 u8 8) u72 72) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2243,(R Z6338 u80 80),Z2243,Z2243⟩,⟨(R u60 Z2949 60),Z7540,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4491,Z936,Z936⟩,⟨Z1734,Z5474,Z1734,Z1734⟩,⟨(R u45 Z2395 45),Z6738,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3563,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1145,(R (R Z4756 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1943,(R Z5788 u127 127),Z1943,Z1943⟩,⟨(R u49 Z2590 49),Z6995,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z529,Z3799,Z529,Z529⟩,⟨Z1343,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1343,Z1343⟩,⟨Z2154,Z6132,Z2154,Z2154⟩,⟨Z2817,Z7357,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4107,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z4967,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2260,Z6402,Z2260,Z2260⟩,⟨(R u60 Z3006 60),Z7680,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),Z4595,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z5550 u127 127),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6783 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3614,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1184,(R (R Z4774 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1966,(R Z5970 u80 80),Z1966,Z1966⟩,⟨(R u84 Z2667 84),(R Z7077 u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z556,Z3877,Z556,Z556⟩,⟨Z1369,(R (R Z4859 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2177,Z6202,Z2177,Z2177⟩,⟨Z2850,(R Z7421 u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z720 u80 80),Z4163,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5028 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2294 u124 124),Z6482,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7743,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3454,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1036 84),Z4667,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u99 Z1845 99),(R Z5649 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2512 113),Z6856,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z472,Z3682,Z472,Z472⟩,⟨Z1216,(R (R Z4806 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2001,Z6030,Z2001,Z2001⟩,⟨Z2750,Z7177,Z2750,Z2750⟩⟩,⟨⟨Z573,(R (R Z3983 u8 8) u72 72),Z573,Z573⟩,⟨Z1408,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1408,Z1408⟩,⟨(R Z2214 u35 35),Z6274,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2878,(R Z7468 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z776,Z4239,Z776,Z776⟩,⟨(R u29 Z1556 29),Z5150,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),Z6562,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7818,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3169 64),Z7830,(R u1 Z5 1)⟩,⟨Z784,Z4314,Z784,Z784⟩,⟨(R u29 Z1568 29),(R Z5267 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2326 109),Z6618,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3462,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1041 84),(R Z4691 u127 127),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u99 Z1850 99),(R Z5671 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6864,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z483,Z3708,Z483,Z483⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z4812 u8 8) u72 72) u127 127),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2033,Z6050,Z2033,Z2033⟩,⟨Z2762,(R Z7197 u80 80),Z2762,Z2762⟩⟩,⟨⟨Z578,(R (R Z3995 u8 8) u72 72),Z578,Z578⟩,⟨Z1413,(R (R Z4885 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2222,(R Z6298 u80 80),Z2222,Z2222⟩,⟨Z2889,(R Z7477 u80 80),Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u60 Z3271 60) 64),Z35,Z35⟩,⟨Z883,(R Z4419 u127 127),Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),Z5441,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2361 109),Z6683,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z257,Z3503,Z257,Z257⟩,⟨Z1114,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1114,Z1114⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨(R u113 Z2554 113),(R Z6941 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z508,Z3756,Z508,Z508⟩,⟨(R u93 Z1281 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨Z2791,(R Z7299 u80 80),Z2791,Z2791⟩⟩,⟨⟨Z605,(R (R Z4042 u8 8) u72 72),Z605,Z605⟩,⟨(R u84 Z1453 84),Z4917,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2248 60),Z6354,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2978,Z7552,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z967 84),Z4515,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1751,Z5514,Z1751,Z1751⟩,⟨(R u109 Z2412 109),Z6748,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3574,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1155,(R (R Z4761 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1950,(R Z5871 u127 127),Z1950,Z1950⟩,⟨(R u113 Z2605 113),Z7022,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z536,Z3816,Z536,Z536⟩,⟨Z1353,(R (R Z4847 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2160,Z6154,Z2160,Z2160⟩,⟨(R (R Z2837 u103 103) u127 127),Z7381,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z682,Z4123,Z682,Z682⟩,⟨(R u93 Z1491 93),Z4981,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2272,Z6430,Z2272,Z2272⟩,⟨(R (R Z3046 u124 124) u127 127),Z7715,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3384,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1025 84),(R Z4618 u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1829,(R Z5571 u127 127),Z1829,Z1829⟩,⟨(R u49 Z2491 49),(R Z6791 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3635,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,(R (R Z4779 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1972,Z5990,Z1972,Z1972⟩,⟨Z2705,Z7114,Z2705,Z2705⟩⟩,⟨⟨Z562,Z3882,Z562,Z562⟩,⟨Z1382,(R (R Z4866 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2183,Z6222,Z2183,Z2183⟩,⟨Z2856,(R Z7437 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z733,(R Z4186 u127 127),Z733,Z733⟩,⟨(R u93 Z1528 93),Z5036,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),Z6506,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7754,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3206 u128 128),Z7840,(R u1 Z18 1)⟩,⟨Z793,(R Z4338 u103 103),Z793,Z793⟩,⟨(R u93 Z1582 93),Z5308,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),Z6636,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3467,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1083 93),(R Z4719 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1854 99),Z5715,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2525 49),Z6875,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z492,Z3716,Z492,Z492⟩,⟨(R u84 Z1232 84),(R (R Z4816 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2053 u8 8),Z6062,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2774,Z7212,Z2774,Z2774⟩⟩,⟨⟨Z582,(R (R Z4007 u8 8) u72 72),Z582,Z582⟩,⟨(R u60 Z1423 60),(R (R Z4890 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u99 Z2229 99),(R Z6310 u80 80),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2893,Z7493,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R u60 Z3277 60) 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z906 u20 20),Z4447,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5455,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2365 109),Z6696,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3531,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1133,(R (R Z4747 u8 8) u72 72),Z1133,Z1133⟩,⟨(R (R Z1920 u97 97) u103 103),Z5770,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2558 113),Z6951,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z512,Z3765,Z512,Z512⟩,⟨Z1307,(R (R Z4833 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R Z6112 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2797,Z7312,Z2797,Z2797⟩⟩,⟨⟨(R Z613 u80 80),Z4050,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),Z4927,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2252 60),Z6372,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z2993 u124 124),Z7592,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z971 84),Z4555,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1760 u97 97),(R Z5531 u127 127),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2453,Z6759,Z2453,Z2453⟩⟩,⟨⟨Z320,Z3585,Z320,Z320⟩,⟨Z1165,(R (R Z4766 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1956,Z5954,Z1956,Z1956⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7065,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z543,Z3830,Z543,Z543⟩,⟨Z1357,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1357,Z1357⟩,⟨Z2166,Z6170,Z2166,Z2166⟩,⟨Z2841,Z7393,Z2841,Z2841⟩⟩,⟨⟨Z694,Z4139,Z694,Z694⟩,⟨(R u93 Z1496 93),Z5012,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2279,Z6450,Z2279,Z2279⟩,⟨(R (R Z3050 u124 124) u127 127),Z7721,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3422,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1029 84),(R Z4635 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨(R u49 Z2497 49),Z6832,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3665,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1198,(R (R Z4799 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1976,Z6008,Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z7154,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z566,Z3886,Z566,Z566⟩,⟨Z1394,(R (R Z4870 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2187,Z6242,Z2187,Z2187⟩,⟨(R u64 Z2860 64),(R Z7447 u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z747,Z4202,Z747,Z747⟩,⟨(R u93 Z1532 93),Z5062,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),Z6538,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3068 60),Z7761,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3216 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z802 u8 8),Z4374,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,Z5421,Z1606,Z1606⟩,⟨(R u45 Z2337 45),Z6656,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3489,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1098,(R (R Z4734 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1858,Z5736,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6897,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z500,Z3722,Z500,Z500⟩,⟨(R u84 Z1240 84),(R (R Z4820 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2070,Z6074,Z2070,Z2070⟩,⟨Z2779,Z7254,Z2779,Z2779⟩⟩,⟨⟨Z588,(R (R Z4015 u8 8) u72 72),Z588,Z588⟩,⟨(R Z1434 u20 20),(R (R Z4896 u8 8) u72 72),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u99 Z2235 99),(R Z6328 u80 80),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2928 113),Z7523,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u60 Z3283 60) 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z922 84),(R Z4466 u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1723,Z5467,Z1723,Z1723⟩,⟨(R u45 Z2386 45),Z6724,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z290,Z3547,Z290,Z290⟩,⟨Z1142,(R (R Z4753 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1936,(R Z5778 u127 127),Z1936,Z1936⟩,⟨(R u49 Z2579 49),Z6976,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z519,Z3793,Z519,Z519⟩,⟨Z1323,(R (R Z4838 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2145,Z6126,Z2145,Z2145⟩,⟨Z2810,Z7341,Z2810,Z2810⟩⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,⟨(R u29 Z1483 29),Z4957,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2256 60),Z6386,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z2998 u124 124),Z7625,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1017 84),(R Z4587 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 Z1799 99),Z5542,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2472,Z6774,Z2472,Z2472⟩⟩,⟨⟨Z343,Z3595,Z343,Z343⟩,⟨Z1177,(R (R Z4771 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1962,Z5962,Z1962,Z1962⟩,⟨(R u60 Z2645 60),(R Z7071 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z547,Z3866,Z547,Z547⟩,⟨Z1363,(R (R Z4855 u8 8) u72 72),Z1363,Z1363⟩,⟨Z2174,Z6186,Z2174,Z2174⟩,⟨Z2847,(R Z7409 u80 80),Z2847,Z2847⟩⟩,⟨⟨Z715,(R Z4158 u103 103),Z715,Z715⟩,⟨(R u29 Z1502 29),(R Z5020 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2290,Z6470,Z2290,Z2290⟩,⟨(R u60 Z3056 60),Z7730,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z150,Z3434,Z150,Z150⟩,⟨(R u84 Z1033 84),Z4654,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1837,Z5615,Z1837,Z1837⟩,⟨(R u113 Z2508 113),Z6842,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z460,Z3675,Z460,Z460⟩,⟨Z1203,(R (R Z4803 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1993,Z6018,Z1993,Z1993⟩,⟨Z2734,Z7168,Z2734,Z2734⟩⟩,⟨⟨Z570,(R (R Z3978 u8 8) u72 72),Z570,Z570⟩,⟨Z1403,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1403,Z1403⟩,⟨(R Z2210 u35 35),Z6262,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2872,(R Z7462 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z772 u80 80),Z4215,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1536 93),Z5144,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2317 109),Z6552,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3072 60),Z7806,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3267 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4399,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1626 64),Z5434,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2357 109),Z6674,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3496,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R (R Z4739 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1862,Z5745,Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6930,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z504,Z3737,Z504,Z504⟩,⟨Z1254,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1254,Z1254⟩,⟨(R (R Z2079 u72 72) u103 103),Z6080,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2784,Z7275,Z2784,Z2784⟩⟩,⟨⟨Z595,(R (R Z4031 u8 8) u72 72),Z595,Z595⟩,⟨Z1445,(R (R (R Z4903 u8 8) u72 72) u127 127),Z1445,Z1445⟩,⟨Z2244,(R Z6340 u80 80),Z2244,Z2244⟩,⟨(R u60 Z2958 60),Z7541,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z957 u20 20),Z4494,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u45 Z2396 45),Z6741,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3564,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1146,(R (R Z4757 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1945,Z5807,Z1945,Z1945⟩,⟨(R Z2600 u35 35),Z6996,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨Z531,Z3800,Z531,Z531⟩,⟨Z1345,(R (R Z4842 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2156,Z6138,Z2156,Z2156⟩,⟨Z2820,Z7360,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4114,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z4970,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2261 60),Z6410,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3009 60),Z7683,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),Z4599,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z5555,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6785 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3615,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1186,(R (R Z4775 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨(R u84 Z2670 84),(R Z7078 u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z557,Z3878,Z557,Z557⟩,⟨Z1374,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1374,Z1374⟩,⟨Z2178,Z6206,Z2178,Z2178⟩,⟨(R u64 Z2851 64),(R Z7429 u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4167,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5030 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2297 45),Z6485,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3060 60),Z7746,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3455,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1037 84),(R Z4670 u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u99 Z1846 99),(R Z5652 u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2514 113),Z6857,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z475,Z3684,Z475,Z475⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4807 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2003 u35 35),Z6034,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2754,Z7181,Z2754,Z2754⟩⟩,⟨⟨Z574,(R (R Z3990 u8 8) u72 72),Z574,Z574⟩,⟨Z1409,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1409,Z1409⟩,⟨(R Z2215 u35 35),Z6278,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2879,(R Z7469 u80 80),Z2879,Z2879⟩⟩,⟨⟨Z778,Z4246,Z778,Z778⟩,⟨(R u29 Z1564 29),(R Z5157 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2321 109),Z6602,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7820,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3183,Z7834,(R u1 Z8 1)⟩,⟨Z787,Z4319,Z787,Z787⟩,⟨(R u29 Z1569 29),Z5275,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2328 109),Z6622,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3463,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1044 29),Z4702,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1851 99),Z5694,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2522,Z6867,Z2522,Z2522⟩⟩,⟨⟨Z486,Z3710,Z486,Z486⟩,⟨(R u84 Z1228 84),(R (R Z4813 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2036,Z6054,Z2036,Z2036⟩,⟨Z2768,(R Z7199 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z579,(R (R Z3998 u8 8) u72 72),Z579,Z579⟩,⟨Z1416,(R (R Z4887 u8 8) u72 72),Z1416,Z1416⟩,⟨(R u99 Z2223 99),(R Z6302 u80 80),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z2890 u128 128),(R Z7481 u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3272 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,Z4422,Z901,Z901⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5442 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2362 109),Z6684,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z267,Z3505,Z267,Z267⟩,⟨Z1119,(R (R Z4744 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u45 Z1873 45),Z5757,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),(R Z6942 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z509,Z3758,Z509,Z509⟩,⟨(R u93 Z1292 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6102,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2792,(R Z7300 u80 80),Z2792,Z2792⟩⟩,⟨⟨Z606,(R (R Z4043 u8 8) u72 72),Z606,Z606⟩,⟨(R u84 Z1456 84),(R Z4920 u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2249,Z6358,Z2249,Z2249⟩,⟨Z2979,Z7559,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z968 84),Z4531,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1755,Z5522,Z1755,Z1755⟩,⟨(R u109 Z2421 109),(R Z6749 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z300,Z3575,Z300,Z300⟩,⟨Z1156,(R (R Z4762 u8 8) u72 72),Z1156,Z1156⟩,⟨Z1951,Z5907,Z1951,Z1951⟩,⟨(R u113 Z2612 113),Z7023,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z537,Z3818,Z537,Z537⟩,⟨Z1354,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1354,Z1354⟩,⟨Z2162,Z6156,Z2162,Z2162⟩,⟨(R (R Z2838 u103 103) u127 127),Z7383,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z684,Z4131,Z684,Z684⟩,⟨(R u93 Z1492 93),Z4991,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,Z6434,Z2273,Z2273⟩,⟨(R (R Z3047 u124 124) u127 127),Z7716,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1026 84),(R Z4619 u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1830,(R Z5576 u127 127),Z1830,Z1830⟩,⟨(R u49 Z2493 49),Z6798,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z429,Z3639,Z429,Z429⟩,⟨Z1195,(R (R Z4780 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1973,Z5998,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z7116,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z563,Z3883,Z563,Z563⟩,⟨Z1383,(R (R (R Z4867 u8 8) u72 72) u127 127),Z1383,Z1383⟩,⟨Z2184,Z6224,Z2184,Z2184⟩,⟨(R u64 Z2857 64),(R Z7442 u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z741,(R Z4187 u127 127),Z741,Z741⟩,⟨(R u93 Z1529 93),(R Z5041 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2305 45),Z6510,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7757,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3207 u128 128),Z7844,(R u65 Z19 65)⟩,⟨Z796,Z4347,Z796,Z796⟩,⟨(R u93 Z1590 93),(R Z5309 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6638,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3471,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1091,(R Z4730 u127 127),Z1091,Z1091⟩,⟨Z1855,(R Z5716 u127 127),Z1855,Z1855⟩,⟨(R u49 Z2526 49),Z6876,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z496,Z3718,Z496,Z496⟩,⟨(R u84 Z1234 84),(R (R Z4817 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2055 u8 8),Z6064,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2775,Z7235,Z2775,Z2775⟩⟩,⟨⟨Z583,(R (R Z4011 u8 8) u72 72),Z583,Z583⟩,⟨(R u60 Z1426 60),(R (R Z4892 u8 8) u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u99 Z2230 99),(R Z6318 u80 80),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2916,Z7504,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3278 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z907 u20 20),Z4450,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,Z6701,Z2382,Z2382⟩⟩,⟨⟨(R Z273 u8 8),Z3540,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1134,(R (R Z4749 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨Z2575,Z6956,Z2575,Z2575⟩⟩,⟨⟨Z513,Z3767,Z513,Z513⟩,⟨Z1309,(R (R Z4834 u8 8) u72 72),Z1309,Z1309⟩,⟨(R Z2133 u97 97),Z6114,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2802,Z7318,Z2802,Z2802⟩⟩,⟨⟨(R Z614 u80 80),Z4054,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1470 29),Z4928,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,Z6374,Z2253,Z2253⟩,⟨(R Z2994 u124 124),Z7607,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3341,Z87,Z87⟩,⟨Z979,Z4563,Z979,Z979⟩,⟨(R Z1761 u97 97),Z5535,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u64 Z2454 64),(R Z6764 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R Z321 u8 8),Z3589,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1167,(R (R (R Z4767 u8 8) u72 72) u127 127),Z1167,Z1167⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨(R u113 Z2616 113),Z7066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z544,Z3840,Z544,Z544⟩,⟨Z1358,(R (R Z4852 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2170,(R Z6174 u80 80),Z2170,Z2170⟩,⟨Z2844,(R Z7399 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z695,Z4143,Z695,Z695⟩,⟨(R u93 Z1498 93),Z5014,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2281,Z6454,Z2281,Z2281⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7725,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3427,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1030 84),(R Z4643 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1834,(R Z5607 u127 127),Z1834,Z1834⟩,⟨(R u49 Z2505 49),Z6837,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3671,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1199,(R (R Z4800 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1980,Z6010,Z1980,Z1980⟩,⟨(R u113 Z2720 113),Z7159,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z567,Z3892,Z567,Z567⟩,⟨Z1395,(R (R Z4871 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2188,Z6246,Z2188,Z2188⟩,⟨Z2867,(R Z7448 u80 80),Z2867,Z2867⟩⟩,⟨⟨Z748,Z4203,Z748,Z748⟩,⟨(R u93 Z1533 93),(R Z5072 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z6542,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7797,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z803 u8 8),Z4382,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1623,Z5422,Z1623,Z1623⟩,⟨(R u45 Z2338 45),Z6658,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3491,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,(R (R Z4736 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1859,(R Z5737 u127 127),Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z6899,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z501,Z3724,Z501,Z501⟩,⟨Z1242,(R (R Z4821 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2073,Z6075,Z2073,Z2073⟩,⟨Z2780,Z7255,Z2780,Z2780⟩⟩,⟨⟨Z590,(R (R (R Z4019 u8 8) u72 72) u103 103),Z590,Z590⟩,⟨Z1440,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1440,Z1440⟩,⟨Z2238,(R Z6330 u80 80),Z2238,Z2238⟩,⟨Z2942,Z7526,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3288 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z923 84),Z4474,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1729,Z5469,Z1729,Z1729⟩,⟨(R u45 Z2393 45),Z6725,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z291,Z3550,Z291,Z291⟩,⟨Z1143,(R (R Z4754 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R u49 Z2586 49),Z6979,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z522,Z3794,Z522,Z522⟩,⟨Z1327,(R (R Z4839 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2150,Z6130,Z2150,Z2150⟩,⟨Z2811,Z7351,Z2811,Z2811⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4094,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z4962,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2257,Z6390,Z2257,Z2257⟩,⟨(R u60 Z3003 60),Z7640,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3355,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1018 84),(R Z4590 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 Z1800 99),(R Z5543 u103 103),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2482 u128 128),Z6777,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z3596,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1180,(R (R Z4772 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1963,Z5966,Z1963,Z1963⟩,⟨(R Z2651 u20 20),(R Z7072 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z548,Z3868,Z548,Z548⟩,⟨Z1366,(R (R Z4857 u8 8) u72 72),Z1366,Z1366⟩,⟨Z2175,Z6190,Z2175,Z2175⟩,⟨(R u64 Z2848 64),(R Z7411 u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4159 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5021 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2291 u124 124),Z6474,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7741,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨Z156,Z3451,Z156,Z156⟩,⟨(R u84 Z1034 84),Z4659,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1838,(R Z5616 u127 127),Z1838,Z1838⟩,⟨(R u113 Z2510 113),Z6843,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z466,Z3679,Z466,Z466⟩,⟨Z1205,(R (R Z4804 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z1998 u35 35),Z6020,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2748,Z7170,Z2748,Z2748⟩⟩,⟨⟨Z571,(R (R Z3979 u8 8) u72 72),Z571,Z571⟩,⟨Z1406,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1406,Z1406⟩,⟨(R Z2211 u35 35),Z6270,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2873,(R Z7463 u80 80),Z2873,Z2873⟩⟩,⟨⟨(R Z773 u80 80),Z4219,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,(R Z5147 u127 127),Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z6554,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7809,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z3268 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4415,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,Z5436,Z1627,Z1627⟩,⟨(R u109 Z2358 109),Z6678,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z244,Z3498,Z244,Z244⟩,⟨Z1109,(R (R Z4740 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1863,(R Z5746 u127 127),Z1863,Z1863⟩,⟨(R u113 Z2551 113),(R Z6932 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z505,Z3738,Z505,Z505⟩,⟨(R u29 Z1255 29),(R (R Z4826 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6082,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2785,Z7278,Z2785,Z2785⟩⟩,⟨⟨Z599,(R (R Z4033 u8 8) u72 72),Z599,Z599⟩,⟨(R u84 Z1447 84),Z4904,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 Z2245 60),(R Z6342 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2959 60),Z7542,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4499,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,Z5479,Z1736,Z1736⟩,⟨(R u45 Z2397 45),Z6742,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3566,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1147,(R (R Z4758 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1946,(R Z5833 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2602 113),Z7016,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z533,Z3809,Z533,Z533⟩,⟨Z1347,(R (R Z4843 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2157,Z6142,Z2157,Z2157⟩,⟨(R (R Z2834 u103 103) u127 127),Z7372,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4115,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R Z4978 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2262 60),Z6418,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3018,Z7685,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1022 84),Z4602,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5559 u103 103),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6786 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3620,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1187,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨Z1969,Z5978,Z1969,Z1969⟩,⟨(R u84 Z2673 84),(R Z7079 u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z559,Z3879,Z559,Z559⟩,⟨Z1375,(R (R Z4861 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2179,Z6210,Z2179,Z2179⟩,⟨Z2852,(R Z7430 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z722,Z4170,Z722,Z722⟩,⟨(R u29 Z1509 29),(R Z5032 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),Z6486,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3061 60),Z7748,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3456,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1038 84),(R Z4671 u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u99 Z1847 99),Z5656,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2515 113),Z6858,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z477,Z3691,Z477,Z477⟩,⟨(R Z1223 u20 20),(R (R Z4808 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨Z2755,Z7183,Z2755,Z2755⟩⟩,⟨⟨Z575,(R (R Z3991 u8 8) u72 72),Z575,Z575⟩,⟨Z1410,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1410,Z1410⟩,⟨(R u99 Z2217 99),Z6284,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2882,(R Z7472 u80 80),Z2882,Z2882⟩⟩,⟨⟨Z780,Z4247,Z780,Z780⟩,⟨(R u29 Z1565 29),Z5213,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),Z6606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7821,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33331 ok33331)
