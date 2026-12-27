import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 7231916400593078714404) (lf 57349)) (node (lf 125906229502117) (lf 117661435084876) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 7896161336625625464904) (lf 8523358271) (lf 8523358271)) (node (lf 15101296848) (lf 1044949473161969744) (lf 15101296848) (lf 15101296848))) (node (node (lf 109960357789828) (lf 3424567) (lf 9076689888258703278118) (lf 109960357789828)) (node (lf 103915728511141) (lf 9297870667660967264284) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 1130537656016338952) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145189) (lf 8707601867903835865096) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321931657363) (lf 3228023) (lf 9076861034940148318264) (lf 86321931657363)) (node (lf 11289920813158069854226) (lf 8855401012569777553438) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1513271053890756680) (lf 1044920335634071572) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856913489) (lf 7305649320498383061004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410071) (lf 131951999451166) (lf 3825410071) (lf 3825410071)) (node (lf 4362543159) (lf 8265060178308352278580) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054145634376) (lf 1130538757541249062) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16577880279) (lf 8781442893991406600212) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 7674728330355460833316) (lf 1409359877)) (node (lf 126455515504774) (lf 131955757547606) (lf 126455515504774) (lf 126455515504774)) (node (lf 17114325151) (lf 9372081008709192351820) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 1108013062084804712) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3260741) (lf 7231952435987167510576) (lf 24740957888523)) (node (lf 61026184060943) (lf 7822230220953321111580) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416009) (lf 882790748511567884) (lf 5436416009) (lf 5436416009)) (node (lf 62129722466349) (lf 8707655911099364409352) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 9003074065242245660740) (lf 6641530511650192507012)) (node (lf 101716973740197) (lf 7822320301741961707564) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 1130511268676403222) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279994892218925104) (lf 7305739392490930634764) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 101165338640532) (lf 98967723868206) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 8855301946572114755638) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1098975076504469552) (lf 1728715) (lf 1728715)) (node (lf 135256306679992) (lf 9076861015148939018260) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 9076734923155465437220) (lf 13221666949)) (node (lf 3825508361) (lf 8855247886883911794712) (lf 3825508361) (lf 3825508361)) (node (lf 1613893) (lf 9298240000213807661152) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 5460866824533992112136) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3293529) (lf 891809491833110576) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 7896161312436369653788) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747592) (lf 1130485979371716622) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590605) (lf 9076680864566774104072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84023517546404981246148614) (lf 116558433779736) (lf 9076861042636729712710) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 8855446056262632734764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 828752495148040219) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 1062926486464200716) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 123157382692916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 112163071557696) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1071957876786708536) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672121417788) (lf 8707691947592964833302) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 792724802472640550) (lf 11208302727)) (node (lf 26941055082509) (lf 123155503644696) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964839556) (lf 1130500272620437512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577798375) (lf 666607520231620616) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3260781) (lf 8707746009480191049784) (lf 1204243)) (node (lf 4362477613) (lf 7896026205547059920926) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323533) (lf 1071941932995690510) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058031) (lf 1044909888931430408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145159) (lf 117658213859356) (lf 1108015259296120940) (lf 118209782145159)) (node (lf 135802102669463) (lf 117659421818926) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 828753601303609382) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 8781325800401094754324) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362330141) (lf 116561118134336) (lf 4362330141) (lf 4362330141)) (node (lf 8389107741) (lf 8855401031261475225664) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 1130537660042870852) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678910) (lf 9076861016248450646038) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 155655) (lf 3260675) (lf 8707655926492527198244) (lf 155655)) (node (lf 125355869642884) (lf 139651667968076) (lf 125355869642884) (lf 125355869642884)) (node (lf 4228243487) (lf 8855401035659521736776) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 1071971070926241872) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3440955) (lf 936839990548758566) (lf 1138699)) (node (lf 130304007577741) (lf 7084324429206577840156) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416071) (lf 137997837139976) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461640) (lf 6789149491433807593480) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117108525670547) (lf 3342711) (lf 1098979472739041336) (lf 117108525670547)) (node (lf 12282388627) (lf 7084360466799689891884) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 1071941933398343700) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 738667313292935180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759285257) (lf 98967589650476) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 7896161325630509187124) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054145536024) (lf 882802294390292528) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 17114783927) (lf 8707691946493453205524) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 882795695508586532) (lf 2483134469)) (node (lf 3825524773) (lf 139653010145376) (lf 3825524773) (lf 3825524773)) (node (lf 4362543153) (lf 131955757547606) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 1130534364192292972) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270128132100) (lf 3211591) (lf 9002839867066505691184) (lf 9887797121270128132100)) (node (lf 91277957943850287122169870) (lf 105563585773596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 936833944040112140) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 7305739390291907379208) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957683957892) (lf 3539327) (lf 9076870048736472842308) (lf 7822230220957683957892)) (node (lf 134702322573461) (lf 7896125292435443646508) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 1044920335768289302) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074417) (lf 828739305840508940) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 112161863598126) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 116560447045686) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 96767426166832) (lf 1663131) (lf 1663131)) (node (lf 16376463544) (lf 7674584207470803320854) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 1044925282094219300) (lf 1006706695)) (node (lf 7046897713) (lf 7822284261949826400280) (lf 7046897713) (lf 7046897713)) (node (lf 11953940561512800755716) (lf 108862054031430) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 7305541231908302716936) (lf 1892455) (lf 1892455))) (node (node (lf 1215988393071165446) (lf 3318163) (lf 936845488106897456) (lf 1215988393071165446)) (node (lf 8781505959783715651750) (lf 7084324430306089467934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128656552321162) (lf 792718756098211854) (lf 128656552321162) (lf 128656552321162)) (node (lf 9298240007368016167084) (lf 8707754990291166740488) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118207768879251) (lf 138548666662936) (lf 1071965571556163654) (lf 118207768879251)) (node (lf 65424767508519) (lf 7084369475098456277038) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1130512369127571492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 7305658328797149446158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873428) (lf 105565330604086) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 9298077853035035983936) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 101165472677944) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703836) (lf 7305793441184017317910) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 8707691956389057855526) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 8855392002071987912728) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1468229558448218118) (lf 1130511267736879112) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040911047) (lf 8559964864919107715080) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 3285391) (lf 8707755016679445807160) (lf 12013723795)) (node (lf 11216124835161333678124) (lf 7527136360068471586846) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8117504253868195217548) (lf 738675560972320788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374758) (lf 1062924287440945160) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7896026202252887867526) (lf 139648446742556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 8855392014166615818286) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553853078) (lf 891803996086911014) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547829) (lf 6493992585651732906004) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092319) (lf 138551351017536) (lf 6510092319) (lf 6510092319)) (node (lf 16980123837) (lf 9371954901322555981888) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 138001863671876) (lf 14967038111) (lf 14967038111)) (node (lf 70927023841393) (lf 1098960781041369110) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7305739405685070168100) (lf 1138821)) (node (lf 3691372583) (lf 1966192) (lf 3691372583) (lf 3691372583)) (node (lf 12953575599) (lf 138552156323916) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 114359612211280) (lf 1892581) (lf 1892581))) (node (node (lf 2885804043) (lf 3350935) (lf 8781713119864653971494) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 7895981168451274506268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 698140415009931276) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 3375485) (lf 9002902928456405270596) (lf 117108525703317)) (node (lf 64324987412501) (lf 8855247897879028072492) (lf 64324987412501) (lf 64324987412501)) (node (lf 131955422757064) (lf 137998642446356) (lf 131955422757064) (lf 131955422757064)) (node (lf 70926084186193) (lf 747674512547692556) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 466969) (lf 112161729380396) (lf 466969) (lf 466969)) (node (lf 106115288719541) (lf 8855401024664405458996) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 936845489918836784) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 7674728321559367811092) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 9463472261) (lf 3260687) (lf 8781541981979301953572) (lf 9463472261)) (node (lf 3288653833) (lf 7379400274593406222360) (lf 3288653833) (lf 3288653833)) (node (lf 96718788228421268288241712) (lf 139654889193596) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778560549) (lf 1130538762238869612) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3342663) (lf 8560172052492199690288) (lf 112711552835723)) (node (lf 131403519221931) (lf 8855337961075482624028) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035269) (lf 1062934733606715404) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 8781478916191355863048) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650343447) (lf 94568200896536) (lf 8707800060372300988486) (lf 30238650343447)) (node (lf 134702591025317) (lf 116559775957036) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 1130534358420930582) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057660081) (lf 8560181039900245147660) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302683) (lf 131953073193006) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 9298113876334496874550) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 891813891691561016) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 6789149499130388987926) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 1062939680603734052) (lf 1543626759)) (node (lf 3154485291) (lf 9371810764144247308312) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 698139315229851656) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 5534689829625983565832) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 3228003) (lf 9003074054247129382960) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 9297933719155262193694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 882790748645785614) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007367613317292) (lf 891787501600555016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615582834823) (lf 95667980976156) (lf 1062963869859545168) (lf 100615582834823)) (node (lf 65424633159703) (lf 8855301942174068244526) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054807) (lf 1130517866685792292) (lf 6376054807) (lf 6376054807)) (node (lf 13724936101522781798484) (lf 7305739393590442262542) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080563215) (lf 117659958689846) (lf 2080563215) (lf 2080563215)) (node (lf 4362575917) (lf 131954281152576) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 936856485035114564) (lf 14832738461) (lf 14832738461)) (node (lf 9335178535360133824700) (lf 8560181045397803286550) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 7305793449980110340134) (lf 7305658333200028598407)) (node (lf 90673421238057828838834188) (lf 9298167903037351002136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118210990497927) (lf 1130517864806744072) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 675614719486377992) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3408241) (lf 8707800052675719594040) (lf 29139004497941)) (node (lf 132504104607917) (lf 9298077834343338311710) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898083468) (lf 1130500273425743892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144046262788341934) (lf 1098953084459974664) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1677910037) (lf 100066161770526) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 7527136372163099492404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167513) (lf 1044926383417786406) (lf 5839167513) (lf 5839167513)) (node (lf 69826975260727) (lf 738671711339446292) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6510092313) (lf 116561655005256) (lf 6510092313) (lf 6510092313)) (node (lf 12684992669) (lf 112163608428616) (lf 12684992669) (lf 12684992669)) (node (lf 794705) (lf 1130531063107223622) (lf 794705) (lf 794705)) (node (lf 70927023743041) (lf 7231871364596804927524) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 8781478931584518651940) (lf 1204363)) (node (lf 100617059360903) (lf 131955623329876) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 8855401037858544992332) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3547567) (lf 9076870032243798425638) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 95667980976156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028805) (lf 792718755963994124) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930667) (lf 6789194527430081380360) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339626117) (lf 3473789) (lf 936856483223175236) (lf 99516339626117)) (node (lf 64324987297813) (lf 8855301941074556616748) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1130500273559961622) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 8707655913298387664908) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094462601) (lf 123156845821996) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 9298239976024551850036) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1062946279485440048) (lf 1827027) (lf 1827027)) (node (lf 16577896633) (lf 8781541973183208931348) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 10000375941) (lf 3162391) (lf 8560226089090658467876) (lf 10000375941)) (node (lf 7046750217) (lf 95667712540696) (lf 7046750217) (lf 7046750217)) (node (lf 106115624304824) (lf 8855446078252865290324) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 1130538762373087342) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3342673) (lf 8560181059691454447664) (lf 774704907278172292)) (node (lf 105015240155279) (lf 9298077833243826683932) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249747652) (lf 1130537656284774412) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057823917) (lf 8560172030501967134728) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447049751) (lf 105563317338136) (lf 9003056051943247773766) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 138550008840236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319253) (lf 137998776664086) (lf 134704470319253) (lf 134704470319253)) (node (lf 8892402629997261095088) (lf 936825696897597452) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1946329101) (lf 105565196386356) (lf 1946329101) (lf 1946329101)) (node (lf 1564843) (lf 9372080996614564446262) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 1044936279022436408) (lf 6241820701) (lf 6241820701)) (node (lf 70926889558125) (lf 7305703369191469744150) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 7231916401692590342182) (lf 4764917767)) (node (lf 11745452171) (lf 8855337958876459368472) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964864197) (lf 738675560167014408) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986798663) (lf 7231790284410349322248) (lf 7986798663) (lf 7986798663))) (node (node (lf 95667109314694) (lf 3260777) (lf 1098975074692530224) (lf 95667109314694)) (node (lf 62125695688749) (lf 8264925058224903012382) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871749) (lf 1044920335231418382) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143666995246) (lf 936823497874341896) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 109961632350236) (lf 9076861061328427384936) (lf 118208171532435)) (node (lf 101717107957927) (lf 9298059828740921819182) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1107975678689460260) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101521842143284) (lf 9076861011850404134926) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 999903581552459926) (lf 139650191573046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 8265096213702441074752) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1062957274601717828) (lf 6510338079) (lf 6510338079)) (node (lf 115457138711704186097745982) (lf 936831194455736342) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 9740205143286557491204) (lf 3473717) (lf 8560181054193896308774) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 6715326497336932417564) (lf 130304007577771) (lf 130304007577771)) (node (lf 126457260597382) (lf 1130533257969762312) (lf 126457260597382) (lf 126457260597382)) (node (lf 13282160193960349040712) (lf 7231862342004387381256) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980732527781374738436) (lf 3277173) (lf 8781695115361749106744) (lf 83418980732527781374738436)) (node (lf 131954281685166) (lf 139648580960286) (lf 131954281685166) (lf 131954281685166)) (node (lf 62128917192781) (lf 1130511268542185492) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202605) (lf 6789077436038792790028) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1677910025) (lf 1294366) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 9298023803242437673012) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 1071947981182058534) (lf 6510256201) (lf 6510256201)) (node (lf 13798732086116386258998) (lf 747678910594203668) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3020201989) (lf 138551887888456) (lf 3020201989) (lf 3020201989)) (node (lf 1564735) (lf 9371864833728054919240) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 1098987171132375110) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889394241) (lf 8707610890496253411364) (lf 70926889394241) (lf 70926889394241)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 7305703376888051138596) (lf 90117)) (node (lf 125905692565637) (lf 123158993305676) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228309039) (lf 8855392028460266979400) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130531063778312272) (lf 843877) (lf 843877))) (node (node (lf 900803497552822404) (lf 3277113) (lf 891803994274971686) (lf 900803497552822404)) (node (lf 97318390243469) (lf 9371657643955939688476) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528773) (lf 1107970729612066824) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 9002749773083725561864) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516071190675) (lf 3252619) (lf 1062950675720011832) (lf 99516071190675)) (node (lf 12282405043) (lf 9298239963929923944478) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 1130531059751780372) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913457) (lf 7674584201973245181964) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677893641) (lf 138549069316126) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558553) (lf 8855355988668131672116) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792315561036808216) (lf 137999850405926) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16577880247) (lf 7231952420594004721684) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 8560172045895129923620) (lf 2483101701)) (node (lf 126456052375686) (lf 138552827412566) (lf 126456052375686) (lf 126456052375686)) (node (lf 9371810785588483047582) (lf 117661971955796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852597349) (lf 1130538761970434152) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3293509) (lf 7305739412282139934768) (lf 42334217805837)) (node (lf 61026049777679) (lf 8855247889082935050268) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028745) (lf 1130511268005314572) (lf 7047028745) (lf 7047028745)) (node (lf 68726792233005) (lf 9002803816279254106120) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822122132367603810436) (lf 3408255) (lf 9076861041537218084932) (lf 7822122132367603810436)) (node (lf 101716973740181) (lf 8855337969871575646252) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 891797948437413910) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 7674674273965792755724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 828746454143238280) (lf 100067235512366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 7896107283534492270646) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 1130537658700693552) (lf 2056403) (lf 2056403)) (node (lf 16510779576) (lf 1062930884510711828) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 936838891037130788) (lf 13221798021)) (node (lf 7046897701) (lf 7896026202248525037592) (lf 7046897701) (lf 7046897701)) (node (lf 46734412161093) (lf 9372026976508780085344) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 5534653800828964536328) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707908) (lf 3342681) (lf 8707800048277673082928) (lf 918828892453707908)) (node (lf 131404458746023) (lf 8855401011470265925660) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044949476249731208) (lf 738675560569667598) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590573) (lf 882780302345797640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546408279848181766) (lf 117657945423896) (lf 1062958372301406278) (lf 84023517546408279848181766)) (node (lf 9002857885867424645268) (lf 9298239971626505338924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 828752501791981604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515))) (node (node (lf 103914386137229) (lf 131953475846196) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 7822338327135587500096) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130534360702631992) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 8781478923887937257494) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 7231952430489609371686) (lf 13355786375)) (node (lf 59926672416805) (lf 131951596797976) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 828747552714588168) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 6789077433839769534472) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3309933) (lf 9002893914660080746552) (lf 1543675923)) (node (lf 7583703085) (lf 8264961087021922041886) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 1130534357884059662) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735727) (lf 8781713103371979554824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6715326495144419672198) (lf 123155772080156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 131953073193006) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 1130504672680280102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549845) (lf 9002686729286012026900) (lf 16980549845) (lf 16980549845))) (node (node (lf 6509813789) (lf 117660629778496) (lf 6509813789) (lf 6509813789)) (node (lf 12953559221) (lf 9371909865326282195008) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 1107993270875504708) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443547838) (lf 1062931984022339606) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 8781442902787499622436) (lf 155659)) (node (lf 125356406513796) (lf 1736788) (lf 125356406513796) (lf 125356406513796)) (node (lf 8523341871) (lf 8855446071655795523656) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 1130534362313244752) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3473723) (lf 8707908129171172032550) (lf 1006739467)) (node (lf 103915460010125) (lf 7527046286976412385308) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453641) (lf 1130481581190922252) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 7231871349203642138632) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 3449251) (lf 8560181070686570725444) (lf 117110136283283)) (node (lf 16308953267) (lf 7527082324569524437036) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 1130534358286712852) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186217) (lf 7231871351402665394188) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677893641) (lf 100067101294636) (lf 1677893641) (lf 1677893641)) (node (lf 3825639449) (lf 8265096207105371308084) (lf 3825639449) (lf 3825639449)) (node (lf 1549291054011318296) (lf 1130511270421233712) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 16577781975) (lf 8781478922788425629716) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 7674737337554715590692) (lf 4630618117)) (node (lf 2617548809) (lf 138554572243056) (lf 2617548809) (lf 2617548809)) (node (lf 70922862534705) (lf 138553498501216) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315693637) (lf 1099008061853302892) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121271134789636) (lf 3227975) (lf 828759097049808944) (lf 9887797121271134789636)) (node (lf 91277957943850287122137102) (lf 9298023790048298139676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035271) (lf 1130517865075179532) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104396091627) (lf 7674674271766769500168) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957885309060) (lf 3244417) (lf 1071964472044535876) (lf 7822230220957885309060)) (node (lf 103916265447589) (lf 8265060173910305767468) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433477) (lf 1130531059885998102) (lf 7852433477) (lf 7852433477)) (node (lf 132507191877809) (lf 7305793435686459179020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 237595) (lf 1425454) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 131953610063926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 138000521494576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 8560027923010472411158) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 8781713118765142343716) (lf 1543577607)) (node (lf 7046832137) (lf 7896071238244798824472) (lf 7046832137) (lf 7046832137)) (node (lf 11953940565910847266820) (lf 698134917183275016) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7449944167) (lf 8559919828922833928200) (lf 7449944167) (lf 7449944167))) (node (node (lf 1215997189164187654) (lf 3514795) (lf 8707908134668730171440) (lf 1215997189164187654)) (node (lf 8781442908838841073806) (lf 7527046288075924013086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 1130500273023090702) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 8781541966586139164680) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421443301511) (lf 139648178307096) (lf 1098987169320435782) (lf 87421443301511)) (node (lf 65424767508503) (lf 100067235512366) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 936838887815544859) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 747675612059320334) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651873420) (lf 112162400469046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 116561118134336) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 138001058365496) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 8560172038198548529174) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 8781478932684030279718) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 9298113859841822457880) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504451858438) (lf 891797947497889800) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911015) (lf 8707538817509052563464) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 9002902921859335503928) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 7896107270340352737310) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 747682760227078164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9372026984762366017710) (lf 9003083039456151584776) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7896026205551489900678) (lf 94568603549726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 9371900848231422787630) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1130512369261789222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443416757) (lf 6789140490831622602772) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362313753) (lf 139650862661696) (lf 4362313753) (lf 4362313753)) (node (lf 12685058221) (lf 9298239982621621616704) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 936857584546742342) (lf 17114587295) (lf 17114587295)) (node (lf 70927023841377) (lf 1107967980296126486) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7674674287159932289060) (lf 1204357)) (node (lf 6912598055) (lf 2064508) (lf 6912598055) (lf 6912598055)) (node (lf 12953575583) (lf 8265096220299510841420) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 138002668978256) (lf 1925349) (lf 1925349))) (node (node (lf 5033287691) (lf 3375425) (lf 9003074048749571244070) (lf 5033287691)) (node (lf 8707655931444491223180) (lf 8855211860285916020764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416069) (lf 738675560435449868) (lf 5436416069) (lf 5436416069)) (node (lf 16040943787) (lf 8707610875103090622472) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 3391869) (lf 9076689904751377694788) (lf 99516071190661)) (node (lf 31339638464533) (lf 9297969755648862617644) (lf 31339638464533) (lf 31339638464533)) (node (lf 131956429430988) (lf 738675561106538518) (lf 131956429430988) (lf 131956429430988)) (node (lf 70926084186161) (lf 7231916387398939181068) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3825410057) (lf 1409068) (lf 3825410057) (lf 3825410057)) (node (lf 101717107974297) (lf 9298122882434240004148) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 1130517867491098672) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 8560172037099036901396) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 9002902910864219226148) (lf 10000343173)) (node (lf 7046832167) (lf 86871619387416) (lf 7046832167) (lf 7046832167)) (node (lf 106115691389105) (lf 8855401042256591503444) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906709733) (lf 129752775000172) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 3178833) (lf 8707746005082144538672) (lf 95118293049477)) (node (lf 105015240155303) (lf 112160655638556) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 1130533258238197772) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 9002839845076273135624) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 95667712540696) (lf 9002947965552190685254) (lf 47830836387863)) (node (lf 134702591025301) (lf 117659287601196) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1098963531296833558) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 9076689873965052117004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269907) (lf 138550143057966) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 8855401025763917086774) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1130512370469748792) (lf 6510321693) (lf 6510321693)) (node (lf 2056435) (lf 7305658333195195957270) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 1071946879858491428) (lf 2617368583)) (node (lf 11745468587) (lf 109961363914776) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 1130484879457419272) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986864231) (lf 6051198663690790535176) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 3178857) (lf 9076861030542101807152) (lf 96217938911367)) (node (lf 1450033) (lf 6715398556030482104350) (lf 1450033) (lf 1450033)) (node (lf 59928820162573) (lf 1130511268139532302) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879239) (lf 98966515908636) (lf 1098992666878574672) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 109962840309806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667591) (lf 1044925283906158628) (lf 7986667591) (lf 7986667591)) (node (lf 13724936101522781798452) (lf 828740405352136718) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86441664369572064459407374) (lf 123157516910646) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 138551351017536) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 1130517868833275972) (lf 16980353181) (lf 16980353181)) (node (lf 2089087) (lf 8707754997987748134934) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3375413) (lf 8707745999584586399782) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 9372026936926361485336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127007083520135) (lf 1044920334828765192) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190542357) (lf 3482023) (lf 9002947957855609290808) (lf 46731190542357)) (node (lf 105564995961004) (lf 116558836432926) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 828747553519894548) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 5534689831825006821388) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13745439023113) (lf 105563719991326) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 7822284277342989189172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272585) (lf 1130531060959739942) (lf 6510272585) (lf 6510272585)) (node (lf 69826975162423) (lf 6494001592850987663380) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1297071879068287000) (lf 117661166649416) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 16980091053) (lf 7822338331533634011208) (lf 16980091053) (lf 16980091053)) (node (lf 1056865) (lf 1062958374113345606) (lf 1056865) (lf 1056865)) (node (lf 70927023611969) (lf 7305658340891777351716) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 80273610948740) (lf 3227913) (lf 9002839860469435924516) (lf 80273610948740)) (node (lf 127005875364007) (lf 138552693194836) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 8855446073854818779212) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 1130534363923857512) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3178821) (lf 1071947979370119206) (lf 13624270987)) (node (lf 1433647) (lf 8855220867485170778140) (lf 1433647) (lf 1433647)) (node (lf 4899512329) (lf 1130500272888872972) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478797) (lf 7231916385199915925512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108525670533) (lf 3506557) (lf 8707908145663846449220) (lf 117108525670533)) (node (lf 93089501971846011145191444) (lf 9298023798844391161900) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 828747553654112278) (lf 14430150867) (lf 14430150867)) (node (lf 70926083956785) (lf 8781442889593360089100) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101715094446217) (lf 131952938975276) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 9372026952319524274228) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 1130533260654116912) (lf 1827019) (lf 1827019)) (node (lf 16577798329) (lf 8707800032884510294036) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074117765) (lf 3211543) (lf 8707800041680603316260) (lf 11074117765)) (node (lf 3825606693) (lf 7379508360984463310872) (lf 3825606693) (lf 3825606693)) (node (lf 106115624304816) (lf 9372026969911710318676) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443613413) (lf 138004682244206) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095354028164) (lf 3178841) (lf 8707755012281399296048) (lf 918820095354028164)) (node (lf 131403519221903) (lf 131951865233436) (lf 131403519221903) (lf 131403519221903)) (node (lf 936859236700815496) (lf 1107970729880502284) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091597) (lf 8707745983091911983112) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 84022336846697872777953286) (lf 109961363914776) (lf 9076843028238220197958) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 7896161321232462676012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 747687708499165220) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085497268139327664) (lf 8707908114877520871436) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 4093878293) (lf 112162266251316) (lf 4093878293) (lf 4093878293)) (node (lf 1564827) (lf 109964048269376) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 1130531062167699512) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 8707655918795945803798) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 7305703377987562766374) (lf 4765048839)) (node (lf 15772016811) (lf 112160387203096) (lf 15772016811) (lf 15772016811)) (node (lf 954875284611965060) (lf 747682759421771784) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986798631) (lf 8559955857719852957704) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988618) (lf 3309929) (lf 7305793459875714990136) (lf 95668115988618)) (node (lf 4362477615) (lf 8855220868584682405918) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 1130531059349127182) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 8707908112678497615880) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488007) (lf 112160655638556) (lf 9003083094431732973676) (lf 100615985488007)) (node (lf 105015777091751) (lf 9371846805035894243374) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 90170356400164) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 1071934785230585870) (lf 16980549875) (lf 16980549875))) (node (node (lf 999903581552459918) (lf 109964048269376) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 8855392024062220468288) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 1130533261996294212) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 8707908120375079010326) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110511187370119) (lf 3506485) (lf 8707755006783841157158) (lf 110511187370119)) (node (lf 95119232770189) (lf 86871887822876) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575462789254) (lf 1071941932593037320) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175145191) (lf 7305649318299359805448) (lf 16175145191) (lf 16175145191))) (node (node (lf 83418980840616371656237074) (lf 3309941) (lf 1044936277210497080) (lf 83418980840616371656237074)) (node (lf 131954281685164) (lf 8265096195010743402526) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192777) (lf 891797948303196180) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 8707538819708075819020) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 204823) (lf 116558836432926) (lf 204823) (lf 204823)) (node (lf 35737953558581) (lf 7527172400960118521908) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256153) (lf 1130534359494672422) (lf 6510256153) (lf 6510256153)) (node (lf 13798700558169410289718) (lf 7305703368091958116372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3557072901) (lf 139651399532616) (lf 3557072901) (lf 3557072901)) (node (lf 4362592311) (lf 117661166649416) (lf 4362592311) (lf 4362592311)) (node (lf 15101313244) (lf 1130537660177088582) (lf 15101313244) (lf 15101313244)) (node (lf 70926084087873) (lf 9002758795676143108132) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 7674638258362913259556) (lf 155653)) (node (lf 98967590576260) (lf 131955086458956) (lf 98967590576260) (lf 98967590576260)) (node (lf 4228309023) (lf 9298113886230101524552) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 1062963871671484496) (lf 876645) (lf 876645))) (node (node (lf 109961364447366) (lf 3359035) (lf 8707800042780114944038) (lf 109961364447366)) (node (lf 130304007577765) (lf 6420241642551826022428) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 1130538755527983112) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 738665114269679624) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235091) (lf 3277175) (lf 9076870042139403075640) (lf 117108257235091)) (node (lf 12148170899) (lf 9372026940224896368670) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 1062934734143586324) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084202577) (lf 8560027917512914272268) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 3825410069) (lf 139648580960286) (lf 3825410069) (lf 3825410069)) (node (lf 3825655833) (lf 9298077846437966217268) (lf 3825655833) (lf 3825655833)) (node (lf 1549291054145634328) (lf 828759098861748272) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17114783975) (lf 7305739396888977145876) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 8707745998485074772004) (lf 4630585349)) (node (lf 1035927981531652230) (lf 131956428636256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1581121) (lf 131955623329876) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 138004279591016) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652997285959254020) (lf 3342661) (lf 8560118009296671146032) (lf 9887652997285959254020)) (node (lf 91276186993368266130636814) (lf 7822239228152575868956) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614661) (lf 891797947766325260) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016824881924623630630988) (lf 792708309798223880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7822230220957885309074) (lf 3441023) (lf 1062957272789778500) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 112161729380396) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089988771796639890) (lf 1130512368188047382) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192107217) (lf 8707691942095406694412) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101165338640520) (lf 105564793733166) (lf 101165338640520) (lf 101165338640520)) (node (lf 864792845495992472) (lf 8855337975369133785142) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 1107982275759226928) (lf 1728667) (lf 1728667)) (node (lf 135256306679992) (lf 1071938083765469204) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 8707908128071660404772) (lf 7231862348606289805445)) (node (lf 7046733833) (lf 8855256894083166552088) (lf 7046733833) (lf 7046733833)) (node (lf 11953940565911115726917) (lf 9372081019704308629600) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15369543845) (lf 6124949611188743929864) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3359067) (lf 8781587024572645507120) (lf 1171471)) (node (lf 131403384938639) (lf 9298239962830412316700) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 747682759824424974) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 7674737322161552801800) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421443301523) (lf 123155503644696) (lf 9003083073541012045894) (lf 87421443301523)) (node (lf 1499191) (lf 9372026947921477763116) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 882795697320525860) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 7674584203072756809742) (lf 16577880275) (lf 16577880275))) (node (node (lf 846763051944411276) (lf 138550545711156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 8265060184905422045248) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130537659237564472) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527037) (lf 9076626829067826954262) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134610055) (lf 3440941) (lf 7305739406784581795878) (lf 10134610055)) (node (lf 59926672416781) (lf 138548666662936) (lf 59926672416781) (lf 59926672416781)) (node (lf 1468229559387750471) (lf 1130504670667014152) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638257831) (lf 7231799291609604079624) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3162479) (lf 882806690624864312) (lf 10134659219)) (node (lf 62126769446957) (lf 8855256897381701435422) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886822541) (lf 1130537656418992142) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 9003074032256896827400) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7895918115861830975622) (lf 131951865233436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 138550143057966) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951382) (lf 882796796832153638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 675621316556144660) (lf 16980549813) (lf 16980549813))) (node (node (lf 4362330137) (lf 123158187999296) (lf 4362330137) (lf 4362330137)) (node (lf 12953559213) (lf 8855446067257749012544) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 1130538759554515012) (lf 15101321375) (lf 15101321375)) (node (lf 1148555359906676926) (lf 9076870023447705403414) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1161938600137375748) (lf 3318163) (lf 792723702961012772) (lf 1161938600137375748)) (node (lf 1026919682631049348) (lf 1753174) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8523341855) (lf 9372026963314640552008) (lf 8523341855) (lf 8523341855)) (node (lf 942187) (lf 1130537660848177232) (lf 942187) (lf 942187))) (node (node (lf 2885787659) (lf 3506491) (lf 9003056034351061729318) (lf 2885787659)) (node (lf 130303739076749) (lf 94568469331996) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028807) (lf 698139315498287116) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 7305658325498614562824) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 3187075) (lf 8707755023276515573828) (lf 86321931657349)) (node (lf 1089971177462849682) (lf 7896017206044386557996) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1080987069898653896) (lf 1130537656821645332) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 7305658327697637818380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410069) (lf 105564659515436) (lf 3825410069) (lf 3825410069)) (node (lf 4362543129) (lf 8855392017465150701620) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 891809493645049904) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781943) (lf 828743703887020052) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 8560181053094384680996) (lf 4630683653)) (node (lf 7046750245) (lf 139654083887216) (lf 7046750245) (lf 7046750245)) (node (lf 8657575993) (lf 138554572243056) (lf 8657575993) (lf 8657575993)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 3260743) (lf 7305793455477668479024) (lf 95118293049483)) (node (lf 97318524510375) (lf 7527172387765978988572) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 1044920335097200652) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873101) (lf 8560117987306438590472) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 85772107743256) (lf 1098986069808808004) (lf 1237015)) (node (lf 103916265447573) (lf 8855355984270085161004) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 1062934734277804054) (lf 5704818709) (lf 5704818709)) (node (lf 132507057856721) (lf 8560172032700990390284) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 253979) (lf 116559910174766) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 8265096208204882935862) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 882806692436803640) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 9076536757075279380502) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617319431) (lf 3277089) (lf 9003074047650059616292) (lf 2617319431)) (node (lf 7046897673) (lf 8265006119719660945432) (lf 7046897673) (lf 7046897673)) (node (lf 11953940565911115702276) (lf 1130480481410842632) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7986815079) (lf 8707493781512778776584) (lf 7986815079) (lf 7986815079))) (node (node (lf 1215997190170861574) (lf 3162467) (lf 1044931879163985968) (lf 1215997190170861574)) (node (lf 8781505959783715651726) (lf 8264916051025648255006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710789) (lf 828747553117241358) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 9002902895471056437256) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985504407) (lf 86871887822876) (lf 1107994368575193158) (lf 100615985504407)) (node (lf 30239992635415) (lf 7896026214343152943150) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 936838892849070116) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 8707655914397899292686) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8117414155484147122316) (lf 1490998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 117660629778496) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 891820488761327684) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054572732) (lf 8707745990788493377558) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 9002839861568947552294) (lf 13355901063)) (node (lf 90673421184014633310388236) (lf 8855401009271242670104) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1468229559387742214) (lf 1130512367248523272) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781959) (lf 8781325793804024987656) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3342703) (lf 9076689898154307928120) (lf 1220629)) (node (lf 132503030849709) (lf 112160789856286) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132620) (lf 1130494775867523092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080995317913796782) (lf 9076870015751124008968) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 8855256909476329340980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 936839992360697894) (lf 6510272597) (lf 6510272597)) (node (lf 9298262528114529304756) (lf 7305649324896429572116) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6509797401) (lf 112163608428616) (lf 6509797401) (lf 6509797401)) (node (lf 12685058205) (lf 9372026958916594040896) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 6494001601647080685604) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8560118002699601379364) (lf 1138823)) (node (lf 6912663591) (lf 2080894) (lf 6912663591) (lf 6912663591)) (node (lf 17114341567) (lf 8855392030659290234956) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1062977065811017832) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3408193) (lf 9076861025044543668262) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 9297933718055750565916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874309) (lf 747682759690207244) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 9002758780282980319240) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 3416479) (lf 891820486949388356) (lf 117108257235077)) (node (lf 64325255864357) (lf 7822284272944942678060) (lf 64325255864357) (lf 64325255864357)) (node (lf 131956429430984) (lf 1130494776001740822) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722499121) (lf 7305703363693911605260) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84122774184073) (lf 116559775957036) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 8855446060660679245876) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 1044931880975925296) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 8560181044298291658772) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074084997) (lf 3195157) (lf 9076689887159191650340) (lf 11074084997)) (node (lf 3825524745) (lf 7527046284777389129752) (lf 3825524745) (lf 3825524745)) (node (lf 869299194305118384) (lf 9298122900026426048596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443580645) (lf 1099009161364930670) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 3211601) (lf 9002893910262034235440) (lf 112710479093893)) (node (lf 97318524477583) (lf 7822338307344378200092) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 1071941932861472780) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091621) (lf 828737106817253384) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447000599) (lf 98966247473176) (lf 936857582734803014) (lf 47832447000599)) (node (lf 103915996881045) (lf 123156845821996) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 1130537656955863062) (lf 134704470319301) (lf 134704470319301)) (node (lf 1085498367919587536) (lf 891789700623810572) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269899) (lf 139649654702126) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 9298122883533751631926) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 936849887965347896) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 8560036930209727168534) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 1098968477622763556) (lf 4764852231)) (node (lf 11611234443) (lf 7822320290746845429784) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 698140414741495816) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 6124985639985762959368) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 3211625) (lf 1062946277673500720) (lf 783713206178758790)) (node (lf 3288719405) (lf 7527055295275178770462) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 1130512367651176462) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 8707800026287440527368) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782161559) (lf 100066027552796) (lf 1107999866133332048) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 7822320302841473335342) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839052823) (lf 1062939682415673380) (lf 5839052823) (lf 5839052823)) (node (lf 13724936101522781667380) (lf 882783600880680974) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 855771350710796430) (lf 131953610063926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389140541) (lf 139650862661696) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 1044942876092203076) (lf 6510338135) (lf 6510338135)) (node (lf 70927023792239) (lf 8781541974282720559126) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4899020805) (lf 3391797) (lf 9002893904764476096550) (lf 4899020805)) (node (lf 97318390292645) (lf 9372080980121890029592) (lf 97318390292645) (lf 97318390292645)) (node (lf 126458200129735) (lf 1130531058946473992) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908841) (lf 6493992579054663139336) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3178869) (lf 936849886153408568) (lf 46732801155093)) (node (lf 131953275027628) (lf 117658348077086) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750395977) (lf 1130504671472320532) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 7674512144379207122956) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301653) (lf 109961766567966) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 8265006135112823734324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272537) (lf 1062940781927301158) (lf 6510272537) (lf 6510272537)) (node (lf 69826975031351) (lf 6789149498030877360148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 8265060189303468556360) (lf 16980091037) (lf 16980091037)) (node (lf 8657838161) (lf 1130533262130511942) (lf 8657838161) (lf 8657838161)) (node (lf 70926889525345) (lf 7674593222366639472676) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1089541) (lf 3260681) (lf 828752499980042276) (lf 1089541)) (node (lf 100067236438150) (lf 139652204838996) (lf 100067236438150) (lf 100067236438150)) (node (lf 12819226783) (lf 9298239989218691383372) (lf 12819226783) (lf 12819226783)) (node (lf 133056612319460) (lf 1099005862830047336) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 1098969577134391334) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 7084360458003596869660) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 828747552983023628) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 7305703361494888349704) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136348821) (lf 3539325) (lf 1044942874280263748) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 7527172396562072010796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 1130504671606538262) (lf 16309199059) (lf 16309199059)) (node (lf 111225898279995991998988336) (lf 9002803818478277361676) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 828746454143238280) (lf 138550008840236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 9372080995515052818484) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 1071953478740197424) (lf 2056415) (lf 2056415)) (node (lf 16443580601) (lf 8707908119275567382548) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221601413) (lf 3277079) (lf 8781587017975575740452) (lf 13221601413)) (node (lf 3288637449) (lf 98966247473176) (lf 3288637449) (lf 3288637449)) (node (lf 106115624272048) (lf 9372081013107238862932) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 1108019659154571380) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 3211609) (lf 9002902917461288992816) (lf 918828891447050372)) (node (lf 96218744414351) (lf 138548935098396) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 1130538755796418572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091565) (lf 8781532959386884407304) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84023517438318590189256710) (lf 112160387203096) (lf 1044943973791891526) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 8265096202707324796972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 747687706351681572) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 8781713105571002810380) (lf 1990771) (lf 1990771))) (node (node (lf 6241361941) (lf 1474612) (lf 6241361941) (lf 6241361941)) (node (lf 2056383) (lf 7896107289032050409536) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 1062950677531951160) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419772) (lf 9076590800270807924758) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 8560081975002093977638) (lf 9597689991)) (node (lf 1053937981860438154) (lf 7822338305145354944536) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026932878649892996) (lf 1130494775062216712) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663))) (node (node (lf 95668115988614) (lf 3195245) (lf 7674728341350577111096) (lf 95668115988614)) (node (lf 7583703087) (lf 9297942726354516951070) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 1062934733740933134) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 9003056017858387312648) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532423) (lf 1277980) (lf 9076870070726705397868) (lf 118208171532423)) (node (lf 101717107859607) (lf 7822338317239982850094) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 792724804284579878) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662549) (lf 6789077440436839301140) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140077751713934) (lf 112163071557696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 9371900858127027437632) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1071964473856475204) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388927) (lf 9076843001849941131286) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 110511187370117) (lf 3359031) (lf 8781541983078813581350) (lf 110511187370117)) (node (lf 130303739125925) (lf 7822131141761518780444) (lf 130303739125925) (lf 130303739125925)) (node (lf 126458200121478) (lf 1130534357481406472) (lf 126458200121478) (lf 126458200121478)) (node (lf 132506789404873) (lf 7674584199774221926408) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83418980840614172431630340) (lf 3162487) (lf 8781713129760258621496) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 8855392005370522796062) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060552) (lf 1130512368053829652) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856946225) (lf 6125057699778824273932) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759301641) (lf 117658348077086) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 8855337974269622157364) (lf 3825655861) (lf 3825655861)) (node (lf 5704851481) (lf 1098969578946330662) (lf 5704851481) (lf 5704851481)) (node (lf 13798732086115580952630) (lf 8560081965106489327636) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10773348927599370608644) (lf 1671244) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362592303) (lf 131954818023496) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 1130538759688732742) (lf 123709958095056) (lf 123709958095056)) (node (lf 14167680482238421270592) (lf 747687706687225892) (lf 14167680482238421270592) (lf 14167680482238421270592)))))) (node (node (node (node (node (lf 90119) (lf 3227907) (lf 8560081973902582349860) (lf 90119)) (node (lf 125356406571173) (lf 138552156323916) (lf 125356406571173) (lf 125356406571173)) (node (lf 8523341879) (lf 9371900862525073948744) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 1130533262801600592) (lf 942181) (lf 942181))) (node (node (lf 109961364447364) (lf 3391803) (lf 9002947947960004640806) (lf 109961364447364)) (node (lf 103915728511117) (lf 6715389547731715719196) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 85221279006728) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145161) (lf 6494001586253917896712) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339626131) (lf 3309943) (lf 1071957874974769208) (lf 99516339626131)) (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579145) (lf 1130533258775068692) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202545) (lf 8707601870102859120652) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 204821) (lf 95669054717996) (lf 204821) (lf 204821)) (node (lf 4362543157) (lf 116560312827956) (lf 4362543157) (lf 4362543157)) (node (lf 1549285556453179416) (lf 1130504673351368752) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17114783959) (lf 8560117993903508357140) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 9002893903664964468772) (lf 1409392645)) (node (lf 3288653861) (lf 138553498501216) (lf 3288653861) (lf 3288653861)) (node (lf 4362575921) (lf 138552693194836) (lf 4362575921) (lf 4362575921)) (node (lf 7047258149) (lf 1071986464089030764) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797112474035109892) (lf 3162439) (lf 8707691961886615994416) (lf 9887797112474035109892)) (node (lf 91277957880799342247591950) (lf 8855256896282189807644) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147973) (lf 1130512367516958732) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630956) (lf 7231952413996934955016) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 9003083072441500418116) (lf 7822230218758660702340)) (node (lf 134702322573477) (lf 7822338316140471222316) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 1130517865746268182) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 9002839847275296391180) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101165338624136) (lf 109962840309806) (lf 101165338624136) (lf 101165338624136)) (node (lf 499755) (lf 8855355989767643299894) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 1130538758212337712) (lf 2056395) (lf 2056395)) (node (lf 16510681272) (lf 7305649325995941199894) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 1105927) (lf 3490077) (lf 9003056033251550101540) (lf 1105927)) (node (lf 3825606665) (lf 105563317338136) (lf 3825606665) (lf 3825606665)) (node (lf 11953868503918762827780) (lf 9372081028500401651824) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 9003074085041038983332) (lf 6493884492663606050824) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448981879698046982) (lf 3490139) (lf 9002947953457562779696) (lf 9961448981879698046982)) (node (lf 7010555477762724118670) (lf 6420241643651337650206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 1130494775464869902) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167116) (lf 8560181037701221892104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615582834835) (lf 131951596797976) (lf 9076870049835984470086) (lf 100615582834835)) (node (lf 31339772698647) (lf 9372080991117006307372) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 891802896575283236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 738668412804562958) (lf 16577880243) (lf 16577880243))) (node (node (lf 990878240020267148) (lf 139650057355316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 8855355995265201438784) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 1130538758749208632) (lf 15101304989) (lf 15101304989)) (node (lf 139104664395965) (lf 828744803398647830) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 59926403915789) (lf 139648178307096) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468220762355195910) (lf 882790748243132424) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577847527) (lf 7305586267904576503816) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3244399) (lf 8560181064089500958776) (lf 12013707411)) (node (lf 7583834161) (lf 9371765731446508404766) (lf 7583834161) (lf 7583834161)) (node (lf 8707854109071898132676) (lf 1130485979774369812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 9076861008551869251592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7896026205551489900690) (lf 138548935098396) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 7896161322331974303790) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 1130511269750145062) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547861) (lf 6125057704176870785044) (lf 16443547861) (lf 16443547861))) (node (node (lf 6509813785) (lf 131954281152576) (lf 6509813785) (lf 6509813785)) (node (lf 12953559197) (lf 9298167925027583557696) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 107762542444612) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 1071939183277096982) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 7231952429390097743908) (lf 1106053)) (node (lf 1368103) (lf 1835104) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 131955086458956) (lf 12953575607) (lf 12953575607)) (node (lf 1594336947366314084) (lf 1130538760359821392) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 5033271307) (lf 3522875) (lf 1044926381605847078) (lf 5033271307)) (node (lf 6936768500368374268044) (lf 7822194192156302082076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899528713) (lf 1130484879725854732) (lf 4899528713) (lf 4899528713)) (node (lf 15906726059) (lf 7674593206973476683784) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 3219847) (lf 8781541999571487998020) (lf 99516339658901)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 85222084313108) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695729) (lf 8560036924712169029644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 204809) (lf 109962706092076) (lf 204809) (lf 204809)) (node (lf 11511056563710617616408) (lf 9298113875234985246772) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827037) (lf 1130512369932877872) (lf 1827037) (lf 1827037)) (node (lf 16577650871) (lf 7305793440084505690132) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 8707755005684329529380) (lf 4630814725)) (node (lf 3825606695) (lf 139654889193596) (lf 3825606695) (lf 3825606695)) (node (lf 8657575985) (lf 139654083887216) (lf 8657575985) (lf 8657575985)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093899) (lf 3293511) (lf 7674728336952530599984) (lf 112710479093899)) (node (lf 97318524510351) (lf 8265042150715703230492) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 1130531059214909452) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 8707691939896383438856) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17044108140563) (lf 86871619387416) (lf 8560226107782356140102) (lf 17044108140563)) (node (lf 101716973625493) (lf 9371864818334892130348) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852433429) (lf 1130533258909286422) (lf 7852433429) (lf 7852433429)) (node (lf 132507057856689) (lf 882782501369053196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1286299) (lf 123156980039726) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 8855392018564662329398) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1130511270958104632) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 738672810851074070) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 9076861023945032040484) (lf 4764803079)) (node (lf 1400875) (lf 8855301930079440338968) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 698136016694919176) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 630578723212591112) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879698046982) (lf 3195235) (lf 8781713125362212110384) (lf 9961448981879698046982)) (node (lf 8781505959783715618958) (lf 8855211861385427648542) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 1130504671069667342) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 9076689871766028861448) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171548823) (lf 94568469331996) (lf 9076861048134287851600) (lf 118208171548823)) (node (lf 34638307581975) (lf 9371765740242601426990) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151127) (lf 936838890701586468) (lf 5839151127) (lf 5839151127)) (node (lf 68727329169461) (lf 792711608333107214) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 123158187999296) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 1130512371275055172) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 882787998927192086) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 828753599491670054) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 8855446045267516456984) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 936833943771676680) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 9002686722688942260232) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509587) (lf 3375473) (lf 891813889879621688) (lf 46731190509587)) (node (lf 132504104607919) (lf 8855355976573503766558) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 792718756500865044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788374702) (lf 1071931486695702536) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1253401) (lf 98966650126366) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 9297978767246163886132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167561) (lf 1130517866820010022) (lf 5839167561) (lf 5839167561)) (node (lf 2023543) (lf 7674584206371291693076) (lf 2023543) (lf 2023543))) (node (node (lf 6510092317) (lf 1638472) (lf 6510092317) (lf 6510092317)) (node (lf 16980091061) (lf 9372081002112122585152) (lf 16980091061) (lf 16980091061)) (node (lf 8657838161) (lf 1044943975603830854) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743073) (lf 6789149506826970382372) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 8707691955289546227748) (lf 1204359)) (node (lf 10847144912193109417990) (lf 123159530176596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12819292335) (lf 9298113888429124780108) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130533264412213352) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3522881) (lf 1062940780115361830) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 9371720694350722990108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120437257) (lf 1130494775330652172) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 747672313524437000) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3441021) (lf 8707800059272789360708) (lf 117110136316053)) (node (lf 64325255864341) (lf 8265006130714777223212) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080987069898653896) (lf 792718756635082774) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084153393) (lf 8560081960708442816524) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101715094462613) (lf 117659287601196) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 9298167918430513791028) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 1130531061630828592) (lf 1810587) (lf 1810587)) (node (lf 16577896681) (lf 8707754996888236507156) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 891802894763343908) (lf 13221568645)) (node (lf 7046897703) (lf 7895981166252251250712) (lf 7046897703) (lf 7046897703)) (node (lf 869299194305118384) (lf 9371909876321398472788) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 1130537662861443182) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 3244369) (lf 882802292578353200) (lf 112711552966797)) (node (lf 131403519221927) (lf 8855355975473992138780) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035209) (lf 1130534357749841932) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823949) (lf 7305793433487435923464) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836371475) (lf 100065759117336) (lf 8707908146763358076998) (lf 47830836371475)) (node (lf 134702322458773) (lf 131952938975276) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 85222218530838) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587504) (lf 8707800028486463782924) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 9298167919530025418806) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1130517868027969592) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 747680010105831446) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 6789194543922755797030) (lf 2617434119)) (node (lf 15772000427) (lf 7896107267041817853976) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 1130485978969063432) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 6789068426640514777096) (lf 7449927719) (lf 7449927719))) (node (node (lf 86871016292486) (lf 3228009) (lf 1071953476928258096) (lf 86871016292486)) (node (lf 35737416622125) (lf 95668115193886) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 1130517865209397262) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332567834670) (lf 9002947931467330224136) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 100615985488019) (lf 105563585773596) (lf 8781713156148537688168) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 8855337970971087274030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667543) (lf 1071946881670430756) (lf 7986667543) (lf 7986667543)) (node (lf 13724904574675183108148) (lf 8707908115977032499214) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999886538786652302) (lf 138550679928886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 7896161332227578953792) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1130531062973005892) (lf 8523620447) (lf 8523620447)) (node (lf 115457138711704186634616894) (lf 891795198181949462) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4899151881) (lf 3424565) (lf 882796795020214310) (lf 4899151881)) (node (lf 97318390292621) (lf 6346391615862070296604) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661167575174) (lf 1062934733338279944) (lf 117661167575174) (lf 117661167575174)) (node (lf 7584161865) (lf 6789140484234552836104) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801187861) (lf 3195253) (lf 8707908139066776682552) (lf 46732801187861)) (node (lf 1080969475564880044) (lf 131951999451166) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843418185) (lf 882790749048438804) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 8707529812508821061644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910037) (lf 112160789856286) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8855301945472603127860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839069209) (lf 1130533259983028262) (lf 5839069209) (lf 5839069209)) (node (lf 13798732086116386390102) (lf 7305658332095684329492) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3557138469) (lf 131954818023496) (lf 3557138469) (lf 3557138469)) (node (lf 9298023808193998979228) (lf 8855355999663247949896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709958095056) (lf 1130534361642156102) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889525313) (lf 8560036937906308562980) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 872488965) (lf 3326217) (lf 7305793448880598712356) (lf 872488965)) (node (lf 126456052433063) (lf 123159664394326) (lf 126456052433063) (lf 126456052433063)) (node (lf 17114325167) (lf 9372026965513663807564) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1130537662458789992) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3227973) (lf 1107976776389148710) (lf 1155085)) (node (lf 61026184060967) (lf 98966515908636) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047094345) (lf 1130504670935449612) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930605) (lf 8560081958509419560968) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283269) (lf 3359103) (lf 8781713136357328388164) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 109962706092076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 882790749182656534) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991730552880) (lf 7231952416195958210572) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84122707067016) (lf 139649520484396) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526453) (lf 105565330604086) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 1130534360165761072) (lf 1826971) (lf 1826971)) (node (lf 16510779624) (lf 9003074038853966594068) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 11074183301) (lf 3326231) (lf 9002947946860493013028) (lf 11074183301)) (node (lf 7046832165) (lf 7822230218754297856024) (lf 7046832165) (lf 7046832165)) (node (lf 106115490054320) (lf 8855446079352376918102) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906676901) (lf 138005084897396) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707914) (lf 3277145) (lf 9076689893756261417008) (lf 918828892453707914)) (node (lf 131403384971431) (lf 139648446742556) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044945627757707400) (lf 85221547442188) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057627309) (lf 9002893888271801679880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84023517546408279848181778) (lf 1245208) (lf 9003074066341757288518) (lf 84023517546408279848181778)) (node (lf 9002839869819446395028) (lf 8855392013067104190508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 792723704772952100) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 9076861010750892507148) (lf 7986913395) (lf 7986913395))) (node (node (lf 33537050976269) (lf 116560312827956) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466539) (lf 8855337980866691924032) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 1130533261190987832) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 7305739397988488773654) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 8707655927592038826022) (lf 10134560903)) (node (lf 1417261) (lf 8855355973274968883224) (lf 1417261) (lf 1417261)) (node (lf 1026937276696404100) (lf 792718755695558664) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040927463) (lf 8781316786604770230280) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 3244397) (lf 8560172056890246201400) (lf 783713206178758790)) (node (lf 62126769446959) (lf 9371729702649489375262) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724033677) (lf 1130533258372415502) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 9076842994153359736840) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782210711) (lf 116558702215196) (lf 9076897092324469669996) (lf 118209782210711)) (node (lf 135802102669479) (lf 8855355985369596788782) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1130500274633703462) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662517) (lf 8559964871516177481748) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080612377) (lf 1572928) (lf 2080612377) (lf 2080612377)) (node (lf 8389107757) (lf 8265105220901695832128) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 1130534361507938372) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443678942) (lf 1044917585512824854) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 83572078723204) (lf 3408183) (lf 9002902911963730853926) (lf 83572078723204)) (node (lf 130303739125901) (lf 8855148809891132719132) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 1098963530357309448) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 8560027915313891016712) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840616371656237060) (lf 3211639) (lf 9003074058645175894072) (lf 83418980840616371656237060)) (node (lf 3691421747) (lf 9371900839435329765406) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884082760) (lf 1130517865612050452) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 70926084202601) (lf 6789140486433576091660) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1677910025) (lf 123155906297886) (lf 1677910025) (lf 1677910025)) (node (lf 31339772813337) (lf 7822338320538517733428) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510157849) (lf 1130537658029604902) (lf 6510157849) (lf 6510157849)) (node (lf 17114783987) (lf 8707655917696434176020) (lf 17114783987) (lf 17114783987))) (node (node (lf 99517413499013) (lf 116561923440716) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 139651399532616) (lf 4362592287) (lf 4362592287)) (node (lf 15101313232) (lf 138001997889606) (lf 15101313232) (lf 15101313232)) (node (lf 3162371) (lf 6789194542823244169252) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p35466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c37651f1868a088a3e9c7d30faa40f439191f0a59b065c93952cb84b60f2a964d021094e11e2923d24711391df60e181288ef31df43058778a58f198c3c7879708f640fc2539021258b009495652c383a23d12960c66524254afe7fa866504454af632c855308d54aee15b920ea57310842f581d884ef0a1c13b83caa56f232442f52b3915e4acc33c52b58b36139a959c8c911b54ac691d88d2a55f0d8482052ad8c5a14ac2254569895249022b3c5670b3215a2955c06f23dd4aa628d8564a54f14b422552a3a53e4a8c0a052a588d604f4951d29111594a860bf855514ad4a7e32c855908d50dd6336806308f50dce1b983b706e94a76018926ea53701440e8813ca5330144045800ca52f240c41752958026003c0b15293801e0592948c8e910794a3e034847886871e1c3c48166867f0d0c1d7833ea51b1704945c5e10bf14a2603791cca50f053c2f48564a50b04442e6854496f3183c3bb88cf121e23fa584d28516f20f7c584528587aa0f3c1e88b12a50716542c7841b0fc505ae018807f002a02f20b3c16b002e059a908c78924214a0601d8204a4ff0394090527d8a1617fa8c5c5c10bf11b4600c80af23151b3636886130d9923ce48c886791e6219a93dc645041949e629b85aaa4ef025405c5275882e0db2932c0e502c9461615487ad2309218e9328862a4e703940935271812a036206ac09501a949be04a80bc8e8f1d1c186526d8b3a0f2a932c915124504260849264a4d719bc1124c4588223112300c5c10b8611822ffc6010b1e17fa447c92907562264447526986ae499e492888192162202932c5cd22c9072e0d781caa4c7025405d5261836a06bc05d525f8a3a1d2292ec8a924b7243c47b5259812a035a92bc2550035495614e89a4a4a7104421a52518cba11a2927c05b08d5214642888f991d223e2926c0410245492e335861ca4930a744d55247921e2062437c90310dd491691d88b2a487005c00c80d6a48300dc22f47458c3a1ecc3a285aaa47f24343ff51c1a38207f291ec3fd086148ee48688a6a473165c2d484e88f771eac3dd47bd8f560f6c3de52378c4a1254224523581ca048a919c1d90842107437740c38bd610843f240bf817e004406148cd8832233239dc6870a0e1cea918c415245f1ec43bf87e2a45b0f7c35187c083b306c40ec51778bc62fa2622c25305d60b32621c7af0b961d8c3e84c418b761a748bb4be98f6210543f24be798822fa45f287e917cd31066228c430fda3102622c7f10fee3112915ca6f14e21fdc52647cf8b9e1f3a095c7af0f9a1f3c3a0863b0c3904960928013025548a601a843f8c8610f6198820a810f10fc1d6843c810b021c0078084a44f017c04252258082116a402c66d08f1200e00688051005488e34884c8a43f01b490f52218f621dfc3f185990e91469617591a4a43f157c8f0521d883e1f9a90dc63708b1486631c8688a42f0ad490ac6710441484e1ae8222a423106c3f0453b8e561bba29ac5350a7616aa907c665044148363b587a4a417198c23d520986060dba903c041024d202e40588bf0b0d481607281688fcf1ec43f3488391d2220a901c043003546ee28d85aa91f7129c8fb4001801200048dd4835921e20d2472c90d11c9203640688fa99c3338c67085aaa4031914021845ca3ff232445151fd8e660be28ddc0fd2376161a8fdc5ed0b1147e625591f78cc611e242ac52d14a920464088854813b06d404e51f585660ab41e551f38b0e46f422551c791d222fa425d1c7109547c634686e8a3df19c423c51ed8cde088a8f5c0e502c547a628285f8908f171c42351e787e2072208dc11b0212006a8f2c105022a006a0e4c5cd0391478e2e48542a3c319b423e51df8ce211f28eec1af2389476e3388224a3b3227c412c9031049475e1f4843aa38706bc8e151d59142474e474883691bf240c46f51bba37620d2495c903125547463d787cea39f243c44e51cd8ce2088a8e5c8df1206227a8e4c91510c5471e4908910a36706bc8d951c58ba2470e1f381caa383228c4648852a37f161c8dec89d2377243c45e51678ba2459a8dcc877121621128b5c60f22d6226a8d9c5d323651f863d887e0a36f227448788d4a36b06c40da80d6a3670fd40e5471d91de1c728d8c8771216245a8d7c6670dd146b612982c8a357186430d86e8a353184430986e8923f204c48d48ef923e248447751a7a2e624428d2c3e50869468e1ce916ea3430efc168519f816a072a8cec2530529215e42b890d1135466e1d882d0a30f1eac8c3519980ba020400880d6a3130fec8c44843922a210a478d18f0861076e06981da90eb245443a472191e21c828cbc06d08f1465634f826ea3270c0c8c8c25307d60f2a8c7c913112946361f6810f22c9462e0e581c707da049a8c4c2ff06ad461e2df87be919b06c40a681d88de3190422f46ef8dde185c37840db81b6005406e4897925210c440ac815112d200640088cd0c1d46168c087d8a30705440d25181924e21b6479886ca2ff045c0d0486b924221aa8bec0e5003545ee0d881daa2f3146c2a251778e3a1f04478c8f11227245448951759242212a8b9c921123d45c61d7836ea2df0f8c21a516d87d60a428b5c90d119945a648f89211125459e0d780b7108f0fc40e548139026211a0e4c1af022207228b2c1af0391458e34a83c50b55) (ReplayFast.packedGroup 6 0x11c80982af00be018402e8fa91fea3d141a3865d0302155423588ad11d220f40e88142855f404c73e92fb2026011c03580671f523d1481585551cfa064c82182af000a4a6c2f9883f177a1622157c555032601e440f889111860aba995c63326531a3439186caa64f0d1409d5325903e22444588466a57f186c37652a38ab20d2c9514a57a3aa4c3a0bac18d262d03860708e7d207205d44e0c663095e11e247bc78f06e5152e0ca808282eb038473e9039205605d43cd879d2086410481f86590aa61cfc2a58fa903324b047fa805b257a22a445788a7121e2324486889d11ee241c45d87771382020c25a90210c5a14ac3a88a3f8fd616024e0c01d006e4ab4810454b8cb2016494f88af1192241c3bd834506a24afa0bad02b202605d452b867f096a4c947fa819113824c8c81090131ede14b499390410f2e40fc19f8317147e151e2a385910a954c9e32e855306924c5a992d01303224c9298bc52d005a161c45e88c1121e232444e89070896181c3bd4a57a05605d44e0901314ae3fd404180331ede063498b87972652410252bd02b0cca088c041836b006e00cc82090211ede154c296818d14aa295c28d85430b1e15824e0d01302de06547b793271fea4ca48208797208617fc81f833f0be60c5c4e0532980b628862a98a2125794c9e0b78665264b088c1b590410cb2154c5108464a63f4c7c7b79323806601fa0bad02b1f521554809818100b205d47fa865d264311ac510c8a7121a22ec4bec5890be6410a0bac17520563ea42aa90130cfe1a1c6a6822304424c5420b8a21264240149638f4503aa07444be532188520b8c4f191a5132d4c7e071852d0282161c98ec83f177b224446141759f52404c5de816f02ea3dbc98dc03301052ef67d4902b177a3fd480983470cba01642aa846b115a23a441e814101c63dbc98cc03301014c5e7b79013207e0cfc18b8a3a977b1994111902b262a3ea42aa86650446088420b901315d64b1c8028429010e2ef2575cfa91a9a3d140ea81d115d54c563c78566a62700cc988c1871edd4c3698688aaa55f15342a992af02d14c3e01580e30a5a06e407c400b80aa15540e8846b254a22ac005930d920620bc063530b88d24c26065929711554c1e2e681c6a60b184c3765303877e0b1a980c40f06da0ebc21a52ff805a14b4071844b0282226c97ec90d10714be682192f920814bee11a8ff48ea7181c3018559253e0d2c196c8af0ea61dea191c32d06460f2a97cd2bd0aa6229c48688bb055d4bd644e852d121e22f42c552e38d161aa28b5c68b22d54b2614d81cf01a94b1e15a920ea56f4adc45752bb8ab616aa3e9d03d0daf195423440e1a072038430186070c3e4b1c82086d720764aec809879d2592410c81f8ff50c5a013481087d30cc6197c815903d257a154c3ea92f48fa708c4802872f009a1a2425387d320551b5e9638629207e1e7480982351fea199436b92e320554b1e3cb92c7207e18a481d52f7831e0abe2f9858884f30abc13c809904b94bd645787530eed4bce0aa81a4a5e31a34977c6e925bf1dfc30e52dd809e4af2070d03901c218cc96392bb20261e7481f92c91fea013411890050e5e4b7c81092dd2056198c976c4a70d114b7607092c720824aec80992c91fea196c026879d207e1cfc82192bd0aa64b74457865f119240f448392e58faa1dda96fc02525ca4ab296ec0e1258e4aec80992c91fea410432d804d0f3a40fc39f90430fa74af42a988af1192241c3e98776a5931e7481f90410cca088c90983451f524b7c81592c902fe012c96e52df82fe196496f52bba58e41043198235048e3fd480286650446088495d872f068a0ad481e86891e8a01240c992e32056129c810802500f2207c448890920861f543bc92e98a9a11f2963c6330cc21e6c8098235048e064c9718ff5200a40ac111836b0e5e4b1c7d48689113a012c253890f204220640128078919f243c467860e8ea7232448340e1a0761d4c33192e9208203847fa823520261e74821903f0e7e1ee496492eb804a14ac9568751101b203445148fd921a23f2070c75325d24104331903b044608841a284170dae404c90983591f52155c07092c88daf198c110829b2082091c0c9900525760ad481e8f4500921b5c47d90208daf194c345802500f2207c44888ed20861be43ea86d6a5d3198c3cd9013046a3fd4973c2230f1e11f2972c89d121e20646a8c18f00f103860bf804b1aa2353401280791032205c487890d113a20e495684490896050481f84d50a4e14b40708f031ede00e4199801b0252025c0e183caa5bb0094966d2ad16f3491c03c4753a07640ac3a986490cca197c3308ff5207a410411a868b20261e74821903f0aa61f5439f8b788ea7013c97190130f361e7496e9043208240fc7fa8659257a154c39f87b9115222bc48788c911ee241c3a887530ef6149c295852f061e0d448108f6f1f52010496652e3809e08d412381931fea401411092bb05360ad481e8f450caa11a445388ab121a240c40b882f00f2000c06552e1915e1b6446488eaa5bf013c2aa846b114e22b448688e9102e20f496d52dd809e199490982231f520d141af9041253e156445388ad121a23a440b883d02fe4b6e03c800502814b6600c80c0a5af1a3436552d5853e1b62969c35f04454b46012844aa40b065c90252cf8e46)) (q (ReplayFast.packedGroup 6 0x48fe98887530ce21f4c0318221056a3d1403f8fa90fa6038400e803300623dbc78180e3267e4a6491f889aa6230384809824920094ba69748586a5f300b499f52c3803202e2957c063238b19a423c519380c647ba81fc68d0d8d1d4e3a99311207e3ea43e9803300be1d4c0b7807ea07f05ec3a948cb882e464a446c8cb1119229e38186788eef018419647538eee03843e9903f0336404c99687d30eee40fc0cd90130ea640e480247538fa60184070902b0c9e12343bb903f032a3ea42aa846b115a23a441e87530cde088c1108345056a4b0c0a147538fa60184070902b091a1ddc81f81951f521554327846b114e243445d85870a4e162445688e9107a22bc46488db0336404c01986751a9a41042b3834b0ea6050c33c81cf03a2078c37a8f45056a088417c80d50102258430891c508c212e281fc0e120561234327903f1f521554990503fa07e0384815848d0fa61ddc327805f01ca4abc990503fa5f240fa8f6c54d02d140fe7fa87d300c24c8c3bb4a218372029a3bbc7771fea47b47b7902b0fa640fc7d48199144140fe070848d0c9e155423588a7115a243447488bb107a161c99e852f06a24cea510c0e1205612348f68f6f0fa619d402f8a2120821e6481f852f269600dc03f534b8972151c52a4a2181c21234510490782d2006406c4777a3da3dbc070902b0c9e1f4c030832d208212342a992bd115e22b446488e911b6241c41e8777068a0d7499e8fa88eef1f4c030832d20820384111866b207a410c37f87d50cf2181c3bb521d8bce48728f6d1ed26933fd497cc0e1254708dc80951eda0560384809848d1ede193c3e9806125f23ea40718555254611ac82088ad0cde47b297cc7d300c240ac070848d107e4be2996c2371fe947c6333868d0c3947b6474883d23e24cf281cc24901c139f603f801101b120fe1b591ec905f200c45447d381c239f412690130fa6013c41f902a8fa7038473e82391fea09348099039200a35343e9865b00de19c49448fa904420d6c15a8f4502fe20bc0ea931d83a228ca575d31d028120be73e80e1049a404c11c8ff50fa60e6c94447d39cfa063c5758f6f01c240ac3278e7d09221f4c2a6846b1156240c41788a7121a205c11c8ff5049a404c996806b00ce159c7a28079268a000c9a3c29b01954cb60708675098239f4815849104723fd41269013065a159c0cb8a5295d739f40108183205603843278e7d09221f4c2a6934108d51f4e0708e7d2056124411c8ff5049a404c81c900515d60d740359205043a3dbc3e98021114e22ac4868903102e20bc996816f00f14cb681c900501c239f411c8ff500d60934809835d043a0ad47a2829b02ce073c0664aeb81c239f481584910c9e08e47fa8fa915d6019c7a2817f0aaa11ac453890d03a2205c99692a4a68b0d7c950c66f043d2bae7d480e11cfa40ac24882391fea09348099039200a19d419690410ab21304950839b043a0acc15a8aeaa687088c110835923e91b462e886d0a683229c486881700f14cfe31292a6a67741043cc903ea5a70ad4938527980de477a29ec53d24f149ae299844a84f31a3c13c51978c9e11a281dc06b06d649aa3e9c2b70fa540e6070824b1cf924262aa846a91cf4a247fa485b86be4a2241fc04d00963fd47d4865b86ba4a22196c66f25a5038642d80e108fe40e43319197065a40e43ce903f0f36410439f88e70cb6216c070847f00ae155c1a8877b1212224441f933d1ede40ec73e8063263540ee99d9005065a40e43cd904111ce0d443ce903f0e7e155c42d866301c211fc24d90210c6e1a24394872f207a40ec3148652a67b038c0bb8140a677239c81c885b0cc6038423f823111da39f298dc19b26354aee2ae92baa67311fc23c5197a32e3ea299bc06d0abe11ea473d03910b6198c070847f11ce3fd299ac5c90a8923fe33188ec865b216c81c866301c211fc19688ed80c611e2196c8ed065a3fd2476d03910b6198c070847f11cf01bc23c46538ca61a2c3bd88cf11fd216e81c902b266e011c42d8e7d00be01847d48ff50cba23b4809879b0f3a410481f855506a2239a95bc7290d1123b6815933710b639f40308ff50cba01747a2805f1f52011c81c834711da197c330903d20820a8c2ac92b691db4cdc42d8e7d00c23fd402f8fa9068e40ac32e805d1e8a011c070847f2072120c2aa93352042401431b86890e5240f415192b691cf1cfc3bd890511d222b4236485ba056123c0704833853a197499c88e711da240c44888ab10b620cc23682170272033299ad33700c24cd299cc68b0dfa1b6246ec90f11b94cde99b902aa56f085c95b846ca66f0384241902108fe123c9998e7ca66b08bc7fa5333806e0202998c62d0a661d5a997c0cb1057243441552db9206239a5dec2650c56135497148858032037a2fec5e30bf90abe49088850755038681c80e1008e0abc037806d00c63fd47d48e7d177a1e6c3ce9041207e05fc1a8865b0aae1cfc3bd8905121223a4448881d107e4b6a996c00500f12ef60378ff500c60cb673e823520250abe0708047207240ac1578bbd00be01847d48ff50cba1e6c3ce9041207e155495e873f06a20cb2005c17b00154bee20a843aa5ef038c0bb852d005a03f25ded03901c20abc8158e7d0f36410c82092dd0aa6229c48688bb25ed0ac615883ca91874c2436b42afa056) (ReplayFast.packedGroup 6 0x5ec2c44a21805a022c2688a20a6431554506531f82f615544a1531ba38e22b292fd2bd0aa6497a98bc5c50f914c4e3118678a62318843868678a61f0ccc2a048b98be2061c97a482989fa029c41488b8a5eb4bd444853078cd211f297fc52f0b154be62e08542a5d717042d54137826e200a974c89b25cf48ec47352dd884217ac8bd410b821603aa802c02b20094b26316844aa58f00dc960c63708b92986530919514654ade0ea8419083a0872952c3e722c94a8e20981d4a53300b49564fad8aa63eb292fc8ad238e1622928c30501d52d865b08139169548fe0308080a45b277c913c1ef12b9484e01880809e073c0c80a8fef04663ffa8f7c603089147b62e485430b4213a28f0c59b0bf1476e0308d4ea34b15542ab9034a33f221c44f51958bca075a8c4c8d30cf1461e11b8ff2a2e314fc378516380c611da821c063241541062f581dca07b131c04e4d499a8e35242d55039a5220032815c4490c0611a2810c66908f5404e8b88436a00b134491b47418f521d043d34ff58c7a11727d4c05f01013dbe2f2917a9e8b171c0e34f438b321512781cf03200e08bc7fb4f03846e09247f64d4f856e353633582209883474c0064bbd8ce211ea490c17725fd037603280dc9067014c419491580b24a92487c49b25d524363d58c409217061c98749058f6a458a481c3df232923a6018807e91a3017403f48c98cbe4ada462c6fd177923063d5922c916f17448cf47c38f561f0a0e0c1ab038122661bd918883a706b40e941db883a076a3edc7ad0fb51f5e3d687d68f7f1eac3df47c18f561f023ecc7ad0fb1224624c92f890932264424480f9122203a414c8911051207e448881e915f2324460488b919222ba43bc90b10ed202648a88088b1b24842c6487d924221f2444c8e912092136474884c910f240c45b4823921e208a180c90d06011ffe48687fe8c1f2344307458d918a16321d5c889075521c644583aa9013221c1d5430190e20c02006c8090019201e403800c8fff1ffc006480f901e00326a5c61b0d91295e0d7930694ab19a423a46d780aa1b5a518c48f25b925f63d9925e91cf016c92847cf8f5e1f3a463c411234922fe03592129147199490c4847835e211a075c1b301d51d263d987488fbf1ec43ef47e38f621f8a3f2c7b10fc907160d781c4838f06bc0e341cd835e073234ac7b50d291f363d787cc8f971ebc3e547c98f5e1f220ebc1b103ad07760d881dc83ab06c40ea47d18f5e1f4244ec3e1230d20fe035883e90bf19b499b483980d64b023e9c067258d030e3d880c28ea701bc8ed40e180aa016c7a140cf89be1172044c0cf0fa6022402f875301c219d4913807f006e12e241bc51b0ac11d4e067902b0ea6016c7fa80551e8a1f4c044805f01c206648098249200a0ad406ec0dd029a0872418c1450035201637a86e8819f033c0b787d30112017c989807e819f033c3e9808900be47bc0678831100a404a418d32d01c120163e980890332017c6a680e101064c6c01b80311ede4084781852d093206e452a930714611bfe0cc9226819f1f4c06780890a9f017c01981bb832a01fa067c7d3019e3fd433880e10952408423f808900be3dbc29692f9113a243c45e92e8819f06ec3e980330112033c1bac05f00fd06ee044921f2082038432881bb0fa612a4810862508fe017c7b792f9262e228c2a688c908fa236c33486790dfe40f20ddc34511ce033c0dd8f6f0fa6022402f932283770d14044847f0fa612a481080e1019e017c29692f9113a243c45e807f0b0e004c8f640cf81c202243e98199254502267d480cf00b240ac3e9808900a23d143388299200a06ec81c90128533018415a8220819f06ec3e9808900c21d4c067867126710a4e14983b105310d3e3c787a4837b03b40d041bb9f5205ec0708fa9037601447a280890fa6018402c902b0ce2088415a9005058a40f438187772082155c326847908fe12a481086250cf2236447488bf12f906ee7d4817b1f521f4c04487772082155c3a99289068a01840dd837508fe12a498f9020837702243e9875325120d1403086710eee41047d4855701c2066c7b78831204212a423c40899f5205ec3e98fa91fea02249a44091a55a46f42c5408981223dbc019808900ae1d4c031807e8123015c3a987d30112018c3e98a5700fd022607080570ea61f4c40284a9204211fc03186511a9e352c0cd8f6f01c614b497c802d1146226c45088c9121a23a442f87ff107220dc006930f01f2022478181bd037602447a2834f0a9e0d448f090408a9f015c10b92c902750d3e2a6813d039e035a1a6c06308f9024e37b86788123015c0e8929b0126024409d85510a9e0d341a7888d8b1a0eac44688c6900b1f4c402819b1ede295c02b875300c6020252bc7d3006e00c4821902114ae3c0a821c7d301c2007401b9021107b126499f48058fa6015c3a98063107a0d444029040907b015c1bac75306ea1f4c03180e12636020c7b78037204220c6312849925fd0dd61ba87d2819f038480980cf26590dd62a6855706ea4102067c7d30ea6018c3388479247e4c443a986710fa6018c11082b51e8a0acc14d9289068a3ea4809818100fa410c82083710aae0c2400d808903a2050c41e88e91062033a821c7530ce21f4c03192e68dff038437f9042a47f1f4c3a98063247e408401b84a90105))) (q (q (ReplayFast.packedGroup 6 0x45049448bbd02aa0e6c7f0910100a20c4c5fd46ff8dfe453a414c1d112ed1bfe2808053212a018424f849322b24ddc891450180a642548ed915d00c2242c7ac86ff2282015436b88ab252e221c4148f3f011620f48a780cb0536483c280483d80a642540308aaf224606ec7d088291e7e009c4858f5923b6457437f91410dae22a48e7852d107a112c8ac861f0cca40e625b8ae18e661a22557c03709660202414c90b1eb2014c84a91db22ba1bfc8a086d71152473c03081bb1f4200c40408829096e12cc8ac8891224520a6029909500c2242c7ac91db22ba1bfc8a086d71156221c8a7882926ee14068ac87010a012456322820890531bfc4858053212a476c8a7806111d205bc7ac915d22821b5c45691c703763e84891852d0be2162a37fc053212a476c8ae806103763e8437f8f3f0062020425484af095a448c8ac914f0c961c0431293528dff014c84a9289068a01840dd8fa112163d6404580270dfe12b45de80850a9a05bc0aa8fe100a2038c81c81408dff453c2f881bb1f4206e44858f59229e014c84a80270116027c03088290996134489180370952116c5de8a57251a2aba029c05303763e845709159122a017c9bb9123005a14b437f84b7095e453c8a088e71152473c22584470c3e18c4268904f1e7e00d4530c28304111bfe48a805f01021bfc01a91010452413a48acae122b23f8453081bb1f4205dc071805312163d6432e855503a22452570c05303763e843288237045a44048279229006a457c2978ae1228247ec7f0817725d324242aa880b901622b2417c0e30116009c41751fb80be066403f4ae180c6020445cc4a9095a22e2417c82f1211287e01a820480a711fc0299159091a12648a0912300c64cca029ca1f229e11fc4858f5900a606ec7d0873315c2448c241852d2282018c33180810d1200d40188635209e3cfc8af85470632022c5fd8fe10dfe0cfc4df4bfb805a038c62092f695c3287c8a7873308fe242c7ac805303763e8401b863726ee033c344806300be3cfc32491411fc2022c01380e30aaa203c458846c943f11fc24f848922b223fc8a0437380c201fa0ddc03306e63f8402f81ba86e704b4019890b1eb2074450f914f25d245042b3855517f6456425b8733247e021484a819b22020dcc1a38ae1232a14525fdd2e9228215540968567143e453c4858f5903a205ec246864f1212245445488ad111600148e791c711b62fec25991230c4a1124265931b23f6144a98dc6f50cf14ba650f914f0066018c9b84a1f8066287c8ac89612282475603191d3895e0202530d1411383018c4e04a1f893e17c44858f5909e607440bd812d006629840cd910112c2450450f854d00c6020425488b9239b477c84a4a1f80c6127c4858f5903a205ec028932d11764bf411b8143212a0d148e64961825a118c2aa85671419242e02e890b224600dc9bb808100fe456423f84b309524dcc8a7914112c23e840ca931b1fc1258602e890b22464ddc8ac936d1e7e00dc04084a9228212cc8a791d31fc2159c2aa80ed0be206e450f8f4512c1474e02e890b22464ddc8ac803700fe06648808237212a037615a80dc921701748ea847f26fa44049bf909525d201fc0cd81991f423f849ba88a926f222848e9890b1e7e4db48ac84af228219744845379a6fa440402e92e900fe066c7d0852d005a475423f8891089645643189379209d4dd69be910100ba4ba403f81991fc2066c7d091d508fe473c41a937512163cfa974d37f212a475423f801d006a00cc8278fa10c6208b48ac84af228214b4974844aa6ff4df488091d508fe01743e98299056a4564338821d0c4a45041a2835d1fc239f402c819b1f421554490537d80ba38c4717937f209e00d49bc9159046e425414c82b50c220874104820b06060a0413a83cb0832036a9bcc05d006a01fc8ea847f088212bc25b86392282453c104820b05060c3c79f84eb09a24de47d081951fc2159c2aa8a00a6f300ac0b7852d266e4de445051d580ba020400e8035006600c48278fa11e7e18c49be91d522024dfe121822922b21f4c84a51d58dfe3f84296890b23aa112a9bec05d26f712648ac84930906453c8fc9140a6f3474c0dc80fea6ef00dc25a8080a6eb00b429684470896132c318929d0506413a9b9c6490ca20a6484a5371895a02029b6c095006201749b6807f209e0a0c94080bd01724dbe08783ed0ba245929b6c05d045a4b4c84a536b8576036245cd14f224608b411b904f220200d445c8fa126d3066c03f44f190fe0d5a275c4eb0b2613c299bc02d266d4d9e35f8738844b0b1433582249a9b0b146a64fad8aaa3eb298dc555263624229b2c62526a24012484c059121122263ad861c8ef71cfc956877b111222828d2c3cb04ff09fc34791a4a6c700ac268936189fe22d445991cf247640aa984c0550dae0a84984535f8cde08829aec25b0c39181630284fea6b7155c3bd535991aa19e29abd2b308d114fe29f8460a6ab0a844d546058c9622cc44388e511ae1b643028678a34b025c12e4fa7a34a3e9a066c05101994d4e4489351a36e19e29a7c41308754d363b58540a697221c280c5f10a014d268cf9004a3b318ac045802b04ca02a48ec8448a67f16642a140cd83a2033299dc4cf246d4ce629681770b0d4916473924509f94c6e98d932ca66f14b4223532d8be2) (ReplayFast.packedGroup 6 0xcbc0c58fa085730034773817d02e644041978fa0814b0034773828702de007c7188e2f047209341258245212a4404869904f0572005c037806b00ce45047f08f5902e6022c36b8fa111520cbc41182050242097c0db80a48573242c9a1861104160824190827523ea0f2c1ad821c850f0034773801f1c6238bc15c9141050e3d6402480791032205c411882b1172456411c824d0496091484a910121a6413c490c06f0ce24d0c485c2810656081245cc00d1dce022c02488b9209e08ac84a806f268e483a45cc663001a3b9c00f8e311c5e18e4104825f0152132c341912309a2453c25586890e66434c118909500de20f2341c4a708b90a1e0068ee7003e10cc8ac82870566434c8a787d3212a08ac0268235209e01e48808639103a082c8e3832f06623e848af91610bde4bfa219c069001a3b9c11c824b212a485c86942b9801a06f477342b3801a3b9c7188e2f050e434c3e99095045608d482791010c72082c104828104ea0c841e582b9086647f2143c00d1dce38c47178231047a425482780671079073e00f827a837b1954027801f268211a2005d15d001a3b9c7188e2f037a413c122822b047a09040119159212a434c88087d3107219947ac8fe100160a1c9a1806f2282073c066827a839f0034773847f0916121c0e7427b809222e2005c00d1dce06f4827822b212a08f4869824522b21f4c7ac8241220220e47f0800b02f2074413d82b303aa0034773824522b218dc8918241220208f4869822b212a24bc4b581f712de0e741c982fb25121a0c8a0848712e9002e48583ad001a3b9c3e98f5910723f8433281d502f2074413d800b04460e6c497427b90723f840068ee702f2199413d821e921720e47f086651c6238bc9a1800b043e033413dc2f3072e24fa066c00d02f23b9a005d15d0fa63d6403791410caa003477388391fc2199414d800b229e122c36b88ab252e0332005c7330d1211fc00541bd801a3b9c4859101037a425411c823104f5242e0068ee7048e093413dd0d322b20a0c0f941bda2ba00347738e311c5e06f448590d30496456431c883d1072082c10480671fc20cbc190827b1eb23e841e582a102e60e847f08a39083a4c72485c1bd0506082494086110c260c849a191f5002a087c12e835b079522e69a086d6837b0cac0de484d910e13fa413c643041520862c78564900f0fac8ce47ff829203aa145c03500c220f20f9c6390411031e0e8808b04c200a402881b9014a2084413882b109a031c16d81f2804f16642fc400d804e003209ec05f26ed014e3b58546804f017c02990d31c6238bc013904f006a47ec8808249045e242a013c23f044e08ec8ac909510724402006c00d1e7e00c409e914100c6009c8e99158837b0a2c1024027827a450403180270a9a47342a687ff22c5009e02990d3004e06f23ffc06308fe22e2013c13d2282018c7f080271eb201440068f3f00621ffc23f84a92246189403f9289068a24844f18fa08fff04f48c99140839f453c8918637019d06f61199094827b25847f04027801a3cfc0188fe100a6434c02e808100fe11fc09e909500ae06f48a085550cba11ac454888b239e236c117910103363e841138027209e456491484b522be4a6489141bd80a6434c257823322b104f602e800d1e7e00c403f8081012a014c8698d4d22ba04f48a084a9095e12b433892890036448c8ac87390442105c184870306e2066c7d080eb0a5a147c50c413d80ba35348ae800d1e7e00c4040847f012a3f840298e311c5e01642aa865508d622a444591cf11b6009c8ac84b5107a1994891904f044218c40178449057a132c05e926307e20a4207cc555091211aa006c00d1eb203e402e809f00a6434c0408037006a448c827829304c24dec4c740f9801a3d6402e809f00a6434c07c9141095212bc256912322b2453c275871909a2281439c82331a9a425207ccfe1001a3d6423f846300b215542b380f922b2193c01392b108d503e604f84b5096e448c8a784eb09a22802013c05d00a6434c1248233047e440484a904f1a9a48a48ae915f0e064c4a006cfe1011603e423f81bd039e003409e8033004e01fa09ec05100a6434c0318061228242542aa865d053a4c342354027818a014c869807b03364adc0ea91010852425420e841324a900360e7805321a6022c7f08fa101c605dc0138051001a201c9489297027604f406383450aaa0a6c14e91410ea642520dec0f91fc206f403e807b13c63e8407180270ffd278e02990d31c6238bc0cd910104760924117904f1217456441e90948fff01ec0b7808b00a2027c3ff8fa103a206e44a6800d1e8a295c948897f12f615b494d483d8cca18e441dc2230442082c46582088fff05bc028805321a6066c88081d1049208bc4019159212a20ec3329327044506f607c808b1fc201440de91410ace4c7a37fc645041506f604f84a9095e12b48919159229e13ac01584d1200a25dc49e889b025e1ffa07cc08500a6434c0628fe101f23e840cd9101085207440de808712e514061dc8294837b07540eb9195082617a44ed89e50ae6278a07cc16f00a6434c0458fe100a2038c01381bd037203e48278261014a06ee412880681f33f84071922922be14bc62080f880a7242c7ac81bb1f42014c84a80610a0211fc37f8aaf0102021489180350062413c79f808b0906)) (q (ReplayFast.packedGroup 6 0x45f29a1c3a3010d4d0628885fea66f1af48e85333865e00fc105532f80da47aa38ec71d0fb14cb6207839908694c9e2f288cc911f1eb43ba82ff111d4c7e207839908714c76336847490f70f6c3a780f7063e21ec43b8813122e07043e1809f0d2e0a528d8d1b1063d4c4e28d8540a61b0ee414852ff813e070297bc11d22c92b163518ac4a5db0e7c04352c9a34e1efa95fc7650f994ade3b187cc911f223c3ed52b1882210ea935c5c7254949563ba87d6a45717842fd521787ae16d405191fd81ee07028fac5c10bf547ce8d4883ca36f19b44764ff580823fd28bec61b0d8d45be207839122dd458601f8204a2bf0e640434f07881a074c3eb812d0ede0dc2726ce4d1e0e090479251598c72081a8a7c5c723852cde59b8c0f01462aea8a0c5c70395448e0368476a203103c1cb8438a1a706549325095831a14b401691f2a09f18e4821c03504113e8625790429dcf01948be4d4d81ce0c32112c06704492216032888502d921c620182a910da21c2500c5e30fc50afe03491c4856714cc964400da5ce205a005c2bf00160034773890b212a08ac159904e9217019c6a642b3857e002c0068ee7046a08e4118910122b2434c8ae86390e523e843ce916103162804159820b1216453c1d0839f0f9617bc2ff922a94030afc0058011001e4daa15fc00d1dce03f484a82bf0456280401f904e9fc30abc430826e94030afc07e9095001a3b9c11582350472413c8808a0122b13d6630c92be9c631c9c34442bf81fa42540068ee7057e08d488040218042126c9534bfb807608224f1c643040d20f632f8688903b18dc97642bf801a3b9c7d080fd212a0afc11c915886b719148db42bf81fa42540068ee7057e08ac82742bf8016197c0068ee700423d640248639057e434c4f1879d22c2457c0c5852f00f2206440e91cf238e4ab42c591230bde0a1c8a742bf81fa425400682311dcd03f60068ee71eb201241ad90d301fa20f48ac914122022fec41c879d1fc2457c15f8fa102e608f482788a308fe01e440c881d0a5e473c8e38587255a155471842bf907a45648a0910106b6434c0068ee7057e457601f8a00a2830034773835b048e434a79fc5e922f51d0e3a1830c9c63448c2539140907b0034773835b0496434a3bec0390ef920ee322804310750d6601f8643066e082a161c03d08b50ae6322804308c103f637a800d1dce3d641ad90d3001619ac8fa91590e4e453c8b091fd220203f411086e305720afe11e904e857338c4717800b0cd6088c1ac822105860afc1e5914f0c7220f48ae832b0076448c27582071e7e0f941f984d11412281c3f689dc81fb47f488088391fc22fec0068ee70092003c0379141091608f482782b90c72280410580791f420c3c19888191036038c8af8835110e03f427f85270a66132c2309122a3fb00341238ee6a3eb00341258ee686b7002c335800d1dce38c471782b70442087c00a800f23ea1ca48ac824d048a4404827835b06b2242c1e5827504bb1a4c12e51f580160adc335930500160adc3358221001e087c0068ee7001638c471791f522020904827820904160a0413a83030796106c377413788ce04dc06451f587320be28e9c2b505e94736072832f024d46de021845ea33b46dc2245193894a033a8b8c6370962033a8aec043107931060209170819f00f406746838c6e1a0a5fdc00d1dce00740118021209e3e84500c639065e082a490c06f11f522e603691f6900f18c422444338cc610ca143c73309621a220e7c4c50d2903363318688814b0c0c1b8400ba2ba0034773800b003a02948ac8287039e3cfc01e803b0072448c8278fa1045608f41208631212a434c88087d310723d647f08049019a01e440c91cf254d124639982fa850f0a1c86988070922448a403c63713c51246006849b1dcd0a1e0068ee7047a413c021849b2245073e0529159003a003c0068ee7039e434c1188247047a4254880904f1072010c01f8fe122463e84025817300f220648e7800d1dce06f41439140839f02948ac801d001e003477381cf212a08ac11a904f2202010c01f91231f42073c84a800d1dce01340c580791032473c956879d22bd10ce255928e850f47e48a784d1266d073e0068ee70fa6483c7ac829b0092022c0e78079265e205a0e7c00d1dce22e40068ee71072064c88040a5803a003c008800d1dce08e4126824b048a425488090d3209e010c01f803b22463e8479f849d014a450402781cf1fc20d7410e829b056a3d6404588c2839f00347738173039e3d6415a80d8814b18940068ee7093a0914827824b21a609348808239212a38c471784330cb619c47ac8fe1268601240b98281065601e410388190c86473c935915e801745740068ee71c6238bc0058f3f014a0a1c827880722b208e4126824b0922425488090d312424502403c287209e11fc0068ee71c6238bc31c820b0412201c8808247046a434c84a883d114601bc5004807801a3b9c4f190d3100e08c484a8665072a087a500c7332282122c8a749e388fe0034773848f094245048a7866315c10a1e0068ee708fe09141159159212a0a1c8a0806f23ed0a1e006848f1dcd02960068ee7050e02948ac82b9209e08ac1209095220220e445cc1791fc10ae60068ee71c6238bc31c820b05723f844b09095046a22e4880496180d620f245cc00d1dce) (q (ReplayFast.packedGroup 6 0x51b6a239455058a0ecc1e28295188651ac2d4859728e2110426a84ef28d951c6a2f8c67096251be11f8c72a8db511ca2a82c507660f1414a8c4304ca2642a35c26507660f1414a85a90b2e13b463784d313215166633804118a209948ecc1af03722a326bec1af28b1310e2d48597189600dc01a803309de5114649823f195a310c6e88c8d1942343e2cb85a50a8614b45934c43991a32842cb85a5096e1c9c8fc8ca5197e150c38984830a5a300a162c2c528aa092c656865f195a0ecc1e28295046208f41238c95192632741118639072a081a162d455288e0ecc1e282951886343c6be91d904963364a2782c528d308c46b851d9849647646ea804328a708f46a951d9890e47626becd7d049637ba6f5c4d5093a11226bec5a90b2e19a423c847f094a13bc6be91b504ca515c6684d7da3b2514a687cc431a1e134c1258e009a1f16a42cb84ed04ca0ecc1e282951321310e11e8d7c9687123c2508dea9633132c90d83b30b3e0eec393879d0ed61e5c62184370fc651a46878dc90e262d0c58c87ed1689343ea3583131a1d51ae389842b163151a6588869d162535f6a348073289a0994a2383b3078a0a542d481b30b2e16940da9203007e18e4277824728d6510c2a482311aca33ac6be84d50a662c9aa35c2311ac151a612394550cbe0994a2383b3078a0a540d981b512160884111946b24064564a3486dd11460e5423f8ccd1b5a476626a91d8a8d7197c11183b3078a0a542cf85a51a8620e41968d131ab215942ab817f073628daa34c3b3078200fc31c9159249651943af833ca8cb0f042d2832d28c9519e47191ff08915196a218748a8ab06d40d883c507765154a31c0d70599517ea2f8043006e3162a2fcc67006a3512a2ec88b11d5516e1ae9294831306cc0d8816f031205cc6a18d1306ba058aa2ad45528b65174a2f5461808233a2a2fcc59289a092c11086651aa55176a2d9455289a08f411f82210cca31caa2dd45528b6324c11f8227195a483c64a545b8b2e16a4a23803709de0ecc1e2829528aa511401b945b28ae3512a2dc037047e089c59284d51baa483c6b2545983722a2aa2ac5970b5206d40d9920309de511c01a83b3078a0a54a2a8c4b046232541108665049632b2a2ac26528aa515e26a8b24a8ab319c1188d6504421994a29c24b1ba95116a2994451961514e13082651aa95146a2882a1053a35e2a28c5a90b3e165c2d28cc5053e3382a27c1b50362037a6e8cdd109a6133c6504dd1995213546e8544da89a089c11e8c5aa89b34ec1188c58a897512c11f82331a75512e6a982271ae1512611f8caca88f06cc0da801aa88b098c649480b8aa6202c95e54438662081a356c6ad0d6e1872a20c63d0c761502a0fc3f50ba6507c8e8875b2869014e08f8052a87f46cc01c9400a87b07bc0f8892ca87705640ae801aa873146c2a14337866e505aa1bc259059950d635a86ab0c3950ce20c85e902be0762a18c4c30976198c23e542f883205340ea542d8bd2053c0eb542b8bd2053c0ec43a7816a0732139c5a10b361592136c273074e09b2a14c95703c625caa13c51509d53a66850849b1d3150962e68763283d50062e99400a847043c19f541387a20b5ca0954218ba6507e1fa87cca83b3a0482282391ff1506e31d86c92833186c3b653b38ba64ecaa0bc6430419500e2e99402a82b107c167c7870bce1f8a165c2cf07720b2a52bc11114ad4f4e1f693d2a827094413754078dc6501aa08c4d521c9503e40a940d870e10c2a05c153034950262f19407883e1f92a02c5c72319500e087940187ea4592270c3f5236613843e753ff882a4f7a9fec87d10e54fee2e291d0a7f31d3c18f53f7810e4fd620882f4a7e7170c288538787d217149c387cca7e30fa488053ef89c217fa9f6c3e927054fae1f491d0a7d310449f3c3e727054f8e2f093e2a7cb07dc18d53e38bf616442b253e18b8e4e629efc3e3073a10e29eec06704394f6e051826ea7b310342ef87d8a7af21dc18e53d5882a10e29e9c10f03894f4634e871d89f21c729e7c63f041121261ee92170e9e212448e93b4a79b16ec3e051eb86ba01ac8f553cb85b24d1a9e4c3e3087109ae157886104d54f1e1cf843890cb0f5c17f837d03ee0c6c4328272a78b18fc10353c38f121f8a152c21105494f061f3931e923f4ed448f81c0a77f170491553bd87ce10e2434c869102607029ddc6430c7e1f429dcc41105de10ea9dbc25105b209ba9dac6a30b761f0a9d9c3f523a123062dd88c0a7630fd40e4486590ee21929d7c50d01114b5e3a79394a4eb18ec96b46b9843249d2357c6b90d5e18729d6c38724794eae1ed874f0f7d4ea61f2937f26854e9e36a890ca5f70bc497d533787e64cda9d2c38705ce10c29d1c6d50fb14e862cd84eca73f23c43df539d8862463c3e0539b822e15129cbc5c7272d4e662f185faa72f211c8b28039015a040400d539587b646c43df53378b8a4cda9c9c64108b94e46335821ea71f147c075538d845641729c5c9130f7d4e2614a937da6fa0a3a9c3c4150bc610e43cc87e2a70b10549c247bb8e421eea9c2c3e527070e8c21c5381882a0f9421d937fa366174c14491d0a6fb18fc105537b821e0cf2958c3e505d64ac29bcc51b0ac54dd61088354a6e70bc49a153718b8a48aa9b6c11706794d4e033801aa68f1b5438e517d8c2a) (ReplayFast.packedGroup 6 0x34ca6d0c665044606cc2cf83bb078216940d8879d0f2e0d641b88561034e05926cec01f004a32826cacb89236a36526c8cd911b3a263416c89e69b3b0b5c16f899a9b23261c6c889b09b2b00841e283bb059a01143968d95241e51426cac98705c626c26c8c2e51349363611e82471a8533be1e283bb236a0b341104cc98a9214cc4d64b89808a1a343928b8919de33226c4c48f093637326c2c023003e324a6bed3c30dd133be31986c90cbe0ecc2cf83bb0b2e1ba43e687970fc533260228b89121e00846648c72866f00fc19b4cc98d1a08c411e82471ae2354c6dc866b0c7e519430e4b89808a1c944878021078a06cc1d981b5051e18fc9018cef171233246568dd5003e08c41238d5d1ae236e4710866b1216088c45f8cd9068a34a4024817f0aae01e440c8817239e4bf4956933d1c3a0d646804d5d8462091c6b8832d1b7134fe32f86e89993197c022868d0e4a167c1dd8cc9008a1a3439283b3078a0a3c31f865f25dd2e26010890f008a1a3439283b3078a0a3c31f8cef036a06cc90185970b4a319c639865f23f231ac00d861d007e07fc62885430a5a357462d805b1a7e31ac0d7859f0b4a320c2b08b889abb31ac0d7859f0b4a088c4858783189e320c2b080551713154c4058b8901e22b0269fc79b045e318a677c1b50366480c23f91c519de20f46394cef88fe33bc243883d1bdd33be23f883d1ba9243e010824b121e33bc010490f921e06cc0da9203094612646334d178146261a687c08b261133263f186e8921f00840d981b5121e3324633920319df08fc62c4cc98496008262fc04124fd243e487802088d7013c235490f8496243a5fac1b3035e00fc091490f849218946258c63005608fc1198c5918b6243c44892ad18a20d6463f490f865a320c326859f0b4a226c8e7923b11aa19e43818c7b0cd622fc62a8565121211f463542c58d1a492a010c2c51b2a00846c2890f049a317a487c2c51b2a00846c281b3036a006c01a82431a7d189e03e801a8043511c48782c51b2a167c2d28bf51aba0cb46d28cc91a2e1594010847f091a2ef46c640218aae008462f807d13dd008631381b3036a091469f9203007e36246778021237a4ce2664c1b30b3e16940d8835d02da196c2b0490f858a36540d981b1121e058c1ae8d5d17ea511a487c90f288d32660d981af0b2e1694091930f02412fe631e846e921f0b146ca890f1aba2fd611682391a7e00d462f490f921e3634338859f0b4a2de61968a378aca11f2487c01d1a2e3654327848d1212016445488b1239e207c4878c5f02fe01e2487c037006636244488cee8c4f18943138d89008634fa237c4dd08b90b160d981b50036011464c82c51b1228dc62f849b121e11ba59dc18b00f1243e39686330b3e0eec4878689095636348da804f1992022c59d868d0dd248bc30e4b3b99920f141dd8d9d059a230c11082a31ab9243e1e283bb0cbe19943318d9d1aba0b246c6804d289e332404582a3118511be1628d89146e317c24d80450c6632646c8923909a211bc59d87230d1a1874363873d0f6e1d6c6d0862d121d2cee59d8d9d0d0e36442cf85971b5217dc2f7870518352cee6c8859f0b2e36a42fb85ef17e911be51b82c50cc6363425d846e961b1f545fc4a5d878a0eec0da81b10cbe199416480de946f0b140228d89006633bc64c85970b4a14b42a18a371b2248e426889fe946f18cc2cf85a50e5a12dc34486630cc236346d285610906154c6004a358cca1a22162c04519320f141d98043051e0b12237cd9118be122c4f742c5808233bc01b8c5f03160b1401b8c5f0c6611fc22884a71b1a06f49948d9c858b00dc62f80410b2e1694162872d09ba486c36687630a890b166c88171894227ba022c3c507660a54a2381711b3232640228d89006e317c0208cef0316010c69f8267035e167c2d28245048208ac1628d951b0a357419688390cca36942b28d170446155c5488a37167603dc1c98b0c858b00dc62f80431a7e01042cb85a50a8a09141208d950f3a3612022c17119323664a23801d0b52165c2d284410c561354277804504ce34fc01a803f18be33bc2a1849b031600842968a5d114a2fcc40f8079009e01340258d8d1aba345c8ef846f02aa088a022c5970b52110427781711932366426a944707660f1414a8045007e33bc2208d0e840f190ca2140458b2e16a422084ef02e232646cc84d5288e00741d983c5052a34fc1038c5f008a0b1462f8d3f04823612162c4d50c560b140b781971a2e126c0258b7908910b1626a81b1146a08ac6ae91eb02fe345a103c1af151600cc0dc8cee82e3511c1d983c5052a0b14658820718ee00d4a228170988713444c841718066476468240c782e2031a103c2c507660f1414a82071633092c70a4207847a355431c8231048e081c6ba8dbd0cca0e5411142c5a88e0ecc1e282950b52165ca2a82c51886099458c803709de35f4a2b945f1ba212dc11f8dd4a8af0994a2b4d7d8b2e00dc01985a909de310c132945909aa35f4a3891c519f5516601b826528be51646e8cdd11321516611f8dd50e4e144258cc3b3078a0a54a239455058a310c132946b28da516426a945f18ce0104a3784cb0b2e169490d8b190a8951661629455288e0ecc1e28295188651b48e28c6b04ca51c4a2c5473811602a2a38c5a90b2e110424184ef1639))))) (q (q (q (ReplayFast.packedGroup 6 0x8eca268c6310720cb462a856b19061564599408d82ea023c5a1802102ea243c04780a1036606d40468ca5009e08c411e8c951926480c1808d9d19421bd49b0408d804208f409d801f004205d4487808f014216a41e281b30766167c2cb85a5036a02341478d49009e091ca268d8d037620e419688b11a2615ac6ac881f0ab201e459481890036518491c408d827600840ba890f011e02840bc81b50366480c6e68c49003e06a411882471ad236c43328221044620e48ae830105360d146918cfb0dea02320bcc13b003e013c0bc88a9115622c44118887103e02ac03c81ed09f905e60ba813b0042243c04780a1008a091c02781b50366480c00f8179037e111c473846923de3592223d15d009e06d40d9920310720c0437a872326c610ae6ee8cf71a3e05cc0de41bf809e229440f8079113e221c0df43018976228a0dfc4fd0aea119a0bcc04f036a06cc901801f1b5a08c46b08179103222d403c81bf113e2094a398ccd12160ba46e041bf82de06d40d992031b5a06c422484470c06149c2358bf50a9a33cc0b281731a3505e68e7902a8277007c0108175008a243c04780a10c6616a40d98597036a097c13081791032205c40d91cf2476221c0df81bb240613a499581b50366480c09d82e98e1213fa09dcddd0276370415994431c6906ee2d4859f0b2e16946a48d43009e06ec41c832d1a264a7c6ac41bf848e00820ddc8e71a7505e60108175121e023c0508179009e01340258d691a4620e46a841798042098400f8175121e023c05080790462091c0bc8d691a8e36c441c915d1a4605cc67d417980420b8c123826102ea243c04780a1008a06cc0da84ff116648ec23486490caa05e49018d571712350a0bcc02104c2097c4878175011e028402285a90b2e13a4995818b0277355c6e0915d1a1102862d481b3035e165c0da81b1195a31cc7008def003e122c027813b02f209846a9920309d212f46ea8aad0142006c01f8d0101de206403c8231048e05bc0b98d71189e36e2077d1cf100603bc2234179995a31cc7008def0276013c245801f0b5206cc0d78597036a08f46a9920309d212f46ea8aad163a006c01f81ff1a022dec07880f700f2491c223413b836606d42688cc51ba9023e4878021036606d42158c73198a00844878175085638040dd8e190e1231cc65681b5036605e400d801d1baa125c268823d1aa600fc680808f1a52012c0b98079109a206a047c65b18fd023602580e302e601e440c88171036473c41192fd10de112422380a90156050409d82e90c0e14c429480f7011e02340df85dd07fe0c0444641bb804205d4487842b18e6380465681b50366006c2d481af0b2e06ec2748dd509a208f46a9803f1a0206e44ad44518eb61f320ddc0450d1a243c2158cad036a06cc0bc801b0ce200841e283b30b2e18f4901924b051e354c13081bb0d9e04ac1e085a516b906ee0208d0118e632b400e81af0996114422b82bf19b226544a78049011651cc07781ba885705e40ba804511f610aa5aec75b0e9123ee319868d24961c8c33885a90b2e0f042d29289103a1e0c27487490eb61b1a215c17902ea167c2d288fb0856196c19685652862482a215d1f70d0e00840ba8b5d0b52165c47d84e90766167c1dd84370bee10ac1238db51b8236b46e484d10e1217bc60d442b8b2e167c2fb8ca9196a327465f8709085617bc5f24b5da3ee16a40ba859711f613a40108c4b18de31ec633870909a21a1c63183b30776321c21b842b178d05e65b38c5b02ea31bc62581790cc6011401085a9078a06cc1dd85970b4a06d4117944d18c6480c8ae84e918ce31442a184d10a5a2e241648c7b053e2d725c4c63307821694346861d0f3a1e6c3a44b6782f205d401085a90366165c2d281b50462091ca268c951ada3584901915d09d235942a18ceb09a214b44ff4a379ada359469d84d104c22c720bcc90f004251a46394175921e05d463981790042167c2d28231048e35746b88db90ce2196c51b4179921e05d46398021195a2e241e281b3077606d46f78b67059205e4662d20328a505e670c8def0caa31cc00f8dd5090e013c0d88469048e22c46dc881f00f205bc0c181791a0247ac6944c7f848e36e2627d45b1a512d9e487817518e62e2470c8021195a06d40d8848f1a1e037c66c41759712008402283c5076618cc3968d95051e33146258b671b4a31ac63d8655036a06cc9018c6700560f141d983bb0d1211fc6878c4f289e0b24111834502ea320c41f879b0f1e3154643843718c61554383842b17c105d6344847f0aa61dec63f879d06b2318c0ba8c5096cf31ec0da81b324060f141dd86650cc61984a238c5b059200fc14f8c51190631ac633859f0b2e16942b085430a5a154c5b34cc59b1200846998b891af219943318cc49af336240108d33078a2e241dd82cd008a1cb43198da5044233161188c951af235a46878cc49b4b12ac3444d89836a06cc1d983c51b2a0a3c90180450e5a18cc23f80cd1b1134ce1d983c51b2a0a3c022872d17120eec699847f11463686164944e9a6710cc0da81b307660f146ca828f240636745c480210776513c16486651b4234cc027804b1a4622fc6a8c2471b6134ce6a88817247634cc6ee8dcd0caa4af44848de3107e347a699cd51102e48ec40c91cf258a37e496292bd1c6a38f432a883f1212) (ReplayFast.packedGroup 6 0x13b40d981af036a0c046ec84d11566006c01981b91a09029e27985a90b2e027c27683c5076606bc05382950375029e294801f0092022c27985a90b2e027c27680c91b7a04bc7138603239e208c09b824d1c2a05f46ec84d1092e112405380a90c5a03bc12f8e2b066e34120bec1b3036a4804901847f094e01ac6f98d2d02fe09ea09bc2411aa904be0648dbd0a52007c04584a1056e01246a7842b00d637cc696817d00f2206440b923b105604da07ec8390cca167c2d2806f16f1032604585290e36007c2cf85a501fa389c17480491be6122c13d88c30dae0a6c4559297019204bc696806b06ba0872097c12f100503f602480c50b3e16940d884a10cd60adc45f842b268a34b42b58df301fa4a7c2ac88b115ea207c407812f00f11c6e02480c51152180c71384a10cd60adc45f842b268a34b46f9929f01f9180e454882d0092032c14d842b1be6122c36b443d887a082c298c32f0a8914a66ba801f0092022c06283c5077608d427e8231045636f46cc8d5522ba18e4682852901964a5c40d853105a226aa298c65f0e521a2423f8b3a8a53341427983b30b3e0eec2cb85a504220a8c71387290f361e748e88e330bee1f8c71585450bde14bc5f3931f175913f66ba82391c2912be8cf844881bf06d40d8806701bd12564bf846f83be258a235c05d2369111e2df83e10f8110ae037921485d301bc338844684c30cb42b241bb92ba264c05189fc835325e40bcc95d01c307844ef40c7854626aa050c9df014225340f48962814307bc0f0897e811f07444b6408d8c7a00dc259846e80430234a238033006a023c010823f192633a41d983c5011a00d414781b900420ecc0d783bb129e0b8421d8956811f0284656808d004206cc0da80e1236a336404781792896354c335823b018e36e445f8d2882f33404019801a81c346d40508e1900420f141dd82cd19b20a840508cad011a00841e283b3288e00d41478d5304c22c1a050c0a1011a008402283c507660eec319872d096e1a2432f8665288e0b2401a944f051e51441e283bb05922c1c1d983bb05c60b8421d8b508143011407081790cd602840d48e010376088a0d4c08d01c202840bc866b0042011411181a90c7e00d41058249072a36d20d4c0a105d20082050c02108560114070808d060205e433582230376242c05081b3036a006c01a80330352401444f8825047e330c5108ce8835300d40d4442b808a03842d48597011a0c0427481790cd6088c0dd80a11baa13444fe41bb8cd61a342cf83bb0375028607081790cd60114346859f0776088c0508cad03771c8c6be40a1804202340d981b5014208fc64941798376023401081b3036a05e4700801b006a0ba611f808882f302340d981b50142008404681bb02f20c041e283b3051e16a42cb84e9164a06a4268842a8353375411f8d4482f3023c0d4830102f20ba424a8cad04c2354a223c65b16f10ba6180817905d210aea248c9285d309842688d531aae4d2417441bb81c20f141dd81b503621994a318220835332a4130808882f305e4650400789a2001a0c4c78f0ac105d601981a082771a3496740e1804203840ba808d060204ec23f944b0b52167c2cb85a523ee062209dc02102760f1407083b302ea0a3c04685a90b3e165c2d284e9289606a42578189831235a20d4d44b0b52167c2cb85a523ee28dc0c4c2271a9104ee0ba8189004103860ba802103120eec1e281a9058e16a41d98175051e04ec04680210b2e10ac18084e9037603841308c4281c334ec0708cc30cba022c14e930a860306cc0da8300885706cc0da848103760c0601b801a837735146688d6504c20a7458341a982ea00840d481bb289506fe4f689590146263a0ddc04507660f140ba828f011a18cc52e932b0e4648e425a868883530f141dd8da0831332541138c9282f309846a24175811e023209dcd6d011a00840d981b5044e0224050c0350035023e01a9446811b00841e283bb02ea023409d8e09011e0b246b6829f1355023e0108175121e023c050866519de04ee0ba808d18de0114010890f011e02840d981b50e4608c411e8d6d0112480c180408d827602340d981b51b0a480c6ce408d8276023c0bc8ca5091600840ba808d0996011448780a10c660ecc2cb81890c92195432c8cb519761a34391812b0d8d06260278469046208f412388b1192a324c64e881f22ba20e403c8c8d02e632420bcc13b011a132c010890f02ea023c050804509a205e46e6848b03124cac118823d048e35940dd8d44831300844878175011e028404684d102f2062409d8dcd091601141e283b3051e06a43918231048e35940ddcdad22ba20e421541a982ea023c25d8bfc8313008438d8de682f304ec0108175011a132c487808f014201141e281b3076606bc0da9203051e4cac0bc8b370e1208f46ab4179836a06cc90185a90b3e165c2d28179047a35220bcc4cb26560eec2cf87e5036a06cc90181af091605e413080a31aae356c55f87d5289a36341968d5882f31a1c58f413b811a00841e281b3076606d462584d118ce480c1478c5904c2264a046c175011e16a40d98597036a023409d8c59240613a40bc4007890200ac27f9363116a001c41180a882f331ac0da81b32406319c24084bb17e104ee010808d1896023c635890f02ea02841e283b30b3e16940fa8261051e)) (q (ReplayFast.packedGroup 6 0x22d620f86e30fc122ce3c292de911b10842f580c30fc61b7c96f44e38842410226cc4d909c616aa0e1c03903864b643be486f81ce1d0a42ac62526a24b12417c4ad242514fe020853e81271884049482d896a23fa415c05f01ca06540b4481b80c219bc41d4817801e11e2407c78726391c6e26e86c68c4f0d445a5460389622fe2294c18b10a913f627e893501e6254a27ec0f701ea24b224bc6250891121e2528bf889031294237c4dd240105ce01d817288d700fc022435d80860112159c80d266106d60f3846e82fb01ec31341738c7e0a3410441378062006a077c48d13dd037e1518b6115ad02ae4ae81df12f1029e3978633019901c633386ec808b0a149e7402183620084702807108fe029c6ec80451aaa00bc31880ab18ee12dc2568e151be6193c11682431aea36f406f8d2d121222a48e792a71a0a00cc0cd8c9881bf0664a2d91fa815702ac6f9804f014e37640228d55005e01c423f80df1a5a05fc03c807100e602ac05384bf1be6376423f8819102e473c91d92c5146204da06fc07100e602ac05384bf008a355411582411aea20e46de40ab81be01160538dd900e211fc0108e050156003c00e803b006a00fc0228c771a0a03bc6f984ab1c2a062c44888a5103e08e403c8d750092485415a8cdc81df02ac01a8c77009e00fc682801d00e211fc0c58079015601c401a8463014e12fc6ec803f1a0a14b463b818b009e007423f8819239e0acc0b98e2a815703bc1ac807108fe02ac70a80211c0a12ac6f984b718ee013c0778d050316029c6ec852d02e71e5c405800a81df008470280710156385425b8c77095637cc0538dd90c7211fc1d983c11c564b1444d923b146238bc077820b0f360cf2077c071004238142558df3096e31dc23f80a71bb238ac962889b247628c471788a1238e14ac2d285970a8245745fa8dbd02de08d42c38d750aaa03ba055c0a700e206cc2cb85a5036a02ac63b81730a8205f45fa807b003505f60108e0500e202ac63b80a71bb212b46f9864f0c4a11fc0d981b51a0a00b4953889b24762424696805f003505ce03880211c0a02ac63b84ad1be6029c6ec862508fe48a46de83591a0a425411b85530aaa35d471780ef907e34b2055c675015637cc0b984fc8157029c039867500e2118c25f40a78042381405380ef1961029e0108e0500e212946f984b318ee013c2588e150c9e11fc0d981b5014e355490180ab1a0a13f4033806b19ba20bc69640ab814e355432280430042381403884b318ee12c470a824d04160cbc6de40a78042381403884b318ee12c40be4071814e27bc0388cdd00d20174235407193de029c0388d2d00be01b4235407180e231dc09684811aea0d746ec80211c0a06bc1dd83c1036203bc0428cb103a225340dc8d05033636f41b6834712e101c6240812d014e0314039807106ba37640108e05015613f43318733103902ae24080ab1ae912064f780a700de0184235cdf3091e31da1aec9ef06ba126c63b43c58c722b821aec0a700c6120c6f9427b8e661442053c0a71c2a09ec6ec8301893227ba13dc1b50366006c0da81b3240635540538e15006e091463b40fd9312028c4dd40ef807a137c93040c9890e11a2053c0211c0a029c63b91f91be6030624789ee814f16a42cb9213008a1ccc9bb84ef0a2100860108cb101de00f407e827b010209ec07e80c10192337407783c5077601846ba80a71c2a18dc4648e2705a2031a053c0fd00c235d4053822d1aa909ee07e80ef014e355425a8e15060201841168d74826f38ac3cb8e2e81fb03f406080c919ba31dc02480a71aaa008c6f9848b026e36f413d8469045609144588d751c2a207c33288bf00f205fc696427b8caa197432c8e271aea38bc15b9344826f04dc63b40c1814e008465884f3078a0ecc0604173836606d4037801a81df13cc2cb85a909ce008465881af036a03bc01880ba81df37640778df3090213cc25d89ee826f029c09b40fd98ee029c06fc0df1aa903be27985970b52139c0538d55004232c4930803118ee037e1158245048235d470a80fd1b7903260538d55236a017463b806701dd030614885a9035e165c0da80bf017200f427340a7804232c427985a90366165c0da803b014e480c06040a7814e35d40108cb1078a0eec0648cdd01be3664097c2c72491037e01d81af036a037a064c021196200ec0d781b50192366406fc2830171032602e8c77014e08c46ba40c189ce4982055c2311b31029e0108cb1007613cc053806100de01ac63b80ab050636640608639041603241238dbc819334b46f9859f0b2e16948ae83311a0a38ac2a285630aaa14bc61140c1963231da055c03b0b5206bc2cb81b50182245427340a7836a06cc0108cb10076006a010c09f014e3374097802101be35d2010c0c918ee01341078021003e029c66e823509fa36f48ae8d05015601a40328df31a5a05cc03c881724764a7c3cd8e2e815700848ae8d050c72032463b801f036606d49018dd909a206e40c180791032473c41182b3015638ac12f94428043032463b8d55004205f61228e1481bf019c02282b501bd00860538cdd013e05f46ba87d300ce00820becd55019208ac63b412f8192128463b40ef845635d2064c0a708d63372053c0a718ee167c2d280c900c6017c6f98d2d0ac64c82064c0a718ee13cc2d48597013e) (q (ReplayFast.packedGroup 6 0x4f5c1d546c18b9e1b0215dc0c305764b72360c6c111131d843e447cf8b9e1f3c3e686b10d822222961c6630c391df63b187c882bf10640af42c180724b0c3be420f841e0314163409985820262969c14d26014b3e203877524d22c926a8d42f029a354451b52cb8c72082a963c30b0eba25f2155c7e90daa441a153c2ab07520a9a962c78f02aa23dc21585669a1f141c68752a781ee4fe294fc7670eba1b9293dc7670f511bfe02186fe908b211443b831aa4e30bbc929526180ba036292ac013002e01fa923c7670c3948e61be906ea45f0a54148921d8076209a90ac4ad0ac51d66482861c84bb0fbc12e84388eab104417791d68dcf0fbc9e346078eb2181c3aa46e58dca1b9a905c3d104dd048e0078122a3e30b34164806724b147be00a800f017947ae018923ea3bf0fb48ef51e3a2f64a740d351df821e2fec9e94ccd8cce333400d51d9846e3a5a8e5cc810f7231e28ddc259015e40f28dac6390c6a0cfa8cfc44f23c5467631d86c8a32319ec71051898c7e1b223edc7750fb531de18187690ebe31da869c7b52595056e30b86c882af056c0ab801aa0bb410403582c6a0830b34163902b8cd6088a803c5c923753fb62108d229c4f003c06c425d9c4e508204cc09904b938562e993b31c2a1a3406143a78ba20fb41d34bfb9e9e2fec19c4fa988364f0a7a7c3390c860cf274fc3df04de23cc3e14e898b761a743e14e87867618fc6754e7d8d0e1ea2154c40b0daa0aa2739c41322f538f62e484e682bf17a40af81dc9c6b090c82e4d519aa20dc2719ce891ce6090c7484e2f8b4616542a14e2b89aa4672713c3332801388633787a09b1323a40188d889c0b3814803938d1d3d38167028239048a3fb270ec8df11ad386602e8061058d1ae60a886b89c2b2ab406186670255382614681cc86434c3421b427d87d60c8413e4e059cea08b47434e01882610e26fcc66b0dd537ce00a821c9bdf166c056809c9bc708bc74543078a421e043af83069bbb1e5c0ca833c9bb33b8411f8e849bab0c0c1b64dd19d4a01747a7427d84fa0f2a6e6cea31d4a1ee4750406583b201948bd411987d6046405981c49b8324448b98b249b7b36e4632824918e936e66308d87049a365a6dacd871abe08d46304d759aea3a5a6a8c66f1aa136c64918b249b5b01749384375a52a0dd26d4c7b91d65369619283ca9b43017473e4d9da0de3a5c1208ffc9b33017c0b44d9580620a3a68dc5eb1a35363603082229b13005405d4d858f122ab26bec52b21c932462ed8c548ee7173464847718ee21dcc40091889af3003c10e4753a5421d4c10e806b0acd35d6742822d1dc135c61ea87be9adb1d94a104d6987de4afa6b2c6bd144135860a781a09abb1dac08b833e911b030c36d888c9ab71aec3e740ff80ba01940cf40fb81fe001407d4d598b2216842774d5789aa43726aac58f2741354e1db833899a30bb46684d5180ce08826a4c7b504ae0f2a6a3c3eb04021da419d4831829620c20fac1f50e960cfa66cc05d010102de05b8cd89a8b05149c74d43834e3ea40d041b383660c148c84cf381a633ca0ffc1ff02260cfa1d3c119074d34ee0fa83389a67141c9b34d2d83fe498a06ac0d5001e49ba694c73f0565348e8bd80951949347e2f588cc9a370f2c8bd80991949344e8e586a89a1f113c2754d09922a151a668c8b50f0a1b8c908841f04a63342682c4c719493406308930499f701ac1104907955a1e244834cf7877e0ec419d4cf381a2006a677c10300350c1e183874885670acc94c4ceb86760cf401f820899d31e1c90e4cdd8ed21e8266cc5d1039933461648cbf0599333612c82d09977459465d81ca998b4d741e54cc3807607ca65fc067044532ee01c80bc996b072c8b2803924dd32c61e58ca984ae1872652c1d922f6019406c4ca1807a1182483c5eb08422ab40ec917b0f0e01944834c9d803205a21a6c4c3069a12e264cc0610439325622784e680e32ab403880c299270c841e547e78bd610843f34c91823a0732373c6e70c392cce2e68b32991b219ca094c8784ae1a52530c03b14c12fa61f68be899071a749e64c7f922a082401a84c298f7113c2a34c778c3a31ce635821b06dd31be149829704a60be2635c7830f1a1872633c3ed22c91b7636e86e10c39318e20593ca90ab128c42a4c5b896e48fa294c49b0a51316624c92f48da300443684c5588164e8a049c64b0125032602780c898a30fb49bd448b87e64dfa0dec48b03790a1e31b828681f3016407c4c4f805a4a9a594c5df16512c962038b2494430fbc5104c4b80ce4b4a417c063105d201e0178806989316dc9d54c4387d24f5240ec6631039306e24d92c497f3017c8694bf587be4ed25f4c5cd25ed2ef62e29398975b016494f4b8988263dba3dec8f10f791bf637e865505421a2c36c48b7835e22da0edc1b103b521be1f381c886530ca4437453f8c8214fa48ac04312292dee1f493fa96f312d49634b6780de2ef25b0c04324f52d4620a8be923e21f8a5a5c41328552d0e2f285fa966f072ca1f80bc966745940e5809502352ca620687d6964b176c92a4b1f8bc6106c3f14b1d8b8614242fb4b198ed61512583c3f1272d2b8637180c2955b17ac21087e294bb1dac9cd4a37829a10641b64a218eca1f2a487c3e908264e0a47dc2c9059a02549a948c38f0e1e8a362c6c50f9d) (ReplayFast.packedGroup 6 0x3e7c87ec033247d424e87f82292125425e870822920e542463cb879b0c721a143198637294a17fc84890850fea283a848c79b0c7218cc3cb86850c6e008ca4b94a2a097412c0308220a097412c842d10320a208a484b504b8dda4214825822921e21c1487e504b81121c148255085a1221c1484254a580460214a514023804641448129017209a1fd424d802503260242011c2410456008c87090ff220641a424d87f5107e02440bf8fc0a9473ba47728ebb1d023abc3fa802f04523a4c41f8e6b030202442418ec929432d9ca4fc78f25110246295809089d71984030935f0c6e18cc34086390d0a18543cd879723d60bac27582c10a29525e41f817582ea48fa091c01702450b062e1934305ea5234a49922b0bf61044a4b859b27ce13bc05c82c12426069aa4ec5c307ca526ca48843886430f941905491881e5242a4dc3e5082a45dc21b82eb0dd95266a4c819309364392a4ccec31d6a120c0c08ed110be39c2a4bd399263e1e52a4ac3e31a5a10e2a49cd2d27bd4c4e2e09312a91b1704a465491a4561e52a47c5c3256a17daa46c5410b3217eaa45c5c92625522681b84832051521e1f487ca8f7b0f3c172869f0f7952162e09178a9070e8c73e54818022003c03e93f4a5df0bfc977547f883a17ac96e947d83b20514679547b8eca517aa3cc2e508611ac63be86b1155951de35d877ca8eb0fa46ad47e1883e1f82a38c66308e938262d9895c84fb06bc13e85951c114b4e1cb92d28da306bc36846c387e61b0a0e9c40503a535160828d449e0f17045a14b4f8bbe3c1a43dc5b710f5223e203888e9693101c5a443fd88020ff41fd8b4ea8df0f7c3df531582aa4c52684c1170ed634246aec3a11ab91ffe08187fe9bc7378c83182311d4d378e1238de2a8db3a6c82c8235214151ae3208460a8d3175c2ec8984a4cb01ac932546591822632a2cc423079511ee036847a8173005400780b8994319c430e4943807a1172272c4e5194124ee4a1893b0aea27ca4f8d45913e1518e41f85609c130fac1978e08a8c316842c98544a8bf0fbc3e84d2d876e0eb419d40bd8032004c05e429187d60a4469682949c0b174c3e8432b9c0a0cac6cb8c611b7b08e46af4db99b7a36e24a1c57f1285494e1f192528ee70fb43b941b58bda06d2085c51f021527c64f8893a851b0a34a114dbd9b7a091c1258dbaa8b718fc36754598afe15e44a04939927215ec4f049438ae6250a3ffc5230ffd510ea21896aa8af174c8d98095166d515631a86390675292e31b845e9493292c524857517ad292e2bd856d1495514e15c833a925f267c4da82d713d506d60da892f03da25320dac1b503c624b2a28c98503ce252a182c6a304a23a7a085c3050215410e31f90428fff0c143ff544f8b6216cc2d78ab8a89b25ac1708972a89716c42d78a06a02b276c0f7895899630fac6584d579aae43c2677c03919dd3fde31e8458994318f46504fef806633bc04143d387a60f441ea8a949d5b018c73bc0350101324e01a8cd886570cac6494e339d5a3fbc73b822d048a38ca7f7cead049a08dc7194e779cee08e47f74ead9fee3ab411482411c653ab6833822b1d593fde80a8ff7046a39faa1ed43d12ae07b449c5429a85207bc0f4894ca89326a416b8990a7f750649fd89a4a88f25b416d8972a88b25ac16b896ca88723044c1537588064dd2a1bc5b10b5e16b460b5431a862079c0f88972a86324bc0f48938a8330b6c170898693e315ec4f8541387a20f544ce4c9d802a32729fdc2d513194ede00b800f0251074e2ee813903a5491e3ae924690c74edc4318c548efb172c3be53f9836248140ee5275a84249d49d953f5a3ca069a13bc27726894f5e62a8c83a34e320a9eac63b28321b1a9e7c2ff10112dd60fb8b74a79b4a048b081c4a79718cc31d87a0a40b03a41e54e1587ea38521b0c0b3021a0712074c36501d109de55683e71c0210842f581d906c2019496e80c3035e1ec407483cb013209dc0e282cf2409389e0088e26a787004400780d69b3349546cc53b5806a01fa7bacf751f0e08b47b553618c861872361c6c30ec21f2a96cc4bf0a291ac635892d881d303a43a3526785764d0a09fc4070eea04fc9339374a3fb4adc99845b987b216e48fe523d8ba204349b04897912e2c928c7c3d506f631248c0d18f24790a9e8c082a6a6db1dac9b653ab82724b3a9d1c15300ba069205bc3f1016d4e8692c9040a737122c9a2539787ca4c7a9cac5e925512d060fb8b40a71b4fd421c49e393c64f143e5537f8a26022251bca37056a50ba996c3e926594dee1f492b6a6c70f3c18f5361816a071a9a9c14d03410a2614482f6a69f0f543e051b1a36650fc59b926f286d1f0e8d887c28d5b1e0435653498f0214842b046ad8f161ab23a2c66d0e8934162cd8d04901309441eb8808a68b0f9c9a747c387b61f0a99ec37f063d4cc6a00943f024d4cae3c787a28d8b0fcc362445187e61142994c3f307954c8604d93098b9213bc98484eca61f18fc363530d8032005c06c530b8f0e4aa2984c44f0a294c161bf8356a60300e4090526986160dba18ec2ff06391f6e203813f0eea04d493441438032004c05d40f58e9e16dc07a9394827f176c3ed40098286002409f52f787b6320a97ac78f0f4d4ade2e592b68a7314e409252ef826a4b3a96fc6bb0f914b6636088b28757)))) (q (q (ReplayFast.packedGroup 6 0x8ac1604e6f8ae615bc513948d143530663cb879b0d0a18e43198637003a0c84a438c19144e5234a4a8a1b138a15bc1be8a230f1e275a60cc5790ae615fc50d8a23129235743c789c506fa275a0bac83f02ea06924f6c48321d63e1429589ec9813420c241907694bf3ad475786f91d610856376931d042a2e9c1148a5f056e3a6c2418e9c974f3a9c2418ea894bf3a342418e8a93f34fcc9cc49ed86322e3a4e1c51521e90c86a4389f885833afc18a8ea6842b39e42418e7a803b2e6c33087970f36185430986850c721a043198637003a08541908a5f010a270c2bc82c11449270e1908b9b0f2e1e6c34286390d0218cc31b801d0cc21854309821514be270c5d3844313d92e9e042902721c608a4a4b907493db270c3cb879b0c72198430a86130d0a1a043198637003a08541908a5f17360214a498b830af215bc5128c1913da1e3c5968ba703ee0df480d49c38f2e1e6c31c86610c2a184c34286810c6618dc00e82150642297c04294930e9e270a5cdc68513dd0b064f682c094bf1a642958a5f181239bc5cd904d1d1e28948e082c0a09b415412091089cdf3e7c75982291d2a20fc7378181034a2962747c56d0fd6145a604c52b0906126c7668f9f1d6608a49558e9494bf1a6429589ef0afa110c241849b14be3b3442f81a48d332cfc3dc8ebf204e09048714321842a007431b86810c721a143cd87970d320c8259fd0911d850c8650c832113ed145e606878718110c8659f948d144a069442f883f20963e247cf851b0a82172428b83211d1e08a4755504b8936123c86d8241203d3e267c48f9f045236a66d48eb49f3f3a143dc8e829f133e243dc8d9d1d862d9c2418ed09f133afc74a848316ce3b3259fcb3f17363e7c8258a6d0ae63e22825d4990f723a0c759822903023a5441f8e6e9f3f296460485751f1352345124eeb8f122e925cdc94700ee27da59fc51b0a82170451289f70afe251a34cc215003a18dc31986810c721a1430986150f361e5c3308699010a28944f6948d0582265a529c5a10b2615024cbcb3f0d46305234cc01d0d02286434280850bda085400e86370c661a043cb899707ca294c50286a3133517be700808707ca0bd210ac01d0d0208541f28699132e17bc50c49ed810a47049a049978d0a021431b86150f361e5c3308547022a06548ea899726f2146c2c785408bdf1a643cb879b0d0a18e431986370bde41347cf9120932f10e498f84150f2917be3cb879b0c721a64342808529261d3c2f7474d97361d3c61d46998f3618e43198087042a0bac1f28213263e4a8227ac5e126f113ae2e080270a81085610a87970f3618e4a4a432193ee13d450242158f2e1e6c34286390d0218cc31b801d0c2a19842f7874d042a289427581f720a214541904215810e0bd420893bd042a1a640424883a76e4c62403d0932099085610a8125100e0e2c4a34807a1c23e242948eae8e9b18dc3cb948d0c6e1e5c34086330c721a14512874d0b9215042d085151c791d3628b899b03ee0c84828469985824d022f7c681003a270a275cb23071f15e459f43218bde0222155c5f320a108560d2883f0427084c7408eaf04523a4a109c213048208d47fc4213a02e08ac8344023848e0904804401d8c6e18cc31c86850f361e5c00e8023294602143cd80870f2e1e6c31c86850c6618dc00e802329461984309868113da185427590850fea084c17582c1141d084e17a91c10a2a412a00ec9ed0c6e18cc34086390d0a184c30a861f0f361e5c33082ab132e0c8417591c1003a1fd43f487b90e2226bc514878913a64a841088515210d00763cd86390c6619843cb861f0c2a1a14340863713da184c155869f132e0c84175816f09961094775801d2956085480e8eb5005e201c11588a5042641ba10ac21510a6201c12092a111423bc41a28883062a0e3a10ace8520aa306c0128235114a3ff4109c81f0442011c03c401d93da19843cb879b0c3e185430986850c721a04319863705561a7c4cb83211dd60bac1f286990996524c275821510a63ff482a852b042611142269489003a4752109c16f084a226c4508883213a1d341be8213100142764d08211071d214e017822929164274429852b102347fc2264215a03a4424837802f0a56113444d88a5102207f43a68801042a084e109931f1345522e0fe8229062a4272a13d489210608a487751c187ca170c9c1949b29213bae31b86390f3640a48728229048241dc2758ec2932f1a7c160898f0d3e26642b98579132d294e2a3886f022a509c05c8080932f2654a45899693e317242a042ab8d3e021415589f11262526403b94a90e2624ec6e649f5805e14ac18a94a692771ee437c8eb312763a0a4f8c69f131d24ee7758229056e3a52155c0850d3e0c84a4e94ad055627d44f8948b12750aae19082eb0996526c3768a532382064c4d382ab13f552b63fa87e913ea526c4fd549d85d60214a54949d29561fd44a254aba956126c848d029048243924f6c6370d0218e4342861f0f361e5c4f69090a3833b0c7428eb51de200bc295844507164702a55cec31d0a3ad424182291da210ac74b54a9a93201dc3dc86f90dda3baa4f6c69f0d3a4d0428b8a030fea27b48a9c0892232454ca52802f0a56529e8e0844c93db13ec4f654a58112454c18a90f4a1231a04342851121213e7e295852d2126) (ReplayFast.packedGroup 6 0x407435087fb18250d561aa8a8f03de2cf21aac3550af22caa1aac355070e15e45874355888613dc28690dc85570aac58a8579162d0aae1aa8b7317b22f0c0fb86a105550d561aa86a116e22f140fb84fb275d0d561aa84430af22f121aad0250af22dd2160c1f703f7406c295900e83873e8487741758606351a029c68513de014c0fd87970f3618e43408637003a0d5c1aa838d0702163434c857302ea29a4a468a6e82eb1e5c31986370f361a1431c8681003a070c16084cd03f60d5c029855106aa0e341c0858d0d3215cc19f8d5d032a2ebc61c81750f120c0c61d8d470fda265c892469998663574536458d8af215bc61f8a6d1766508c9938ac303c22c021aacf6b06a90d5e3cb879b0c721a0431b801d0d0a18cc0e182c103f6014c266855119ee0cfc3c7835706aa15e42be8be5149e17840ca85fb0bfe16442c9856300c610cc417809d1fdd0d5e696838106ae508c553942b03c22b922a8c699204a090475d44cd80a61e6c31c879703f60cfc34286810c6618dc00e81c305821334241849b0a5615447668ee51d063e24114878f25123a522a8d31900c2018c83f8229206514662e1922a8a2f1fb461741758f361e5c31c8d2d0d0a185433085c3273248ac0ba8dd50f291336241849b0c721a0400e81fb00a60d541c084cd175e35741ab44cd8f2e1e6c34286390d0218cc31b801d03860b040fd805306aa0e3419f878f0f120c0c19d8a23099a1fb461d8d5d14e5133631b8639284e43f47684357871a29121aacbdb1aba293c1c28ba10f1e15dc5f0405386aa1e5c3cd86330c6e1a1431c8681003a070c1608e6f03f61dbc5df805318060e3c74787ed1816145c6068eeb0ae22964a118ab107f60e3c3f68c0d0bc614642db83d5067e03b429590ff06ae2fdc2e185fa86af06ac3d586a3099a135459181c11a8e210417e887d0b1a15441ab438f9afa44221aac7970f361a1431b866106aa421c3a64355a1ca0c7e241849b1d51014e31b81fb00a61e5c3cd8639067e04746ae86850d020c7c87183550906126c87580831d650c7e31b81fb00a61e5c3cd8639067e04746ae86330d0a1a0400e81c3058230b418f908706a90c7e18f835594b207ac558431f8906126c8778eb50107018c04141fb8f2e1a0431b801d03f62ddc1aa8899071e0c7a44cc547071a29040888aa303de52345ca438f8f2e18dc1aa8a530d021a140fd8b7d003a1e6c31c863303860b0461690870926120c24d910321ea43bc60c8eb5105e2e0c2e484ee86ab1a040fd801d16ee1e5c3cd86850c7218cc31b81c305822e341c783550a5630b21aacb8d06aa2df21c7c6810d0a07ec5be801d16ee0c7c1aac38116da1e3c2b78b90863f1a0434281fb1dfe2df20fdc7970f361a1431c86810c6618dc00e81c30582187c3b783db071e2efc1c381fb18061d3c871901b221214b43f68c0d0a2e1e243c38ba507f60bfc18f887310fa22641aa8555045643ac7d0832083f70e1c1ed876f0a4e151c0768b4121c6406c88481fb0ff21fb42258c0d0a2e22843c491c7174a162c17f8135063e4ff444c4b418a4e0e1c71e8bc70f7240740fd92ad1142471c5a0858103e2161a5a0c547168215d452c811103de2ac25e3c38722061fe45a0d48d18150e3e3cb879b0d0a18e434086330c6e00740e182c1071e151c8268b411c7a3afc5e38483093643a4757806326313afe3cd86390c6618dc3cb86850d0200740e182c11c7a19843dc8ebf0f2e1e6c34286390d0218cc31b801d03860b041be831517421e3c7934e3d985a0c5481487b920492d065a08bc786fa2e843c78be10ae652345f24b4194a62d048718bc70906126c2e48e3d21d63acc41784eea09b1e5c3cd8637070e1d343cb879b0c661a1431c86810c6e00740e182c1070e198482690878f2e1e6c31986850c721a0431b801d03860b0433087b921c2120c24d90e911da3aba826d0e522063afe241849b1d7d3c9e31b86330c7240a4a44905109363e847cf4eff8c6e1e6c3cb874da1c6120c24d8efe871f1e5c3cd86850c721a043198637003a070c1608661071e1d345ed874f1e4e0df45d0878f1ed715bc5f04f278906126c87588ed06411d363cb879b0d0218cc31b801d0d0a18e40e182c1071e19841c3848309363bfc75f910321d23abc3f68fa10f0e1d3277fc7970f361a1433090eb11da3aca75fc7b91d533ad4753c8ed21dd0e3e1c78bdb070e39be8718c2da1ca1ee48704c198f72135475a90f521de20bc7944b41a1fe438c24984830936135487990eb1d6620bc793438f8e9e438c2b7838706fa2f843c78ba083874ecc510877d0d861f2c36087c90b8a070c5f28bbf0af22f6a0e1c38f15622df46018b2317ee0e1c07b81f701463dac0e18efe871f0e3c1c38c2d17290e3e60c838f168230b62bc8b8c9833406c80e900f0a5617cc61c4b4196822e521c7c1f7071e2d02511c3ad075e217c5b3836c86433a9c2958eb285831a04616401d8c661a043cb9487003a28ac60c87970f361a143198637003a0c84a4382c1010a252403b857f0aee15f45d38a271446286c2ad89c38b821502160cc190f2e1e6c34286810c6618dc00e8321290e39bc5118787145e0b0451384fb0fde270a160cc190f2e1e6c34286390c6618dc00e8321290e5234a4a81752456286c4e285c70b86259c50380f708863e0c831900f1106)) (q (ReplayFast.packedGroup 6 0x239c83741c3803a198439986890f3643943cb910902ea3ad460d88a1238e226c91d8053071e007425590ef038607f42c3906f055705fc10ac83f1f8d070e75a804f1836229440f88a111f2226c91d862d1b92372c330854d0aaa3f1c41f906f045640740e1803f041608241878335064a09d43ab83cb0e7a0da43ca841f0fba108488388850dae3d4a0e1ceb5004a2cec7c6417580a61e5c3cd838f21ca442400e866102ea42ac0e1903921e9070e31681c30a9a3e8487785551f8e20fc83782151152473c22292ad189e133c0178f8d220611ac80e42159f42239c87741c3838617c42c041c38c5a22f48e78445255a133c268802f22063ca40b9901c82eb1e6c0ba90f50be2070a0fec65d249d070e3cb879b071e4424872862d00a605d487a81c31e521344222889f110e007433085030dea1c54384910325e2441a0e1c79b02ea43d4029879721ca00c40e19103221205cc80e802f044e41bc41f8fc70be205ec04841c38f3605d487a80530f2e4424872862d071e1c542678445113e228446f88f903fa1aa43068757061e070c965901c83871e5c3cd838f22124394316805302ea43d42678445113e237c38a81fd0d52182444d923b0cc2089c837883f1b1a3f1c3c780f9038507f612f8263209e40720bac0530f361e5c88490e50c5a007433084b70d121cb43939103220e07e40ba8f2883f313540159467118905d6018882f19b243bc7a986d728ba1bf2029c79b21ca198423f831e80a344642419134803b2e6c02986370c6618e4342879b0f2e19840ba81f9003a154424d848329463e247cf878f047608a46e680511b3a3b44037822280a31ee449d87531d2900a63f48bd4803b07e40ba80530c6e18cc31c86850c3e1e6c3cb8661003a085434f82ab225a40a471e823b045242dc83b87d323d6476c41f8d8d1eaa3cbc8958fcf0f1e01440148fa103fa445442785550caa48ec23642ab82ea014c10a869f0d3a00740fc8b9b0c6e18e4342861f0f361e5c33084930906454c155878f1b1a509c4298ffd10be018c4178433238a0d547848f471f5e015c829802b068e0a8c32b844d10ae085a155c4830c3e3e8479389f52295085600e8b9b0c6e18cc31c879b0cc24494842848300c2088c8a1878f1f4100760fc817500a6007431b86330c721e6c3cb86610fd21fdc10a82ab204a425c41f806104463f343c7878917c63e842aa910c85571ee437c8713204e42d4893822923b641d210ac17500a607e45cd86390f2e120c10a87b90df21c4c1559033217a451411491db20fd0aae342866111d908565cd84830c6618e43cd8797042a44fc2668806842b2e6c241817500a61fdc3f487f503f20aac00e86370c661a0431c86850f361e5c2958215205e08ec1148315217641ec91f808505f600cc0ff854716e5085600e86370d021e5c7d087870ab62f9c4e18bdc83f305d45cd80530c6e18cc31c86850f361e5c737849b03f208545cd87970f3618cc31b8e6f09061a143308ea6842b1e5c3cd86850c7218cc31b805302ea2e6c737849b03f2120c2498661042a23b487442158f7243cc1c690ea83f336a4a514175855605d400e8bd282eb07e41558b9b00a618dc31986390c3e1e6c3cb8b39042a1244160817506ae13dc513948f140d0d5e86e849b1d5505d61c383810a1a13ac0ba83570fe21a643c487870ade2ed20bacb8f02ea2ec2160c7fb0af20b02286cb9702ea2eda248c21505562e6c02986370d0a1e6c3cb84910a1a00cc8ea85ff0b1a1fec513450d8a8e286a248cb9b055608542bc85ff144d08563cb879b0d0a18e434086330c6e014c5cd82ab03f22ce43308491042a1434388838f06aa0e1c1c082290e9a00cc91f8c088e9b2e6c3cd91b516de1e3c2b78b928e23014c15587f10ff6289c51786850d0227e210ac357042a1c421abc38f06aa09041ab42158fe2203c42f82e70d32085403b81a514e91a661c38381173a05d45dc44918f2e1e6c34286390d0218dc5cd82ab03f2187c248869905821c4442f874c842b184c52f91a90f0e08523a6c1a5085a1d3403b817b1cc51d36535948d14e11c46216904b174d1a663cb879b0d0a1a0431b805317360aac248850d144e52342c687f113f230f22c6c6370c7252242c68033247e509c6048483045243922c6c6390c6e52248da8547171e0e1c4f690e48a1b1a1447f44918bda1452160cb3f09363a1475a8ef1005e0e1c303885103f907e602982e71736007431b86330d0218e412f82c109220bec5cd80530c6e18cc31c86850c3e1e6c3cb81f92166429c011848304523a8485d905f099b527c7d041f983f207dc35082670b1a13342868711092642da286d0c70a1a42ba2c6ce9904823a6c751850d889a203430344cd899a42847898229006248fc82c44cd8906113445088f90c0e42f44178f1c89230b9c17d900d201240043888483093602248018e75071b018c8fc4355a05214ac82a42c180a60b9c00e86370d021e5c160835521b214ac85b4357967e14ac77842c18f2e1e6c3408637003a014c173842d05820d5612f82fa858342a429590a085572e6c029801d0c6e18cc34086390d0a1e6c3cb93b314421df436186c10f92171415582e706aa0d5c2bc838d070e0b021c6cb8109ee110c3509117092242ca1abc2e706ae2dfc5c584f70d421fec8a8849121a90d5e1c381f7202e) (q (ReplayFast.packedGroup 6 0x3cec78b8e4b255e3cc41c68f0504c6263c05f8f05086600dc2418f2c886710cc91f8f0e8867089c78b438d8a12142c9008f2d063f120c4f7428b86ae142405f850b071a10cc18f828b091a3922145d2ab051510ce219850b0a1202fc1ab838d063e4abc2339201047e08cc77e446788ce12141198f0a88cf08cc78644338a164abc28480bf086627ba226c055232d10ce030848d09322abc795438f80c239da1c6c72b1c8e1cac28589ef255e123478a43578a16030428480bf0e4e142c18f83570cd2471423a8015001e178491184a3195e32b424d8f2d08b6117429e83698c8252121abc4a31e610c7e28589ee85833274652428b84663912143c28714561a8c50242878d421a7c503426787ce071212dc32f250108561f282f1087505065cd86610d1104f61f785c5257d032e20a87e2818f179420981d88013155400440a786624872046d2e90aaa182c2c3875724b622f2025c05f0066152a006c55d2639000e23f801d0f2e1984344800d001e012c0208037000652841108223011a31ac396872704b6073c34a94612435000e001800d009600dc3cd804300a10236046848f094244d2046ced909123b42029c193031a3982028cd9d046a032a025c00d001e198423f804b08f2014489a84932229012e006801d0cc211fc34480030e66012c01a80532942522411d80a680a70034025847f006a003c001808d00a65222053d0c1090642da046c66108f1012e330847f001a003c025813d08f20502006c01d0cc211fc344800d014e031c3998797000602343cd813d0282528424d8de3216d050624d9114827b007433086890e66000c7688ea5255608bc74b40c7818e3b0c2498ed8818f128424d9118814f11fc00e845d0cc21e5c001800d011a029c25080c7027a137489a90c9124208c4844413d818e007422f845d0b9219843448003027a1c9c26b8141048e43020a0c01d0cc24c743c0855b0aba1d6209ec2472191031e3308003050e44d449082352111029e00e845f08ba172433080031da2248474b80c7050e029c1ab82ab019708a474240c792423a5c001822f1d49023623f86890dea012c22f845d0a4e132c244848f1de23b648b88603050e1c9c7278ee91d4a3bbc13286290d161aa447088f904763a149658209061e0fac3ab82950e7a32a2025c483091e3b0a006c01d0cc2000c006804b00a240e42418de91bce42dc11d822f20520a2c83b405188c61224028405384523022025c00d003a198423f8003009623b423f91150926014481c92132182018411790828097003400e866108fe1a243cb804b222a452c79a862d092614ac015805120721cb439390c12286452446284d51022238a025c66108fe23b2006c47f001a014c00e845d08be1984344800323aa48fc04290830096413c114808c8097000c2e486610d7e08a4117808d21824b2c143804a80a7003423f805300050236416903680a7475491f9083045208bc81b82ab2181003623f8003001a45c42448e131c22014c044881b0556031c8444053a2e20232006c47f091200347088e1300060234044881b00a64222063c22f21910236114923f2111014e00e845d08be172433086890006021411782292192022439792cb009713b42d08a5c801b007403986610d12000c81c8c5b0e4e4ddc66c82cb001a0b2c830909b26aa3d2a006c22f1ba2031c86b4003803a1e6c3308053000611fc344800d00963ad441690ef091243d481c808d18b61c9c855910320de441c9bb8cd900be3d4c4198fc680971984250848f21ea43bc1438921215608c4837400d801e00dc75a84a1091e43d48fc90ee80071e6c02980031d6a20b4877801d0f2e442425a8215006e48fc837865d001a3f1c974816f01090036029879b000604f475a40038f3600347e3817f0096000c794801f00f21e6c0068fc704ce43bc2aa804b2649000e3cd800d1f8e099c8778555009605fc029831f1ea6119c45588ad11624a5c948881f00f2000c00280cb02820b0414d8345254241ba18fc79b00a637246e58661058241bc3e98067107642ac11e901c858308ac80e8231055642aa133c79b00a61e5c039800d1f8e05fc25382c10d06132c025801d0cc20c7c87a9193090e10cc79491031ea6007c04580791032208c054826704ca40741e290aa863f19843cb879b003a014c00684a700e63f1c0bf82c10d0613cc18f845f1b92372c1c684db06d214f21c6c053003a129c3cb879b00e600347e3817f0582117c3308683063e14dc2e48dc91b960d5c26c83698aba11d21abc01d0cc213b498e84c506ab1e0430e431f80e63f1c0bf82c108be17248bc8474858344240208043067e068c7c6901d063228ea10ac5270a5e117c0208f8c801b014c3cd800d21de129c42f400d80a61e6c3cb9109003a20fc837800d0a4e14bc7c6804108c2117c26584b121ea17c4922400d8f3620fc837800d25ce22ea006c79b107e41bc029879b001a013c10a42ab8506245210ac18f0b1617c487a91711e52070e00f807882eb05fc2aa858680a71e6c0e190ab21ca1e5c88481751d6a306c452881f004a014c118906f0556012c10a42ab855601e20e1c79b21ca1e5c88481751d6a306c452881f004a014c0e18fc702fe012c03c41fd8506330a0e1c79b038643943cb910902ea3ad460d889b2476014c0fe921f097507f642f90ef107e) (ReplayFast.packedGroup 6 0x92468c91db053234c436b8cc0905f1ddc32780091116236c33c883310761204295882e890336bc6ed8249090120ee32786f70e1e20bc2958ddf23b6362a419c83f0eee3474124882d1a321bdc8ed8d30905f05ec974482d9a321364697482983024ba2411c72b0e79206e3378819846a35ca408c4330c9e4aca407c035065e066c3a8d255024d161e0048678893b189439f867911aa473c92d849d088a1d442c38c78901b4acc5d6480791aa024a064d23b01911f766b38759846e36ba32bc6571ae51d3614184ee80ab337c6ed80550c4a4d5a39ec7b50f620adc6fc471b98f2136463047119c7e37a42a88d108dd736fc1268c7889d308e46bf40cf8c4e033c27486390a6200241e383bd0dd6228c1648711134d1c4e3f48daa8e231ec44fd86d513ed1bae33d8639099b1ed43d9861c819f033c31c8531099a367c274c73309d21442266c7b50f6608c430e86651af50d2e6cf82311af5033e2668035259612dc067872d19260214040804700be0d2a266c0cf0e5a136426686278c721ed43d98494899b318431c8009078e0ef43d787b10a62228c63e8c5d05920a7c5ad8b5716b21fa464440cf899a033c63c44cd8c721ed43d98035096e4b2c64980850102011c02f834b0cf618721a5c16f0b3a118c31c853100120f1c1de85a30282228c16883a10a2214542b584e90bda0d2c92f8da6819f31a431580cf0c721ed43d984cd190a198430e44cd990231a431c846300121ed43d9859d0b2a168c3b785410ac214ac2a98c01092b19fc30e40cf98d200241ac8c530f3a1e5c6328c850aa64252004c495099a11b433086650dfe11fc1ad8009019e16741de83c30b46129c8ae811706de158431386eb091e3212375c48f18ca31742a981910692290a313cc6d1ad608d46d944cd8012033c26645318cbe38c2274c4bb0b4e165426c81fd09dd12ee2d3859509d205cc27344a78b2a168c58c4495892a00240678c75091e37c224ac0cf0012128c2468c6c892706d424a8944825f50f44a289e503d6258a004c0cf006a002496586ff025e129c6f8412f80121bfc01a92cb0e2201840978483011e375a097c0cf00121bfc01a92cb041618fc10283bd0e2201742ce805f03ba169c2ca828309de04bc2428e1719b634ac65784d5105104be2538dd68013033c23f8009025e124c14ec683240104be004829d025e12246c9412f8e220184004829d0a62017409784ba8a6312246b744bb8912335a097c711077a0f1c02e8061025d0a760678711077a0f1c02e8061058e33546b592491b1d0806384829f16c5037e6c982331add002623f80090109023e6b382331b1500261de871100ba017c03080cf0f6a0f1c3d983c3001233546b58d25011e37c431c82010c3a0b1c6c78661053a0ddc3138dfc811f1c4406780611ad608dc0474009891a0022047c0cf08fe16542d184a709760d6c914853080131c4402e805f00c2011c06780df0402336c6b98d2b011e0a6c00483a11b75002632e816f068e085c42e929103a20022047cd2b1ae60ef42ce87b50f620f0c2d1808f0e561bac17c8667073a0ddc711856b1b7615641a489d0811f34ac6b98cdb077a16740ee8e1b0546023a100c71100c2017423f83c7076a0ef431c88c90e660b449c182f881bf1c441de805d0b3a017c0ee8061019e0f1c1e185a3058e080438986610cbe0ddc2b583a10696367c6658d5f01be34621a5c3bd07860ddc2ce81dd069634541178d1c86970d2c663822f199d0d2e38d8d631b0235ec2ac834b05422d3238dc0df045e370a389c3bd078e0b1c2ce81dd19b6365c6958713073a0744a2347139ae608bc6dd4201877a0f1c388805d00c20b1c3da87b30c3a18e41008d9723464fea388c03508fe020230fca5d06b5124e30f8493090637b230fcdcf0912374a067c47f0c3e3ab4067469b878e0ed4102820b0c7e0a5234cc60d0c8a16346b982311b2d1a0e2d3859506ba0aac276461f8946183430f8dd70c8a16346b9847f06b6480437f86990d06387a34cc3310cad1a0e2d1874b266a0cbc32bc2351b75183e34586f70d51120626c8d8a819f187c306847f18ea31a437f835b019e188c3b58c80819f187c63486450b1a3174236866918fa16742ca87b50b4e0f243a28c850c9211fc021860d18ea127c6388481019e31e446f868b0c1e1cfc640843f046e3192067c46d0cd231f490084cb122a097c322860d18ea0f1c1da8481019e0a5463c84db25c5187e24c861e8c6731741198c608c3f183424d8c7508fe3ab2306c6390a6d0afe3da87b10cd20afc304c72b0dd1180e012933a8b1b1ed43d98ca088cb154c23245878d36233a2aec7190e02367a2adc03f2399154624292988a971ed43d786f50e321c3c638871b18f11276312849d25a10afe3da83c7077a1ec433482bf058e1bca29bc7b50f664b0a286c03b050649ba26cc73109b1140e3128de889ef08dc6bb401f803e18846f544eb89aa112226cc7b50f5e136226dc7b50f5e1bd437b8c7909b30a148c444cd899a31a42478dce899b120c24d8c6c897712346d944af81b60272253c48d0932373a248cdb300b6358a243cd6f00b637b2236c7b50f66191430e446b8c5214ac267844488cf193c3288d6a886718943118de0871b0d6c28282b886af133c31584af0a050a2e1f487cc84c7142c284872b0e4a1c9c05f83570516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375c388c6390f6a1ecc21946fd80ce375c31c801f1ba612ec00487b50f661aa42698ca314c2362c26686490cbe19946ef8d670d164b52354cc0f17e219f430e450380ce375c31c801f1ba6002466986a91156221c28184ff1b16298465146a98f6a1ecc47386d71ace492c6ef45038f6a1ecc96d86fd1bbe10ce32f861c80cf007c6e984bb0012193c0338cd3089a222c46d84331b1611949888dda89ff134c27f44658f6a1ebc31f82850d9d10ce004824904961c646d78c69245210cc33c40678c9e007c6e9800900ce362c124824b04661c646d78c691ace0174914832d0866379433c88d324761192033c59d00ce36bc126823718d2359c02e82b5276a326446680da80cf193c33a801f08c600243d8852918d212f40278239232e359c4458067065a242c15a88db1bca377c5a98bff0daa1f5428186788a5300d4275c05d09720202240ce2f0f661ebc3b687970f3a0c3c7078db70a5a00020bac7b50f661ebc31c861d0cc219f4363800a82d70a0c0b540dd821e02fa067c02b09d5023626784d11a0e05cc647401f819e118c00487b30f5e023425f801f1bae31d402780dd0c860d647178d030eda14a40c5852d0662068c4058dbb1c4608d441f8d7281bb033c00f8dd7011a31d423184bf001216543d785a30a82387c2958c1b180a226c450923b238e28c40ba8e231a5620fc6b982311b2e136471287b91c2d007e327808d0012007c63482390496359c6c5882309b2377c6ed809311a648ec51889091bca20fc690401f81ba193c0678463011a12fc3d987af0902007c274c64306b20b161988e2f0ed9007e067808d08c612fc32780dd0902189400487b30b2a168c2a0801f0d2e18fc26c933309d2320438d8c5304664a6462e91cf058a23544538c7c89d31ebc3d8824b1b4614ac42a8c050e26301a00fc5a30b2a1504067808d08c612fc004801f09d232041258da289d303243d7852b180a1ee464487b9049636aa064cc790496366a00fc64f011a007c7168c791836032444d401f8b4616542a080cf011a118c25f864f003e1aa42748c808d5300242d385950f5e14ac60287b90d521a7c34e8b210e9a2fca354c8551911007e2d185950a82033c23184bf00121ebc411801f190214ac602855ba396322200fc0090ab638dc04988d511a6473c91d801f0dae32e46258ce48ab7193c42a86f50e161bdc39e8e3a890336e463284d904721bac6b184811b8a215437a86f70e7a370a240c0090b4e1654321835914c238bc67a84ef0902327a06ec64f019e118c04684bf0012169c2ca8379049a08dc1248db918d2317438d84d901ba190c1ac8a611c5e314c2778c4d090314b426a8bf281bb31a41bc8c810a5620a462b883f0f4902360678009006a02343218359245208242ad80dd0c4a1aa467a8237049233b467884d923b60a0c6838d0b191e024c0158e2a81bb00240678035011a0d64914855b0c9e36bc24082370492359c6c591db06e6377c04988d32476242436b8d2101ba334a354c009019e02341ac92290ab6193c31288911136473c91d88d5121219e435487111066358c6e582330e1620b46c3471188ca371a354c009019e00d404683590c8648a4413830f0ab618943278891239e235433c86f5113648ec484852d0412169c2ca8249031a000462c85ed0d52369c26c828309de144a354c249046e20cc6af8d8309b21c2c6bb455b9c5e375c681852d0ab500060c685530002202a2adcdbb076a16741de85951c4a10e42fd85f3085a2f62046c0cf00120ed42ca83c30b4615042ad8dd71c3e14ac3548dbb011a34ac388833d1a060c5c4df471180be06549da408d9b7614ac3168463076a16741de85a3025a155441481810ac6197432a808d1ae6386c1c391db086a2f5a354c62d0012203c6818c4f1142471c4278d2b0aaa4ce22adc5a30b2a150401a80090c9e10cc2ad8de10e22242469a91fb0ab6002432785a30b2a15042198de10e22242469a80351b8a08dc1248d7f1b4620fc26c91db1c5a0dcc3548e368e230024454888b239e236c6278d0d101e371411b82491afe368c26c91db1c5a024c71b455b8866193c2d185950a82118c004859d105e20ec2ad812d0aaa24242b188ad1116471c46d86790fba1c4442882330e2e360a428c7af0f62362c6d5852b186e28fc61a4711801210cc32789091116236c33c88ad238e22a48e785550b4616542a084d9101e1c443858ddb2672341a3eec0090c9e242444588db0b46118c2ce812d0ac61ecc1de87b107860db43ca86670fba08dc1198dc31b0e024c416c4d91b7d1f766b18d670a5620a22adc83b105e10cc2d185950a8200d41da83c30ab61f74416805f10a2358c1248d5f00fe065419e916519da081418b8283154206e464b485180be00d42d383b50b2a0f0c11b82331b5e361c26c8dbf00fe065419e8cf522ca081414184ef193e13540dc8ab4905b345411b8d1c8fbb193c01a80090f6a1ec43ee884f1a2a08cc416880f19ce22448e788d50cf2024c37a91af1a61213e01a91fa8fbb47ec690455b8a5614bc6908cf90fba06642ad48418aa63602417c433105e20ee067879e8d5310cc01a8009076a0f0c04986f70dae1a2c46a88dd1076065419e820b040a184412f828305321aa464584d519a520ee1de83c306e2330415a8c98905f193c00487770cde20fc41789091a3a) (ReplayFast.packedGroup 6 0x183470186510c4a00243d88cff2532473c46a867901261bd48d48e0a8307183470186510c4a00243da85a70f660f242ce85950e8a4ccc30e8e0f19fe19a439f929922d6382a02cc0071bda183470187b30f5e190c1ac858d058a35bc11b8db680ab001c6f6860d1c0612ec02a8cab01ba381c02c82011c1905d6124824d046e364c63891db1add03763da87af28b501666e984d500b21d2c6e985950f5e168c2a0852b182d01663dc8e1280ab001c6f6860d1c06374c004817300764a047038209061e190c7068055065e33fc00f870b1c2501560038ded0c1a380c25d80dc803f189494c82b3239e182c9ac40078012007c25d8059000e0154701864f0c4a05d470682b71c0e060c2348cab00764a0410480dd065e33fc2a8889b239e48ec46a84811b261c3c33c44818c9e00243d8850d19ae1b5c705931b2351037601d820925020ed41e18db71e9e09341248c711b2603740b54469803e12ec02c800700aa380c0ba8e0d056e060c70386250c9e00243da87b1019e473c46a846922c20cbc6db8237049235bc6c9809300f2382a234c625019e473c46a84d51c1a16543d785a319fe15242998b27182e1a7c33c42b7801205cc31f84651b26092c124823318e236dc6b780350eee4ccc34d8e0f097a33fa0c1c25f00b2007c00380551c0618940048e070306382c34586f7056e32ac26a844d9a26033a15bc007003e381c02a8e030306382c34584bb00b205d470686250c9e00241418d93049609241198c711b6e35bc3bb8e0f0e7e081e04988cf11a9060e003801f1c0e016402a8e030c4a193c004818319560a0c6c9824b049208cc3878c711b6e35bc3bb866b1c1e22fc4068d268307001c00f8e0704be016402a8e030c4a118c00487b5078e0ed43d8809f005613540678295113e01e44128d6f047231c4294947319ad05d631280090f6a1ec432181831b2611945308e0719561354067889f11be080412f860f1c1601e46b78239046e05d2100c6430412081c01a8db7049a31c20c1c24b049205d663892291b6d01560038059003e002431c805506b2120467f40558c721ed43d9805501f3199430e4055800e007c70684bb0c7201540548e0b1c2611946c9869700b200241e383bd0b2a1ec42d18d6f05920a7c1178db722ba33fc2a4853316d62d543ea817480ab18e40038059003e118c00487b5078e1ecc1de85950b46381c3888e0b0c3a19843328e0f1ade121c02a8cab19860a0c6c982c9053e08c41178c711b6e48a48ae8e0d199233fa02ac62b019e226c91d92bc800f1ed43d9800700aa18e421940a98f6a1ebc39186c680ab016423484cf09a2015470b8173195d0156100800700b211a426887b50f6601540b9863f249602a202ac0070402016423484d101f2193c26781830dea002402a4201800e016423484cf09a2060c37a801f097600242328e1719662984286864319be20442264183803e12ec3d882991c2e32cc0c191a914c1060e07c87b5078e0ef43d886e90dde19ac16340f9803e118c48580a9007603e46af824b09d6317207cc03b003e118c11c823309d63182054cc9b0466325a03cc2b70cd61bca033ccdb199608cc663400780b2007c25d80090f6a1ebc00380790dea019c71481730c7e1b3c65b80a91c36193c9b240a98f6619ec357406780f2001c02c806718fa009437a80091c7617d41ab406780b2133c03c86f5000e007c25d80090b4e16742ca85a30152386c0338ce1089a2134455406780ce386a054c6f500121ed43d986390d5101e6003801f00b212ec00487b50f660a6471484cf0402386c31c80791b3e1c5424a8bf680f318e414c8e29099e18ac00487af14c232dc01580cf1136227c452923b104a207c07c8c7d009e01e40548ce30fa635ec11a8dc322ba060c68540a98116303c608869f015103e631c8a61196e169c2ce85950b46413c12f80f928e6338207cc035259600241da83c30fa601746bd93b50cba016c95e80f91c7234c43cd8ddc84030164003801f09760a6471484cf0e1a303a033c675003e118c2944007803e12ec02c846300ce001c00482010532385c38084b917f9140e141816b040a463405f42998f6a1ebc9874007803e12ec02c80670f6a1ecc3d786f5053218fc36786af00b205cc00f84bb08ca1ed43d7863f0d9e097c003800908d2134464d8249049608cc64f8c4d192e4ccc91480350cde023465c820b197a12f61878d2888d3007c25d8463001211a2003c007195d0a6637a801f09760164033865500121ce414c861114c212f470b9365196512f602c801f0976118c00484bc8533016400f84bb08c6002414c84bd899e11a625c8bf08533016400f84bb08c6002470b8469196613448028bf1113612f491d844d11ce337c14c8d7688d31bd432a801f0976002401d828324de0152033c7b50f6618e430e863900121ed43d786650cf61b1c100806714c232cc268867f17e1019e1e383bd0592019a100c4cf0df6303a033cd770402366a02cc01f097600243da87b30f5e1ec40338dd70c7201646ed86c70e46377c6f4861d0cc219f46f287d517fd01660338dd7003e374c3da87b100b21bd437d8d3f1bbd01663898ddf0caa007c28180671bae18e46e984bb00121ed43d986a90dfa134c4758ca31116025447384691ace011c02780590cca32fc6348d21276a053406b471380ce)) (q (ReplayFast.packedGroup 6 0x498c03f801b0202459207cc2d30d2e0f1c1da82951946134c1328b2c80b3015432580490df61a2c27984bb00120824321805901f2024c46988d711ca221c1af8cd30a1a13fc651435f8db20a6c151842b1acd03e6004804909e612ec104864300b2015432580f90012012417485a30b2a15042678621006a1bec27984bb078623748e792e3200a224412f8cb91a1a08140b5880f18a202fa174c46908d50ace8e780f880b31bec369869709e616542d18d8b0e72368c26780588413015401a80490df61b4c34b84f3097608240ba82831b161ce42678c0e82eb00d4104825f0c42012400481751946134c0498e1d0c1d05d601a820904be192c31080490012133c30788dd01f323549884055806a012437d868b0d2e00246eb862b099e01546cb80f90412298412f844d195d03e63218e1f0092375c26786fb0da61a5c27984bb0b2a168c2a0852b0e6a3052064c5f1182501566eb86d3009213cc25d85950b460b4c39c80550c86387c02cc5410a56305202ac009009213cc25d8bf705a61b4c1de858d18fe35cc8d6829f16bd0126003805500b2012406481751be1032631c860d18da12dc298838f1bed012602c80550192001c00487b50f6601246e78df10c5618e407c915d09d233f46fd92991136187412dc6490cbe19846fb8dfd0d161cfc40040f9800e189c6d980df078a091c6c740df9b66199411a8d6a809301643068dd701f2037c6dd82351ae6183421582b519b601242c686431c3e36ec012800903264b3206fc0550192183402c80df1c361a2c6eb862b09d2387c60d852b113e228446f88f91c4a1be43dc86a50d4e181c26a825f061e4a0465740f980b218346cb80731b7208c41748d7281bf01643068dd700aa03243da87b30b2a1ebc2d186690c3a190c70f85411c4a14ac3dc8a1a80b3015400380f901be373c6ef8059092a31a41258d8a81bf03e402a80c904b6037c38782b300b231f424a8c608567032406f870b000e37fa06fc675000e037c1598df71b66092411b84968567016463e84951b71037e159805918fa125463082e901bd0ace0648621000e002463682b3239e235433c864d08ce1ddc6fe425b8cea01540648007001201cc12d835f09d2120224bcd8f104635aa240cdfb0b2a1ebc2d184bf0a8214ac2408c0486bf001c24b425b81f20154064825b09d212f471b835f0e1638ea1afc35f1af6194442a435fa5120d7c71c864d10a912f624a82e9049636f212dc0f900aa096c24a824d1b8512563da87b10cd2182212dc073058903e602a867501f2125412d8db900aa03e412d84950c96032437b84bd09b2473c275824d0a5336bc6e2889106b233d2275c055019203e412d86f70c96125425e84d9239e093460d8dae89b3192c37b862100124d6225ec0c90c4200249ac8c690192188434b8009239e496c0678c4d050629849408643061e3204295855b0c0d096e25e84950c96032437b86210012136446a91cf09d613a4174852918d232040679299189a096c629452989d2473c0648621001208e46b38d7f019e4a6464b8ced04b70a0c12d44e98f661ebc27444eb98c20ba46de44d9819218842c344bd892a192c06486f70c42001c0048dcf1b1e31b424b93510012033c6538283014e4a046fd832f253233f224bc24d1b6512560648621000e002402c8dcf1b1e024c46a91cf24b6033c4488ca719fa0a0c1ac92811bf60c3c295860709031ee46ff4469a39e201a1c7c0350da600241e383bd071e33646b58cd505a20a8c5a940f980aa03e402c8469049631a2174c59d0b460ba2234c05501f2032437b86210d2e00240fc8469049631340538c810c960024295849d190a08cc42d8c5c88d30b4c162c6751b710afe14d829f08563172159c0071b9e00242ca85a3245237ec94c8cfd0a82203a07cc007019200243108dcf03f2329c01d86f70d1616742ca87b10b460924119824b1b6635ac6368777245247ec6fe8dfb1a4a15ac2a0873f0aae14ac61b87710ca5032600380090192373c6fa863f09b2363c07c8df1056631b401a820b061e0afc6fb8703049236cc914832f1bf6007c67e42bf856631b4821825f02e6329c01580f91be213646c780090e4a0a642658497113e2094a398cd512160ade1198d6a856703e46f884d90403092c6c740f989b2363c31f87b50f661cb41008c6d046203e46b542079a7e37da100cd8f00120f1c1de8035096e316c2988d6b1bee0b2414f8b570e0e37fa064c60d0192385c31f84d90b1a365c6b9823102eb016463a40c98f6a1ecc3d881750cd21874374863f0e56032495582be82eb05d426c8ddb1c52192c26c805918f2009400487b50f661bac11c8d770ce24a2445f9361068a0d7c6978e2d0016155c3bd417582ea163431f92ab019312b4064417581be357c11c80590e35037e119824b18ba01662568eac80ab001c25d8ded0c1a380c02a8e070c7e11942c680de80ab01546e980071bda18347018625001201646db81751c16024c46a91cf019e32ac14181838492364a0bac0591b6e001c6f6860d02ea380a02cc0071bda183470180591c1a374c3128009030635bc944806f0cb60d141af8d271c1e1cfc32682011c16353c6c9870f040719e446988fd26b50806326873f0c4a1a2c1034183800e37b402c8e0d00aa374c0c1820304021834701823918e2018c9b442018306) (q (ReplayFast.packedGroup 6 0x23c25a865f189a31f426986fb0d51023e279859d0b2a17e404780070dfe0aac279868305721dcc14e846d076a16741de83c300b213049b6920d0f1a1e2c9da8d9900ba077424940a7a41a1bfa047c00709e61a0c15c86ff0c8a1ed42d383c90b3a165405340678d2e13cc003846d0dfe19143da85a7079216742ca807300ce023c14e86830cfa0ae426080a780b21d14906408f89e6001c236808f0c1a19a439c408f800e11b433d800709e611b437f80090e7219ac33380250b3a168c2b0807309e613046f88e230aa627ca033c0730d2e13cc003846d00ce029c34c80a90192130404740c98b3a168c33086650ac203241188d8f1b4e154c61440c98b3a168c2b08d6b108230a2054c7150df6365c32f8d9e814f001c27986830572016414e806708da191433f80730982163432b406780e61a5c279867500ce023e00386450b4e16542d1920106b60a742768db9014e01e6999933480cf19d403984f3000e1bfc32284c10b1a019c155802480cf167400386450b2a1ed42d383c900e613cc33a84c10e8a1a5c37f84ed0572483402cc0070c8a010c2ca85a3087901269998544804b01cc1e383c9077a36e4125832a803f1c3437d8e1a800f0124279801f00e6001c306802509864aaa02ac2311ae5009601280070c1a007c02484f3097601546eb8d73099e08d46dd84e91c3e1ebc50387b91c49015600f80550472359a02ac049004a007c27984bb099e08e41268d6309d205d2012c01f00e6001c306804909e6130c003860d003e012427984bb004a119470b8239255635da012c025000e183400f8d971b3608e431f858d1abd0096003860d003e012427984bb0f66092c1188e171ae60a6406e86710d5d001e00f804909e612ec00380251be201546fa8465040101560038dcf004a37c4024801f00121ed43d88603239e092c11c88d51b1e35ac03c80931bed009600f80071b9e009402480090f6a1ecc31c80671bea18ac2678449113e237c02c825f00aa1bec9714059800e373c02480671bea133c00f8025001218ac224889b0c721ed43d991590c3a199412d8d6b1bf608d41988db2803f012427984bb000e00243da87b3003e18e43068dcf00b2019c6fa84cf0d51019e003860d1b9e18e402484f3097600243da87b30f6205cc14c80a9194e37dc2688dff0c3a198433e8b0d1bf90166003801f0c1a01646c7804909e612ec37a8715053237d202cc01f000e1834636904f04be373c31c804909e612ec00487b50f6211945308df5194e18ac26780cf113e237c02c86f50df6081a02cc7b50f664b8c02ac4331bed007e02480070012007c6e78c6d1be201546fa870d00b2329c01585f106ad016602c8035009213cc25d85950a0501660038df11b1e0adc0038df11b1e01641248db280b301240038dcf00aa37d400484e90eee37ec6fe864d00cd01560038dcf0c4a012427984bb001205cc232829901ba329c6c786f504be00ac2689005113e473c41288d528e6335415b890b1bee192c33c401f809213cc25d805500b2007c63c863f08ca1634319408d8466317200fc04909e6018c04781f91c5219a400f8d9b046635dc1248dbf04c20d34810401f811e03240fc8203196608243d987b51c5219a430e86431c5a18940318035009213cc25d80091a9e05ac1418d77040a02fc07c830f021e007c0464209806a012427984bb0b2a1c642818d9a8407023c06481f90f6a38a4334862500921ec480291cf11aa201403180090cf219441328d7683f3012427984bb0f6a1ecc31f84650b1a1874334820881931ed43d98ddb1bbe18fc334861c811f012427984bb0192376c31f84650b1a023a064c0090c96012438086250cf24d2c46b405980aa012427984bb0f6a0f1c3d983bd1c2e375c0b9863f08ca32bc2c6861d1b2e13446b986691c360b2414f89a880ab012427984bb0f6a1ecc2ca85a300aa01640fc8dd71c36133c334861d0c86387c2a0852b09e616742ca85f9019107e60fc8ddf0f661ed4334861d0c863784024870d0c4200242ca85a30a82080c6b386510cf223648e38759009200244078cf90be214bc0c3858a84071ecc3da86690c3a190c6f080490e1a188403180092512476c1a282a10cb60cb46908de50c9a1cfc10142a19b1609246d742658b1a190c944867108fa0d3c130c59d0b46196c13042099af608cc6cf41f98092133c02484f3097616742ca85f90be2280a0bacd7f0b2a1ebc2d185410a56305c3dc8d8281f3194411b87b30f6a19a430e86430092002407c9351246d03e6004802d26a2002422285270a563434407852880b3015402480090f6a1ecc63a8c7d18d219a430e864319020164033d31111aa473c235405998ea19443268c5d190a01bc6a7832d1b710156024800900aa31d4634864b00b231840338c4d05664012033c04918d20024530864305d2320202cc04900aa31a42678c750c96188437d86d30d2e13cc25d8009078e0ef43d783c30b460b4c15f81f90e722d7c6268c1d00ce0b2401d8db900d2196c19688fb09d203ac6428c81065e12743a78b8280ab012437d86d30d2e13cc25d8009076a165401a806300aa188402c82d30e7203e426781f900ce08240ba864305d232e2033c2d30da60f1c1de82cd08562d7c150806681f30b4c03186fb0da60f1c1da83bd0b2a03e410482cd085608cc6b34209812a) (ReplayFast.packedGroup 6 0x1fe11a8c7480b3001c37f876b0091015600386ff00920cc41ac846d001233d402c8c6500aa062c6dd860d0cc2199425880df1b8e12441ad85271015016600386ff00920cc423686490086002425980851d5a02041ad816f1b66017c29392e91a39015600386ff00920cc402a8db3094a1dac1ad405580920d6400386ff066233d4632818b0c8a00243da87b3009e01546e38a311016222c29388db057208e426e8d630dd6492c0498dc280ab012400386ff066201642364049800e1bfc48a80490c8a4ccc2ca85a30a8a0e3415c80b7073e0e840974049800e11b4024835b096612c402a8dbb18ea388440c4055800e01241ad84b1096611b402a8c65046e388462e4055800e01241ad84b108da093402c87a48093001c23686ff061e00242938049096612c4252805518ca36ec6e28db30c46013c03380591b8d01560038049096212cc23680550cde0234126807e811b001c236866f00f3206463a4055800e012425880a68093001c37f83b507860cf408b846d010a01540248079241a0214126800708da19bc03fc23718b901e61da83c3067a045c042804918ca483402cc66f0472358a02ac0070dfe0ed41e1833d022e11bc042852708da1924004860d0cbe198402a8c651b6636fc6e18dc70d1628c44548dc50c521cfc467405587860ef4330866506de01542ce85a30ac231746428c6d0692154c5d140558cca198406f8235009e36040c9880a809336ec63a881b241900961ae8d92803f015400f800708da009402c866f00920d740464059804a016402a8675014e001a024cd77046e36fa012c059004a001c32285950b4648a4024405b8952458a02cc59d000e191401285690b4611b402c866f0ac224541ad80550cea13cc15c86830f6a1ecc9258d330aba30a402d8df70aa638e202dc055000e1914012856909e60ae4341846d00b219bc3da87b3249616742d185610aba24541ad86751a6630a402d84cb0dfe002403c829b0c0901e664c8b6305b645bc5e8405b9b1e154c6d3405989e6001c15c86830c8a00941ad80550cea245402c855d1a66016c6af82371b0e309491493331b4614bc678405b800e24541ad80550cea13cc15c868300b234cc2ae8645004a08cc03f9229266635fc0648cec80b3001c322846d0cce13cc15c868300aa19d402c805b00f20d6499987a480b316740038645004a15a42d1846d0cce158427982b90d06015400f86490dfe0c3c48a8009011e016202dc007004a13cc15c868300aa14bc02d808fa452023603f8d87046e357a03fc2330492358a03cccf1046633b202dcda3046635fa02cc05b1c5a368c35f805880b7188c03c871900b219e435f88d31bea35dc005923b00b64af203ccd8f1abe369c02d80678e7e4af492e875680b31c646198233108235aa02ac025003e001c23686ff0c8a24542ce83bd0b2a168c0678055096a385c6f8817306ba32bc02c9229266609f470f85451a060ae429786bf00ce01e43338e230ac2154c0dc8ac080f335cc6cb83c7077a0b2470d8709053e2da2033cdf10b3a168c3378e230ac2154c6114059804a001c02a84b5003e385c1ae8d97019e37c4279846d0dfe191448a87b50f6616742d18dbb045e35cc925866f1c36388c2b087090aa630a49b3920d0571015601280070dfe0d6c02a8059022e021202cc3b507861dac19e4055800e0d6c90080250c8a168c9148078804b007c003802500ce015402c860d0d320d7470b4059800e11b46fa8df106ba19946c782311ad501560338007004a007c02a8df506ba080202ac05909e6001c02a80070c8a163433a807f00cf001c012801f0c8a31e4636835d0119016601280070c8a01640338c6d011b1834046406780b2009400380670d32363c1238db280cf0b1402cc025003e001c322835d1bea36fc306858d09ee385a012c01f000e11b4012835d18f201646df86eb046a385c3328d7680b3001c27980558d06016415c402588c613cc003846d0dfe19142ca85a3004a1994260835b1b720cc40244025800e11b43228067004a31842a5870918ea197c63e402580ce009438c87090696001c02a846c804b019c003846d0dfe023c0128d96811f197c6cf87051b55019e00f800708da0024033808f0152366c6cb81730cbe326c6cf81bd1b6a45740c58cf081530024003846d00ce023c05480558cbe0152054c01f046235cc6bb8d7b02e6091c64b8d63037a45740c58cec811f0f1c1de8c6118ba31d432f82c918fa0a7c5a9867d16c501fe01286fe80cf19d400386ff004a18ca00fc0070c8a019c04780a9003e023403f8c6c811b318463a858d011901fe04780670152007c63a8c61011a118c0548067003e31d438680070d2e023c279864500121ed43d9924b0e7213045fe401f800e11b400f86670cd6245434b83c7076a023c14a80cf008601fc1de83c7058e13cc1da859d0b2a1ec41e185a31a4615842fc80dd06ee27344d58a15141a08443ba8d8081bb47ec5fc843522ca028200fc697011e02a4279801f0e72284203fc0070dfe010c1e185a300fd033e00384a91d5903262978c2480ff017404a925900fe480c4188cef01d502a6003808f00ce11b432486ff001219d4306865f0cca02a406484b506b6021408b84a6819331b46308c7d18ba1a2c14f92e111cd023e03384f3000e11b432280090f6a1ecc14e82ab0d06)))) (q (q (ReplayFast.packedGroup 6 0x8b4749467d8e5e4eca335d0191d6208ac83542a984a20aa21ddc3bb0b3e1f92028c05120de40741158eb48ccf08a4847465da1f641bc116901c847f08fc6ba8ffd0472412232bc5e1163919563f98a2e8ca74a24a314367a7224a843ef436386ce0d8c1e54651817a4cc2053c0a703b1193e30d86ca8c9b12dc909464b8c8a4cca31fc03700c612a404045cb8b961d8c3be86b50d561f343cf83af0cf625f430e4633803a49ea001c7a300061ea2314c5090bfd189e1fa8e048c43004c0078168838303b40e0460b872a182a294c5c90a510e3e2de838e830b0f8c0c2408d891e023230fc37f25dd183e000896085c31fbc17044e9873613a2272c5cb09c9125e2f4849685d3103c174401f8fea007a306c66f1999182e20b8c768c13176c447460787c24a9a302c3a126d9180e20a82ce8bf3348c52b45f584223de22e7c7af2651169e20f83ca8b470bfc9d5458d86f60bfc9b14587a8ea0fa42e9822f197515ae746822d1d8d15a61cd92c48abb1fac59240f585fe03d214ac5b10529156e2e792de8aa3175c3ec42098ba608222a5c7e918a915262d887eb28dd14ce34f87ba8a53141c64a450d8e6217fa281c187031e394c72d822d1ca913fe0c3818f0322395a27dc187031e05ec72843a992322474433881524160ea421844f7825a4b3a276c5c1273113ae7d68fa689d3055447b44e58ec645e226dc5e72615136628285fe89870bfc98244bd8d5612f43f2858f0b3647441d88694897b0eb41dc91d10b261a5225dc9ef09f62842143c2871322266c34e899c8727023475b40bb802a003c05d433d86060e4c19e44a7883a3dba101c5eb040511b620e846c825704ac3f1449587ce171c8a0849522c912768bd80651665125e29181590ac912560638465171112461d081a0890f178c06544818a8a317c2a0446d8bca3dbc77381d888d7171c91544698bc617143f1812b0fc9119e2f186ee88cb025401c8ee6889b0fcc22886c323a21acc30e412b8cce4744346812a88931e2458f444580d211da21ec5e1106d10de7a191f4886b00f427284610c821f4213ec3e304f910ce23c861709910f262f387870fbd0f1e1ca9208878b00dc22d4371a6be0dc410e43c389ba3fd21dec3bd07862c2c34e8b1087871a8c34f8b82877b2e1458986a117310ed63328d8c871f0f84051891e86db0efc1d8833886bf19841aec01d0d1109b60fb826c869f29241a7435780264a4a1a7cbd917be15c4526434d869a078c0f48a88869b29dc0f78ac886970f3c9d2432b8bc61f7a052c40f01490ba61c8920885c3175c62a42a188260852123c7eb118102961c880a48047008c8049017048e3a02011c0231d5e08f48534023804608ec750423f9aea08ac122908e844f3c0c150823b047e089c83342a1854208a471a42c98d0e1e9a162d38d010d0afe9f683a327ed0ade3508c62856708f4113823f1d210a8682b822d21490a661fa8298853f35b4998429d87ce10d214dc41527cd0a666b691fc852b1fe46b8428b88420b3a13ecd53086d099635e93b284c31ccc28a42338ba60fd49d98d5b0465097e1f986bd0f95096e0fb82e11ffd08ce35e8b36845f1af49f5420987ea07320e1c3e30385081e210942a84071084652420187aa4e7a0fcc3db11e231220e1c30307220cf20dec3030722103c1b6418588264f1a0c1c39f279105d62f0856082d7020471941178eda1ea207dc5e10ac503e62098f3e81bf0e7492940dd8bca033e2e385fa819342e424c90ac81531074a1540a78b1e4592049c3e525f5023e24784a30936442a046c483091a3ae203fc3a30e66021a03cc4991d8d019e20e81d880b30f8c21d40559bc651b2027c1b9030a03ea024c6110c2e1b2a012c3e72771007e1ef869f0b621f02004c2dd268d001e2e2828a8003001c00f8049009e36dc000852705721a0c6c980090492380a004c049003e001c000852705721a0c6c9804f1b6e11b4332822f1add0006024801f009e36dc003846d0c921bfc18780090b3a0ef41e185a3004a380c30686610cca37b4707856106de121c414880b0002349c0c98cff105631c2012c049003e013c6db800708da0024012835919fe063402a8e0b0cd219ac3338ded090e202c7074055803e01240278db70306007c024804f1b6e00941ac8cff031a001c37f830f00120aac1ae8cab1c0e024c46a8835037203ea012c049003e013c6db800708da1bfc18780091c1a188c02a8e0b00b2024c12480251c0d016600f8049000e11b437f830f1c1a188c0278db711aa496c3ab873f1c1e19bc11b8d6e809f007c02480070dfe0c3c2368645122a00242ca85a306624ccc706854519fe0ae429786831b26013c701862300aa382c38193670742061c53440558cd219ac3338ded090e019c707404f800e1bfc1988645266616542d1854506b619fc2364049809e001c37f804909ba1dac15c404f80b2013c02a80070dfe0124198891504be191400487b5078e1ecc1da876b0572132c26f82950dd6093411b862118ba492c63e84db012638749714059800e1bfc2ca85a300b1013e00386ff0b2a168c02780598966187c042404f80aa001c37f8049066211b4322804f00b218342c6807880b331b406f8df0809f0154003804906b211b4004805906b60ae425884df1a0631d4657818d009e01fc6b9866f1c4628c4458881f0385) (ReplayFast.packedGroup 6 0x1592411c6ff104e150240fc3db0f7d0d5628d924706aa11544f8475182a61d423ffc3db27151f865e48bc318922dc23efc3b900ca495a0acc5e9083a45ec0ec815919e51f3e4898c4917951e161ce86e70eca28849a182851a5903fe07f8785051f078c4ae4119842248e207fc0ff051e04649589430851f0464405828e8f0b03fc4bc477b83d2277a371c6e319d11d460a4801a823303fc14781190ea21dec39e87ef0c0651423bdc22f012651443f5894903ce260a3a8c119051e4dcc30193a90e051cf64c081e7128d1b0e4b681e71265046607f81190d7f25e42cac1e7127d12be49e81e712ed0c8e0f3896e82330a3c3ef8119051e21bc8b3860326e64ea41918a1d135a1b0c50d4323851e0e8c248828f0fbe03fc2bc89ef064602b414e4491829204040d043238fbe099c35f81010b260a7412a84ae854f495c1e5429d803605f4a05428f81fe277c10ac1e912f1046608787ff27a602b400d8153092103fe0d885e928660a9c1f8916701fe1074129917b03b203443bd943b016604640e286bf007e1654147829707960bb48be8d4c81ff0a9c1f880ff0e92104c14e8439042a0c8c13b87038caa28bc3fa8a2c8cab1fac3f78a2a853b0a743018a14853b1d2450986550bd2104c8b384610e7a1c0c1cf829d05a626ac4fe840b14221b543e247038af626b4361c9ff137e28641ed8c8305c11a664e580f5137519565a5893e864717a420981d902b201940d8811924ae348c8e182670b2a0c8a07fc0ff092f277c213c1f1127d03d61bf80f481ff17cc07f42b385660c6e3fc865485671a644f540ff854e057424b876f06c250b4a1993dd0e7250ac1fc83b9040e277c38180ad01b24e8c02e80ff06f21e6c3cc80ed28421b0c213875105660b6c4da42b38bae1f5c49182b306351d4616d89a0863721d418d82ff13991c0e1f891b30d860b4c9c446c38d8627644da8a1d138e463c51746c38bae1f5c4948815137a0f3ca0646998fd62f4a24bc361285a053c2b38497250e01a42c8801b012a1afa153c2a7083a50ac327c95d0c4f07b449f42a792ba0a9c0f789de854f50cc5a580f90826031430182150c4e07b44a5893712660a9c4a3462792a225544b48965054f084416e86d5054e0b82294d34309160afa25ec3e90589025e65d809707960ca46a686270c2a193a24ec0330ea111462e9845088e750fc2e992a50f5e4dec6b6849d2662039495143f38cfe11ca12fc3f30d7a1c0c12f44698dc612f4a03858f116a1e143bf86c3286a222205ccd0f0a521a6405c84688d8722cc3f0429fa84a0a7a146c5d3021e1d941d0947b051a0822228c451083e0fd40d787af1ada1b0ca1093b30eb61d8402486e5198a4844194830d017a0822361c3f528421b043e7875b103d1146361844d08a2207e37287850fc1206e3bf86e4903319bc3ca4811883a094c1f88361014e161c67988311bde45ea053c1450202029a407c6151a9505063d1835f0f51000e3d1800302821ea2406c0bb24b10d861f8836090170e8c463480791e6240a402d1a71891037e17580de9003212c62447e5843e1864308876d23210a0612691d884eb09d414083ca8ddb1bb43f347e3821e06823efc10d0166099a236c5c708d917f62e185050bf90b0e16192251e8900e61f680388fbb33cc8dd47d985fe4dd20abc2ef268904268ee88b7021202bc0ab85868fa735249fc930d06191f4620a93c68f970c0c51b47c58bae1fd49e847b3a7ba087403592a28df707dc1be901c814b029493282e8894f1074a3e84a68073171c8a0916500721bea3c4c69f10c51bee20c86fb012a3dba3bdd40108ca46ca3b9c41523ad08be2e9822e8ee314349a1447388e612fa271c66d09c51d66320845883871dac0e144e388fa487c03484e28dbf1e247d4859906164a0c90886df0db650d4444861c86170c2c5ae474d860e28843b283a1286a1e2c3d147458b961ad435583558f160d5226dc14f09b51cee20985e90e8a03e2356c151016907762f4943b03b9114e34387a70d5a1cea05ac0af016a006a0aec1c9075a50aa08dc5cd02ba50ec08d8452826f02540cf80ff026d1d262f480f9082646cca00874588ca076239ec2f126891ce60a7810f0921148e46082d72301041e2918159020e4942391c6df07911c7e08881c9247a295c1d780af1a8a20c400d83ad01fe07522c3c41d19e6075224ed34508260f9c0d793b32736161c13c82f50796039c679446187ce104c24e443587ea174c21a8209008214fc230863d0c4d1c6e0c282768e33479400d84570a851c5e3ad86dc8de300f437847158b862d0a389c47508ee1844007845c8e231174989470f88ea4c74387446d87e2211c0569165016611b2387c6df06550a7e8d980bd053d020e01b80828e1b17142fd445388a650e2385c5c516851c262e191e888d3131c8f2441b883611a2383ccf303b91c1687d8ee1046a423a381c25305da48ba380c3f50ba646c237ec71f11de4f6237dc5e502ae076226ec4dd1fed1bae1e894788dd30fd4a2b46d98d2e4eca36bceed220a08d484c46cf8aae154c7df46cb84b20272363c03f25951afe1f881ca8d670bfc96b46a9876e4682353cfbf0aa63f12352c661003a40e234dc3af0f8a1d2221fc043087d1a6629485a1233d1a367b48f73045a3df2345c40b23091a0ea0e8683211608ac76d4683848a)) (q (ReplayFast.packedGroup 6 0x231621690a6916310a488141138606477a081c1030226006a454c0ed25fd228e35188a31181229e6e088c09147323448c42c18bca4ae4210844905160b022a2c5c10a891fee1d8825919750e4e04783928cd319a495582ca8feb027c8a747f394ca291c3fb8a628fdf18e41a047e38f0e0caa3e2c5bb0fc509b634f801f11e609b23d0c9690fde25923aac3e3263d0fbe1f7876514420e541818e868e9322a451046e395c2241a361c135026625c2328c3e7263e27322e5c11b0aea2832159c3e9263d09b6171826c853f2c945cf41578efa172c35a86ab18d5046e4fe80f582361afc07a8157053e0a2c15987fb0fde2942159ca730fe6293a14fc11b01ea055c3018a630fde299a0abc5ed0d7e046c07a8157053e1944a1e429f85161fd20abc6bf01ea046c30181570e9228543f781ed12c9055e30180f50e06046a07ac0f50dc6055c5338157053e046c3f98a46853f055c08d80f50eaa1b8c467415781fe046c07a86e302ae50f414f82b282af046c07a86e30d7e0bbc9a281ed0eaa232208dc93f03e21afc07a81ed023621344ef815712b9046e35f80f502b207b407f85ed0236144c4ae943f0aff1b34143915082371afc07a8159002250cc20e85e903b203fc36181570afe24e408d89da8d8707b42f6812f129e2554177875525da259c4a983df11820dfc17f8917030e21dc9f246998a264542345c8bf1465195617181f7201115ee31e8641290d12be0fb937e892f26143f7898089272b3c3518b0288c351944f4424b929a028c4b5415f9226091a07cc1f71ee103d624b860301f203d450440f981ea125c2578a5b286617a40f6895b0e92118450389ff0fd6061434c40f581ea125c3618a390bd2124c230857b135903d607a849702be092c07c80c514ce03fc4a382e1124e21b415489308497057c533815f01ea1e842eb815f01ea03fc49887c50e79057e24b815f01ea1a2c3a48703092e03d40af868b0caa1d2407f8a2f145a092c4cf8899114519563a486550bae1d2407f8287142213e4004468b8d16079c57c468b81ea1a2c3f7873c8d17175c0f380f501fe1cf43e2896a82bf03d424b815f14ce125c07a815f0d161e863f789468d17175c07f89310f8a251a0afc1ed03ce057c3d080f9018a03fc4b2894f12d21b543f7825105b2175c34547c589f20ada3d0c57b26f629f20afc1ed02be50cc4aa80ff12ca253c4b4896708061b5416c87c482bf079c0f68a7f15062a0427c869d0fde175c00440f5892e057c07a8a390e5e1d240f38ad681eb057c24b872f1472079c4b689b5136617a4a1984610fd6268c4d680f5030a2682397c933092707b44a8415f892e17b445883e926f61cbc98f80ff053e124c05f841302be278c3d089310be6229a3d0c12503da253c4a984fd0f422552458c8c51162233e4a487eb129522c646284970d7e0614a1980ff1162252449887ab04a20f7c460894b126e24d4496891108160bfc0d582ae919325a43f58966918b125c35f80ff116207b44ae48bf83ce25e2453c92d126e028c45348b78d422b1245ac6a3188d1e8610881f71ecd1cbe3b2830714420e7c97694350e5e1e2c3d048b388161eb49e748b187ce104c2f48e7308c2389c937818503b249cc0e248ad945e23044cf48ab8d3a1a8456848a9876e3a1a453c2111e2115962b28560914b345c4a8485592d2028c4cf48338fd24f5a239c90f08e51f8e3fb88a481e30f640784335866a20ca234c39d0fc51146234845085530b6415447f58fea2f9a3e8c3ff10a9097e6b2825e86171e0c18543d187c61f42041c4a901050ea61e883a88013102c00447bd8fee1ef221bc5c1086d229634e934e8e8b1d143be452387aa148a451c3df05b22432328d1b307ea174c6b492b701fe1942450cb450d3a2d1a44cca1113561b5450a47f98daa2f42106c9fd0d46264a104c3070ed2187201fc20d007e00ec10443d387a61fe4584415fa7ba057a3a9c5690ea51d1e122900c82bf057c6f98898854f1d1c15347918f2249a2125ca2d09f2282211ec24b047a412244fc58f2569226e2c8858f0ac522660af8d7903b9223e12a809c910f00dc01985428e0b017c03193788acb40ec2b144b9911e1592190c7a90972199c26041fb83f60c8438282291d1614ac74a47059d0614ac73c4321848208d47fd852b1fe107ee0fd870504560c82382d06d0a56418a1aec78b06b9199e01b946a8cbb1974333823704863ff2140c70505023ad411c906e80a7014c4438eb48ccf199c824488f91721582445c6190d1122261298e19010200d46ca40cd819a159a443c18b1f19045e3a08116910b1644410932f0ac11fe61ed83d9155503c617f80f126791fd63fa87fb0fe61fe462347f58fea1fac3f78bea8feb2fb43fa8bee90eb146c9a647078bd2053c38348638ed21a043d4485d927e216e03b89ee90af4a5491a485588020fec5734853866231ba428c5650ac2054c8e24355a72a1e2c1aa484f8eda1e7a27ec4fd12be250407889be909b284427c89fc8b4f1ec412985a690970e1c1c089b6861b0c3430c82229083284436a89aa89d34c5495584e890431644410483b8d2a18723c9c7930f22187241bd2cb0dfe12fa140c2810e090cce3cf83330f4d20ce0008da4905f10042058b48905b481c01984be905319fc342861c8e0f107438348259f8e05fc75a45218a42) (q (ReplayFast.packedGroup 6 0x70655d82a91519041e1e783fd157e041c0e0940f125107062ae8a98820f0b6c39c40d19282079c4bd401f803e034408385cb127d041ea1e8be9061e0024a1885ed020e28341a781f10381075e0eb8a9088d34d7434a40d18ad211a49b793d3231a163c1d0830f01661074068917a8ad3342400f830f285202cc20e942b141a15b44f081ef12bd0e9e32d8839097d0e4e4b481ef13d5007e00f839307c60e9c1828a0d0aea24fa1d3c01f0c9d0e4e00f83930d15007e1f1830f073a0e9c2348413016650ac8d192710f960f4400f40d1a53a034200fc9931422283400f891122e6132e50a8497964a2732234c39312f10e9e1d38409921e284a1d3c393073a1d244c143938ef6079c1c9893e8227153408943938e760a3a12ec41518860e7412e81b4867b043c1f681af0606105c138833c82270e84087826726de47bc05e811302da11a21a6c8a1165d0c6e2d885b315290c1e11182ca856f4f4c9b780bd23de05b2081c2fb2081034e3af82b681a303440698102811f45ec12c926c811b4a246c6866f0acd01e61c9808f011a01e215bc7690dca030a146cfd90aaa44d2138d0d30c1508f6123823d1bb1091e86687471d49077612c903c820f107408383a719e646ec0ee4009801202cc2ba81b517d207062b6894082371854308879481eb1a3c3644009941a046c4d580b3060e00240e081e3099603d49ff80ff0636091c39d88c8848f078c4ae831b099603d408793d3013e0f8c26580f5073a4ffc0f180ff048e1eb420481ad142609c44c94247881206b44b4899f021e4f4c128809f0ad1070626580f527fe0e742d783e3135602cc07f831b069a260c4c287ab08161fac4a681ab07c225aca2182510146070448d4009856e078c20481ad099603d41ce83e301fe180c1239403021e4f4c381809f001228b4515899b0f5a09c2004c70301fe132c14385d909f2125c1468009133d125e4ce8c63145d091e3d08965129e091c4b4427184a209c20e0c813038209c215bc0ff0c06125c4c084f928d225ac15b898484e309c44604569945e22b43d5827187be1a8c138434d81fe132c39d80f48637132c3a680f4860f046c183831b03c60d344ad80ff0e750d369b7828e86371654183c0b312f10a560e7861c851b094416c8807003d046e08d8a0c84e3244448c82af10ce0bf469d827082370c1c14689ab0166046c3a6820913be0c6c4ef872303d203fc08d874d0eca15a40f7834d15020a5453c476581fe4f4c4c1896b013e228a391cbc103d22bb2152c25105aa0a9236dc39525e90c1e059877e84130c1c3c3872307921b6c104861d0d021e7a146c28d01662bd40f48bcc851b02cc1468bd103d22bda146c9ab0166277c3bf81e9051a1d9416f85ed01fe0bdc28986cd050e430a146c2df051a07bc53d476589f22bb2146c11b07421d9446186ef0bda0a3417b8513109a2264862477fa8624dbca14473b87c60e8408793e704ce0edc5fd43ef92da078c4a841038206069a1b8cd6507dd06f61b881bc8e732a141728a9a854f2c944d140b3816626f20e2c1b106c20fc405388cd00ca3fb43ef82a7038a0f2c3f38d4d0c2a22347ac471d90621bb40d242578f6206c403882570fa51bb66d692a2850324d40f6895280a301448ac8280848f0b64123461b8ada282a059c0b3030a277a182c305023515761708aba8a4b25944b3801f129d0c162e892a50e76072a14ac3810a4509a61fb809884ab172c51e42478bae1b54350871c82bf057c491420384aa40f20fac03124ed02ce0598427137a500c91340b39356109c0fa89bd03de0e84059895c83eb07d44de409ba572051496e82070bd61ec40d885d10e3e080c04d85ab0a4a185430c861b0efe223437641f5884e10941d081f5244e4dbc9e9918d2896163c69193d3013e4dbc1db842118a228bc4cf892f14121d2c18241f5884e0e840f787830e722834913810f27a6463404f858f119a07d48c6858f119a283450989cd1326091c8d3855c83eb504c50394491322272c128855d12464724489826903ea0a5239cc73912b91e0e0f7936f12b9075e54b8b25150d06763c192c68167043c9e98c67016602b42c7883103ae49840ce48f983e224d2404cfc327223ec218bcf7f06260c5c804941721a102660d887b10842030c55692dd01324ae2278c2ff0806202427847198b921c62422d281108923ce47c88f31d0503ae1d780ea91f7004c007816c8133026490248f78f7223dc47cc8f9045a091474a48f9a11a08ac76e48f79f3e23ce7fd8239208d23c647888f3048608a484548f3a08a08dc7fc48f1a1ee405c116906891db23b44788237049a3a4a478d08b046a3b6a477c8ef11e209041218eda91e33abc12290f691df405c822824d1d0123b687b8eaf047241a2475ced3091a3b12473c04108b923960fb8acc91c73d64680876c87770eec0c681931cbd0eee7c5818b1d6104ae2cb859f02560eea470c62124fd01ae03581a491bf0ca48d248dd87363542184c309020a4e3a3a4c3e90dce1d943a448d987364bca43cc51b090121165b093c509dd1b663ad9220807f0fd42e993bb007d163690b80f710890b5e2c6825105ae21e443386d904dd106620c8d50869745a41a548978802225a46bc2ff06f64eaa46ac14f0349234e36a82df21ad231621788c4916322c486a48cf8fee4d3c173838111e1) (ReplayFast.packedGroup 6 0x26c01e85f9245900f6001809b011e0444a3f8a57007a040a047c08f0209040e0818546820b09a4001408f8136000c02885ed15c2144c426842109b61d8c95b8a0d075e030c556877d0db21b94271863d0c660a340cb854680a3000c047809b003e17b40d887b10bd6108403292b9028a014428e85a10746041406592670c662d446919308811f026c00185eb0842045426d808e822b295c0538d22820b22343b3868108aa1adc32391610a8d040e94f80c2817318cc446408f8206000c05c801f011e0fdc95c84210f6206c40748d1a8207000c05c84e3011e17aca03801f07ee000c21085eb0f62026c2f692b90b9206c40a5814501d2014486983cb0b4209648f2883108ae151c3cb919d2612139c01892d881732ab4001408f80061ac404d40518b9216ac26387188007000c2ba80510136000c506815d011e513c00f83d30bd2053c954876f142a175ca1583f914261f5c4918913041a1f02047c09b0006283402885ed0e8a1394289884d022a041438382f71b224322028c09b000628342e481b10bd2053c28d856325520d543da84c52575000e50a809b00a207241d78d45075a044452b886f003e000c4c4898d0bb2040c096898a8007285404780510172000a081c13703a902e604d93b1289607241d6811114ae21bc00f85d90172046408180f50b3227340ec812d85fe0dec27b411993ba11846e089c88207295c08892810d0e17648f781c9075e35144258103012a4a74937813727ea00f41d3823e820707241d883cd075a21bc9d8917b03aa1664942874b02060b4c82e93fa820710042ae820113ad03d608885cd250a150c3b38942817326ec4e2815f136d023e04d871f00a317c4001801f011e02e40288988817302e404781ef131902e64a7808f817202fc001809b12ba06ac916841326f60e8c9a182ef1c0202cc1d7808f11ba03d408180a30d463ce43988f408207272c15489a881d707bc4dc40b98172264a028c3a31c020ebc209934305de261c6a88051131502e62f8801f000648b4075947508260e8c9a182ef1c0202cc1d78d5112ba06ac07a80b3013638242e4801f0bda341424b88451246244c223946f0d2e1d2c05c87a904c2529207ac9d7055226ca075c9c7011f104c1d1934305de38044da83af1aa22764028c7b30231000e02880031422026c9d882870d9a17b44fe84f90d310146001884d0bda144c916841327da1b3405f828703763cda01dc8551411000e04d871f000650bc02888cd0b3616641cb814d0826026c2e485ed27da023c0d282bd24ee017498494410d92185c01d400380062732028c00312ba07bc4e4814d013617b41cd808f057a03aa01dc2f504424b4a001c03b26860bd42f6809b00760e8c0478413068a153415e814b028a33cc8bd859900061d7407a84130bda026c1d1808f057a0514679917b0b32052c1a2801f0f4e040c33f919f0446065402840f58c1a1e52001c3a3013627c42278002807703d401d8d9105ee1bbc86b81ef0726041e3fc89a4820715342f685150976448c89a855322a903d604d85ed0ad204b454c810708264fb41d18d05157e023c5928923124e244c436810322f616640e092a30e9620c499a819501e907060e0831b103e2a520e0c5491579040e06281c081eb17242f6917b0b3215040818455261203d481e4107868a041c554412d81360d142a685ed00760e8c04782bd048e10742f6809b00760e8c04782bd028a33cc8bd8599106207749f68569068a1534096810303ae0c6c54a874b0ffe248a15ec587020a0682123c41d029605144158cf322f61664123412d8bda026c01d83a3011e10742b4801f034a05144188cf303ba45ec2cc8103282e1bea081c12d05fe153400f89f116c2113c26f84bb224602240818315259e25a2081ced72266123c4ac408f8022003c08a845729024fd428a803123d900ee04d8345003e040c3b183f70076023c2c38017020a147c0cf8247a33e0202047c41d036205144188cf30e86023a01dc01f01361d8c1fb87670eba10742e481b10bda0044009800f022a115c38c87431c5e16642d090d3079645ec36482bd09ce356428a803b006220a411f410381360d142a682070206091c2c381050a3e4cd2123c41d028a20ac67993350b3245ea081c09b040e040c2c38105033d040e04d8207083a0d140a58145106233cc12c8102840f045422b8546827f0df409f41cb879e157204dc523069e072c04d82071a3e16542d7871b13fe2ea44d68bcb06f6091a2d7ce15184d1656291834f0396385404d82071a3e50dc38d8ae1143627fc5d48bcb07b60fec1bd89950d4616549ce4523840e007c5c342479796148c59842078396081c2d7409b814e026a0e5ca0b142a072c12386150ada28341a7942d28560eb465a859128662d2c41780b30bae4a1c3b787d71246244c6248a128c2b0d3c0e586e9285a16ba2ecc39b26a5091e05485ae83970d3c00f85d1014e16bca16942b261a0eb40e580b500ba01a4a1583ad029e2d2c46a85670f360bcc9fd93cd048d16be2b68a0c81d71bbc6c882f71132435a053d23d014e05143ee8830814f10742c381d90202029c2cc80ea82bf057c592459585ca28621a7ca0b069e25722bacb4b141915a600f8a9e8abb0dec44b43fd803e26f21a7c1ef0ada28345a589de84d3007c13442a588060a92154c8b31b61))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc5068009016606dc04980b1024e226409f810913a902c605080af082617cc0688d050132000c1d1801f01fe283400480b30ada17b436a82e11246244c223889d0d2e1d2c06980e9040e4c24058871c81d304fc4e740d3814202bc00f8009036e0422068c9ab1422026405780a10be6000c00f80ff141a002405985d507c206dc36a82e1106604fc08489ca815f17cc00f800301fe2834004856d0baa0f842d981b7012617b41c989a513ce278417088330ae6248c4ee90151086244c2278447113a1a5c3a5828f115231ea050c01f03c625e2004c01f014207b40db85f3129206d4a1e83e908260024373937b25620a044f180f8801307b44998009036e50f40da85f305664dec49b812509fa1ecc2fa40a1803e17cc00180af019617cc00181b70bda02cc050814b0f0a04b2057c5f3000602bc065c80b13bd02be00f89df081217cc00181b702960fbc9b980930be6078c4c2800301fe28340db814705c2249444082b312e21dd4134401f92ba040c06880d313be0f9c9dc85f3029a24fc0579167003e26f405791dd013e459c0658a0d0be615c40b4861f036609b450c80e9175506ce4ca80e9131505a6049899f04da28b20a6c5f30e7a24fc05781e722ce47744b5801f013e09b44b740d3820617cc4ef893f0d7e032c0598a0d01a60262093c0930be6102c44c855082130e5c2f9800308320efc466858f0b3250bc9868e27029a02cc1ed830f07ca16c449189130f7e1f043a586970342069409486ed0a821bfc14b410392ba17cc00180ff141a479c30d40d192ba284c4ef810301a2042416480ae8213040c49f40d192f2034450680ff03ce0732068c1030ada4dec06841038be64ea400140f9824a24c427e80f881d74dec50940e987ce0422069c61f0ca1032e5a5812681332854049c0990f6217cc049801f01d206c42f5842101664ae496e81db0366232c67980ff02d20e8406981fe8127026404985f301d6032c081800311f2026404989b882070264059916710220952065c0990126032a075c0eb12a5032e4dc81e912dd026604c9227019502c605880952641026606580e90132109a074c2150197024c4ef4099884217ac18787b10be6000c40881c48127026495880cb0be6000c00f80930e360a02065c0930be6007c19185f30006075a049c099256217cc001809325ba4ae42f5830f0132180c6c280cb0576021c310879b11a2081411e4093813217cc04992b1000611440da4093812609ac0b780af03ce1cf40da91dd1306459c04f826d12d5026604c80b304ae024c12e8773046604b204cc257082a040c1f4830f0132095c3b987b701261054146827481332ab4621877325724b7404c80e90f32173c13c948684af09dc05985eb04d605bc0048093082a180c38d8d85019648c4506872f0ede07b44aa8403026a130c43f89130a4a0f9412b4277917e09aa12bc5eb04ad09ae49f9385039b17cc001893e8127024c1848603141a0f9c16b830504ee0c3405785d1039a4c7c19181670be6079c1358971026a3eba186c2d7127d0c2618482d70dc50c2616b81b4860b17cc049801e85af17cc049800285934dec36884728467122c17a4019803208ca15fc39b18e50af618683ca8533045c08d87a6839b4a048b081cc8033006414c42a9873631ac3d3428f94a64c22146d38105e909d60da93ed0295059602f816483ef07dc4ca426b83ee25aa134c37d0fb1071e9409161038d0986495890084b70bfc12881f704220df469e83aa84070f5c0fb820284b3108c46f422187b60882123c5990d35088616a81f704a21eac20182ff06fa09ac3dc83aa84070bfc1be858c84032a240fb8a9c83bb0f3c8d99401013e03b416b40f581ea295a0ebc01f1479075608b888b0ed9070656d8add0f8a2b520ddc3eb0c0905f63c38851079105761e782db275904fe17f813e828b1fc4469412b8b6e1aca093c3e706090466000827482070ecc0954009861e0022058c0b1040502be0b785ca813720b409340898b1e2212012c7e9274d000e0ae81e30006026c437895c803705f48c1801a8007264c5058089028a046404d801f07460b24a418687022e190c00183e705360094880811b0ea61972001c1190112026ca418145003e0e8c34381170c76184c3088003020615b45068603015e16b41ef94830e961efc488917307460b243b7812d03762ca40f1896883772534424897682070514001814a815f180c343850708a61cd417786f2811306ec08c81c101360f9c00f83fd0e9e312448b8877015e15b450693cd03ee040c4ea85f111b24c542568088815f026c1d183fd0ada283424880af07ce007c9e689fd09f20e8c24880af0bda12ba0e0c145142502be91e91dd015e0a720ddc28f02bb000c4bc41458232026c0a2815d032f4ecca3a83a305921a1ca0f93430cda1cc4190415d82ba05120afd4750af611620aec09b28ea02fc1f483a30006007c096931f13c607dc80e8f0906fa255405189ca8297260c0f18966828f26040f18964828b0afc04d412d825a25ba09bd161143e069a096c1e312a504662bc89ee822b0e8c0d2410387ae07dc08141058d3e3082081c37d063902e626f85428137277c0018214811f051c1844051870e096a01ec317214d000e001809b007a014455683a30171014601e8051121e17b4289884d0afd00f600184210bd6) (ReplayFast.packedGroup 6 0x16642ff850901ea012201fc0af003649f406785990bfe142407a85c716864f8400483f1160e0bb48b280ed007e01240288a150fda212c4e685a3025625ea028c00904be284a024cbcb0ade2eea01fc4170736054444481a4803702bc9f085c700362d0c06785ff0b3200fc8b384e100a20124058809d0fda029a04ec0b5014101462e381110172295a024cbd517a62e7c06a80d0807f02bc2e38b430036002401f87fb019602bc00d803f009202742e38b4327c202c407487d100a2028201fc09d015e171c9a08b4300364f841f88b0723ce459403d80ed01a600fc05680e98fda02d63f88a2a815b02d401fc03f145e1fdc516409d815e171c5a1801b001202743fd80ad0197072452b83ad23de0bec9d040ad815e006c04e804927c2171c5ea80ad038e0bec06a80ca809300248d993b324ea1ba48f7804905f60c1a04ec0af2682006c9f08b0723ce01ec0698bd5013a2f4c06ac7e917a1034e2e3844d086a0fca053c009014e273417f837b275625e2068cb250f9e248a058cbd5016228ba028c0e9164a2eac1738050816b02743e880a101d2125a059c5e5094d02c64ec8a2d143a267c1bd83fb0e9e1ef2056cbd5013b2f4c14f91a7013a1f82050c9d711ae260a04ecc4925ee2f6a028c9d7139e212c0fc403f93b2212c517812b1439006e05785c70736033c2ff85990036044401f91e714ae150c0d391ef155d006e05780cf0b3617fc1cd85c70012006c8b3923d09c2136417d80b119b2069c0d2846502823104a0d84ee803702bc067859b0bfe0e6c0048417264e4f842e39341015a1fec05a81c705f603447a29141021a04041d7801b013a031405982fb0d9a0a1c05088c500a103461cd841723de49648f882c7235646a408b876d0c9a1e8c1b581a4816b002420b927505f61c02059c6cd050e02d2058c39b27c202c406880b307624502028c40101a6014406a80e992460d2c4898c49143103565058801169d0146028896a81a701444ce4023850e008a068c39b082e02c416382cd235646a48f9876d0f4a0dac0d081a5021a0202065c6cd17d62c6c32a8beb16361a845e440b585f6263432a89e6815b2c1c4238361015a005c00d40b3a47a02d40408101034d02c620b821926061ae2050c9eb00a2267a04cc00307f600242dd869d0f8a4e7448882d305ca45d48b9887d13322c941298811145225fc20f813903a6083c1a940979cfa143a004c0af280a00244de40939b821efa004c009007b0374057402580062cd200fd1b307ea174c0d780968013002400f802524fa17fc28480cf0b3203d44bd856f12e90096004803c803f00240128425003e1edc1878093022200f49f08f4523ce026404f944505ee028456f8adb158e072c34f8ad3073600fc0d381c10d9a00c418b83a8814304447a2809f27c202648f383db130a26044b585db0f11024e0048025003e00f49f0809901262b5a04cc7f70fda2c12049c025003e002401e93e102ba224c44a91731226312457f8c9115f900f6001897e80130024057803d24fa033c2ff85990a1203d201ec01f004a02bc9f0803d0fee145a01ec009003e009405791e7084a0bdc6c881111e8a4f843db854d007a00fc50a81cb139900fe088803f1e8900f618786cd050e02f406a91ef1e9a07447dd816d0736069c018803c807f0e6c01f4009804a007c0478093001226aa049c7ed14290026505801f004a3124004891c811f000c9f08a0e804b007c3db830f0a9a009404789df07ce21bc9f09101268617fc1d187330531023e0018025003e0f6c3db830f01260f9c437937327ce0e8c98f83f9279a1f940478ad915f62b3457188e50e9e0df46a0825a811f0c3c1f393cd035a000c4d78a170e9e02c201fc08f0d5a0682012c03f003e00944b9896d130221bc9f0897b130a176c2a587e91009009601f801f004a26c44d283e710de4f844d689b50fd23124488910122e60a9a012c5dd035a00fc00f83db13be0f9c8a793e1013e4d0c2ff82d3220213cc0128a151132264c128860913aa1fa43c44025a7c2459c50a89fd004a284201fc003003e0f6c4f289af12fe289443785dd0536285c514874f0b6e152c3f492c8803f000c01f801f0132109418789af014226ca01fca13007e007c04c8425061e02869f091b328024ecc13f80a0807f000c6158003003e0264187897f035a02cc51487ad04ca00fc4cc80cb13a604e43ba837b09e1032e0018999084a0e6c17980508167000c132899928421d2c36f81dd13a5007e0598b65013202cc065898314564f8451786d50fe2007c9ec40cb8006289a059c9ab013202bc1fa9141084a02cc9d98289019e119c0a28a10816750041fa91410f5e10940d780b328424ecc9f0825881670fd420d8a148133277c04c8a1307ce44048d99475045e47bc10e91b328ea08bc8f7830f287e081443783a32686065c33e816a8163000c4cc89d307ae096a04cc09913be14a41f38a2b13661b54880813f13ad02be0018a0e81434ecc35594210c760fd43d781af283e1d6c33d82a91a9a516204cc099014202641f39101035e1ebca1093b323665004194827f079610542948771000628a2050c29b186102665ea93e101272f3c001c00303e224fc00181ef0205007e4948009902a0572001c01f0c4e00242f9800326e6277a004c5f30006032c4d580a1015e17cc04c8003003e)) (q (ReplayFast.packedGroup 6 0x120c7e8415781ea12347e44077849625da00cc0af24fa009c05785c500ee06fc0038019266e51d43ce937b0e1604f40af922b010a059c0ab41bf80ee009c057813d074905fe93e80ae82af24fc092815709fa07b472d84991cb1055e05f893f024a06fc0bf409789f624fa03bc019043201dc057813d0a16096a03bc7630efa1cb43d44027812e009c35a86ab283e19ec1548018804f055c04b86ab0d6a0dc401382a9024a025c35a86ab004e0aa405780970a1a025c35d893f0d7a02fc09780af02ae0dc4996927d010a27bc0e9822f09fa01dc4c6895701463902013c0af0b8a025c396867b286a009c185412f8e1602ba04bc097266e02ba04bc26704c64ecc108809728ea1b046ad8265075e0eb41d88735039e142430e826d025d025e15993b303ce47442e2825f012e1d8413482a9025d079e12f8267012e1d8430e821104d21cd49d98263075e0eb41f487c704da04bc17982550436142c0f3922b08ed09b615f82f2812f0844134873527664c5ca43812f0736025a12fc25f04d71714057425f815e08448e883b104bd09a6133826304221a04399867b0c3a0acc17980af26ba17148f0869484cf1d6c18585910f91098e13180ae84cb19ec34082110ab6356c3ad83b10529098e10887370cf61a042e2931723a21d6c1d8861d04bf1a5412cc59b0bf5084605782110bfd095e26a84d31f21084639293b3015e142499b850b04c606fc2e2877d04b21d8422c8b7b04ae1c9c395821104bb4fec0644211a4562952064c2110191096e042818a84b31c9498b80ae84af1d8438b42558cf61e34370821b0ce508f63b1877d086e52341e185fe846707844b3422f83ca07ac4a6421f88ba0da422d42198bfe02ba10ac48d038d0846241848d216106f6181840f0379029e9be80a6841f094416c8870840f0af4168418b831624fa102c5c1267e47d20ffd1f50249062e09284fe82ff05fc0c581771c8505fe779817f1c8107de0fb8710805300a43fb87f1145d07e64f081eb12bd07de9898041290907be0f78f8f09323e520f8c0a3132907be24684831f2500a601489e883db05fc251818b1ebd0246296809083b7076c37741e983d241e4115902c83d3091411c8ff283c7078c250849f09123b1a0f3c06d06ee1e4c98e41e391d6128c247912e83bb43e4116906a83b734040ebc0231079074e55981df03d62ba2085c19102f63f0a073c53f01ce042ca2941cd8b22009a0e5c18703223dd20e4c6cf21d9071e2a985551fb907162ef88328383438487884d11e4906d63a788f2836717842b081b18b2248aa00bd1f71172005c00781a5033e06be1d08128832f2084945416b918a22c20b4c69f07be0fec1728383273900960128a8d03be25aa012c0250bca47d44cd927d131e15f44ca415d9b1a01ac111415b88220f8c18182710675000e015800282a30f74434826e829b0ab41b1414b8e42111a0a3cef7031a3c920a2c61102b504fe8418fb70ab2427a082c34d027e1a84082413f916a307a09dca8b0d3e2ae2096c8ab15961a7c578412b89262bba093ca93116e2ada089c28716f602ba087c37f05fe1d3c3e1410d892a02ba084c3d52739040e25b827a820312d492040ff831a03d2048c499237e2242001c003012103e6001925e81eb000c62c40e98006160a06fc0030b090356001858881a7000c3fe40d180061602065c0030b1502de1f083db12a502c605d9212815b178438440718dba4d7416640238d0e1a1405680b1155a1e6c2f782f90f2e030c09d931700e21a4c21080dd036217f42f185ff23ea4b7416084b71c4e4c340d38129066a0a4401140b1a7c22ef4224867f0d0a02b410f85fd0d0e02b422480b701a211244e6821101620be406590611426277c3fb8a1081a302b422489a9136626c44a889a312da16ec1f0869d080a034446789a481a302b44d989a913621a744b68449134645dc2438603082a0f9481f879b141a4e0c09c893306860e147e040cb85ba0b6c4f340b1889245dc2438603082a0f94369879b0162283205bc6cd05ea0a1c05b89cd0173084482f82dd05aa266a05bc0bf05ea26a44d88987114a0b8c78c40b1a70624fc1a18135070a2022056c0ad016102d62e2844c8163107c50040ad90365022053c3ad0a010276891847722c64edc0cf40998b7e14ca034c069260d024e35d855b113e1bc46aa404991b212b498a403f8012283423580ae8037321c30e40098012006c087803f08224dbc8c680df073a099c2c791e30012006c01f80df022500fe00d810f00120e8401f93d326de46342c78049083a478a024c03f00360e84004833d021e153415b81a0807f000c00d810f016e0024408803f07420cf4a0289e512fe280c4e983d50b7604e40248a290fda024c3a58c5105fa0e0496740498006006ca02800913ca0cf44e9803f021e02dc50183d507da06bc66885a7144a0bf43fb8381013100fe001803f00365014615403fa806006e4de800927d202bc9f0801b24fa033c2ff85990a1203d401f8049013a029c50989ef0ade28744ff8995139e1fb445340a7803600fc04e8049015e49f406785990bfe142407a85c727c20e6c0e38a13014228740fb87ed070e4072050c56f13dd0276057927d019e16642ff850901ea0b0c00493b3283e50fc8d986e90e621cb48f786690102014603c89ee809302bc00d927d019e) (q (ReplayFast.packedGroup 6 0x2ba035cc9900d608720f7c3e3073a0b120ecc3dd27b506c61f2910083370e8c04940e1a456164441091b701f5024e01f895d012603844bc41078bc22abc25481cd0ac503e607c897a8173178405c410585964fea06ed02d063e408a05cc1b10ac5029e2c98258812702bc06e80af0bca06648ca8105020e33640ec841d0336066405785e503b2107404983a11341024e0838199015e46542f28cd90e12498c05785e50332465466c8709264e076420e8c9907421c2c04980a7077a26dc36680b8833749f417c4107833202bc2f281d9083a389c8ca4105833202bc2f281d9083a465404982f9020e389c0578199232a17940ec841d01261c2c18792b919b21c249199263014e506408286cd050e210486741058d9a041401d8f18820f066495c810713d5024e93e8092820f02bc18781990bca076420e9195012602bc0cc85e503b210748ca819b0e1201f493e926305f2041c91980a7143e364480581ef0401029e1dc83ad014d07be0ec841d020e48cc7c081b91e3507b623f867881d311fc07440d588fe03520f3c47f0895034623f80d0819711fc06541e3893627ba0f0c67713dd01d603a89ee83b715dc4f741d7891227ba0e3c48513dd06f625189ee82fb127c4f74007838e001a073c3910379039607280e682d31ca40ed41138d2e044a0b1c7f702d1056e12987fa820318dc080415784d6517a09ec13d015d052e2668cb082633e6c12b8ef4825b18dc473408986ae49fa036c0af282a1f8c0448787277e48ac2ff81b3104201b48e291f90f3e4dc493e88e2811302240574121a8aa3372044c5e70f0e112414581210666008c09685f7039a05f4044412d8f0e048419982090046146428841218a321e1c301941504120b3c1db83ad05f20ee43f1813d025a04c43cf87a70ed2048481f916d1b2104c6011865f0d121da43f7412d859e0eb41db94150892179c096834106721e741d083670d1a061c49f412d859e0eb41db82090fc61e1c0908f4f03ae1e9a090c3310f3e008c32f9218823315f44f740f992be07844f040ed8f02148204fc5550aa63ef204ec505015d011e7dc8557217d001e7e885572275000e001854f000e011c25f81570a0a14fa023c0e5243e01b43d383a307320e7c04e81631e0e0492003c7a907460e641cf809d01d9000e23f86870046153c26c8047013e17fc2588797291a4d0c0038797107e1e6c08c816f01f20f8c9ef9495058a104414281fd0dde284444c89fd0242456c79e8003223d048634e8a1281f31e6c41f87970a9e1b1c07c88c70dde22640fd866b139e0df44df41198a9e44043aa83e50d8e03e636682870425027e34286870f361e5c011809d01f21e3c1b28c6b0232027c1ab4119881e039409083e322de0cec6758285118e046437785a9190d03e604e80ed030a059c42b85c1251a12c443a409d821a11ac9e08166808f011c1d18399073e1e74076810d08d60272076c12511c2170443c404789b2153c34387a306b2011c46380f90e162e2404386cd23a603b207cc4d9008e10449de88c7017e1e8c1ac854f00461a1c33a80f90bfe4d0c9f684f305a61b3450882871c9a00ec098895d014604b44ce4131940e256c096c7e9029503e60238411277a0274096923509b2011c463868708224ef404e812d024a04f436680590f4617841ac800f27864a5407c860b02b6353c2d285970b522412096d28d095610f207cc67f0d0a1334934920906de20a4092853907821aa434892ea813b0d5c04e40478cfe33ec3d183590a9e008c34380e508fe17fc04384ab0a760bd41f2931f0872104c0d9816d008e059c0b788990dae19ac07c9031045241f2076c113042502ce05985ee813f0614783818a813b03940b393c1014a048200fca0d0eea04340b7834502ce04c48a7809f24d603b41f393e103c604b420893b9256210ec21c82d306f2284400f809d0c3e0bfc3f487db133a1be4432409d931227143f4869f1fd602747f1401fa29e49ac3d78b7b27de007a096c16f0259078e0b7839f277a1044096ca0d021a0d140b3893f070a24fc9f0857713de49f4377889902161f6c1cf82ff137904ae096812a83bb180494541d38ce201bc2f0847c81fb03f44a941cf83ba40620dfc1a709fe24fa04bc19f012d05ee0c7817b1cd9057e2698d5680030004900835b09ae401a0abc4c103c627ba0a2c1c11e3e133c7914143888627ba094c4b90f4d03260a19300813b051440787948127389c66c40798032213a013d341003302bc2e28129003219ec3cd879d262e1f343969435048e17da00cc01902520e8c049817f004e02bc2e2870b02de4cdc09e823d24562834004809d01924c5c3b0879908b227bc03c8883033207bc05f821502be055c03b85571e65032605793370bfe137439889ef001205bc03c80c911060664a26815f03dd04a6049817f004e02bc2e280190e164cdc09e8211273208f491585ff037e1d043d487a70ec24c7440c845902521cc43b88a0d001227bc03c825d11060b2c9e18d42825302bc0df933704222dec39b82f3004e02bc2e291d107620eb49d98019037e1d0491593990f4e20640bf823d0e1604f410882d12786490c0948d42837f02bc2e285fb0b3617fc10886810cf61cb42e281be812705fc05794770a12024c58e41bfa62e47443ad83b11075057e2b7815702722ea20abc1571f96) (ReplayFast.packedGroup 6 0x112450889fd0b7a06dc034806b066e284c3f487bb20a2090c8814087804e00940db812509fa01a60578449142227f498f82b307ca02fc08986cd1dee3e8c42a87e904ed009e3aa813d030a0094508801f13fa275c4b883e103924ffc9ef89d9082207144d14025803e08bc1cc89cc803f0094013801f02a24d0c49f806903be2bca034c0af24fa4efc032c1db1419007e0138065015e2844034937b277e283400f80b3127e0e8c034937b00ca009c50880af277e283400f80b3127e028c9a085ff010e14fc25981a6810f02bc03485c1268247d44fe8065004e28449bd93bf141a007c059893f010e06dc07294810b32208c36681130bfe0d14102948d00061d740d281030f4e206447840b383be26144c1896f0fd2187a00fc0af23ea16642e0839f003e4d32034c0251415009e01280af1e0e282a012c0af004e031c012893f0bfe0e8c062821d0006069c03e80b2804b02bc01381850e1600945098a11036e03cc4fe85bd016e1a7408789bc804b06dc0578027030a149c0b7812501e61c2c4fe86f5054249f405f808500d2009407e885b1c8100960db8849004901a60bc89c4804f02bc01383e3073e10e4208822f142201a4976406b933e0e3c517406985a617fc279813d00ca27f444c8a13142a0f843f4890c804f01941a280af00d24d0c1d1822f026a17149f593ed004e1044377889900d60bd405a82850cfe073c1be89bc826b01a41d180af045e4d0c2ff852700ca0d140db89fd018a039408986cd026e03c607881030cfe057410940f1822e23c447786111b1903961d180af045e28449a182d30bfe13cc9588899142602dc48687e9142903161d180af045e4d02051c3a3015e08bc9a185ff0f521e8c35281a7034a000c0a0406980ca24fc06280a300d20dfc17f83d913fa06dc0d580f103be21cc43b89851306245c3d6840704223a2415780771422093c1f2815110f5031649f80af0ae24dc450640a383be25ba034c74f03be260a032c345036e27f40579387082a121c0368a0d07a2028c032852700d2260c4b788490e9e03dc4b583e5270624fc1a1812501ca0e2c09a87991eb901a60368a0d00d215c449f4069a6860e8c93381510bdd019605183d1015e45dc3698415270e06ac0dd87ab040626fc5798b89018a019449f93432706499c0a883e5135a28440ec899480cb0f4405180af04062bcc2f1834522ee2e24112841500ca031c03681b702de04943718621193a4dac04391fb00da45dc03484870bfe06fc3cd8511106e140a101c4ed015d06ee0578a1b1e0e260a051c1c907a206dc0dd8415015e4e1c2f189fd07464e0c11791f507ca26fc4ca81130d9a02fc051837d1e4906ee1e8841513fa06ec0ef893f27060f944c98849137906ee1e88415015e4e1c4fe89c503be24fc9c183e502f3080c4ce411d815e091c49f8179047a06ec50a811d139909e60ed8119141a17849df80cf12bd046e08d948c84ef281c4b380a3133909d6051899282f3023c0bc81bb82a225740ef9343127d05e604781788297351c0a540e5941a24fc0b3812509fa1b0c7b1401f8376007c1f1827504ee14fc69680e527be493213bc33f0cce06fa13ac1bb04ea14fca4a427583761dac19f41bb815e0ae490081bb064a0c9c0df8545096607320ddc2b9015e08bc9df81ba845f054404341bb922a231c05782b90b824e643aa86ef113209d40dd822e84eb042c8bf893e821b10ac2b2401f815e4f8450a80af280a24fc1f1810d08d64c7c00f89cc823b11ac00f410d815e49ac08e810d15e611ac138c5711419027e0f289de808f027c023426f89ae010429e8a4a84db3bec0c08f2484d342dc18f90c084cf099c06081e32229099e768831f1d850996850831f2145098e95d931c84bf0c7c8a3413b91ce14f4308813b002a11e212ecfd50aa63f9212dc52f1f2d09667d58e6904563ed212bd10f01823af2129c25301de06f4764411b89da1e7c21b811b11cd09563ce812d086e486a129cedb018244da0e0c1c11d760c0476d41c183c606f488d415f82be3b2418f8eba82bf078c060910c828b07040af81448277184c22a84c8824f049c54686a1027509463c783c684970e543b5932a8253163c2c88128848f05449a1423d82a2457a117c167193a104c2f28ca48443030418f8e9a843b142c057401b8d5e006a015c6250056079a0c4c5e10311086e77083011d8500260048a0c842b3b3c18f8ec0842316e48dc8606841f1e74106c437015d056657580d481b312ac10c4095812a49640ac80d88413064449f42018a1202ba0fec5e1200d032e2958c1b237a032a0fdc1e515e5076617f83d7041d07260ef893e835b1a9c2aa81c882a305440578a1522ee1cac10c415185e20bbc16987ad03f607f40d6840d0402264c4fe89ab041a0f7c12885bb03b2218443382af12322fd410493c112ba028c0a883110eaa26f2104c1fd035a0804178899305de26ac0fd89fd05a608341ef825103b2219c48c88c10412218420687ad055e2fd43a582fd139a08844de83e310c633aa104c399073e273411089bc83b302bc0ec826f0fea2572100c019142507f60fd82f105de07f4100801913050806057870b142507f64d587ad015e0b4c205899312f227f410683df04a204345c485bb12ba03140d580a303b2054474f8fe110c20c4443589bd054a1d544e641fb8c52)))) (q (q (ReplayFast.packedGroup 6 0x6a2040ca4b020201040d3405f812201ec10c83a3028219840d982810cca197c081829f2332025436281b1141a017c0d08359018d017e02f88fb0101031e0d684eb1426285450887e9045204fa048c07b04320e8c33081b301220a0404686650cbe185c28880e901ba231c20893ed018d037606e8a0c81d3044c0d381a5014e28342778465012a4ac406ec5531132095c0f18eca812301ec052408d80f6023404880e9014b0e8c05280dc81d30244046807b007e029406e82550226037e14481a881bb050406acc41034d029601b819b1a8631040a040918cc206cc032c065127d023603d82190a2219840468215010a01ec02b80090cbe044c0cd8091052219941449199035202549588898812b0bd416284112335024612f9128811b086403d86650cc2078c0609081222645c442d822b046a40d4876846f0dfe24541d0839f01d61fcc8a64087801206a203dc7330431018e16f896c80c3018418f90de80c3118c0e382b6805700ac10c405782260762012c02521cd013e8458f570546455a022c08701f100ae0ec81130a2100160158005043100c617a8283111d00b630e86dd08d100ae0ba805f00c603ec2c88136804b0c0486d4005804a01840cd854d02de001403e8031006a00cc2748d61034200b4027804500560244807404f9f0a3e0c4e083011f0d00ae2a680450cea00ac9448091045a418a022c1b7008a157c86d90e70a5a0d74024caf3023a03e2022c7a7138206ca016c19b000a00cc0d0802d0abe27043d3402d833600cc6b08031036e01f42748035004a018401683b5008a01247b68f011fe614b40dc80f9154a091c1a4835d2069012603e84e9005a0ed4114823b20b61a940d94045a03e08a4838402d806600c403e8035004a15340b7802d0602090c80f402da21603747ca8f31062614b40278835117a037a002c025033615340b78081095a12dc0028195005601148858f950a5a00b407488bd239e20d40f38631011a18ac8168827226e0c3c0b9804f1e6101160b7854d033600940ca802b0ea205540ba80450486407c11b824920e242b43298d8d19320ad42d0861114c21b2a022c16f0a9a066c01281950056055404086250122035445788db046e3ddc6c6902b0c923e640f686f70492090c7cb8f7b008a3db2015d0db21ce02447c24005804a020425b84ad033615340b781a100f60d64046804900ae436c8738fbf21d614ac06f88bd1176473c97e81e700560014790929b012a3d42024c04901010236046910b0c5a44e2046c6250c46444202bc54d00ae41e483f8fb320e214ac06a88bd1176473c97e81e700560014786929b012a3d2202bc23722163f4489c8057068e14ac06a8159117a00148e781e680f7020425684b7033601ec04690e70452012483c408d895a066c0248243020d01ee25684b7033640b480882371fe60126024808c80c305d40b480fd0a361c1444382a5014a0202012c175004a03f43828aae804b00dc0128645044a0772012c1010c7e00dc0cd8025205a404415d808100c2461a012c07b004a0aee2598218804b110431f819b004a00dc0408061020f08b4832407b820218fc01b824300f6020403082ba80f7090c08081750c7e01ec2598107039a055432982bb845241e2066c35d01c2033210bc80310b2085a15cc30122790056008801501010ade07790da856703bc88e42af8a360a92119c23313050ab6217842928223ca2070c635003a1e8a057c0e1015d01a603480ae84f309e4057411b823602ba12ac255015d041e08380ae817302e405742a989ea02ba153d3e3015d03ee07d80ae854b4be405741fd83fa02ba0c4c189015d0a7e38a80ae83a7074c0574003800602ba056c0ad015d0a6e32b80ae814f029c05741b3836602ba10fc21f015d07de0fb80ae83ff07fc0574197832e02ba01cc039015d07760ee80ae839b07340574023804602ba14cd371015d0a5623680ae819f033c0574291865602ba147c70f015d0a3638680ae85171c240574289968602ba142c449015d0a0624380ae84ff10f4057427b88ce02ba13ac4d9015d093e98980ae84975214057423da4d602ba112c38d015d0886a4680ae84272e2405742119e0e02ba102d28b015d07ce8a780ae83b348ac05741cfa77e02ba0e4d1f5015d07169a080ae83874c9c05741bba32a02ba0dbcf45015d06ae8c580ae83274e1c0574179a2ee02ba0bac5e1015d05a62e080ae82af178c057414b8bca02ba09bc5fb015d04d62fb80ae823f171c05741138b8602ba087c1a10336067a07ed28d015d03de0ba80ae81e74e6405740eb815e0fac0ab933710a503969448e32818f4f2c36440c5904a064c0c08e7080a312fc02840b7815e4ac401f846d127e277c05ac1e512f102ce0598221215902ce11081e31d3902960ca9214810f050c4fe406ba76e11e2013c1bd03c64472012d0e70202436a00fc01f139a02bc01384ed26f6009450881b713fa4c7c1f280bf02261b340358a150fd209d47a0406b81d6009a034c19d0732103c78383e30ed60c0c8b781c30496047c05287a906761e34319804503e6052c63588c70b5205a46434027803e27340138025142202bc224808727e2028c0d8941b022601a403589c701ee2872035c1b7017e284c0dc87e91e8101a604380af004a06c4089802727e2028ca0d874b26860b4c2ff84f30732) (ReplayFast.packedGroup 6 0x417c80930432068498c84b70f520d64113402b800a0764231889a80174d0c015800b0012066c0008219005a05e4140819301e60f4410191db0d4a044c3d4811700424f5432188f0805b00ac5068009005a2572005c3a3006e00c4015800a806f0e8c01b4031806200041d1934301c2069c0d2800300be1a22020c14d241d00c606c8663005611ec08a402b800200ac056803107460102018c2990002010c02b800508c6066c0e7821926864c5402380310d9a07bc50f828701e100c6021804700fa066c002846303b2164407d8149053a2d2c14c800126864c543d3878b1b1a029c03688c701b600c4000800d0cb9011e000802a80870e8c0214045894a03da021c057034a069c000821900061442020d343043200042888103006f069c00181a4805b009c5088a150a9a4d0c00f83a3005a1fa450986c5097900b600f829f12f20864279827507460b4c0138a11005a104417593ed0282264c509874b03c20262016ca110dde210406d8f5b0dfa07440778fe722464522013c0110431009609e812480371b3414381468033103c8094017803e033c4b340158a22004610e801100022172008c015007a004200ac01502a20874000893f03b6283408c81cf03f100560008015009e24fa00ac011040208744fe841300b20a8405f814b000224fc09b816903fe13f40428e41023207c413c4013901a311405f4011800224fc4bc811d013d001e06891bd03cd00060bf8001141a08640038201002e4b04008921b0422003c06b87330e5a48048b8829300262de40968637000251c400a801902da0e6c0d3401983461e6c02340158e661c9c03f801500320c1c9fd4019833a4fec20b8070802f0864003807f0032005c0008219000e1ccc3968009040202c40cd89fd13be0ab40b540178002086400394710e6602cc13480170336099421689de8033000410c800728e21ccc04a934313bd005e0cd822e800f000400b800700171e9c3d4931d01aa0142003c0170002006450683a307420e6c0038051004e2d9c23b931d051e11d4891800f0f3e1864308820b0eda0844005801b0272010a005c00b037a096200dc9c913ae1fb44ec40078736005c0008219141a080438980070036046c22d401b8f3e48040078041065a006c0f4807480370e8447980a101de030472d8e7f063208345c340078e261e64320875908ba084447d800701de001c06381bd0aae399a00bc19b043208043d48017006e4e4a00bc00122c6009400b842d00360ae488a401b863e0aca00bc22f13bd00563328104800305d40e48175019e006414d817f09d200541e2921b24021d64912845b08b23fdc3d480a3001e18440008223074202940cf814f046623dc11f4015817205fc0ec801500d6069200ac015017201440bf815300f1005610c817f09d205d433d86810e5a1c9c3999343002e27040cd8015014e02bc0d993490ea2012c3cb802d003600d49fd833f01ba099200bc175019e05fc022879b002e06ca022c21902fe1ccc9a1867b053605d406784e911aa0574022805481bb212c4e4837d137101e623c885f0c32184409483a100f102e605c814f02ea033c0cc822f035102e60bf80af034a05fc035c3a102ea033c0e480b9054e067c3c5806a814b27845e981b51371022e1358204810313cc10c40758ad639ea027c9df009307ac4ae404392e6260c3f689848043284400f89fd0d3a259a005ce65060239a2000c02101820084000800b02e244c2010c00100163b240eb8ed480170004129800102be002c3cd804904020d7a006ca1514261fa4508400b80ea002c620915d0f45002e00680c1000201d4021800b009e09fc50685571fa60084307907b041e08d48744075801a0304000800b009e09fc50685571fa640bc115824120f620e4874404f818218dc22c8a4b04020104027913f0f3a43a411a8a3520f5013e12d8a0a801b0004764815f04a618dc006879d0f363ba4772800b009e1cfc32c855306b6292c74080410c5e397429783190eae23d429888fd25ca3b8a027c00b04fe01362a98a0c801b3abc0c8893f0002057c1298049040231e401081a701020034088814b014a06a2024c12d037d0036137812c8003000422081c128e205d4331928f117200040dd81cf043204dc08f811313fa14440a180488003000407492ab01da0034845804d046201d434188ed21960d6c21f864b0556092c7ce8f3b08ea448c2228a55263a19247ed8f57009e002c1a880e30116085a006c0ed01ba0004075802128e247dc007800d149503b6000911b0cc603a4955907301ba03e410086890c7208ac812401d82ea03b42628273003a187207cc0fd01d1037600080eb01d2008495580dd223641cc07c80fd82e2445a07cc5110e6608c485940dd8e2605d406e821f0022003c23c84330c22116429a81f681d7385c6ed86370a6d03a60008ebb1db618dc33180e9102e1172074c63718f20084a3891f7001e117c006c1fd09ae03f2000c1bd1d7605f476a8c7900420004005800d01d219b498e80dd08f2003c10f40e98226135c131400182fa3b5433a8021255603a40ba80010d0503a650691230aae39aa06ec13b2449031e0638ecf01de3b7a063c0c1037a44ea04ac267085e02ca013c0270435018609581df024d0096030802480f70634098405f80f60864288811300be00fc06f4091807e)) (q (ReplayFast.packedGroup 6 0x340fd802702d2109450881e501e62fa44b7800507121bac218896b016e018a006c007141600345f48048801b26f4509800d03d6003c1018968801f023c50a400d804e0e24508804313fa1f1448e88150fee0f5420086eb08620b7c02489ab052a264a003c049011e02d4013800d084a28440148a13004e1004293804313fa28441ea87c5123a205400789cd000e0e0c14a843105be26aa007d43304e10036013804313fa16d42128a11005228bc00782e7004e010c4fe8a110d3a04240f2898507060e2400689d8801f109401e8004801b00e44e3400b801600fc49f400b884a06a2003c0271422282c50989cd132616dc0b14001829e0002002c005081a0ffc4f5400592e610044c2400380120044145801b0016000c067893f0422283400f857112bd000e004800b019e00141cf8003024a01b4008828b02fe0034007828d25621b3405f8013003a001a009c6cd050e3bda007c0090016033c002839f000613f2006c0090016033c002839f000613f4004800b000a006c097801102fe01b437780cf073e000c092828b1132005c7d240038012001400881ab00064aa41548799094a093a001c0090a3606ac0b48005073e0044067800b0006120415787990089001600481c90009001e1438fa2800b002400a87a900220a2c00280cf0016001c091853f06b24c8c0728050800f001c27f8019000a002c00683751b42084a006c0150f5200843b480110032004c0bf8007001e238c0bc800c80430024010800b00220a2c0678d890032004c00a874102fe001c002811707c6061413e836d06ea0bd414b800f16a20032010c00b006a2344109801b8012033c005804e803300543d4800709fe00643218015000e001400c86111b1a072a00cc411002600540c18116802b00440038015006213fa00ac0090022000c1458025000e002c0678123264603140bf8023002d004e004828c800b002c49f8009000a1e3c3d380e10f4615341a280cf001610940138013008e021434486650cbe198c00c827f011a04940ea805307761edc3ea877904c2034a009c009000a1e3c3d3801502c2009c07087a32866103c14280cf0516000c33f84cd004206ac09a808b039a165c0c48081003620743b693d50f2246ac4fe810d002601ec0a24021800a1e3c3d384ab0365006e1f1916f00820ba200ac0270ace065c25580cc800b010c00a802700090056004801b002a001c067800b017e02ec46380e711d2032427d4005a72e001200bc009019e005c50840058012006c00a8007050a033c01080250d9a0014030826c800b001403b40258012033c005937b00490016506801d00090086004801b002a001c14280cf001e0a3450686cd003a051c09581331de6063477c401d8076284200dc009000e103c14280cf0016084c14f8211025e061421c8027031607fc1f281f500361b3450884fd004200ec7d14015800e007427f800b00290076004800b06ae033c04480692469005e00b801f0fd225a2004c0090432009c016800b0296055c2cf859d0b1e00bc00e8899009e104495881f307ce4f1c008809d196a02f40ad91ef040d007601581750012001c0a5802f0d86002c0b38219004e00b42c78599021605ec008839f003a12cc0c3825d1ec21e642a0849c805f0024005814b2782013a016c0090296001c055800904f610440ab91ab0b3e167411e83e727824f1c21d8d4d056100ae0ba8a0c803b05d42569162801305d400e80090095000600081a4803b24fc4ef814b016900160998004802b49540b24011804e010c0e2400f800a06040bb8f8c800f002c49f40059a7234dc0408fd9000e02740028fdf00223f5c33191f9138251c40078e7102ea007480381e314963f3a008c0811fb2001c04e8011018239c2008c463000a3f7c0408fd9002200b4026400581023f64003809d060203bc0de8fcf1fae39c402d80050105001e0408fd9006e3f7c00a80551ce212cc2568fcf1fae189402b8faf005e00ac7f4852b000e090c11685531f8e3edc3bb8fea805702047ec801500aa39c42598fcf00ae3ebc01780371fbe12b47eb862500563d9429680ff1f8e001c2a987991fd500ae02b8faf00aa39c401b8fdf006600ac1b9822d1f6d015e02a8e7100b23fa49148fc700ae082202cc057127e01640c38f6480b300dc02b80811fb2005402a8e710e9612b492a805901360cbc3d4405981023f6402a8e71002a12cc3a5822080af02047ec801500aa39c42598fcf006e3f7c0b7802b00ad01560398097006e3f7c02a82451f5d015601b8fdf01023f64039805500a2191412693331f8d005604080151fb100de0408fd9002200dc02c404d809a3f5a02cc0811fb200442888e71031e02047ec84ab1fae01647f48797009b3fac2b3804c80b302047ec84b101963f3a02ace71037a39c433a80591fd619b402a81a500be153402e847c80bf28342388239065a3eda02cc4ab1fbe12b4738876f00b249e40e98821026d01767ef806f00b308e47db405781ea3d9202ac4ad127e063c738404384ea044c0ec804300c9013e055893e8097052c0d4404787c60e7c20783030f1e1b6c1288121146900ee13b87e90075010e02b80090226002c06f4037896e1442018c4b7043100ae0ca8001800200ac0a580668057002c04840018002002c0158086805b12dc1af4001837601740e18c990016) (q (ReplayFast.packedGroup 2 0x2c0b4800d007e02a4a16814f00024c3471381af021d003650680271422010c4fe87f707aa001c040800d01861b4c173890c801b009c508804313fa1f1448891730fee001449f80070386132a005c009026d001e005800583d6003400281e512990016013800714260f5450887f7008627f43e2891d102a) (ReplayFast.packedGroup 0 0xc4ef8009051a284c002893f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35466 : (runProg 6 (evenMask 217) (s35466,get4 s35466 0) p35466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h72 h80 h84 h103 h108 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have good : Claims4 f s35466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z7502,(R u1 Z3 1)⟩,⟨Z927,(R (R Z4870 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1557 29),Z5768,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6606,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3575,Z7603,(R (R Z190 u72 72) u84 84)⟩,⟨Z1132,Z5071,Z1132,Z1132⟩,⟨Z1819,Z6020,Z1819,Z1819⟩,⟨(R u124 Z2665 124),Z6801,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z486,Z3853,Z7725,Z486⟩,⟨(R Z1278 u17 17),Z5299,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6210,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2846,Z6950,Z2846,Z2846⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4780 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u20 Z1418 20),Z5620,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6444,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3028 124),Z7234,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,Z7523,(R u1 Z37 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z4890 u8 8) u72 72),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1595 93),Z5816,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),Z6666,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3637,Z7633,Z255⟩,⟨Z1158,Z5120,Z1158,Z1158⟩,⟨(R u44 Z1836 44),Z6062,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2750,Z6824,Z2750,Z2750⟩⟩,⟨⟨Z506,Z3881,Z7760,Z506⟩,⟨Z1335,Z5466,Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6256,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2866,Z6983,Z2866,Z2866⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4813 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z5659,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6482,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7285,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z7544,(R u65 Z70 65)⟩,⟨(R u20 Z1003 20),Z4987,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1712,Z5864,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z6714,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z3730,(R Z7659 u128 128),Z298⟩,⟨Z1190,Z5172,Z1190,Z1190⟩,⟨(R Z1869 u108 108),Z6108,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2777,Z6846,Z2777,Z2777⟩⟩,⟨⟨Z536,(R (R Z4744 u8 8) u72 72),Z7789,Z536⟩,⟨Z1358,Z5499,Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z6357,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2921 113),(R Z7030 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,(R (R Z4833 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1494 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6518,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3182,Z7348,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R Z7577 u128 128),(R u65 Z117 65)⟩,⟨Z1107,(R (R Z5031 u39 39) u103 103),Z1107,Z1107⟩,⟨(R Z1763 u97 97),Z5984,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2603 113),(R Z6763 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3814,Z7692,Z406⟩,⟨(R u20 Z1212 20),Z5252,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1966,Z6154,Z1966,Z1966⟩,⟨Z2820,(R Z6873 u128 128),Z2820,Z2820⟩⟩,⟨⟨Z558,(R (R Z4762 u8 8) u72 72),(R Z7848 u128 128),Z558⟩,⟨Z1396,(R (R Z5560 u39 39) u103 103),Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z6406,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2983 124),Z7184,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4852 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1510 29),Z5739,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),Z6560,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3259 u128 128),Z7390,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,Z7507,(R u1 Z9 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z4875 u8 8) u72 72),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1567 29),Z5775,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),Z6614,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3593,(R Z7611 u128 128),Z194⟩,⟨Z1137,Z5091,Z1137,Z1137⟩,⟨(R u44 Z1823 44),(R Z6028 u128 128),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2677 u84 84),Z6807,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z492,Z3857,(R Z7731 u128 128),Z492⟩,⟨(R u93 Z1292 93),Z5432,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2070,Z6218,Z2070,Z2070⟩,⟨Z2850,(R Z6958 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z579,(R (R Z4800 u8 8) u72 72),Z579,Z579⟩,⟨Z1425,Z5632,Z1425,Z1425⟩,⟨(R (R u44 Z2267 44) u60 60),Z6454,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3032 124),Z7243,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R Z7530 u128 128),(R u1 Z41 1)⟩,⟨(R u20 Z991 20),(R (R Z4897 u8 8) u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u16 Z1623 16),(R (R Z5824 u39 39) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2527 49),Z6676,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3644,Z7640,(R Z270 u8 8)⟩,⟨Z1172,(R (R Z5140 u39 39) u103 103),Z1172,Z1172⟩,⟨Z1848,Z6070,Z1848,Z1848⟩,⟨Z2757,Z6830,Z2757,Z2757⟩⟩,⟨⟨Z510,Z3886,Z7764,Z510⟩,⟨Z1343,Z5475,Z1343,Z1343⟩,⟨Z2145,Z6270,Z2145,Z2145⟩,⟨Z2873,(R Z6991 u128 128),Z2873,Z2873⟩⟩,⟨⟨Z618,(R (R Z4817 u8 8) u72 72),Z618,Z618⟩,⟨(R u29 Z1474 29),(R (R Z5680 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R Z6490 u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7312,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R Z7556 u128 128),(R u1 Z89 1)⟩,⟨(R u20 Z1007 20),Z5005,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1735 u33 33),Z5919,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2575,Z6722,Z2575,Z2575⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3756,(R Z7666 u128 128),(R (R Z322 u8 8) u39 39)⟩,⟨Z1196,Z5211,Z1196,Z1196⟩,⟨(R (R Z1920 u97 97) u103 103),Z6122,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2782,Z6851,Z2782,Z2782⟩⟩,⟨⟨Z542,(R (R Z4749 u8 8) u72 72),(R Z7793 u128 128),Z542⟩,⟨Z1369,Z5521,Z1369,Z1369⟩,⟨Z2187,Z6368,Z2187,Z2187⟩,⟨Z2942,Z7098,Z2942,Z2942⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4838 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),Z5723,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),(R Z6530 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3205 u128 128),Z7353,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,Z7583,(R u65 Z127 65)⟩,⟨Z1116,Z5038,Z1116,Z1116⟩,⟨(R (R Z1788 u33 33) u39 39),Z5992,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2613 113),Z6773,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,Z7700,(R u65 Z446 65)⟩,⟨(R Z1225 u8 8),Z5259,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1972,Z6178,Z1972,Z1972⟩,⟨(R Z2834 u103 103),(R Z6877 u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z562,(R (R Z4767 u8 8) u72 72),Z562,Z562⟩,⟨Z1405,Z5568,Z1405,Z1405⟩,⟨(R Z2240 u108 108),Z6414,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2987 124),Z7203,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4857 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1530 93),Z5746,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),(R Z6568 u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3266,(R Z7396 u128 128),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,Z7513,(R u65 Z20 65)⟩,⟨(R u20 Z941 20),(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1581 93),(R (R Z5794 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R Z6626 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,Z7623,(R u1 Z206 1)⟩,⟨Z1143,Z5096,Z1143,Z1143⟩,⟨Z1828,Z6038,Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z6812,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,Z3873,Z7738,Z498⟩,⟨Z1317,Z5439,Z1317,Z1317⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6232 u128 128),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2854,(R Z6970 u128 128),Z2854,Z2854⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4804 u8 8) u72 72),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1440,Z5639,Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6462,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z7249,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3386,Z7535,(R u65 Z62 65)⟩,⟨(R u20 Z995 20),Z4911,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1628,(R (R Z5837 u39 39) u103 103),Z1628,Z1628⟩,⟨(R u49 Z2532 49),Z6684,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3651,Z7646,Z283⟩,⟨Z1178,Z5153,Z1178,Z1178⟩,⟨Z1856,Z6082,Z1856,Z1856⟩,⟨Z2768,Z6835,Z2768,Z2768⟩⟩,⟨⟨Z518,(R (R Z4736 u8 8) u72 72),Z7771,Z518⟩,⟨Z1348,(R (R Z5481 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2154,Z6280,Z2154,Z2154⟩,⟨Z2882,Z7003,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4822 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5691,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6498,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7321,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R Z7560 u128 128),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z5011,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z5962,Z1751,Z1751⟩,⟨(R u49 Z2579 49),Z6748,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z3769,Z7679,Z340⟩,⟨Z1200,Z5220,Z1200,Z1200⟩,⟨Z1937,Z6130,Z1937,Z1937⟩,⟨Z2786,(R Z6855 u128 128),Z2786,Z2786⟩⟩,⟨⟨Z546,(R (R Z4754 u8 8) u72 72),(R Z7811 u128 128),Z546⟩,⟨Z1380,Z5538,Z1380,Z1380⟩,⟨(R u44 Z2196 44),Z6372,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z2967 u60 60),Z7119,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4843 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1502 29),(R (R Z5728 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6538,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3209,Z7364,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z139,Z3553,Z7588,Z139⟩,⟨Z1120,Z5049,Z1120,Z1120⟩,⟨Z1800,Z6000,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R Z6778 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3827,Z7707,Z471⟩,⟨Z1242,Z5283,Z1242,Z1242⟩,⟨Z1976,Z6188,Z1976,Z1976⟩,⟨(R Z2838 u103 103),(R Z6882 u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4772 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1409,Z5599,Z1409,Z1409⟩,⟨(R u44 Z2246 44),Z6426,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3012,(R Z7214 u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4861 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1534 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6580,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3273,Z7491,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,Z7518,(R u65 Z28 65)⟩,⟨Z979,(R (R Z4885 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1591 93),Z5803,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,Z7628,(R u65 Z232 65)⟩,⟨Z1147,(R (R Z5107 u39 39) u103 103),Z1147,Z1147⟩,⟨(R u44 Z1832 44),Z6054,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2736,Z6818,Z2736,Z2736⟩⟩,⟨⟨Z502,Z3877,(R Z7747 u128 128),Z502⟩,⟨Z1327,Z5460,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6248,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2859,Z6977,Z2859,Z2859⟩⟩,⟨⟨Z599,(R (R Z4808 u8 8) u72 72),Z599,Z599⟩,⟨(R u124 Z1446 124),Z5648,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),Z6474,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3082 124),Z7261,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3422,Z7540,(R u65 Z66 65)⟩,⟨(R u20 Z999 20),(R (R Z4971 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5843,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2552 113),Z6696,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3696,Z7654,(R Z294 u72 72)⟩,⟨Z1182,Z5163,Z1182,Z1182⟩,⟨(R Z1865 u108 108),Z6092,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2773,Z6842,Z2773,Z2773⟩⟩,⟨⟨Z531,(R (R Z4740 u8 8) u72 72),Z7784,Z531⟩,⟨Z1354,(R (R Z5486 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2172,(R Z6292 u128 128),Z2172,Z2172⟩,⟨Z2889,(R Z7015 u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4827 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1490 93),Z5707,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z6510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3169,Z7334,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,Z7568,(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z5017,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u97 97),Z5974,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2589 49),Z6754,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3797,(R Z7686 u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1205,Z5230,Z1205,Z1205⟩,⟨Z1956,Z6146,Z1956,Z1956⟩,⟨(R Z2810 u39 39),(R Z6862 u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z551,(R (R Z4758 u8 8) u72 72),Z7835,Z551⟩,⟨Z1388,Z5549,Z1388,Z1388⟩,⟨Z2209,Z6394,Z2209,Z2209⟩,⟨(R Z2972 u60 60),Z7165,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4848 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),Z5733,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6550,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3235,(R Z7376 u128 128),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3568,Z7599,(R Z163 u8 8)⟩,⟨Z1125,Z5061,Z1125,Z1125⟩,⟨(R (R Z1814 u97 97) u103 103),Z6012,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2649 u60 60),Z6796,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z481,Z3847,Z7719,Z481⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5291 u39 39) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2044,Z6196,Z2044,Z2044⟩,⟨Z2842,Z6921,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z570 16),(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1413,Z5606,Z1413,Z1413⟩,⟨(R u44 Z2253 44),Z6434,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3022 u60 60),(R Z7226 u128 128),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z4866 u8 8) u72 72),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1553,Z5760,Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),Z6590,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3280,Z7496,Z3280,Z3280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z7503,(R u1 Z4 1)⟩,⟨Z928,(R (R Z4871 u8 8) u72 72),Z928,Z928⟩,⟨(R u29 Z1564 29),Z5770,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6608,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3585,(R Z7604 u128 128),(R Z191 u84 84)⟩,⟨Z1133,Z5072,Z1133,Z1133⟩,⟨(R u44 Z1820 44),Z6022,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2666,Z6803,Z2666,Z2666⟩⟩,⟨⟨Z488,Z3854,(R Z7726 u128 128),Z488⟩,⟨(R u93 Z1281 93),Z5308,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2056 u8 8),Z6212,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2847,Z6951,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4782 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1419,Z5621,Z1419,Z1419⟩,⟨(R u44 Z2264 44),(R Z6448 u128 128),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u124 Z3029 124),Z7238,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,Z7525,(R u1 Z38 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z4892 u8 8) u72 72),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1604,(R (R Z5817 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3639,Z7634,Z267⟩,⟨Z1167,Z5123,Z1167,Z1167⟩,⟨(R u44 Z1838 44),Z6064,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2754,Z6826,Z2754,Z2754⟩⟩,⟨⟨Z507,Z3882,Z7761,Z507⟩,⟨Z1336,Z5469,Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z6258,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z6984,Z2867,Z2867⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4814 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1458 124),Z5666,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2323 109),Z6484,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z7286 u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R Z7545 u128 128),(R u65 Z71 65)⟩,⟨(R u20 Z1004 20),Z4996,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1723,Z5865,Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6715,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3732,Z7662,(R Z299 u72 72)⟩,⟨Z1192,Z5179,Z1192,Z1192⟩,⟨(R Z1870 u108 108),Z6114,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2778,(R Z6847 u128 128),Z2778,Z2778⟩⟩,⟨⟨Z537,(R (R Z4745 u8 8) u72 72),(R Z7790 u128 128),Z537⟩,⟨Z1359,Z5504,Z1359,Z1359⟩,⟨(R Z2184 u108 108),Z6358,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2928 113),Z7082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z714,(R (R Z4834 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1495 93),Z5718,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6520,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,Z7349,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,Z7578,(R u65 Z118 65)⟩,⟨Z1108,(R (R Z5032 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6768,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3816,Z7694,(R u1 Z408 1)⟩,⟨(R u20 Z1214 20),Z5253,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1967,Z6156,Z1967,Z1967⟩,⟨Z2822,Z6874,Z2822,Z2822⟩⟩,⟨⟨Z559,(R (R Z4763 u8 8) u72 72),Z559,Z559⟩,⟨Z1400,(R (R Z5562 u39 39) u103 103),Z1400,Z1400⟩,⟨(R Z2237 u108 108),Z6408,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2984 124),Z7185,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4853 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1527 93),Z5742,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z6562,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3260 u128 128),(R Z7391 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,Z7508,(R u1 Z12 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 Z1568 29),Z5779,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),Z6616,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3594,Z7618,(R u1 Z195 1)⟩,⟨Z1138,Z5093,Z1138,Z1138⟩,⟨Z1825,Z6032,Z1825,Z1825⟩,⟨(R u49 Z2682 49),Z6808,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,Z3861,Z7735,Z495⟩,⟨(R u93 Z1293 93),Z5434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2073,Z6220,Z2073,Z2073⟩,⟨Z2851,Z6961,Z2851,Z2851⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4801 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u20 Z1427 20),Z5633,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6456,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3033 124),Z7244,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,Z7531,(R u1 Z42 1)⟩,⟨(R u20 Z992 20),(R (R Z4899 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1624,(R (R Z5830 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u49 Z2528 49),Z6678,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3645,(R Z7642 u128 128),(R Z273 u8 8)⟩,⟨Z1173,Z5146,Z1173,Z1173⟩,⟨Z1850,Z6072,Z1850,Z1850⟩,⟨Z2762,Z6831,Z2762,Z2762⟩⟩,⟨⟨Z511,Z3889,(R Z7765 u128 128),Z511⟩,⟨Z1344,Z5476,Z1344,Z1344⟩,⟨(R u44 Z2150 44),Z6272,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2876,Z6992,Z2876,Z2876⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z5683 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),(R Z6492 u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7314,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,Z7557,(R u1 Z90 1)⟩,⟨(R u20 Z1008 20),Z5006,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1736 u33 33),Z5954,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2576 49),Z6725,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3763,Z7673,(R (R Z323 u8 8) u39 39)⟩,⟨Z1197,Z5213,Z1197,Z1197⟩,⟨Z1924,Z6124,Z1924,Z1924⟩,⟨Z2783,Z6852,Z2783,Z2783⟩⟩,⟨⟨Z543,(R (R Z4750 u8 8) u72 72),(R Z7795 u128 128),Z543⟩,⟨Z1370,(R (R Z5524 u39 39) u103 103),Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z6369,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,(R Z7106 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4840 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R Z6532 u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u128 128),Z7356,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z7584,(R u65 Z128 65)⟩,⟨Z1117,Z5040,Z1117,Z1117⟩,⟨(R Z1789 u33 33),Z5994,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2614 113),Z6774,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3824,Z7702,Z455⟩,⟨Z1229,Z5271,Z1229,Z1229⟩,⟨Z1973,Z6182,Z1973,Z1973⟩,⟨Z2835,Z6878,Z2835,Z2835⟩⟩,⟨⟨Z563,(R (R Z4769 u8 8) u72 72),Z563,Z563⟩,⟨Z1406,Z5571,Z1406,Z1406⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨(R u124 Z2988 124),Z7204,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4858 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1531 93),Z5748,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),Z6570,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3267,(R Z7397 u128 128),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,Z7514,(R u65 Z21 65)⟩,⟨(R u20 Z943 20),(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u93 Z1582 93),Z5797,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R Z6628 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3614,Z7624,(R u1 Z207 1)⟩,⟨Z1144,Z5098,Z1144,Z1144⟩,⟨(R u44 Z1829 44),Z6046,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2720 113),Z6813,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z3874,Z7739,Z499⟩,⟨Z1321,Z5441,Z1321,Z1321⟩,⟨(R (R Z2080 u72 72) u103 103),Z6238,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2855,Z6972,Z2855,Z2855⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1442,Z5641,Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z6464,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,Z7251,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,Z7536,(R u65 Z63 65)⟩,⟨(R u20 Z996 20),(R (R Z4929 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1637,Z5839,Z1637,Z1637⟩,⟨(R u113 Z2549 113),(R Z6686 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3689,Z7647,Z290⟩,⟨Z1179,(R (R Z5157 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1857,Z6084,Z1857,Z1857⟩,⟨Z2769,Z6836,Z2769,Z2769⟩⟩,⟨⟨Z519,(R (R Z4737 u8 8) u72 72),Z7773,Z519⟩,⟨Z1349,(R (R Z5482 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2156,Z6282,Z2156,Z2156⟩,⟨Z2885,Z7007,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4824 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5694,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6500,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7323,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7563 u128 128),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R (R Z5013 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z5964,Z1753,Z1753⟩,⟨(R u49 Z2586 49),Z6750,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,Z3793,Z7680,Z343⟩,⟨Z1201,Z5223,Z1201,Z1201⟩,⟨Z1940,Z6132,Z1940,Z1940⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩,⟨⟨Z547,(R (R Z4755 u8 8) u72 72),(R Z7816 u128 128),Z547⟩,⟨Z1381,(R (R Z5543 u39 39) u103 103),Z1381,Z1381⟩,⟨(R u44 Z2197 44),Z6378,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2968 u60 60),(R Z7127 u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z750,(R (R Z4844 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1503 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z6540,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3211,Z7365,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3563,Z7592,Z141⟩,⟨Z1121,Z5053,Z1121,Z1121⟩,⟨Z1801,Z6006,Z1801,Z1801⟩,⟨Z2626,Z6793,Z2626,Z2626⟩⟩,⟨⟨Z472,Z3830,Z7709,Z472⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5285 u39 39) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2030,Z6190,Z2030,Z2030⟩,⟨(R Z2839 u103 103),Z6901,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z567,(R (R Z4773 u8 8) u72 72),Z567,Z567⟩,⟨Z1410,Z5601,Z1410,Z1410⟩,⟨(R u44 Z2247 44),Z6428,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3017,Z7215,Z3017,Z3017⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4862 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1535 93),Z5754,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6582,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3274,Z7492,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3353,Z7519,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z980,(R (R Z4887 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1592 93),Z5807,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z6660,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R Z7629 u128 128),(R u65 Z233 65)⟩,⟨Z1148,Z5111,Z1148,Z1148⟩,⟨(R u44 Z1833 44),Z6056,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2742,Z6819,Z2742,Z2742⟩⟩,⟨⟨Z503,Z3878,Z7754,Z503⟩,⟨Z1328,Z5462,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6250,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2860,Z6978,Z2860,Z2860⟩⟩,⟨⟨Z605,(R (R Z4809 u8 8) u72 72),Z605,Z605⟩,⟨(R u124 Z1449 124),Z5649,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2319 109),Z6476,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3087 124),Z7267,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3424,Z7541,(R u65 Z67 65)⟩,⟨(R u20 Z1000 20),Z4981,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5849,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2553 113),(R Z6700 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3725,Z7655,(R Z295 u72 72)⟩,⟨Z1184,(R (R Z5168 u39 39) u103 103),Z1184,Z1184⟩,⟨(R Z1866 u108 108),Z6094,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2774,Z6843,Z2774,Z2774⟩⟩,⟨⟨Z533,(R (R Z4741 u8 8) u72 72),Z7785,Z533⟩,⟨Z1355,Z5488,Z1355,Z1355⟩,⟨Z2179,Z6350,Z2179,Z2179⟩,⟨(R Z2892 u128 128),Z7022,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4829 u8 8) u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1491 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6512,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3179,Z7338,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,Z7569,(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z5021 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u97 97),Z5978,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2590 49),Z6758,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3799,Z7688,(R (R Z350 u72 72) u103 103)⟩,⟨(R u20 Z1206 20),Z5231,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1957,Z6148,Z1957,Z1957⟩,⟨Z2815,Z6869,Z2815,Z2815⟩⟩,⟨⟨Z555,(R (R Z4759 u8 8) u72 72),Z7843,Z555⟩,⟨Z1391,Z5550,Z1391,Z1391⟩,⟨Z2229,(R Z6398 u128 128),Z2229,Z2229⟩,⟨(R u124 Z2973 124),(R Z7169 u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4849 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1507 29),Z5734,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z6552,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z7383,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z176,Z3569,Z7600,Z176⟩,⟨Z1127,(R (R Z5065 u39 39) u103 103),Z1127,Z1127⟩,⟨(R Z1815 u97 97),Z6014,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u124 Z2659 124),Z6797,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z482,Z3848,(R Z7722 u128 128),Z482⟩,⟨(R (R Z1253 u72 72) u84 84),Z5293,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2047,Z6198,Z2047,Z2047⟩,⟨Z2843,Z6927,Z2843,Z2843⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4777 u8 8) u72 72),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1414,Z5608,Z1414,Z1414⟩,⟨(R u44 Z2255 44),Z6436,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3023 u60 60),Z7229,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u20 Z897 20),(R (R Z4867 u8 8) u72 72),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1554 29),(R (R Z5762 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6592,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3284,Z7498,Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z7504,(R u1 Z5 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z4872 u8 8) u72 72),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1565 29),Z5772,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),Z6610,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3589,Z7607,(R (R Z192 u72 72) u84 84)⟩,⟨Z1134,Z5088,Z1134,Z1134⟩,⟨Z1821,Z6024,Z1821,Z1821⟩,⟨(R u124 Z2668 124),(R Z6805 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z489,Z3855,Z7728,Z489⟩,⟨(R u93 Z1286 93),Z5309,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z6214,Z2067,Z2067⟩,⟨Z2848,Z6953,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4783 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u20 Z1421 20),Z5623,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6450,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3030 124),Z7239,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,Z7526,(R u1 Z39 1)⟩,⟨(R Z988 u81 81),(R (R Z4894 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1606,(R (R Z5819 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z6672 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3641,Z7637,(R Z268 u8 8)⟩,⟨Z1169,Z5131,Z1169,Z1169⟩,⟨Z1845,Z6066,Z1845,Z1845⟩,⟨Z2755,(R Z6828 u128 128),Z2755,Z2755⟩⟩,⟨⟨Z508,Z3883,(R Z7762 u128 128),Z508⟩,⟨Z1341,(R (R Z5473 u39 39) u103 103),Z1341,Z1341⟩,⟨(R Z2133 u97 97),Z6260,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2869,Z6987,Z2869,Z2869⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4815 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1460 u84 84),Z5668,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2324 109),Z6486,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7289 u128 128),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z87,Z3454,Z7552,Z87⟩,⟨(R u20 Z1005 20),Z4998,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1733 u33 33),Z5868,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2558 113),Z6718,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3733,Z7663,Z300⟩,⟨Z1193,Z5188,Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z6118,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z6848,Z2780,Z2780⟩⟩,⟨⟨Z539,(R (R Z4746 u8 8) u72 72),Z7791,Z539⟩,⟨Z1360,Z5505,Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z6362,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2933 113),Z7087,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4836 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),Z5720,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6524,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3202,Z7351,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3530,Z7579,(R u65 Z125 65)⟩,⟨Z1111,(R (R Z5034 u39 39) u103 103),Z1111,Z1111⟩,⟨(R (R Z1786 u33 33) u39 39),Z5988,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),Z6769,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3818,(R Z7696 u128 128),(R u65 Z434 65)⟩,⟨Z1216,Z5254,Z1216,Z1216⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨Z2828,Z6875,Z2828,Z2828⟩⟩,⟨⟨Z560,(R (R Z4764 u8 8) u72 72),Z560,Z560⟩,⟨Z1402,(R (R Z5564 u39 39) u103 103),Z1402,Z1402⟩,⟨(R Z2238 u108 108),Z6410,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2985 124),(R Z7187 u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4854 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1528 93),Z5743,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z6564,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3261 u128 128),Z7393,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3326,(R Z7511 u128 128),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z934 u81 81),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1569 29),Z5785,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2499 49),Z6620,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3595,Z7620,(R u1 Z200 1)⟩,⟨Z1140,(R (R Z5094 u39 39) u103 103),Z1140,Z1140⟩,⟨(R u44 Z1826 44),Z6034,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2708 113),Z6809,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,Z3866,Z7736,Z496⟩,⟨(R Z1304 u81 81),Z5437,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2077 u103 103),Z6224,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2852,Z6962,Z2852,Z2852⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4802 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u20 Z1430 20),Z5634,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2312 45),Z6458,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3034 124),(R Z7247 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,Z7533,(R u1 Z44 1)⟩,⟨(R u20 Z993 20),(R (R Z4900 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u16 Z1625 16),(R (R Z5833 u39 39) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z3647,Z7643,Z281⟩,⟨Z1175,Z5148,Z1175,Z1175⟩,⟨Z1851,Z6078,Z1851,Z1851⟩,⟨Z2763,Z6833,Z2763,Z2763⟩⟩,⟨⟨Z512,(R (R Z4733 u8 8) u72 72),(R Z7767 u128 128),Z512⟩,⟨Z1345,Z5477,Z1345,Z1345⟩,⟨(R u44 Z2151 44),Z6274,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2878,Z6995,Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4819 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z5688,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6494,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7318,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3472,Z7558,(R u1 Z91 1)⟩,⟨(R u20 Z1009 20),Z5007,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1737 u33 33),Z5956,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2577 49),Z6726,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3765,(R Z7677 u128 128),(R (R Z325 u8 8) u39 39)⟩,⟨Z1198,Z5217,Z1198,Z1198⟩,⟨Z1930,Z6126,Z1930,Z1930⟩,⟨Z2784,Z6853,Z2784,Z2784⟩⟩,⟨⟨Z544,(R (R Z4751 u8 8) u72 72),(R Z7796 u128 128),Z544⟩,⟨Z1374,Z5526,Z1374,Z1374⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨Z2953,Z7113,Z2953,Z2953⟩⟩,⟨⟨Z722,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),Z722,Z722⟩,⟨Z1500,(R (R Z5726 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6534,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3207 u128 128),Z7357,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z7585,(R u65 Z129 65)⟩,⟨Z1118,Z5043,Z1118,Z1118⟩,⟨(R (R Z1791 u33 33) u39 39),Z5996,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2615 113),Z6775,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3825,Z7703,Z459⟩,⟨Z1231,(R (R Z5277 u39 39) u103 103),Z1231,Z1231⟩,⟨Z1974,Z6184,Z1974,Z1974⟩,⟨(R Z2836 u103 103),Z6879,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z564,(R (R Z4770 u8 8) u72 72),Z564,Z564⟩,⟨Z1407,Z5594,Z1407,Z1407⟩,⟨(R u44 Z2243 44),Z6418,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2997,Z7206,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4859 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1532 93),Z5749,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6572,Z2435,Z2435⟩,⟨Z3268,Z7489,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z7516,(R u65 Z24 65)⟩,⟨(R u20 Z945 20),(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u93 Z1583 93),Z5798,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),Z6654,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,Z7625,(R u65 Z221 65)⟩,⟨Z1145,Z5100,Z1145,Z1145⟩,⟨Z1830,Z6050,Z1830,Z1830⟩,⟨Z2731,Z6815,Z2731,Z2731⟩⟩,⟨⟨Z500,Z3875,(R Z7740 u128 128),Z500⟩,⟨Z1322,Z5457,Z1322,Z1322⟩,⟨(R (R Z2081 u72 72) u103 103),Z6244,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2856,Z6973,Z2856,Z2856⟩⟩,⟨⟨Z593,(R (R Z4806 u8 8) u72 72),Z593,Z593⟩,⟨(R u124 Z1443 124),Z5643,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2316 109),Z6470,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,Z7259,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3413,Z7537,(R u65 Z64 65)⟩,⟨(R u20 Z997 20),Z4957,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1653 u80 80),Z5841,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2550 113),Z6690,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z3690,Z7649,Z291⟩,⟨Z1180,Z5158,Z1180,Z1180⟩,⟨Z1860,Z6086,Z1860,Z1860⟩,⟨Z2771,(R Z6838 u128 128),Z2771,Z2771⟩⟩,⟨⟨Z522,(R (R Z4738 u8 8) u72 72),(R Z7775 u128 128),Z522⟩,⟨Z1350,(R (R Z5483 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2170,Z6284,Z2170,Z2170⟩,⟨(R Z2887 u128 128),(R Z7008 u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4825 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z5696,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6502,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7326,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R Z7565 u128 128),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z5014,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z5966,Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z6751,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3794,(R Z7681 u128 128),(R Z347 u72 72)⟩,⟨(R u20 Z1202 20),Z5226,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1943,Z6136,Z1943,Z1943⟩,⟨Z2796,Z6858,Z2796,Z2796⟩⟩,⟨⟨Z548,(R (R Z4756 u8 8) u72 72),(R Z7817 u128 128),Z548⟩,⟨Z1382,Z5544,Z1382,Z1382⟩,⟨(R u44 Z2198 44),Z6382,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2969 u60 60),(R Z7136 u128 128),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4845 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z6546,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3216,Z7366,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3564,Z7594,(R u20 Z157 20)⟩,⟨Z1122,Z5056,Z1122,Z1122⟩,⟨(R (R Z1812 u97 97) u103 103),Z6008,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2628,Z6794,Z2628,Z2628⟩⟩,⟨⟨Z475,Z3842,(R Z7711 u128 128),Z475⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5286 u39 39) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2041,Z6192,Z2041,Z2041⟩,⟨Z2840,Z6909,Z2840,Z2840⟩⟩,⟨⟨Z568,(R (R Z4774 u8 8) u72 72),Z568,Z568⟩,⟨Z1411,Z5603,Z1411,Z1411⟩,⟨(R u44 Z2249 44),Z6430,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3018,Z7216,Z3018,Z3018⟩⟩,⟨⟨Z883,(R (R Z4863 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1536 93),Z5756,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u16 Z2455 16),Z6584,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3278,Z7493,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3355,(R Z7521 u128 128),Z35⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z4888 u8 8) u72 72),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1593 93),Z5812,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6662,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z244,Z3633,(R Z7631 u128 128),Z244⟩,⟨Z1154,Z5116,Z1154,Z1154⟩,⟨Z1834,Z6058,Z1834,Z1834⟩,⟨Z2748,Z6820,Z2748,Z2748⟩⟩,⟨⟨Z504,Z3879,(R Z7758 u128 128),Z504⟩,⟨Z1329,Z5464,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z6252,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2864,Z6979,Z2864,Z2864⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4811 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z5652,Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z6478,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3093 124),Z7278,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3427,Z7542,(R u65 Z68 65)⟩,⟨(R u20 Z1001 20),(R (R Z4983 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5852,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2554 113),Z6702,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3726,Z7657,(R Z296 u72 72)⟩,⟨Z1186,(R (R Z5170 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1867,Z6096,Z1867,Z1867⟩,⟨Z2775,Z6844,Z2775,Z2775⟩⟩,⟨⟨Z534,(R (R Z4742 u8 8) u72 72),(R Z7786 u128 128),Z534⟩,⟨Z1356,Z5489,Z1356,Z1356⟩,⟨Z2180,Z6351,Z2180,Z2180⟩,⟨Z2893,Z7027,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z684 16),(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1492 93),Z5711,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6514,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3180,Z7341,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,Z7572,(R u65 Z115 65)⟩,⟨(R Z1091 u81 81),Z5022,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1761 u97 97),Z5980,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2591 49),Z6759,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3811,Z7689,(R (R Z351 u72 72) u103 103)⟩,⟨(R u20 Z1208 20),Z5233,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1962,Z6150,Z1962,Z1962⟩,⟨Z2817,Z6871,Z2817,Z2817⟩⟩,⟨⟨Z556,(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),Z7844,Z556⟩,⟨Z1394,Z5552,Z1394,Z1394⟩,⟨Z2232,Z6402,Z2232,Z2232⟩,⟨(R u124 Z2975 124),Z7177,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z776,(R (R Z4850 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1508 29),Z5737,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z6554,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3255,Z7386,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z182,Z3572,Z7601,Z182⟩,⟨Z1128,Z5066,Z1128,Z1128⟩,⟨(R (R Z1817 u97 97) u103 103),Z6016,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2660,Z6798,Z2660,Z2660⟩⟩,⟨⟨Z483,Z3850,Z7723,Z483⟩,⟨Z1254,Z5294,Z1254,Z1254⟩,⟨(R (R Z2052 u8 8) u39 39),Z6200,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2844,Z6946,Z2844,Z2844⟩⟩,⟨⟨Z573,(R (R Z4778 u8 8) u72 72),Z573,Z573⟩,⟨(R u20 Z1415 20),Z5613,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2257 44),Z6438,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3024 u60 60),Z7232,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z908 u17 17),(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1555 29),(R (R Z5764 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6596,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨(R Z3287 u60 60),(R Z7500 u128 128),(R Z3287 u60 60),(R Z3287 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3321,Z7506,(R u1 Z8 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z4874 u8 8) u72 72),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1566 29),Z5773,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),Z6612,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3591,Z7609,(R (R Z193 u72 72) u84 84)⟩,⟨Z1135,Z5090,Z1135,Z1135⟩,⟨Z1822,(R Z6026 u128 128),Z1822,Z1822⟩,⟨(R u124 Z2671 124),Z6806,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z491,Z3856,(R Z7729 u128 128),Z491⟩,⟨(R u93 Z1287 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2068,Z6216,Z2068,Z2068⟩,⟨Z2849,Z6954,Z2849,Z2849⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4799 u8 8) u72 72),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u20 Z1424 20),(R (R Z5625 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6452,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3031 124),Z7242,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,Z7528,(R u1 Z40 1)⟩,⟨(R u20 Z990 20),(R (R Z4896 u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u16 Z1620 16),(R (R Z5821 u39 39) u103 103),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2526 49),Z6674,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3642,Z7638,(R Z269 u8 8)⟩,⟨Z1171,Z5134,Z1171,Z1171⟩,⟨Z1847,Z6068,Z1847,Z1847⟩,⟨Z2756,Z6829,Z2756,Z2756⟩⟩,⟨⟨Z509,Z3884,Z7763,Z509⟩,⟨Z1342,Z5474,Z1342,Z1342⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨Z2872,Z6989,Z2872,Z2872⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4816 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5676,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6488,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7311,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z7554,Z88⟩,⟨(R u20 Z1006 20),(R (R Z5004 u39 39) u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1734 u33 33),Z5871,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2574,Z6719,Z2574,Z2574⟩⟩,⟨⟨(R Z321 u8 8),Z3739,Z7664,(R Z321 u8 8)⟩,⟨Z1195,Z5208,Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z6120,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2781,Z6850,Z2781,Z2781⟩⟩,⟨⟨Z541,(R (R Z4747 u8 8) u72 72),Z7792,Z541⟩,⟨Z1368,Z5508,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6366,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7094 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4837 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),Z5721,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6528,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3203,(R Z7352 u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z7582,(R u65 Z126 65)⟩,⟨Z1114,(R (R Z5035 u39 39) u103 103),Z1114,Z1114⟩,⟨(R (R Z1787 u33 33) u39 39),Z5990,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),Z6770,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,Z7699,(R u65 Z440 65)⟩,⟨(R u20 Z1219 20),Z5257,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1971,Z6172,Z1971,Z1971⟩,⟨Z2831,Z6876,Z2831,Z2831⟩⟩,⟨⟨Z561,(R (R Z4766 u8 8) u72 72),Z561,Z561⟩,⟨Z1403,Z5566,Z1403,Z1403⟩,⟨(R Z2239 u108 108),Z6412,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2986 124),Z7202,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4855 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1529 93),Z5745,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),(R Z6566 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,(R Z7394 u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,Z7512,(R u65 Z19 65)⟩,⟨Z936,(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),Z936,Z936⟩,⟨(R u93 Z1580 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6624,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3596,(R Z7622 u128 128),(R u1 Z201 1)⟩,⟨Z1142,Z5095,Z1142,Z1142⟩,⟨(R u44 Z1827 44),Z6036,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2714 113),Z6810,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,Z3868,Z7737,Z497⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6230 u128 128),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2853,Z6965,Z2853,Z2853⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4803 u8 8) u72 72),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R Z1436 u60 60),Z5636,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2313 109),Z6460,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3035 124),Z7248,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,Z7534,(R u1 Z45 1)⟩,⟨(R u20 Z994 20),(R (R Z4903 u8 8) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u16 Z1626 16),(R (R Z5834 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z282,Z3649,Z7644,Z282⟩,⟨Z1177,Z5152,Z1177,Z1177⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨Z2764,Z6834,Z2764,Z2764⟩⟩,⟨⟨Z513,(R (R Z4734 u8 8) u72 72),Z7770,Z513⟩,⟨Z1347,Z5480,Z1347,Z1347⟩,⟨(R u44 Z2152 44),Z6276,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2879,(R Z7000 u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4821 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5689,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6496,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7319 u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,Z7559,(R u1 Z92 1)⟩,⟨Z1042,Z5008,Z1042,Z1042⟩,⟨Z1749,Z5958,Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R Z6730 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3767,Z7678,(R Z326 u39 39)⟩,⟨Z1199,Z5218,Z1199,Z1199⟩,⟨Z1936,Z6128,Z1936,Z1936⟩,⟨Z2785,Z6854,Z2785,Z2785⟩⟩,⟨⟨Z545,(R (R Z4753 u8 8) u72 72),Z7810,Z545⟩,⟨Z1377,Z5531,Z1377,Z1377⟩,⟨(R u44 Z2193 44),Z6371,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2965,(R Z7117 u128 128),Z2965,Z2965⟩⟩,⟨⟨Z724,(R (R Z4842 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1501 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z6536,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u128 128),(R Z7361 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,(R Z7587 u128 128),(R u65 Z130 65)⟩,⟨Z1119,Z5047,Z1119,Z1119⟩,⟨Z1799,Z5998,Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6776,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z466,Z3826,(R Z7704 u128 128),Z466⟩,⟨Z1236,Z5281,Z1236,Z1236⟩,⟨Z1975,Z6186,Z1975,Z1975⟩,⟨(R Z2837 u103 103),(R Z6880 u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z565,(R (R Z4771 u8 8) u72 72),Z565,Z565⟩,⟨Z1408,Z5596,Z1408,Z1408⟩,⟨(R u44 Z2244 44),Z6420,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2999,Z7207,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1533 93),Z5752,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u44 Z2452 44),Z6578,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3272,Z7490,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,Z7517,(R u65 Z25 65)⟩,⟨(R Z962 u17 17),(R (R Z4884 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1590 93),Z5800,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R Z7626 u128 128),(R u65 Z226 65)⟩,⟨Z1146,Z5101,Z1146,Z1146⟩,⟨Z1831,Z6052,Z1831,Z1831⟩,⟨Z2734,(R Z6817 u128 128),Z2734,Z2734⟩⟩,⟨⟨Z501,Z3876,Z7743,Z501⟩,⟨Z1323,Z5459,Z1323,Z1323⟩,⟨(R Z2082 u72 72),Z6246,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2858,Z6976,Z2858,Z2858⟩⟩,⟨⟨Z594,(R (R Z4807 u8 8) u72 72),Z594,Z594⟩,⟨Z1445,Z5645,Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6472,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3080 124),Z7260,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R Z7538 u128 128),(R u65 Z65 65)⟩,⟨(R u20 Z998 20),Z4960,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1654 u128 128),Z5842,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2551 113),Z6692,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z3691,(R Z7651 u128 128),Z293⟩,⟨Z1181,Z5161,Z1181,Z1181⟩,⟨Z1863,Z6088,Z1863,Z1863⟩,⟨Z2772,Z6839,Z2772,Z2772⟩⟩,⟨⟨Z525,(R (R Z4739 u8 8) u72 72),Z7782,Z525⟩,⟨Z1353,(R (R Z5484 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2171,(R Z6290 u128 128),Z2171,Z2171⟩,⟨(R Z2888 u128 128),Z7011,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z671,(R (R Z4826 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1489 93),Z5700,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6504,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R Z7331 u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,Z7567,(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z5015,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,Z5968,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z6753,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3795,(R Z7684 u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨Z1203,(R (R Z5227 u39 39) u103 103),Z1203,Z1203⟩,⟨Z1951,Z6140,Z1951,Z1951⟩,⟨Z2809,Z6860,Z2809,Z2809⟩⟩,⟨⟨Z550,(R (R Z4757 u8 8) u72 72),Z7833,Z550⟩,⟨Z1383,Z5547,Z1383,Z1383⟩,⟨(R u44 Z2199 44),Z6386,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2970 u60 60),Z7158,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4847 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),Z5732,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z6548,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3234,(R Z7369 u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3566,(R Z7596 u128 128),(R u20 Z161 20)⟩,⟨Z1124,Z5058,Z1124,Z1124⟩,⟨(R (R Z1813 u97 97) u103 103),Z6010,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u20 Z2647 20),Z6795,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z478,Z3843,Z7718,Z478⟩,⟨(R Z1251 u72 72),(R (R Z5288 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2042,Z6194,Z2042,Z2042⟩,⟨Z2841,Z6912,Z2841,Z2841⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4775 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1412,Z5604,Z1412,Z1412⟩,⟨(R u44 Z2251 44),Z6432,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3020 u60 60),Z7218,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4864 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1552,Z5757,Z1552,Z1552⟩,⟨(R (R Z2482 u108 108) u128 128),Z6588,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3279,Z7495,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3359,Z7522,(R u1 Z36 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z4889 u8 8) u72 72),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1594 93),Z5813,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z6664,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3635,(R Z7632 u128 128),Z247⟩,⟨Z1155,(R (R Z5119 u39 39) u103 103),Z1155,Z1155⟩,⟨(R u44 Z1835 44),Z6060,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2749,Z6823,Z2749,Z2749⟩⟩,⟨⟨Z505,Z3880,Z7759,Z505⟩,⟨Z1330,(R (R Z5465 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z6254,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2865,Z6982,Z2865,Z2865⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4812 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),(R (R Z5655 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),Z6480,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7284,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3430,Z7543,(R u65 Z69 65)⟩,⟨(R u20 Z1002 20),Z4984,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5853,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2555 113),(R Z6708 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3729,Z7658,(R Z297 u72 72)⟩,⟨Z1187,(R (R Z5171 u39 39) u103 103),Z1187,Z1187⟩,⟨(R Z1868 u108 108),(R Z6098 u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2776,Z6845,Z2776,Z2776⟩⟩,⟨⟨Z535,(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),Z7788,Z535⟩,⟨Z1357,Z5490,Z1357,Z1357⟩,⟨Z2182,Z6354,Z2182,Z2182⟩,⟨(R u49 Z2895 49),Z7029,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z688,(R (R Z4831 u8 8) u72 72),Z688,Z688⟩,⟨(R u93 Z1493 93),Z5713,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z6516,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3181,Z7344,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,Z7573,(R u65 Z116 65)⟩,⟨Z1095,Z5025,Z1095,Z1095⟩,⟨(R Z1762 u97 97),Z5982,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2602 113),Z6760,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3813,Z7691,(R Z352 u103 103)⟩,⟨Z1210,Z5234,Z1210,Z1210⟩,⟨Z1963,Z6152,Z1963,Z1963⟩,⟨Z2818,Z6872,Z2818,Z2818⟩⟩,⟨⟨Z557,(R (R Z4761 u8 8) u72 72),Z7846,Z557⟩,⟨Z1395,Z5555,Z1395,Z1395⟩,⟨Z2235,Z6404,Z2235,Z2235⟩,⟨(R u124 Z2976 124),Z7182,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1509 29),Z5738,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2398 45),Z6556,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3258 u128 128),(R Z7387 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3574,Z7602,(R (R Z188 u72 72) u84 84)⟩,⟨Z1131,Z5069,Z1131,Z1131⟩,⟨Z1818,Z6018,Z1818,Z1818⟩,⟨(R u124 Z2662 124),Z6800,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z485,Z3852,Z7724,Z485⟩,⟨(R u29 Z1255 29),Z5297,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6204,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2845,Z6948,Z2845,Z2845⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4779 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1416,Z5618,Z1416,Z1416⟩,⟨(R u44 Z2260 44),Z6440,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3026 124),Z7233,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z926,(R (R Z4869 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1556 29),(R (R Z5767 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z6600 u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3317,Z7501,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35466 ok35466)
