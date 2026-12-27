import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s38784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 74772696842248) (lf 57349)) (node (lf 1466531) (lf 1008913530995081268) (lf 130849266401350) (lf 1466531)) (node (lf 117111747322053) (lf 7379562406379015110684) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 1130531059214909452) (lf 1908841) (lf 1908841))) (node (node (lf 1188989884648439812) (lf 3514795) (lf 1153012773601722382) (lf 1188989884648439812)) (node (lf 130304812884133) (lf 138546787237955) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 7379508371979579588652) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479568) (lf 85222218203158) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 9961593105863866925062) (lf 112159850332227) (lf 1153051257046138902) (lf 9961593105863866925062)) (node (lf 65424767508519) (lf 864785696119324716) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 7896107282434980642868) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323383) (lf 1062950677531951160) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429642899) (lf 1144021518205829148) (lf 9076861025044543668262) (lf 14429642899)) (node (lf 9224227824150015983770) (lf 1135019265948090444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668560) (lf 9298113888429124780108) (lf 140752589668560) (lf 140752589668560)) (node (lf 140204310388959) (lf 138005084799064) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204363) (lf 3424567) (lf 140746615881736) (lf 1204363)) (node (lf 10846928735012479320070) (lf 900827140743299136) (lf 1071971067906162768) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 7896125283639350624284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 882790748645785614) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 3195253) (lf 1153049057485979662) (lf 13490004101)) (node (lf 61026049777679) (lf 1117010363385823299) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504262753983447054) (lf 7527172396562072010796) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 68727329169461) (lf 882795697320525860) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 136349106503747) (lf 7674728330355460833316) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 954858788178526254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 8265042165009354391606) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 1044942876092203076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416376969) (lf 878297596391964716) (lf 8560226100085774745656) (lf 12416376969)) (node (lf 16980091061) (lf 1144031962760986710) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 9372062999808240975958) (lf 1990887) (lf 1990887)) (node (lf 141303956119745) (lf 1130534364192292972) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 7674728317161321299980) (lf 4630814725)) (node (lf 15637733541) (lf 1144019866924638272) (lf 1071984262045827160) (lf 15637733541)) (node (lf 48933166948361) (lf 9298275991627431346204) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590573) (lf 747682760227078164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42333143932939) (lf 3359103) (lf 140747421188116) (lf 42333143932939)) (node (lf 3691421747) (lf 711654512695427100) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 9371954890327439704108) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905641074869) (lf 140748495478820) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 8707800041680603316260) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 864791193677463606) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 9371846814931498893376) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 127553751547974) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288063580368977934) (lf 1008913530458210348) (lf 1098986069003124804) (lf 1288063580368977934)) (node (lf 12953575607) (lf 6641602571436743295004) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 85221278531592) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 140753998405750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 6124994650483552600078) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 112161125417036) (lf 1153052362329145452) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 8265060166213724373022) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773485231) (lf 1098963531162615828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479126669) (lf 95668451541038) (lf 1153029266813255702) (lf 112710479126669)) (node (lf 93091568025198314593337380) (lf 783713206245113886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 8265042160611307880494) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 1071947981182058534) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295670933) (lf 954848888547205148) (lf 1153022670817132582) (lf 14295670933)) (node (lf 417835) (lf 1116998270368809024) (lf 417835) (lf 417835)) (node (lf 630813) (lf 7822338331533634011208) (lf 630813) (lf 630813)) (node (lf 1153060609606975724) (lf 1062963871671484496) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1286289) (lf 1008901984982138926) (lf 1153049061109858372) (lf 1286289)) (node (lf 12953559225) (lf 783712102304301084) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 140747891343368) (lf 7449944167) (lf 7449944167)) (node (lf 3424531) (lf 747672309632122888) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 155655) (lf 3227943) (lf 1107960283043250184) (lf 155655)) (node (lf 10773348923200854310916) (lf 864791194952532022) (lf 1071984262045827142) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 7896071240443822080028) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016103) (lf 1130534357749841932) (lf 16712016103) (lf 16712016103))) (node (node (lf 145140366778372) (lf 3309923) (lf 936826793187917838) (lf 145140366778372)) (node (lf 1062952877763674276) (lf 1008922875703066708) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 936861435992506508) (lf 8264952087519248678956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16443662547) (lf 1062934734277804054) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911371) (lf 13087408206) (lf 1153056754604359702) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 954857688666898476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1540295949653041174) (lf 8265060178308352278580) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 9372063017957968363702) (lf 1098979474550980664) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282159239) (lf 819744752982736926) (lf 1153055656166457382) (lf 12282159239)) (node (lf 8389140541) (lf 123154966773838) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 9371954907919625748556) (lf 827427) (lf 827427)) (node (lf 9445881521099733975230) (lf 17181925464) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597587) (lf 3277113) (lf 1153052355618258952) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 954868679756505152) (lf 8707908152260916215888) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 9371864809538799108124) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1044920335231418382) (lf 1941613) (lf 1941613))) (node (node (lf 1646729) (lf 3277175) (lf 738671707447132180) (lf 1646729)) (node (lf 855780147877691534) (lf 1117015860944044099) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436465229) (lf 7822338316140471222316) (lf 5436465229) (lf 5436465229)) (node (lf 112434676557187076642734132) (lf 90170356072484) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14026940557) (lf 138551552508028) (lf 9076680879959936892964) (lf 14026940557)) (node (lf 1515577) (lf 1135002773273673774) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 8265060179407863906358) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164280) (lf 1071964473856475204) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1515657) (lf 900814494413422636) (lf 1062950674377670712) (lf 1515657)) (node (lf 9298023808193998979228) (lf 1135043455203901560) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925315) (lf 698134917183275016) (lf 1925315) (lf 1925315)) (node (lf 1157564759124213952) (lf 1130538762238869612) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 1044912086343794700) (lf 13221568645)) (node (lf 12416491657) (lf 109964249645128) (lf 1108015258624950360) (lf 12416491657)) (node (lf 57729796874249) (lf 7379472335485979164702) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 882790749048438804) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887797121270128132100) (lf 3473791) (lf 6789140491931134230550) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 819740903752515612) (lf 12148170899) (lf 12148170899)) (node (lf 123159329702032) (lf 7379517380278345973806) (lf 123159329702032) (lf 123159329702032)) (node (lf 134705544077493) (lf 882796796832153638) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182981046450943836164) (lf 819744752848519196) (lf 1153035864822644772) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 954863186225037366) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 1008911876090347584) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 130852286480454) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546511) (lf 1144008874291871788) (lf 8560226106682844512324) (lf 10671546511)) (node (lf 12819292319) (lf 7527046286976412385308) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 85221278679048) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 666607517547266056) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 9076473702282449567758) (lf 2617434119)) (node (lf 11745452171) (lf 963882476215304259) (lf 9076897093423981297774) (lf 11745452171)) (node (lf 1053954476615417994) (lf 9150539910550412492830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 140754333892628) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112711552835717) (lf 98965710725172) (lf 140747555258390) (lf 112711552835717)) (node (lf 101716973625493) (lf 900806796556959774) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486509076) (lf 963865983540903982) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905775538391) (lf 1107976778201088038) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 117110136283269) (lf 963877533110681628) (lf 1153029267886997542) (lf 117110136283269)) (node (lf 1548459) (lf 109960827093064) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 1008916274136858696) (lf 15101321375) (lf 15101321375)) (node (lf 1139548161054703804) (lf 1098992668690514000) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15101075613) (lf 1135002771931029550) (lf 1153052359644790852) (lf 15101075613)) (node (lf 1597507) (lf 9297942725255005323292) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 698140415009931276) (lf 7449927751) (lf 7449927751)) (node (lf 3162391) (lf 7231952413996934955016) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 8707800026287440527368) (lf 1138821)) (node (lf 15369347237) (lf 963877534855512118) (lf 1108015258624950342) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 9371810766343270563868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 1130538755796418572) (lf 15638241481) (lf 15638241481))) (node (node (lf 1122439) (lf 3260777) (lf 140747018387470) (lf 1122439)) (node (lf 1062952877763625100) (lf 1117009268907638868) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806791) (lf 7527091331768779194412) (lf 61028331806791) (lf 61028331806791)) (node (lf 16309182643) (lf 1130537656955863062) (lf 16309182643) (lf 16309182643))) (node (node (lf 783705509597364358) (lf 117658684096598) (lf 1153012775078117412) (lf 783705509597364358)) (node (lf 135802102669479) (lf 1135001673762045996) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830145746) (lf 8265105214304626065460) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372058511608756486326) (lf 140749837656120) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488007) (lf 954870333990141982) (lf 8707746009480191049784) (lf 100615985488007)) (node (lf 4094009373) (lf 963886878154211412) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 1144037459110920270) (lf 942187) (lf 942187)) (node (lf 141304359002337) (lf 1130534363923857512) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1153003977374351372) (lf 1409359877)) (node (lf 12282290311) (lf 1008911880586788928) (lf 8781713142954398154832) (lf 12282290311)) (node (lf 44535120453641) (lf 8265096193911231774748) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501005) (lf 1130534357884059662) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 3424633) (lf 7674728321559367811092) (lf 9597722763)) (node (lf 1071961176664227982) (lf 1144037459110920259) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 963864884029276204) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576213) (lf 1062939682415673380) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 734173611149213724) (lf 1044925280483328036) (lf 1543675923)) (node (lf 66524816023605) (lf 918833289694380084) (lf 66524816023605) (lf 66524816023605)) (node (lf 103972048137830297584173128) (lf 9371909859828724056118) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 141303956300021) (lf 1107993270875504708) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1269907) (lf 94568939372588) (lf 9076861034940148318264) (lf 1269907)) (node (lf 4362592287) (lf 6420178592157042720796) (lf 4362592287) (lf 4362592287)) (node (lf 1597603) (lf 738675560167014408) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 1130537662861443182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 8707800028486463782924) (lf 11074183301)) (node (lf 101166211170440) (lf 963880284506996808) (lf 1108019656671527000) (lf 101166211170440)) (node (lf 114912455598217) (lf 9297933719155262193694) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413527748780) (lf 936833944576983060) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95117487743115) (lf 85771571191836) (lf 738672808166719510) (lf 95117487743115)) (node (lf 16308920467) (lf 85771571281948) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 9150404811357684154414) (lf 14295916691) (lf 14295916691)) (node (lf 9150688575524852891828) (lf 936839992360697894) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295408787) (lf 864776894858919964) (lf 1098968476817227812) (lf 14295408787)) (node (lf 136902151184565) (lf 1135007171320184886) (lf 136902151184565) (lf 136902151184565)) (node (lf 794709) (lf 9298113881832055013440) (lf 794709) (lf 794709)) (node (lf 2089211) (lf 135250333057094) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140077751713934) (lf 878307492130979886) (lf 9076734940747651481668) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 8264916049926136627228) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 1062934733338279944) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 675614716802023432) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 7231862345302922264590) (lf 10134560903)) (node (lf 3020251173) (lf 1117004870861127756) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162573) (lf 6641611587432091074604) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976937) (lf 1130494776001740822) (lf 7449976937) (lf 7449976937))) (node (node (lf 7527046280383705464964) (lf 105564056191040) (lf 1153035863883120662) (lf 7527046280383705464964)) (node (lf 6936804533563976614036) (lf 963857191340261406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154714497220) (lf 9150593962542034059310) (lf 134154714497220) (lf 134154714497220)) (node (lf 140204444672183) (lf 882806692436803640) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836371475) (lf 1116982328255512604) (lf 936839987864404006) (lf 47830836371475)) (node (lf 1564843) (lf 1117002668415320136) (lf 1564843) (lf 1564843)) (node (lf 1144037465621446814) (lf 9298122893429356281928) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 210015244697662) (lf 140751448268880) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 15101075601) (lf 864790095440904244) (lf 1044949469739221062) (lf 15101075601)) (node (lf 1663171) (lf 9297969746852769595420) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1130494775330652172) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 882780298453483528) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1062924286098604040) (lf 1138823)) (node (lf 99517413499013) (lf 1116992774085738550) (lf 140753863868486) (lf 99517413499013)) (node (lf 98531217821735768226848834) (lf 9150485866255372320796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 698140415144149006) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731907717) (lf 3285391) (lf 1153035863346249742) (lf 9731907717)) (node (lf 7449468967) (lf 1144030866671910996) (lf 7449468967) (lf 7449468967)) (node (lf 1504262754050629702) (lf 7379562415175108132908) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 68727329415253) (lf 140754333909014) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79724190736521) (lf 123156242235488) (lf 828752497295687716) (lf 79724190736521)) (node (lf 135802505322663) (lf 864786795630952494) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830145686) (lf 9372080995515052818484) (lf 135254830145686) (lf 135254830145686)) (node (lf 66528440295513) (lf 936856485035114564) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10134659209) (lf 1008893184392585246) (lf 101160975908920) (lf 10134659209)) (node (lf 12953559197) (lf 1144030863249358932) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 9371954912317672259668) (lf 1990885) (lf 1990885)) (node (lf 141304358772929) (lf 1130538761970434152) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 1153012773467504652) (lf 2483134469)) (node (lf 127005875364007) (lf 1135012670153392192) (lf 1153052360450097232) (lf 127005875364007)) (node (lf 48933703852101) (lf 9298122869240100470812) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127639757) (lf 698140415546802196) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 3187075) (lf 81369766608916) (lf 13624500363)) (node (lf 532527) (lf 1144050657881211000) (lf 532527) (lf 532527)) (node (lf 12396644407632502292552) (lf 9298113870836938735660) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104933028053) (lf 1098968479434702884) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 774704902311346204) (lf 1107975676206039076) (lf 14161191059)) (node (lf 1405189058732695604) (lf 1008905282241953844) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12691900407449987498056) (lf 900825483825446976) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956299961) (lf 114359611818054) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1279055281468375052) (lf 963864889196724268) (lf 936856480001867844) (lf 1279055281468375052)) (node (lf 8523341879) (lf 7822131141761518780444) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 828747552714588168) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 140754334629998) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1153051256375050252) (lf 1105927)) (node (lf 127555698213000) (lf 1117002671837872200) (lf 9076861061328427384936) (lf 127555698213000)) (node (lf 114362699776136) (lf 9150395795362336374814) (lf 114362699776136) (lf 114362699776136)) (node (lf 8523735087) (lf 1130531059751780372) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835723) (lf 107212988088350) (lf 747680006213517334) (lf 112711552835723)) (node (lf 31339638464533) (lf 1116978479159509020) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 7822284274044454305838) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511255) (lf 1044926383417786406) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147990677) (lf 918841536836894748) (lf 9076861023945032040484) (lf 12147990677)) (node (lf 1581241) (lf 105562780581952) (lf 1581241) (lf 1581241)) (node (lf 696397) (lf 9298167925027583557696) (lf 696397) (lf 696397)) (node (lf 1711436585663037500) (lf 114359611883600) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1302673) (lf 918829992434565166) (lf 1071964470836396100) (lf 1302673)) (node (lf 1441187619047702584) (lf 6641611578635998052380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 1098963530357309448) (lf 16443547845) (lf 16443547845)) (node (lf 3162383) (lf 7674584199774221926408) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3342681) (lf 8560027918612425900046) (lf 11208417415)) (node (lf 7315234829) (lf 116561319460942) (lf 7315234829) (lf 7315234829)) (node (lf 130305886871749) (lf 783720898397323308) (lf 130305886871749) (lf 130305886871749)) (node (lf 909393) (lf 1130511268676403222) (lf 909393) (lf 909393))) (node (node (lf 1171471) (lf 109962102702152) (lf 140747555405846) (lf 1171471)) (node (lf 9002857884217955877012) (lf 1144001176435408926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154714382484) (lf 7896026217641687826484) (lf 134154714382484) (lf 134154714382484)) (node (lf 140204310421719) (lf 936849887965347896) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777031044682629126) (lf 1134992876326379548) (lf 1062940778773020710) (lf 10256777031044682629126)) (node (lf 1466523) (lf 954875280852942924) (lf 1466523) (lf 1466523)) (node (lf 141302345490641) (lf 9372062992111659581512) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358953183) (lf 129752774836312) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 352291) (lf 918841538447507508) (lf 1107999865461932102) (lf 352291)) (node (lf 97926090784102505085681668) (lf 8264961085922410414108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 936833944040112140) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 9002893888271801679880) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 1044909887320539144) (lf 90117)) (node (lf 1351717) (lf 1116991674574110772) (lf 134148203937862) (lf 1351717)) (node (lf 125907840344261) (lf 7527136358968959959068) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032777) (lf 1062934733606715404) (lf 8121032777) (lf 8121032777))) (node (node (lf 1188989884648439812) (lf 3539297) (lf 828740402667782158) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 138551552344142) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 7527082324569524437036) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 137998776336406) (lf 1990771) (lf 1990771))) (node (node (lf 96216999387275) (lf 112163273441356) (lf 1153052356557783062) (lf 96216999387275)) (node (lf 65424767508503) (lf 900814493138354220) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 9150485879449511854132) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 1130533261190987832) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10671546503) (lf 774708756708950046) (lf 1153051258119880742) (lf 10671546503)) (node (lf 4362575925) (lf 1144026465202847820) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 8265105227498765598796) (lf 843877) (lf 843877)) (node (lf 140204310257855) (lf 135250333057112) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335435) (lf 3522871) (lf 1153049057083326472) (lf 1335435)) (node (lf 10847144912193109418018) (lf 918839888039215168) (lf 1098992666073038928) (lf 10847144912193109418018)) (node (lf 1646665) (lf 8265060165114212745244) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 85221681184782) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187977) (lf 3277173) (lf 9076861011850404134926) (lf 1187977)) (node (lf 131403384971431) (lf 1117010368419266646) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 900814488709169196) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389300) (lf 1130511269615927332) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14026940559) (lf 136352529252472) (lf 882795692824231972) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 963865987433283630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 9150485880549023481910) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305946681) (lf 1130531062973005892) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220745) (lf 810742501865848876) (lf 8707800052675719594040) (lf 1220745)) (node (lf 12684992669) (lf 1117015862554853472) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 9298276029010826690656) (lf 1892547) (lf 1892547)) (node (lf 1157564759124410592) (lf 1099008061853302892) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 882782498684698636) (lf 9463472261)) (node (lf 12416508041) (lf 918844280247222307) (lf 1108013059601662040) (lf 12416508041)) (node (lf 57729259970569) (lf 9372080982320913285148) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 1130494775867523092) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42333143932933) (lf 3383707) (lf 9076861015148939018260) (lf 42333143932933)) (node (lf 3691405331) (lf 774704907478728732) (lf 3691405331) (lf 3691405331)) (node (lf 123159329734856) (lf 9298276000423524368428) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461525) (lf 140754334023716) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 810737553593761820) (lf 8781587017975575740452) (lf 1220629)) (node (lf 12953526455) (lf 900819990696493110) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 7822338327135587500096) (lf 1826971) (lf 1826971)) (node (lf 141303956185273) (lf 138004279394374) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 157232243326990) (lf 1116987276527599660) (lf 1107993268392083524) (lf 157232243326990)) (node (lf 12953575599) (lf 6715389547731715719196) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 137997836664840) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 140754334695542) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3539279) (lf 675618014128947214) (lf 1543626759)) (node (lf 11745468587) (lf 112163272900684) (lf 9076897092324469669996) (lf 11745468587)) (node (lf 15772262603) (lf 963857187447881758) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 1130537656821645332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552868493) (lf 95667175841838) (lf 936831191234428950) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 810734804009386014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 9371846805035894243374) (lf 64327403610133) (lf 64327403610133)) (node (lf 113039213253971786519593014) (lf 1130534359494672422) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 99516339626117) (lf 954870333855924252) (lf 882796791127900198) (lf 99516339626117)) (node (lf 1414164371881738282) (lf 1135012668878323776) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1024029) (lf 7896125307828606435400) (lf 1024029) (lf 1024029)) (node (lf 9445872513900345131196) (lf 1130533262801600592) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1581213) (lf 1008901980485607470) (lf 9003074065242245660740) (lf 1581213)) (node (lf 17248559293) (lf 7822203199355556839452) (lf 17248559293) (lf 17248559293)) (node (lf 7986815079) (lf 140754333794312) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 7674593206973476683784) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 140746615734280) (lf 155659)) (node (lf 10773348927598900822020) (lf 900819991971561526) (lf 1108013059601662022) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 8265006121918684200988) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257865) (lf 1098963530625744908) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731907719) (lf 3342691) (lf 78071231725582) (lf 9731907719)) (node (lf 1062944631225090188) (lf 1008922871206674499) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963875027697804) (lf 9150395803058917769260) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443662515) (lf 1130533258909286422) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 116559172468820) (lf 747687702794911780) (lf 96217938911367)) (node (lf 93696104730988573316399126) (lf 963864887921655852) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1540295949585793046) (lf 1116991671688085556) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 9372063017957968232630) (lf 1130537659237564472) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14429642887) (lf 864780749256523806) (lf 882806686732550200) (lf 14429642887)) (node (lf 4094074925) (lf 136349106503758) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 1008923970718318670) (lf 942183) (lf 942183)) (node (lf 9445881521099197104318) (lf 1062977065811017832) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 1153055654153191432) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 954870336271843392) (lf 8781695128555888640080) (lf 12282355879)) (node (lf 40136939708425) (lf 954848888547295260) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501035) (lf 1130531059349127182) (lf 8389501035) (lf 8389501035))) (node (node (lf 1138699) (lf 3309943) (lf 7674584206371291693076) (lf 1138699)) (node (lf 1071961176664260774) (lf 1135030262339436640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412361) (lf 8265060173910305767468) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028083) (lf 137999715860516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14026940553) (lf 139648916652158) (lf 1153029267752779812) (lf 14026940553)) (node (lf 35737953558581) (lf 1144009972528431150) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769429) (lf 9371864823832450269238) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466033208) (lf 1130534361507938372) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 101165137297544) (lf 900827139401121836) (lf 1071957873766629432) (lf 101165137297544)) (node (lf 1564735) (lf 1144050654458658936) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 698136016694919176) (lf 1925283) (lf 1925283)) (node (lf 1157564758855778496) (lf 140753327317100) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 140746884169740) (lf 10000375941)) (node (lf 15637880997) (lf 954873077803057187) (lf 140753326932056) (lf 15637880997)) (node (lf 57730333745161) (lf 7822194193255813709854) (lf 57730333745161) (lf 57730333745161)) (node (lf 1067481769849749676) (lf 1130511268542185492) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887797121271134789642) (lf 3506559) (lf 7231862349700968775702) (lf 9887797121271134789642)) (node (lf 16308936883) (lf 864776900026302492) (lf 16308936883) (lf 16308936883)) (node (lf 1008921229187940496) (lf 819750794927980590) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9298276040563618513108) (lf 1130511269750145062) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981059645083369476) (lf 819740898585133084) (lf 1044925280483475492) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 963870385479794742) (lf 16711622839) (lf 16711622839)) (node (lf 2056395) (lf 7896161332227578953792) (lf 2056395) (lf 2056395)) (node (lf 1153058410315186360) (lf 138004682096710) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14966579351) (lf 1144008871808360492) (lf 8707800059272789360708) (lf 14966579351)) (node (lf 17114325175) (lf 774704903049543708) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 137997836812296) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 1153002877594271752) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 1153003977508569102) (lf 4764917767)) (node (lf 15772016811) (lf 1008918477656555596) (lf 1153055660998295662) (lf 15772016811)) (node (lf 1679437) (lf 9150548917749667250206) (lf 1679437) (lf 1679437)) (node (lf 139654017663150) (lf 738675561106538518) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 112711552966797) (lf 100066498052150) (lf 936831191771381782) (lf 112711552966797)) (node (lf 134702591025317) (lf 918821195066474526) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1008901980485697582) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775538359) (lf 1130538757541249062) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7822230220957683957892) (lf 1008895937198424092) (lf 936839987327451174) (lf 7822230220957683957892)) (node (lf 1548443) (lf 954873081829687368) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1117002666804363336) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 1130537660848177232) (lf 2089087) (lf 2089087))) (node (node (lf 1581201) (lf 1144009973803499566) (lf 1153055658179723332) (lf 1581201)) (node (lf 565315) (lf 7084360458003596869660) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 738675560435449868) (lf 7449927719) (lf 7449927719)) (node (lf 3277079) (lf 828737102924939272) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 8781587002582412951560) (lf 1204357)) (node (lf 12148056197) (lf 1008906383028650038) (lf 140753326932038) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 7527172387765978988572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016073) (lf 140747891376140) (lf 16712016073) (lf 16712016073))) (node (node (lf 13490004103) (lf 3309929) (lf 936826793724870670) (lf 13490004103)) (node (lf 1433647) (lf 1135023662652096579) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 7822239236948668891180) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224480056519836713138) (lf 1107970730551590934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206245908618) (lf 117657408553027) (lf 7231952429390097743908) (lf 783713206245908618)) (node (lf 135802102669463) (lf 1144008873016803372) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060220809366) (lf 9150593965840568942644) (lf 122060220809366) (lf 122060220809366)) (node (lf 2039929) (lf 140754334187576) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 963859941058854942) (lf 8781532985775163473976) (lf 118209782210711)) (node (lf 8389107757) (lf 1008922874427998292) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 9371909876321398472788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002305) (lf 1099005862830047336) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 738667309400621068) (lf 2483101701)) (node (lf 15503646887) (lf 1008911876090257472) (lf 9003074071839315427408) (lf 15503646887)) (node (lf 57730333745223) (lf 9298113862040845713436) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389500973) (lf 1098963530759962638) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 3449251) (lf 882786896731209748) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1144037463741677664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448841) (lf 1008900880974069804) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 1130533259848810532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1234013787166769171) (lf 711654507528044572) (lf 1062939679261245476) (lf 1234013787166769171)) (node (lf 1405158271937331252) (lf 98965710815284) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12691792317210438565960) (lf 9150593966940080570422) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775554793) (lf 1130538759554515012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269899) (lf 107213927071788) (lf 1153051259327840312) (lf 1269899)) (node (lf 8523358271) (lf 6641539521041959993372) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 1130493675550572552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 1108016360619688046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 1062926485121859596) (lf 13221666949)) (node (lf 127555698213028) (lf 1008916274136809539) (lf 140753863868504) (lf 127555698213028)) (node (lf 128106595131529) (lf 7379481342685233922078) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 85222083985428) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 107212853870620) (lf 8560027923010472411158) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 954848892573876252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 9371765740242601426990) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 1130517866820010022) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117108525670547) (lf 900805692213452828) (lf 1107975676206186532) (lf 117108525670547)) (node (lf 1515701) (lf 1144014370574942262) (lf 1515701) (lf 1515701)) (node (lf 794701) (lf 8265105220901695832128) (lf 794701) (lf 794701)) (node (lf 2056435) (lf 138005219033158) (lf 2056435) (lf 2056435))) (node (node (lf 1302685) (lf 900815587817930787) (lf 1153035866970128452) (lf 1302685)) (node (lf 9371810785588483047582) (lf 9150359765465805717532) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443613413) (lf 1130533257969762312) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 1153003977105915912) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 738668408912248846) (lf 11208302727)) (node (lf 7315234859) (lf 1135019267223158860) (lf 7315234859) (lf 7315234859)) (node (lf 59928551661581) (lf 6715398563727063498796) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976913) (lf 828747553654112278) (lf 7449976913) (lf 7449976913))) (node (node (lf 7527046286980976582794) (lf 105562780491840) (lf 1044917583902081046) (lf 7527046286980976582794)) (node (lf 9002857885867424759972) (lf 1008893187614048286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112082825364) (lf 9298167915131978907694) (lf 117112082825364) (lf 117112082825364)) (node (lf 136905775440087) (lf 1130511270958104632) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 30238650327047) (lf 1116978477548462108) (lf 8707800042780114944038) (lf 30238650327047)) (node (lf 1564827) (lf 1135017066924834888) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 9371909869724328706120) (lf 1843297) (lf 1843297)) (node (lf 210015244632126) (lf 140754334384208) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1008911880251736208) (lf 900818886352863267) (lf 1062963868517138502) (lf 1008911880251736208)) (node (lf 1728707) (lf 7084369465202851627036) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 828747552983023628) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 7674728314962298044424) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1071931485487562760) (lf 1204359)) (node (lf 125906229502117) (lf 1116999922186387510) (lf 140753998102598) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 9298059818845317169180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545496281130) (lf 738675560569667598) (lf 1630363545496281130) (lf 1630363545496281130))) (node (node (lf 110510650499205) (lf 3375473) (lf 1044913185855569934) (lf 110510650499205)) (node (lf 7449468943) (lf 1008923975214694486) (lf 7449468943) (lf 7449468943)) (node (lf 1504246261309030414) (lf 864785691690139692) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 68727597867093) (lf 747687708499165220) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956877) (lf 123154966773827) (lf 9076626836764408348708) (lf 9731956877)) (node (lf 135801968320663) (lf 900815592649981998) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 7822284278442500816950) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295481) (lf 1130517868833275972) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416376981) (lf 1116999920575774750) (lf 1062950674377523256) (lf 12416376981)) (node (lf 16980123837) (lf 1008923973939626070) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 9372062998708729348180) (lf 1876163) (lf 1876163)) (node (lf 141304224751841) (lf 140753058881640) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 828739303156154380) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1135012667535679552) (lf 1153055658985029712) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 9150593952646429409308) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 1130485979774369812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 140747421040660) (lf 7453250302387237781643)) (node (lf 532525) (lf 1144052854756982908) (lf 532525) (lf 532525)) (node (lf 123709085556937) (lf 8265105209906579554348) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104933028021) (lf 1130537657895387172) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 140748494782500) (lf 12013723795)) (node (lf 106115288719541) (lf 1116991673299042356) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900407449987481672) (lf 7822320312737077985344) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905775456441) (lf 138002668585030) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312397) (lf 963864884029186092) (lf 107758045675588) (lf 10537312397)) (node (lf 4228243487) (lf 8264852999531353325596) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 1130504670667014152) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 1108019659154571380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1153055654421626892) (lf 1006706695)) (node (lf 127555698196616) (lf 1135017070347386952) (lf 1153052362060709992) (lf 127555698196616)) (node (lf 1044949476249731208) (lf 7379562407478526738462) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449731119) (lf 1062934734143586324) (lf 7449731119) (lf 7449731119))) (node (node (lf 95117487743109) (lf 94568939913260) (lf 8781397859094644441110) (lf 95117487743109)) (node (lf 64325255864357) (lf 1134992877669023772) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 8265006131814288850990) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 1130531060959739942) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295474325) (lf 85767142006812) (lf 1153051257985663012) (lf 14295474325)) (node (lf 16711688377) (lf 954868683783176256) (lf 16711688377) (lf 16711688377)) (node (lf 1024085) (lf 9371954901322555981888) (lf 1024085) (lf 1024085)) (node (lf 141304224719085) (lf 138002668650576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1581215) (lf 918841538044854318) (lf 1098986069003272260) (lf 1581215)) (node (lf 12953575609) (lf 7084333436405832597532) (lf 12953575609) (lf 12953575609)) (node (lf 16443547813) (lf 1130537656016338952) (lf 16443547813) (lf 16443547813)) (node (lf 3211535) (lf 738665111585325064) (lf 3211535) (lf 3211535)))) (node (node (node (lf 747680011046158471) (lf 3318163) (lf 8781388847497343172622) (lf 747680011046158471)) (node (lf 59926403915789) (lf 123151745400899) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 7822203208151649861676) (lf 112713566560397) (lf 112713566560397)) (node (lf 893033) (lf 85222218055702) (lf 893033) (lf 893033))) (node (node (lf 43432789794827) (lf 109960827043907) (lf 9076843001849941131286) (lf 43432789794827)) (node (lf 9002857885867424645268) (lf 783720902826508332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8264961099116549947444) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 1130517868027969592) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256777044238822162438) (lf 1135014318951071772) (lf 1098969576328855590) (lf 10256777044238822162438)) (node (lf 2056371) (lf 963882480107700300) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 1008918473160114252) (lf 15101321425) (lf 15101321425)) (node (lf 141304358953151) (lf 138004547862616) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351843) (lf 954862087988478004) (lf 140751447654470) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 9150404801462079504412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 85221547114508) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 9076680864566774104072) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 1062924286098456584) (lf 155653)) (node (lf 10773132750418740527108) (lf 1135006073083625524) (lf 135247849783366) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 864776895597117468) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282196222757368004680) (lf 1130533258238197772) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1188989884648439812) (lf 3162467) (lf 1153022669206519822) (lf 1188989884648439812)) (node (lf 130304812884109) (lf 963886874261880899) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 810742496161595436) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 1044920335768289302) (lf 7986913395) (lf 7986913395))) (node (node (lf 96216999387271) (lf 10939924558) (lf 9076897045045469675542) (lf 96216999387271)) (node (lf 65424633159703) (lf 918828891647868972) (lf 65424633159703) (lf 65424633159703)) (node (lf 1540295949653041222) (lf 9298059832039456702516) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 135805189939383) (lf 1071957876786708536) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282224791) (lf 878296495940796446) (lf 1153052357631524902) (lf 12282224791)) (node (lf 4362575917) (lf 116557896908878) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 9150593979034708475980) (lf 942181) (lf 942181)) (node (lf 9445881521099734106334) (lf 138005219033176) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597579) (lf 3178809) (lf 9076861008551869251592) (lf 1597579)) (node (lf 10847144907794593103878) (lf 918841539252813888) (lf 1107999865461997648) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 9150503880653881835548) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 936833944174329870) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490069641) (lf 3162487) (lf 1153052356020912142) (lf 13490069641)) (node (lf 131403384971407) (lf 1135024762163740739) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523156041) (lf 7822320301741961707564) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676557187077582258228) (lf 90170355925028) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9731940489) (lf 138549405024380) (lf 8781532974780047196196) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 1008901983707070510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 9371846809433940754486) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 1062957274601717828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1515669) (lf 819749701120606252) (lf 9002947957855609290808) (lf 1515669)) (node (lf 16980091053) (lf 1135030261064368224) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 9372063005305799114848) (lf 1892515) (lf 1892515)) (node (lf 1157564759124410560) (lf 1130537662727225452) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1153029266142167052) (lf 10000343173)) (node (lf 15637880999) (lf 918844288233209928) (lf 140753058463832) (lf 15637880999)) (node (lf 57730333810761) (lf 6420241643651337650206) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127393965) (lf 828747553519894548) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217805837) (lf 3408255) (lf 1153055654958497812) (lf 42334217805837)) (node (lf 7717969971) (lf 783712106733486108) (lf 7717969971) (lf 7717969971)) (node (lf 114912656949392) (lf 7822230230848925761582) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664461493) (lf 828753601303609382) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190509587) (lf 810733699330375708) (lf 9002947946860493013028) (lf 46731190509587)) (node (lf 12953526455) (lf 918834389206007862) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 8265060184905422045248) (lf 1728715) (lf 1728715)) (node (lf 1153058410315284712) (lf 129752774836294) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 157234323775510) (lf 1135001675037114412) (lf 140750642266180) (lf 157234323775510)) (node (lf 17114341567) (lf 7084324429206577840156) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 936833943771676680) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 1152998479547695112) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 675618015336906766) (lf 2617368583)) (node (lf 11611234443) (lf 954875276826345539) (lf 1153055660864077932) (lf 11611234443)) (node (lf 13758980235) (lf 7896161313535881281566) (lf 13758980235) (lf 13758980235)) (node (lf 139654017663206) (lf 1130538756333289492) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 95118293049477) (lf 107214061830190) (lf 1044917583901933590) (lf 95118293049477)) (node (lf 99517816152213) (lf 819742003264143390) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433477) (lf 918829986730311726) (lf 7852433477) (lf 7852433477)) (node (lf 113038991888536552793096246) (lf 1098969578946330662) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 117108525670533) (lf 963859940924637212) (lf 7674728331454972461094) (lf 117108525670533)) (node (lf 1564861) (lf 1144019868133081152) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 9150503904843137646664) (lf 15101321431) (lf 15101321431)) (node (lf 1153060609606975676) (lf 1071971070926241872) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1843357) (lf 1116988376039227438) (lf 9076861041537218084932) (lf 1843357)) (node (lf 17248559289) (lf 8264925057125391384604) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 698136016963354636) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 747672310840082440) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 936823495189987336) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 900827140072210486) (lf 140753058463814) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 9150449837458353291292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835899593) (lf 1130537656284774412) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731907719) (lf 3178857) (lf 1044913185855422478) (lf 9731907719)) (node (lf 1062952877763674252) (lf 1008922877850550356) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062962225558880396) (lf 9297969755648862617644) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880275) (lf 1071941933532561430) (lf 16577880275) (lf 16577880275))) (node (node (lf 6420178585566483398790) (lf 116557896908867) (lf 7674593222366639472676) (lf 6420178585566483398790)) (node (lf 101717107957927) (lf 1008900884195442732) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 8265096207105371308084) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 1107986673805738040) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 900827138461597726) (lf 7674728341350577111096) (lf 14429905047)) (node (lf 4094074909) (lf 138548129792078) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 1117015860944044110) (lf 843843) (lf 843843)) (node (lf 9408965512754617893054) (lf 1130533264412213352) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3391803) (lf 6051171644292049518604) (lf 1089541)) (node (lf 11745419399) (lf 963875884313002048) (lf 9003056057440805912656) (lf 11745419399)) (node (lf 48933703852103) (lf 1008892084881047580) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792478765) (lf 1062934733740933134) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1006739467) (lf 3342711) (lf 738671708655091732) (lf 1006739467)) (node (lf 1071952929991475342) (lf 1135030259721961539) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436465225) (lf 9150503889449974857772) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320661) (lf 1044925283906158628) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936828446616682632) (lf 139647641436227) (lf 936838887815823396) (lf 936828446616682632)) (node (lf 66524279136309) (lf 819754097892048948) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 9150539923744552026166) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543862660726840) (lf 1098986071620747332) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1286299) (lf 918828892922937388) (lf 140749837107256) (lf 1286299)) (node (lf 4362592311) (lf 1144052853481914492) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 698139315229851656) (lf 1990851) (lf 1990851)) (node (lf 1157563659344150720) (lf 140754334613612) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 936825694213242892) (lf 11074117765)) (node (lf 15637717129) (lf 954873085252239432) (lf 1108016358136594520) (lf 15637717129)) (node (lf 99135754527527676485877828) (lf 7895981169550786134046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1135037413930401964) (lf 85222083837972) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81000834017453136196747268) (lf 3539327) (lf 738672806958759958) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 900805697045331996) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 7896026214343152943150) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513076) (lf 91269867552806) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 878301993364799516) (lf 1062939679261392932) (lf 10537312403)) (node (lf 12953526453) (lf 1008906381753581622) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 8265096213702441074752) (lf 1663131) (lf 1663131)) (node (lf 1153058410180968632) (lf 134150821412934) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12819095695) (lf 819750800632234030) (lf 8781587035567761784900) (lf 12819095695)) (node (lf 12819226783) (lf 7822194192156302082076) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 1044920334828765192) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 6124994647185017716744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 6125057700878335901710) (lf 4765048839)) (node (lf 15771984011) (lf 1008918473160097859) (lf 1153056760509939822) (lf 15771984011)) (node (lf 59928820162629) (lf 9150593953745941037086) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017630382) (lf 1130493676490096662) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6346382602072256233604) (lf 100065222352950) (lf 8560226081394077073430) (lf 6346382602072256233604)) (node (lf 134702591025301) (lf 86871082909726) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 8265096203806836424750) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672231) (lf 140748629696550) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1237015) (lf 1008892084880957468) (lf 91265371258918) (lf 1237015)) (node (lf 2056381) (lf 963880281084444744) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 7896161336625625464904) (lf 14967038111) (lf 14967038111)) (node (lf 210015244697710) (lf 1107999867945271376) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1843345) (lf 1144021519413788718) (lf 1153056757691367492) (lf 1843345)) (node (lf 581699) (lf 7527082315773431414812) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1130493675819008012) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 828737104132898824) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1153035862943596552) (lf 1335429)) (node (lf 15369412773) (lf 1008906378532118582) (lf 140753461166150) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 900805692616146972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020816129425608) (lf 140754333827084) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490004103) (lf 3342697) (lf 8560226076996030562318) (lf 13490004103)) (node (lf 3154468903) (lf 1135023667417153620) (lf 3154468903) (lf 3154468903)) (node (lf 61028331806735) (lf 8264961094718503436332) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 1130538756467507222) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908614) (lf 117660831580246) (lf 828752496087728164) (lf 783713206245908614)) (node (lf 135801968418983) (lf 810743600102408238) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 9298167918430513791028) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393833) (lf 107762541969476) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7896026205551422750854) (lf 963877533244899358) (lf 1153029269094957112) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 1117009265485086804) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 9150593983432754987092) (lf 1892581) (lf 1892581)) (node (lf 141304358969569) (lf 1130537662458789992) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 738667310608580620) (lf 4630585349)) (node (lf 15503515783) (lf 1008913531800387648) (lf 9076861048134287851600) (lf 15503515783)) (node (lf 48933166964745) (lf 9371900838335818137628) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 1107970730014720014) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 3506553) (lf 1153029266679037972) (lf 13624254603)) (node (lf 4362461229) (lf 1135043456478969976) (lf 4362461229) (lf 4362461229)) (node (lf 6510223437) (lf 8265096202707324796972) (lf 6510223437) (lf 6510223437)) (node (lf 134706483601589) (lf 1071946881670430756) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659219) (lf 878288799225069596) (lf 1071946878650204196) (lf 10134659219)) (node (lf 1405189058262908980) (lf 954862086713409588) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12691900407449987498068) (lf 9298167919530025418806) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775554745) (lf 140750642962500) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 954857689941966892) (lf 1153052358839484472) (lf 1286173)) (node (lf 4228309039) (lf 7084261378811794538524) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 747682759421771784) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1130538762373087342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 140746884317196) (lf 13221798021)) (node (lf 127554490237064) (lf 1008916280780783688) (lf 140753998102616) (lf 127554490237064)) (node (lf 128107132035209) (lf 8264925058224903012382) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735147) (lf 137998642118676) (lf 8523735147) (lf 8523735147))) (node (node (lf 95118293049483) (lf 89620802043934) (lf 9076536757075279380502) (lf 95118293049483)) (node (lf 1482805) (lf 963856091828633628) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7379562416274619760686) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 91269867700262) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136283283) (lf 900827138327379996) (lf 140748494929956) (lf 117110136283283)) (node (lf 16711622837) (lf 900825488254632000) (lf 16711622837) (lf 16711622837)) (node (lf 1024097) (lf 9150548936441364922432) (lf 1024097) (lf 1024097)) (node (lf 2056427) (lf 17181139014) (lf 2056427) (lf 2056427))) (node (node (lf 10671595665) (lf 900815593925050414) (lf 1044942872669519940) (lf 10671595665)) (node (lf 1581121) (lf 9297933718055750565916) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1071941932593037320) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 7231862342004387381256) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3277145) (lf 7674584203072756809742) (lf 10134610055)) (node (lf 3020201997) (lf 1144026463994478659) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 7379481350381815316524) (lf 114912724082885) (lf 114912724082885)) (node (lf 909421) (lf 1130504671606538262) (lf 909421) (lf 909421))) (node (node (lf 7527046286980775231620) (lf 107215269789760) (lf 1098960780235833366) (lf 7527046286980775231620)) (node (lf 9002857885867424759956) (lf 1116979578671136798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154714497172) (lf 9371954891426951331886) (lf 134154714497172) (lf 134154714497172)) (node (lf 136905775440055) (lf 101165472202808) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832447049751) (lf 1116999920441557020) (lf 8781587019075087368230) (lf 47832447049751)) (node (lf 2056383) (lf 1144024266179592264) (lf 2056383) (lf 2056383)) (node (lf 6510288977) (lf 9150593976835685220424) (lf 6510288977) (lf 6510288977)) (node (lf 1720444884563640382) (lf 127553751547992) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 303139) (lf 900818892459933748) (lf 1071971067906097222) (lf 303139)) (node (lf 1613893) (lf 7527091322972686172188) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 882790748511567884) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 882780299661443080) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1098953083654438920) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1135007172595253302) (lf 1044949469739286608) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 918820091125661724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 747682759824424974) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122437) (lf 3457393) (lf 1107963581578280974) (lf 1122437)) (node (lf 25841409253391) (lf 1008923970718318659) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504262754050629646) (lf 7822284272944942678060) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 68727597867061) (lf 828752501791981604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059469) (lf 123158389719136) (lf 1153022670682914852) (lf 114908697059469)) (node (lf 7010591510958326464662) (lf 918829991159496750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 8265006136212335362102) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440164409) (lf 107762542116932) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1237129) (lf 1134993975838007326) (lf 140749836959800) (lf 1237129)) (node (lf 12685058221) (lf 1117010364996714582) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 9150593984532266614870) (lf 1876131) (lf 1876131)) (node (lf 141304224751809) (lf 140754334580840) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 1153022669072302092) (lf 2483200005)) (node (lf 12416508069) (lf 1135014321366990912) (lf 1153056758496673872) (lf 12416508069)) (node (lf 44535120437257) (lf 9298167905236374257692) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 738675560972320788) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 3416479) (lf 936830092259754004) (lf 1155085)) (node (lf 167130062766124) (lf 1144052852273938499) (lf 167130062766124) (lf 167130062766124)) (node (lf 114912724066449) (lf 9150593961442522431532) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641205973) (lf 1107975678689460260) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 936838888352776228) (lf 14161207443)) (node (lf 12416639157) (lf 1135006071808557108) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 8265042170506912530496) (lf 1827027) (lf 1827027)) (node (lf 141303956283625) (lf 10402594886) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 846763051944411276) (lf 1008900885470511148) (lf 1044942872669372484) (lf 846763051944411276)) (node (lf 8523341871) (lf 9297870667660967264284) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 882790748243132424) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 140753864188020) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 6051198666989325418510) (lf 1543577607)) (node (lf 1400875) (lf 1144024267454660680) (lf 1153055660595642472) (lf 1400875)) (node (lf 127556839309448) (lf 7822284265248361283614) (lf 127556839309448) (lf 127556839309448)) (node (lf 61030076637231) (lf 1130533258775068692) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 112709673787525) (lf 94567664214060) (lf 1153012774138593302) (lf 112709673787525)) (node (lf 64325255864341) (lf 1144000076923781148) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385285) (lf 900815588220796974) (lf 5973385285) (lf 5973385285)) (node (lf 66528440148023) (lf 1062940781927301158) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147925125) (lf 107212853329948) (lf 1153056755543883812) (lf 12147925125)) (node (lf 2039993) (lf 963875883037933632) (lf 2039993) (lf 2039993)) (node (lf 696349) (lf 9372081002112122585152) (lf 696349) (lf 696349)) (node (lf 141304224719037) (lf 1044949473161969744) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1843359) (lf 95668451000366) (lf 1107993268392230980) (lf 1843359)) (node (lf 141300197744825) (lf 7379481341585722294300) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 1107970729612066824) (lf 15369543845) (lf 15369543845)) (node (lf 3244303) (lf 1153011673687425032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3375457) (lf 9002749776382260445198) (lf 1122313)) (node (lf 95119232770189) (lf 123158389325902) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 7895990184446622285868) (lf 130305886871693) (lf 130305886871693)) (node (lf 893009) (lf 137998776188950) (lf 893009) (lf 893009))) (node (node (lf 43433863667727) (lf 109964250185800) (lf 1153049058022850582) (lf 43433863667727)) (node (lf 1499191) (lf 810742500590780460) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 8265006135112823734324) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 138001058037816) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671546515) (lf 1144003926019784732) (lf 1107976775717814310) (lf 10671546515)) (node (lf 1400987) (lf 1008918476381487180) (lf 1400987) (lf 1400987)) (node (lf 17248821471) (lf 8265096220299510841420) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887647) (lf 130852286480472) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368227) (lf 1008905283517022260) (lf 127550328864838) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 9297978754052024352796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 137998105247756) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 1153029265873731592) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 1098953083654291464) (lf 90119)) (node (lf 10773348927599370608674) (lf 1135014320561684532) (lf 17180590150) (lf 10773348927599370608674)) (node (lf 117111478853765) (lf 7822284264148849655836) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 1071941932861472780) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 145140366778374) (lf 3195235) (lf 1153029266276384782) (lf 145140366778374)) (node (lf 846771849111306380) (lf 963886881576763476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062963875027697860) (lf 7822230229749414133804) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577896691) (lf 1130531059885998102) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 9664315459) (lf 1153055655092715542) (lf 96217938927759)) (node (lf 93696104730989123407855654) (lf 94567664304172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1540279456911376406) (lf 9371846808334429126708) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 9372063017957968363734) (lf 1130534360702631992) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14429708439) (lf 810737553727979550) (lf 9076897053841562697766) (lf 14429708439)) (node (lf 4362575901) (lf 117657408553038) (lf 4362575901) (lf 4362575901)) (node (lf 827459) (lf 9298167931624653324364) (lf 827459) (lf 827459)) (node (lf 9445881521099734106302) (lf 17181139032) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3211577) (lf 1153051256106614792) (lf 1335443)) (node (lf 10847144912192639614982) (lf 954868685058244672) (lf 140751447720016) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 9298077833243826683932) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 85221681332238) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490069641) (lf 3252619) (lf 1153003977911222292) (lf 13490069641)) (node (lf 131403384938639) (lf 1117015863829921888) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 918828887218683948) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434528969722038816768052) (lf 137999715713060) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 114908697043081) (lf 138548129792067) (lf 9002893903664964468772) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 1116988374764159022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 7822338321638029361206) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466164312) (lf 1130533261996294212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416360585) (lf 864785697394393132) (lf 1153035866164822072) (lf 12416360585)) (node (lf 16980091037) (lf 1144037460319125600) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 9372081019704308629600) (lf 1990891) (lf 1990891)) (node (lf 9482770506747171569856) (lf 1108015261108060268) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 76971720097804) (lf 11074084997)) (node (lf 15637733513) (lf 109956397858851) (lf 1099008059235991640) (lf 15637733513)) (node (lf 48933703852041) (lf 7084324430306089467934) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135037413930598604) (lf 1130504671472320532) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9887797112474035109892) (lf 3441023) (lf 6125057705276382412822) (lf 9887797112474035109892)) (node (lf 12282405043) (lf 810733704497758236) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734800) (lf 8264952088618760306734) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664330421) (lf 1130504672680280102) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 878300893853155356) (lf 9076734923155465437220) (lf 46732801187861)) (node (lf 1515703) (lf 100065222443062) (lf 1515703) (lf 1515703)) (node (lf 2056403) (lf 9298077853035035983936) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284664) (lf 138004547862598) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 157234323775502) (lf 1135014320024813612) (lf 936856480538820676) (lf 157234323775502)) (node (lf 12819292335) (lf 7379472334386467536924) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 1130517864806744072) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 1152999579059339272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 8781325797102559870990) (lf 4764852231)) (node (lf 15772000427) (lf 954875284275494988) (lf 1153056760375722092) (lf 15772000427)) (node (lf 15772246155) (lf 8265096195010743402526) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 140747891441684) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093893) (lf 98966986424372) (lf 1098960780235685910) (lf 112710479093893)) (node (lf 134702322573461) (lf 864777999537930270) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 8265060175009817395246) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672243) (lf 1130537658029604902) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117110136348821) (lf 963856087936163868) (lf 882796792335859750) (lf 117110136348821)) (node (lf 1548467) (lf 918844284810657864) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 963880277192065096) (lf 17114603743) (lf 17114603743)) (node (lf 1153060609606910140) (lf 1130534362313244752) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12953297041) (lf 1135002774548742190) (lf 1153051260133146692) (lf 12953297041)) (node (lf 1153027620231151800) (lf 9150368772665060474908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 698139315498287116) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 1153012773199069192) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 8560226073697495678984) (lf 1106053)) (node (lf 11611185285) (lf 954870335600754742) (lf 1099008059235991622) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 9298023790048298139676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016101) (lf 1107970729880502284) (lf 16712016101) (lf 16712016101))) (node (node (lf 110510650499207) (lf 3211625) (lf 1107963581578133518) (lf 110510650499207)) (node (lf 8707709974640019669132) (lf 1117009263874179139) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027648652) (lf 7379517379178834346028) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577880243) (lf 1130534358420930582) (lf 16577880243) (lf 16577880243))) (node (node (lf 711647915559436422) (lf 116561319952468) (lf 747687704002871332) (lf 711647915559436422)) (node (lf 101717107859607) (lf 1116987275252531244) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 9150539922645040398388) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957162926262) (lf 1130538758749208632) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100615985488019) (lf 89620801503262) (lf 882806687940509752) (lf 100615985488019)) (node (lf 8389107765) (lf 139647641436238) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 1135030259721961550) (lf 843811) (lf 843811)) (node (lf 141304359002361) (lf 1071984265065775208) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 872488965) (lf 3440955) (lf 6051207673089068548108) (lf 872488965)) (node (lf 15503581351) (lf 963877535526600768) (lf 1153049061915164752) (lf 15503581351)) (node (lf 57729796874311) (lf 1134992876326469660) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693645) (lf 1071941932995690510) (lf 7315693645) (lf 7315693645))) (node (node (lf 2885804043) (lf 3375481) (lf 1153022669609173012) (lf 2885804043)) (node (lf 1071961176664260750) (lf 1135030264486920288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223439) (lf 9298077842039919706156) (lf 6510223439) (lf 6510223439)) (node (lf 136905641320629) (lf 1130531060825522212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 139651064135806) (lf 90165859631140) (lf 1204243)) (node (lf 66524816023607) (lf 864790094165835828) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769417) (lf 9150548930943806783542) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496542763149099064) (lf 1130537660042870852) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302683) (lf 918841537910636588) (lf 1153049060304551992) (lf 1302683)) (node (lf 4362592303) (lf 6346391615862070296604) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 698140414741495816) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1099009161364930670) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 8560226075896518934540) (lf 13221601413)) (node (lf 15637880969) (lf 963880282359513160) (lf 140753461166168) (lf 15637880969)) (node (lf 128107132035269) (lf 8264916051025648255006) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298226494919463764140) (lf 137998641971220) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797121271134789636) (lf 89620667826204) (lf 7674584207470803320854) (lf 9887797121271134789636)) (node (lf 16308953267) (lf 918820095554846748) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 8264961095818015064110) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618382004) (lf 137999849930790) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147925139) (lf 864780749122306076) (lf 1071946878650351652) (lf 12147925139)) (node (lf 12953526453) (lf 1116992772810670134) (lf 12953526453) (lf 12953526453)) (node (lf 1126021966727823514) (lf 9150539929242110165056) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2072827) (lf 138005084799046) (lf 2072827) (lf 2072827))) (node (node (lf 122606218043535) (lf 864786796906020910) (lf 9002947964452679057476) (lf 122606218043535)) (node (lf 17114325167) (lf 7895981168451274506268) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 1130531058946473992) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 675614715594063880) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 6789140487533087719438) (lf 9597689991)) (node (lf 1417261) (lf 1008918479804039244) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9298167906335885885470) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 747682760361295894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7526974222789667537028) (lf 107214598701110) (lf 9076734915458884042774) (lf 7526974222789667537028)) (node (lf 134702322458773) (lf 954849992085504030) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 8265105211006091182126) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672215) (lf 140754334040102) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650327059) (lf 1008913529384468508) (lf 140748629000230) (lf 30238650327059)) (node (lf 1564851) (lf 1008916277358231624) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 9150548940839411433544) (lf 17114587295) (lf 17114587295)) (node (lf 1720444884563640382) (lf 1130538760359821392) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1843393) (lf 819754099167117364) (lf 114355115524166) (lf 1843393)) (node (lf 1614019) (lf 8264952078723155656732) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 747682759690207244) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 1153022668803866632) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1044909887320686600) (lf 1597573)) (node (lf 15369281669) (lf 1008913531129298998) (lf 1108019656671526982) (lf 15369281669)) (node (lf 47834058006599) (lf 8265042150715703230492) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 698139315632504846) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 3391851) (lf 8781587005880947834894) (lf 9731907717)) (node (lf 3154436111) (lf 1144030862041055299) (lf 3154436111) (lf 3154436111)) (node (lf 61028197523471) (lf 9297978762848117375020) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528306159701) (lf 140747891458070) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 783713206178758790) (lf 123154966773795) (lf 7674674287159932289060) (lf 783713206178758790)) (node (lf 135801968418967) (lf 819750799357165614) (lf 135801968418967) (lf 135801968418967)) (node (lf 135254360342678) (lf 9371954894725486215220) (lf 135254360342678) (lf 135254360342678)) (node (lf 66528440393785) (lf 138001863196740) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237141) (lf 1008895937332641822) (lf 936849882932101176) (lf 1237141)) (node (lf 12953559213) (lf 1135023663994601556) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 9298167936022699835476) (lf 1925349) (lf 1925349)) (node (lf 141304358969537) (lf 1108013062084804712) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1153011673955860492) (lf 1409392645)) (node (lf 100617059360903) (lf 1116998271643877440) (lf 1153051260938453072) (lf 100617059360903)) (node (lf 57729259986953) (lf 8265105201110486532124) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 140747891392526) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 3539321) (lf 936830091722801172) (lf 13624270987)) (node (lf 385069) (lf 1144050655733727352) (lf 385069) (lf 385069)) (node (lf 6510223433) (lf 9150539918246993887276) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028069) (lf 1130534359360454692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 774708756574732316) (lf 1098968476817080356) (lf 12013707411)) (node (lf 1405189058732695606) (lf 963869285968166964) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12691900403601495457864) (lf 9298276005921082507318) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303956300009) (lf 140754334285892) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1946329101) (lf 954870334929666092) (lf 1153055657374416952) (lf 1946329101)) (node (lf 4228309023) (lf 7526983236581629083676) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 1130494775062216712) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 140753461534830) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 9076861010750892507148) (lf 7231862348606289805445)) (node (lf 1044936279761125512) (lf 1117002669690388552) (lf 8781713156148537688168) (lf 1044936279761125512)) (node (lf 127557309112516) (lf 8264952079822667284510) (lf 127557309112516) (lf 127557309112516)) (node (lf 8523735119) (lf 1044920335634071572) (lf 8523735119) (lf 8523735119))) (node (node (lf 112710479093899) (lf 86871082819614) (lf 1153011674626949142) (lf 112710479093899)) (node (lf 29140480991253) (lf 1008892088102420508) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 7527136368864564609070) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 137999850078246) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 918820090991370268) (lf 1153049058962374692) (lf 10537312389)) (node (lf 16711622837) (lf 918839886764146752) (lf 16711622837) (lf 16711622837)) (node (lf 794653) (lf 9150593972437638709312) (lf 794653) (lf 794653)) (node (lf 2072701) (lf 17181925446) (lf 2072701) (lf 2072701))) (node (node (lf 15100797085) (lf 900827139535339566) (lf 1062957271447437380) (lf 15100797085)) (node (lf 4362575929) (lf 9371720694350722990108) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 1130534357481406472) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 738665110377365512) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3293529) (lf 738668410120208398) (lf 11208351879)) (node (lf 7315234853) (lf 1144026468625399884) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323595) (lf 7527055302971760164908) (lf 130306155323595) (lf 130306155323595)) (node (lf 909417) (lf 882790749182656534) (lf 909417) (lf 909417))) (node (node (lf 7527046286980976582788) (lf 109960827043875) (lf 1107967979624792086) (lf 7527046286980976582788)) (node (lf 9002839869819446395028) (lf 1134993977180651550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 7379517383576880857140) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775308983) (lf 138001057890360) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256632915856606773254) (lf 1134996726765027356) (lf 1153035864956862502) (lf 10256632915856606773254)) (node (lf 1466539) (lf 112159850348620) (lf 1466539) (lf 1466539)) (node (lf 193520556769360) (lf 9298167929425630068808) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304358953199) (lf 138004279394392) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 319523) (lf 900827139937992756) (lf 1098992666072973382) (lf 319523)) (node (lf 46734412161093) (lf 7822239228152575868956) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 85221546967052) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 8560172030501967134728) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1107960283043397640) (lf 1597575)) (node (lf 1368103) (lf 1144021519950659638) (lf 1062963868517204048) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 7822338307344378200092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 828747553117241358) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 3482023) (lf 140747018534926) (lf 13490004101)) (node (lf 34637770711055) (lf 1008923977362178134) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758518798) (lf 8265006130714777223212) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 66528305913909) (lf 1130504672546062372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956873) (lf 136350381768824) (lf 882795691616272420) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 95667175931950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 7896107283534492270646) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077785) (lf 138001863344196) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1515671) (lf 783720904101576748) (lf 936849883469054008) (lf 1515671)) (node (lf 12685058205) (lf 1135024763506229334) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 9298167937122211463254) (lf 1925351) (lf 1925351)) (node (lf 141304224555201) (lf 1071986464089030764) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 882782497476739084) (lf 4630683653)) (node (lf 11208532105) (lf 1144019869408149568) (lf 1062977062656868440) (lf 11208532105)) (node (lf 57730333745221) (lf 9371954881531346681884) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127590605) (lf 1130493676355878932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 24740957888523) (lf 3539325) (lf 8560226080294565445652) (lf 24740957888523)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 9298167914032467279916) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641205941) (lf 1130538757407031332) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161436819) (lf 783712101566103580) (lf 8560226089090658467876) (lf 14161436819)) (node (lf 12416639157) (lf 1144013271063314484) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 9150485886046581620800) (lf 1827019) (lf 1827019)) (node (lf 141303956283577) (lf 16845045830) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1302559) (lf 1008900880973979692) (lf 1071964470836248644) (lf 1302559)) (node (lf 8523341855) (lf 6420241642551826022428) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 1130511267736879112) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 140754334679156) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 6051207674188580175886) (lf 2617319431)) (node (lf 3154485291) (lf 1144024269602144328) (lf 9076870070726705397868) (lf 3154485291)) (node (lf 127557309112456) (lf 8265006123018195828766) (lf 127557309112456) (lf 127557309112456)) (node (lf 69826438094895) (lf 1071941933398343700) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95118293082253) (lf 107213927612460) (lf 1153022669743390742) (lf 95118293082253)) (node (lf 64324987297813) (lf 774706006990356510) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 7896107279136445759534) (lf 64327403610181) (lf 64327403610181)) (node (lf 65428660084791) (lf 1130533259983028262) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14295408773) (lf 954852741669879836) (lf 828753596807315494) (lf 14295408773)) (node (lf 499763) (lf 1008911879311720512) (lf 499763) (lf 499763)) (node (lf 1024077) (lf 918844280381472840) (lf 1024077) (lf 1024077)) (node (lf 141304224653501) (lf 1130531063778312272) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12953313425) (lf 107214061289518) (lf 140750642413636) (lf 12953313425)) (node (lf 17248559295) (lf 7527055294175667142684) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 1130538755527983112) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 7231871349203642138632) (lf 3293455) (lf 3293455)))) (node (node (node (lf 145136138895364) (lf 3490145) (lf 7674593210272011567118) (lf 145136138895364)) (node (lf 130303739125925) (lf 136350381572174) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 8264925065921484406828) (lf 130306155323589) (lf 130306155323589)) (node (lf 860241) (lf 936833944711200790) (lf 860241) (lf 860241))) (node (node (lf 9961448981879698046982) (lf 112161125957708) (lf 9076861016248450646038) (lf 9961448981879698046982)) (node (lf 31339772698647) (lf 819749699845537836) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 7527172400960118521908) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323415) (lf 1130531062167699512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12282159251) (lf 1144000075715338268) (lf 140748629147686) (lf 12282159251)) (node (lf 2056363) (lf 1117004867438575692) (lf 2056363) (lf 2056363)) (node (lf 17248821457) (lf 9150539935839179931724) (lf 17248821457) (lf 17248821457)) (node (lf 141304358887615) (lf 138004682096728) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1400995) (lf 1008905279020490804) (lf 129749620555846) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 9371765730346996776988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1108016365787996326) (lf 1044920335097200652) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3260709) (lf 936823494653034504) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p38784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c29b802b09f604d409e84f50e66200a9fcc3ed0bda13f420f53f78bee07f418d823b27964fbc5b853f5a25a018489e80870fa620cc43c93f389fe14dc2a88538a7e3014c0d553ef8e6e45229f6c6850dc94fae9628850a7d321ec40653e78a7e121a9f2c5b70c094f8e2fc87110b4e19ba9f0c60527bf4ce444653dd80624f6e0cb90aaa7b30a6411253d78eb64f5632493d38b4e1b2a9e6c3eb0b8a137c1fe53cb845e08b4115845908be173c3098fd9084644b489e93cb228644b42f4806107da4f349e8d365083d4f3e45c87c9010d4f36896806109f613fc27e90cf228e1c343439145010e1f962f480610f961f4c45d88330fca216420e849720ea07240ca8197025e42ac271803105ba052a9e5cfd9227a01841f781fd010e1f4c4198859279613ec27e914727921c2a9e5c3ed083e17b48a3851925664f263bb91488a331c2433085b28a2f145c29e8518a78f133428a53c58d0e17642d953c3834642aa9e0c4e107f920fe1f7883ea75f0c149d753bf8fd621529dec5ed0a06107a9ddd39700c2224c9dcc085064b21ec3e8432386460dbc19253b780c602b4006532b83ea4caa9dac6cb059619429d7c1f7275d229e40487dd914e1f729d9c1f7044a4ec69a88084a75f179c0348226a75b1a1c39a870ca75707dc09882ff044e4ea60bd880b0fd722643f542fb842605a417bc2fb06ce0bda9d3c3bf274b1dc49d1d27b03894e860c3939f8ada14529cec15b09e91b5622785cf0c291b3e37893028ca31b542cc86ce8c9b19442cb864ca7370db41b287910f154e6625d848ea72f179430253958bba0872276c4ed0a9d4e4e34386cca7231a1c2ec86cca64f0b6c993538f878e0c729c6c5af00554e2e9c3938d271648729c6d38723414e2e391922ca713488490e8671243d22564198894841307d401c827b04114e1e9c392230e42467a9c3c7250e3e46929c2c16705e94e0e058810ca70302c4078470f826a02c4015470b8e161684387537f8bfa08ea9bec3c325a14dee466883186c62104418537986124dde4638821916620829bac5f90eee1c229b9c7090e0e0c6c2895371816203ba9b7c1b3035a03ba9b6c4cf0d25228645d88a0a6d702c4087536983fe09940155367883a4d9699f8086a68701849a153638602089a9b0c2930cd14d7e00e85b2a6bb17c420ec3ed08394d6e1f6806d083d4d663ff88a39132228a9abc2c707014d561b5837d050d4d4e0fe85fb0b654d4633587c8a69f0dac2a7534d852e2c7a9a5d34b167a1a6c59a534b8d3a1a7c5cb534981061fee3fd934791761f2a40ac8a710294d16335888c90cb4ce4432534387da10749a0c083267f213c45c87c8a5f3006c97c533d84c60aa2785cf0b05b2398a458c38707b11f0e3e188b087f70fac1fd533b87da106299cc8b9109d4cde2a68488a66b07d41045333855219a2998c5f30c291a263a98688a65f0fac2dd843b07f54cb63eb87fc8d131a242a7532b85b216f401e820aa65316ec21f8604a64f07dc03482ff044a4c9619a880511722092991c6c70ec94c860c3856d03a103de2b783d10f1503ce079801101ed4c7e2008488a63b1d442b587030f114c6e1dd80fd038d4c6636186b10b654c5e3a786b90ed14c561e2878aa6271424988c86b0fe14c3e257865724711d9e3a787650ece1a1c2e985b28f6b00343da87b2a61b1d4437387890a7a1a4a985d27910f94c261e7878ca60f173c20653058b7a0822981c3cb0f0d4c06275854ea5ff06d497ec57303e54bee2bd84c8a5f3008408752f7859e0e0297ac2c7063d21d697388268f771eec43a85368f1b1d443c64829913220a2979c3ef03f6015401552f1899a153a977c8bb0fc94bb67188e2f0a9d4bae973888ea5d3177402a8410909721ec42552e791761fea972c1c90225200e343870c8f831f0440140bb836602ea971c89910e94b8605b810e9a1f0b7468752d7841e00aa3f7d2d70fdd4b7e32982aea5bb126c948c7c50fe521869488860a5b7187433252d983fa08ea96bc8c310f94b560a8815f00554b4e2d386cca5a3098c15752cf89761222966c7950f2e1e3c6ac4847908e1f5e45387d690bf230c42f47e791321f9a965c6870d954b261d092c78e9e1d9a962c8bb108921a646188688f8b1f14430486d910221b2435c7c310d54b0e425887b10014b0613192a28f0f1d443c352bf908a22ec44752bd835e06cc08752bb85722c6a95cc61d0c914ade13182aaa56b17d430a52b38b42169c33252b18b2a165c33248c18bf21c2244dc8c11186226a44ec7c511391db632b876ca55f0c9c1bb82b2a55b07fc1008380a557098c14652a988ca153a953c74f074a19143b452a5875a4a4a3f6c8bd0fd920461ce8263041a4a8c24182888f631ec44088260a54708341ce8286a54320dc40cc8bd10314a7e1f883f30a9d23e647e88f900554a760748219051d4a6e205802aa5330b1c94bc263073a0e0294ac2bb16054a4e1608308907f1764209466d8ff219ae45c8804822b19ac2cf866c8227044c00c81148f8f1f1c41f48858f6222142c95291913e2322947c3cf07861e92946c13500554a2e26684f4a51301bc0875287906a4a1646187eea507195c940c3bf24ff1dcc93ec1c724f7232c3fac8810fe949e646188c0a4ef0e7414452759182230c41a5273961e03145bf527187620712937c463090d) (ReplayFast.packedGroup 6 0x505e9a8807e9117203c2c9883311154eae03493aa90ef017c2f7871710ed44fe16e8717221b0c0499287e482f344b40bc913f221a44f421a824f1fb11f6645c87d8a787008408b53a9860a140c9d493e2a21b44b40bc913d222e505c88684351fb250842f8806d09fe4eac9e15417a27a05e489f8435048e3f62415c8c310560d8a62cc60f0b6508ee17f81f7052e021c9a8822082f308ec89f8c59035205e2a02c13109c200fc0a54229826200dc1144179a27e05e411d53ff873a0be29fdc1f727fd4fbe343870682f331640cf8179221a316402c90cf1fb244b42f883ed227a13fc20f884f11721f240d290ab20eb00c4042417998b2016403c8077225a433c7ec9075227a13fca028031026205e40404c59a25a3164039807100b244342f89117219e0fb49fd53c989fe505a3f4c5cb01111ece2f48497083905e63e488b90fd21f4c41988590f9622ec3d983ed083e05e420d858f01f6003262cd117225a01649e4807900ea060c0c58189221a44f49db914727de445c7ec9075227a4edc8a385f50e1a1a1c8a28723032e45142f8911721560bdc01882dd18b24ecca15c0fd268550762d38668a82f0fb4a0b53c9a25a433c7ec911707da0164a0e8087221a1f4c116883310b24ef48a3913d09fe107c2f4914327920452a0ec5f1279d505e2f8942b115b0bfc9f1484587d62112455c0690bde4eaa43bc7e50d0a1b94456880e90e71bdc191484589c200fc29b887310ee22ec43d884511560ff42c286e4a76f01b4a0b47db8dee145a11dd13f04763f640d4941c8f7f17d49d642298be201b40fb83ed015a0a5c9db87bf0f7a1ecc419887b1176216440687db083e08a40ba80fea85b0fbc209542ba7d2107a429c41d0fbb04043ee8852a83b5074a1054298b2e19a2a13c5450a7e14429fdc2ff227a13fc9fd841ea84b4e3c1e3942386ee0aa2a0ed12d00d6445c1f68247221a07dc2f882ff283a089aa10c19d219d507e1b482a8a83b203c4198859083e13fc89e541b8b12160ca0cc2ff044d4d961f7804f26c9505e9fc93e90fc9505634286e28fcb07dc3f25413908a138445d88730a75504627d870aa81b04c40bd540b837e4daaa04c5a30b4a00aaa03c3ed060a4ef49fdd3e327d34fa442b53f380c202129eec05f01094f4642288bb27954d962428410910f11ec2a748058526044232ec1bb009603ba11dd13f047619723e8c8050b7f22e43e48086847744b49b293ef0475161e37385b2863301849fc4315862a0c641c0423b8b7e44b42c385b50476443403080870b12160c3e8887b101a089414988868477501c0fe913d225a018403e823a8b0f44b42c385bf8bea4fca2c3c061228216fc8a2913d010e1f4c419885927f2451c34385870b061f4c3e8883310f62164406841f27f613ec27f940d221922b641988ac914b22e445253cb8f9602029b1c02101e9221e14c86832285200e0fb805f0fcb17bc9b140898c3a192a043c0870002022236fc3eb006a0ff232ec803227e44b41f68061279644340fb85f10cba4fcc2fa873b0e66445c8a293cf219e021c3e987d1106621ec42c880d083e4f8c11284fb05fa0a4c89e86830fca450a341c61d0cd1197689685f100c20fb49ee91170cba00c4855913d27a213fca05465d8be207dc03083ed01064d0c3e587d30fa222ec419887b110e2164406841f27c608941498683228e1b7c2c986170cba450c9fbc5f30cd11a0e2f881f7044a0a4c1f68682a7bb44b42f88061279e433c9ee85f103ee01841f6808326861f2c3e987d1117620cc43d888710b220349f1822506020a4c9fb53cba27e4f2c8968061227a021c3e9883310b24fe4a0453cba27e501c89f85f703fa44b403088030b9601f489e823b810e1f4c4198859282208ec9e58614a8234fe48a385f707da0c6c86784ff083e17a48a1861d045619a29ebd3d70eb6098c9518650a7ef451c341c5f527f6169c34185930cba4fda9e9d3d30c8d503e343875b0d955036386831b219d502e0cd90cea8134fbc8a35407848a445aa02c1a52155500e1358380a68f4d1c4225401806a4f329fec1f70bde0c141134803900644fa9fbc66922854f8e0fb85f1044d4f3e0fb82ff044e4f3c4024803a25a450489e880327fa445c9f1824522194f8e89e912d00c20fb42f893f327ee4ff488b83130bea1c4c03093e3010d4ffe14b8224a7fb1c4c03083ed0e3a1c8c0439149228e45143e987d10bea1a1c419887b10b220349fd910d27fa0c6c86784ff083e17a48a18777045604529fec3ed0e1a4dd427d91430bd2107a9fdc3ed03ee17c4113841f05fa13ec38653f7a19e13fc9e853f58526045a9f1c5f103ee0fb43e587d30fa222ec419887b110e2164406841f044a13ec14993e30e194fce8969365a27a01848a3936527f14f6e42b93e90449200e8969141100644342f881f7227a01841f680870fa61f44419887b10b220349fc841f044e08948a384fb05fa0a4c14c93daa7c7169c34186690b2618648a153dba2864f249f14803848a44b4030913d010e1f4c419885927f2451c43c85f703fa200c83a93f3219e0c6c11d82a70cea450a401d12d00c244f488b80870fa620cc42c93f9228e21e43e588bb108a17dc0fe83ed00fa03e49fa90cf063608ec9e593f7025a200c890803507fa13849ed4803863617dc0fe83ef0b9e013c209841109b6)) (q (ReplayFast.packedGroup 6 0xfac01d80ad08de04c427083f910861ebc5218a4b1ad313cc2a284889acf43342498d6716d235ac0f68d68909305e411493bb033a40bc4249475225d21260d481a320f2447c898903328da42a488a803b265e1384392884925c612bc29d507d89c22daa817d02f21a6433486585e50926019c01d913d265d41e624987bd89fe359a299c4ff0a0244e2114c19d0452417c3de817920ee14cc83c907309fe068c0d4905d20de091c83685398be24eaa299d05f009241cc03584ff0bca107c42a92e30aea14e4299871f09b641f2114d4710f7a06740bc81a328ca124c6b3946f16d207b46b48d6b09fe42b41148247221d35ae86884fd0a4a435486b87371ad55196a3885cf009250b420881a303521ef40ce8179219a44bc88a946d226a091c885946505fe0c8c89c85011a3d51d6249946ca8e70aec06454718f7a05e4a368493275151be81784ff206951b60518b68a8d719fc8695135892a124c89a546989de20fa3dec1790f7a5166839842d20ed5156a2f832328ba432489a912f227212542808b86a19310b4249910f28aa2d1a3ded459048e1ef2482c905095624623ded4590092173c208942d033a05e412780a303464324a3287bca8cf15bc0e854658b9e0fbc2f9946309ea1514267848b0c3a1a0c33285b3079e07fc15454638be6173ca3150c9a8ba43242169153215a515e88788bd826222f2864c323206642a48859139026217bca2b47bd8b9e05e43de85f528c6517c17b9465085a124c85690c922a151968549135226e1254864c2dd16651ef6a2e83230f7a10b481a9153215a443c05685ed02624322a31c7330c291ef61919033215244d488580ad026200dc2f587bca8c33a9c2168ea91d56153aa2fd115085a4462a2ed0d1085a4332a2dc46501753a9e7528ea70a9d4abe1e392aea8b34dcc0bc5457815a432601b87bd80ca515c3de90c9060a446aa2bc0650f7a515617f830121a91ef60fb88ed286e1ef4406545388de0fea8a1c065228551462f38224a89f4fa49f1532f88de4cbaa22d44720ee443ca21c5f1052e50ee9de935ca8371754208540fa89a17c414b93bca80f4acc38353d7a5624cc29e4d2b3109d4f162f992daa0fb50b42ec907ca0f7124c248907a914f04044538224a6e74dcc897842f22954ef642c880f04494eee9dd912f084a448a9ddc439085a447a9d4c67f226100363f3800ca6e711142169130a647174c9eb5305a53e50ea28cc5f90a314a962fe9372a533017c9d95141886e4eea89fc5e728890a862f482a09187017c88648bd80da4ea245dc06d279122e61f79442916710cc8a048ad80b6450a43bc30110ed22a602f913e913f017c9fd489980d2506a44bc3ef27892226036940691030fb49de487f80da22b243dc1f52609219e3a79322840f07d4103420583ea0812105c1f504150fe61f583f887ff0fac1ff485d86564a92110c1f70441107e1f6841e844b07dc112422383ee088a20dc3ed083510861f6842090af10fc94c48418e62503a411c84110451fde42087f69067220443f482f9102219a3e9c8330fa51ef643d87bc905b21ec42b47df90f61f7a40ec89f10b904ce4598132903722cc40d461b917a186a3dcc8bd0f71204e461881c8fc3226445447d591761f523d7c8b90f5d186e44b861a8b2722242c94363905e0d8a3dcc82d06c50986409826082671f84099400d8f7200323dbc7b700191ebe3d7800c8f7b1ef400653d58eb6174c9ea544d8be201b4a25c49308391ece03387b2a7c701b49f14319886a0c629cac1fb27294db63a9936c8413170c104535d80da4d729cdc56727354c860d79320a62b1d4498a530787de4c1a0a0c1b102811a4e3a986928f0b1d443c247898ea21e223c5c7510f1511a61f88468837b06b40de421d83f60872207c3ef081d10561f784148c4f1d5431347658e9e1d923b1c74f0ec51d863a7876085a7080416944d987e613620e8c1af03a11da63a7876888230fbc208440d87de103298ec3cb263903de3a880f6a5d30fbc974544780ce01b48365443890210429f0c37706e20c7a20cc5e507da4f8420c5433899a14420bccfd9033a05e29e0c11f25c944b621f9446a19f1eac35c87a8844f179c0fb9443044d05e6867817900d644b2148d2ef02950a2e145836905214d9621f93c0a53300fc9e051458c3a191a89ed3eb083944862ea9364a22f0f1c94c480f9066203a855c7770e1505e67ec81a302f121c6232848a909f17e4a19417982f206a47ec44138ad64c220bcd12d02f2445c89e8725086642ac2f283ed1fb2512c86784ff083e213c45c88710a6e136c27184e1228a44842ec83ef009202a4209544b833a3f62a24c5f90c3a16caa23c03f26524afc9e054458e361f94a21d3450c094f061f585bb2781510601a8084a87f06fc0f9514987da4522a1ec5fd06224eb2a1dc6890a9e04f426c5439804205aa1fec3eb07f950de0fb8226a83307dc2f39418a7b70e841c042a183ee1ecc15093daa86b17e434154338eee1c1a9bfc07903fa0c6c9bf540f8ba6503aa10c05300554f6641987d3010d45062dc871f272d3f660bc8fd9227a1804896825500c205e4225942127f245028a4c4ff083d451e0fb93d8a287179c9fd5141a28e17f40bc867b0cee45048a49143286318743bb8664a85f18743ad8646912b22543e9542182f210dc2dfc5bf109d) (q (ReplayFast.packedGroup 6 0x497ca2fc4352491497e92f92110bd205dc812806128fe47942e7945f23020a6489b8225246a203422783252902020c0179056a8bf51fc8f2925f242217a40bb902500c209048ac94850066517c91a54858b9e113ca40905702ee40948ac803301061f2c9738275282608142e3824524c646c416c90c32907014ca345481809e22e2a3fd25f242205dc8128061006a020c3e587c9258a19ac8a39181048245642e4947d87fa15641fd547b8246043aa3cc24122b151de2e39412a8eb05dc81284472491451e2f59146a8e71f2403f547182ee4094019824b22b1518e16d9462a8df173439e8614a8db05dc03f9024a8d70c9403f54658b920feaa31c5c70415514e2e49452a8c317a4017945f89224d0aa2ec16105e951662318626a8af0b1c190487590ea0cd299dd33b02954dce0bb902526e610ac02791e4a8ab11049245445805e50929b9c177204a108c218842b26e5509602d93410f6550662129032a82700e413a9334a81f00fc16c820aa81b20a419c540b80d20bfca1b52eb808210a410592eb272d50161ce92aaa77f038c24753bd82c24a2a997c181028105de05181768f8301042e4913305b221343e0820aa29301b42f89146a26713841fe4857887e4f220bbc19d242243fc0bb90a300c64cbc82b924909fe145c42b91332302091c92c8243047e179421991b122b2107c39285bd277d44ce27f806300860a5c2f8913324b24ef442c880f10fe45229dec4ff083e501c2139373a46a47942e788b8a26717c421993bd083d215e21190ff09fe428c031913324b2179420f8851258a501491a845123ca215c9b95405a1fe13fc40290a2a26743fc27f90a308aa48d4402c493170d05de997905721fe49240bb9159100a108c89991810486091c8d892590e4a16f4908806b09fe179420f93bfa7be4e5a899c423242201a4058806f09fe17c420f8859101e44ca402d249265e415c8a4806f008602c487f93bf0e261c94391925924c6091c2e6918100d20bfc402880b0fd6501430a540789fe10b420f54058b4616940159211025e13fc0bd53bf80de43fc0bb80b1277e209c41292e70cd6501ca029259048e46040348805900a0882a02d40522b1501e03782fd05fe4604123898f27534ea492c53bfa2b24efc17e940705fe49641239180a80f0ca4037860104a6263c9d45405a6564dca9dfc33505b24dca0bbc0b100de092411f824d2362460492c80690bce506417f8725101619ac3f5888d26524794979812f281605da997d0ff249202a499780bd22b20a2c01c827516064efc8f291490092068c1949159218604c416c8afd040a0bdc3ff85d90fce50b426d814aa65f08fc8c0932f24214f262e4933525860ff29dfc42724214ea633b925e8f77435427f87bb10a9003601f83eb02620034a0253738346430a99dc7e70ffd4cbe2f881a9033a068c8d890ff1156430a8a5c67f246945260d491b085af1f2c3e492e70cd6082c99a8225286e0e2c16b825f076a1ee440f8308a27b017c83a484589fe17b41818844a2731ddc9e451378be201b414c8491287541ce01f9072a26b17c4036866b226720141125131973a2e8c28e8b94931f0a9c2fd92d8920b241427f898ea22b0f24190510b8e22135c3478140a0df41bc99d50d580d64522869c6ab0b65211638e8844a1a30f041f347dd80ce1ecc14d87dca19b19fc0bc50cb858e0bc2864c2cf26d9431e13585b2a15b050401550ab89de1052854c59f0c8d41e62fc9406908f1704056803b04f2032442383faa0e713841fc507187960e02837d2e310a941b69598710a0bf06d40f9505da826215a114c0a9045140ce032940ea05f1ce4855502d8d0e1cc44274d6b8c3a225a6b4c1550281359e2dc87210c09358e01d932e9a7317141fe4ccb8092229e2e784108a670a5c45342298a660674665822920be41dc83984ff00d6068c0d4905d048e41bc83682ff0be250349df841e8453332c2998229033a05e409281a9048e358c2498d3909262db4a224d63a22a433488582ff052e2d0ca128b1a9a73019ca2190c6999714cc114819d02f20494665946b16da19fc8a54b6d89fe2db2665d3a902f1263e2819152920b434427e90d4915713fc9d5453382f24eec0bc945904524484021819d02f204949b985cf285a104423d82470a651e0e6748175199514ce0bc93730352517c0d189050a661e0c17b84f51a7214f426781ef0b02358c39b884e8f074dcc275946128c6292c89a856f131e1e0a299d45f28ba0c8c864912f2152442c89c8533115524160bc93730b9e06a4a2f81a3120a0bdc27a853d1a7207bc2c08d630be6185439b8323219219f48994d63a8be4dcca2a91350e6e291a69ccd390956124c59c90a905ba44da69ccb8717122ccc29190ad05ba4542482d37328be13aca3089050ace15f45258323219244ea525c5f50e664fba482c905037e4dcca2e85710f06518c3be8a4b1a711e0e9b994550bea225c39986870f06189c3868377063934e6856915328ae44ba525c42d2275291e5998b8b06622d62424c2cd02811ede2c183fa845308a40ce817927761edc816907120be41dc237907309fe358c0d1905d09c235a46b647b782f208a49dd819d1092068c6b38063149644bc8919035215a0fb4249803b015a11bc0988a4716d21edc0f587d728e634e2525c06302f241e488f90332152) (ReplayFast.packedGroup 6 0x498a312d21102ee517c81240c7a42205dc812945f0396456412591b102ee40940639211048246042f8813524b2515494c87c9052619ac99c9498826b031c90881cb02ee40940168033006a00c4017947122b247948619057236207ec12083ef01624dcc8c09249117643fc03a928c826704cc21194968267072c0999211018e05dc81287c90cd618940198031005e51c48ac90c320ae46c412080b1230221fc87f8075026a4bca312c1cb026648443e4866b24ce4ce422792352492108c92c80c70c4a46c412291810be24f8ca039480a4cf4964063925f05260a9c8c08fa98be20892312c1cb0f924ce433592110846496492f85f3018e19a408a85a70c4618947d491590482526c8c04fa982ee072c09983290f964b9c3098611018e497c7d48fa70406518c128926329160f2c9ed84eb0a9e1df493353db8da21b2c16393daa93717c4a4cc87f27c6520620f948121fd04ce0bb902523ca00d421180c72422526403b8075230243fc2f88133293952668f2921102ee409401a842324b2031ca4c91590b92522482b80b1293a1f2408d80c72936497aa4ec42324b25152a4dd13502220a9c8c05499a3ca48440bb9025006a072c2119259018e09041259455230246c43e485f10cd64ce4a058225286e107c87f829329030bf427d9468a4b305dc92c9024839705dc81281cb24b3018490841cb839648428a5c13705a5072e8a5915924b205dc81281cb005a00d4018802f23ca430c82b85dd29325204a1694930902117aa4cd25902ee409444ac4372909072e0bb902524b210dc2f294550f924ce40e58894a91701dc4c74895a4b217940bb9025086e51543e49339083e13ec33580c721fe22548c093e328a251d617e829328d307249e1c0752786065244ac0c724be0a9c92c80c7112a4b92a2ac177010a40928a5c0c702ee080c8a5807704a9452e0bb902524b2484421b80612296415ca0ec033269252528a5c17704064964063925f016209541538111023a452a9d4d3a910014d962b38788a6c700d49e893cca14700c483a934726c934e62738d38912b19fc0919234853f4b1401a823b8b7651f2099c7c92672072a063d363034a031a097c5e70e4a4ca2063d1b1018e05dc81290a300b604bc8c08133047643fa099c19726c5031e063945523c9031e92480c720ae0a7c92c947f246a51d4099429f82ee40942258133a92e04bc8c08177204a428c3e4866b026622b492c41338f924ce40639057025e4604851947f246a51d4a269210818f4d8c029812f2302428c0bb9025018e49642f3813328d2498c2dc924908961c7ca4688950c0904ce097918102ee409406392590bce428c211948d0f9219ac02d9437053e04cc8d8430f8b42507214fc12f23024d8c17f819721fd04ce0d29362818f428c0bb9025005e04bc8c0805b249248442f88435018e113c91a9341061d031e9b1924902ee40949088435025e46042f883ed0b9e428c056802f00a6050c0fb805b082211aca4687cb0f921f543da866b26720324063822527c643541c8829d053e0b0c0998362a8f300c42209132a8db0b641025363a6c6430aa25c5dd29154d8e0bb90250062428c02d807f025e46040bb90252146016c3e4866b27f617c490853058b8e0b7c03f87fb041504be09792592146497c2fd944b21fe4d8c8f28245236251e40bb90250b9e016c019930505b251b416d90c30f92498c277805326724924a168423089e484491a84ff0926106a9b1c12f24b2428c92f85fb048a46c41209159260a05dc81280352146016c097925928aa02043e592e7048245642e4941320ae04bc92c93630b9251e29b1c2d502ee409401a90a300b604bc92c945501021f2c97392c507fa0fec26d846b249244cc861804b0482456499a826f03764d8c0b5545582ee5154812544b825e4964851925f0bf609148d8824122b24c1416c819721851a2e34582d2a60b05dc812803300b601fc3e592e728c6498c3e49339041608142c185c904ea479482b947f246a0c3c2c4d46f24cd0c3e0bb902500b6108ca25921083974354924412fa42249242f28177204a10dc851805b292e1f2c3e48325258a4ce4449841f025e479401a85bb265214841fe412f82ee409421b85e52146016ca4b87c92672435487f8079083a124c91a841f09f60c9444987d90f964b9c1f6925f0bf6072c8d8823d061e456496c819b03ea00cc2de887b292a0a4c861939704de415c290804f09025264097800b2939072e0bb90252146016c21b9497064a224c45992630bca1f2499c841d092648d486a90ff083e13ec3e792e30fb21f2c3ea83ed0c02497c7d48fa706521c9412d86050b12499c98284db09d613bc29d90c30ae600c4a4d84c7025201e40bb90252146497c2fd805b1f523e9c82b80ad0f6a04bc0e5854f0c4619a4149822b293b03fc0df8194a93711d42a781cb8efa072c2b8530580aa17640bb902500b6497c7d48fa7292650b423584bb08ea120498290570efa15c401780ad019206fc15b80fea9334bbc3da8149015606d407a549782ee021c81254958b7a504aa49c5dd00aa1052a48c7b9106e0f62a47c5a70b2e1b42a46c02f00b6020aa45c0552859522604287cb25ce504a99dd33b0415521e23583faa90b224c9d4c325010d497e92f93a8a90313bc92488b324c551fe2e7844f2901497e0bb90252422)))) (q (q (ReplayFast.packedGroup 6 0x237a061d50d035a24ec7018eb10186543aa91d50d036206cc4d09523130a3e7c758829900723b740fe950f005526164d081b3035e045c0d881b32a4207f401583ef1309548e4d081b3035e381c14d81171bc95436a91950d1c0518be174836b06fa0a342a681b106e606cc24683ef005607f4155951f2a422684a91862f1c05548e13a82791d615486a90829b052e3b82a90c54d0a86152470e829925d9547e0d981af022d4ee676482971c4118be6f78de51bd60a5c13b89a085d30ba41b5837d051a4ee40d881b30c5e09dc13c8deb03f600aca8f867d1bf1547e13c8df7036606c413b8deb25e637d46f7951f00da17c4a8d8da9006a10ac4c1551f8b52168ca8ec37d06e64cca4c1c1b3035e045c14993b28c5f0dac1be828d27720ba4317854d091a260c95e89ad024654624d7c3b107b126b60d881b3135a26bc0155519aa3211c42368df4aa3337e42398f18aa2b047c95e498386fa06c41b981b3035e0aa44d08985005626c44c19515135926160d789b3135e2614a8ac0fd1c4211cc6f2462f85d20dac1be828d277215340d881b307de4bcc01589b12a32547424589ad0c5e029c46d462f884606b449b862f095237e46e281791e72030ca8a551986d60df414681b303620fbc015859d27721534208848b036606c41f795190055546e09092bcaa3316ac2d2947d86fa0dcc33482a91373048c95e42e986d60df414693b90362150c1b981b31c063b74174802b03f616742d285ab1d6209d4a8c8f251e8a26c4a8d89a9082e51f44dc880725ce5254a098f8b0b8e18547d186650dde1cf43c4551b83f60dac1be828d0a9a546c4d6848b2a3b113c2288254aa3707ec46d80a704aa113c2548f60aa333b740fd8eb11c0618943fc866b1e8a51f60d981af0be201b4a3e42e986d60df414693b91dba380c0d981af07de3c947a2803b0be201b41748eb104ea172499a95190ff10ba676e8f4500da17c41f78f250076166c0d981af043a0ba47c5824d1ba210ac04187c92a3319aca3ed3fb27eb08949fa8e2c85d33b747a283ef1e4a00ec21485bb05d25464425947caa3301b42f881b3035e20348a182250cfe38b41498f612a2f048408642e987de3c947a284290c023b74036803b1ba2096417482eb0106396c7d187cb258a34e29dcc1b1036607f42fd802b07de16a49dc8e031e4a3d1401d95171d6208f411f82411e0237447c5844300c217942dd8083064a224c302871b0cca3eac3bb8fa6aa2f0fbc792803b04ea543ea878f8b07de3c942e4803b1e8a091c6e8842b2a29543e46f8f4507de3c94214887b13562004053832527e637429dcc54d07de1234a888277135e545ca87854d07de123413b89af2a2e37d40208df70b8617ec1b586311c26271c3b4946f048e108c99a8da9100201849dc551784ee170c1f785fb06d600e42398f150cf63c843188f35138e1da4a378247084636f4a8ac061291154461f7951104f226bc2398ea10482544e33d8f20aa2337ac120950f8cf637fa4d0c1b1036626844cf802aaa1b09dc6f548678742219aa85c22b068e0962a84c1612a0f0d4c0d555058a5214ac5b8550387e6144aa80c5d50ba613c2a7fc821107153f63aa94fb8c46153aa7cc4cd09e5538e17794e2a9ef09a415754f587de0fc424354f38d661b142d954f18b42165436847ef8fde15daa77c5d9290650b4a76c0e7037953ae2a2853f0a2953a61d38764a9cf0d74a7054e582b20bdaa40c36906ca08b4a4054e38bb60872a70c22d04a1537e1a3823104a153761e782b18dde15ac3c442ad85620dc415654db84560c8aa65c70329955366a6c8d03065e33daa6cc3310656348aa6bc15b09e5535611594d3a7c20aaaa68c5670f2a533e1e7878aa99b0e6c96354cb831a0c82a64c3bf0ee5206e40d82e0a98f1e7c96354c585da1b329bdc6db05824dec3b854c38d1a136296fc0f925bd530637887888edf19643b754bf874e4b1a1b0c36104e20b82a5ec651236d52ee3cd94b98d761d92a5bc5670f1952d611b938ea9670ecca2a54b187661dc2a57c20d05920bc2a4cc3a50ace1e441e592c70f121e2c31d949881a3036c06854ad84c60f3c15754ab877e517aa54c20d05e1529e32c877281a3034401554a18d725282a52c5d52859528e2a2848aa9430e943cd8764a6ef4ddc3b8549f82c213d244dc89b0d01527610f8306a93720843f854998bf21d9aa4bc4d10281520608282a8a8e31f1c45b545f8cae1dcaa2ac6d90ee14f6e3ad8288a6e70834179533f899a144a94cc07700554a36071828ca4fb4a4424e506d8bf241b2933c5250aed498e1df927d0ee121864308498a4bf197c3b952598ee6218424e524986ee0a2291ac4cd09e148461b88288a3cb1cac3e188c6a3c70f0c15751b18dc21dc28c0c3b90db61dc28acc86d119543fe234854ea1b3014ca0d50c38ba61b342d38646a0af05b436b83209f9f08ac1544fcda0ae3f3c036806b1f993f3e82b8fe100d23f3a82bc05d00be018486c502580be10d42f88085267e107a312c5c92825165ea3182db10e916262e685cf23c5072e02d807e82ef4ea4a0741358082518c96193cc82671f24335887e818f497c09992110396031c8d88625026a49642f98177204a02143e4866b24ce19a42cb835d0c29031e31280c7026a497c0999259039617cc0bb9025010a1f2c97394630b12) (q (ReplayFast.packedGroup 6 0x293c528802aa753175442b538d8bc61c6430250a3a6822202722c219050d320e0d881b30b5a4e3242bc47f08211efe0d881b3281118be27e902481871ae427a4097818600b41b5837d051a153404b8e030c5e123479287bf1ba2011c022950d1d62396c641809b19463d8422a8f8b1ef2138442b4ca388de2c12641cf45190638b4a8d8f6108de10946504c839e8a320c6518cad884e3de2651c12b1605320e7a28f61084a124c65147bf812e030c3178f251c0600b43df8f8b0886320c65686771f3d32b6a8f82a727523b72641c097018618bc792802d1c06320c75880510f7e3e2c2218e5b1c5a016c8518f788f7f3c946418eb10f7e1f243358e451e8a32b4983c1b3035e17c444f93f49c8b017c656c2411db9320e3128801064a3d14030842b010518be01680550092014ca868eb11ba2396c31787bf9ef2021c21a8f448c5f380c3e587c925ce4ce499a949528da160c2e38f8b1e023e8c7bc8f4500c210d418c841f1f4e0d1c27d87be85d30dac0d68379179232a40a38c8306a60bc204bc0c306d60df4146854d0c5e0ba4a8b8279195a0124246809701363914983951916094c1e22a95129c8b09e42398b04812f01242a6848d2a2e012413c8e452a32025a722c12b098932b61b5837d051a030c31782e92a2e09e4a968cad2a6211cca918dbd00a654bc2358549260e391427a553185d218bc061836b06fa0a34a8b952d195a37046e48279005a54c4a9182090ffa1f5ca9989b91b5554ce05680c8aa6315341fa8427091a3282656c0c30c5e0ba41b5837d051a545ca96854d2a620fd4239848d195954c66de844f2a5f19ec6e64cad8846030c31782e906d60df414695172a5a372413c89b91b56211c58281ad17920dac1bc95231b7a080c0298dad080e32a40a38c8303da0bc41ab8cab0a5632b2a96c67d1b89545e2a68da90092011c022848d2a1a19ec6ff95172a5a54646f38df50a9237ec27984e1195154b62f9845528de384aa8bcde71bd637d41b583790a92382c17c84f72a2d0ba61748df705d2030ca9684351bf554b6016806101061f2c96292e72a5e37ac2e1952caa5f06c40d992f300a237d46f385c128f237eaa96d50d266a37aaa95c061036606bc08b82a71bde549e2f8898285d318bc061802d05d2549c030952b0cf638a4a8f8293054e3b642f882251306201c21592e71e42082402a8eacaa570184016867b2a563c8402a8ead041251aea358800aa5710ac42355278cf63d02a92d35129194ea602f85e7130532462248f40990f4ea4a4a42e985d2170ca098801064a18bc061802d036606bc6439489291a018402f8e232a4e3b32643cc910b86504c4008325005a321c733c06100fd321e1b5827906fa0a347a6820306d60de42a48f3d08823c5402982f91c9a13d416f84e3190d32462e1941310020c943fe87d704f200b464880078192001c03f4e619cc23ce42238f3c9cc310c421a8f589923170c016836b06fa0a342388c9100a63984211844f2912018479c4e6188e2170ca098801064a09e47228f59010e10d479c4e4588d64c1c2f9836b0daa51bc3a086c1262e54bc78882d91ccd324623985c30be63244a378f349923108ca4480611e290ba63178279018600b41b5837d051a15340d8854903665494a9592f300a21744109824b091a398417484731de23b2402f807f0f9219ac3f28f310d0e1ccc27986d085d317cc1b58c8319224b1ca37842305d23904724805f2a590ba60d68bc90a920ba2648c1ad1792320c2a482e919060dcc1bc8e491c8a54c465686cd065a1a1c18f8c90aa63184c65084411ca539862a6848d06d606b42a4876909ee54c46418bc9195e32a435081471cc154c62398ef11e5a392416e952f8c623232a95c27900fa00b41b5837d051a152474d825100be54bc3b48eb92a6211ac239952b1d42184c02984f5260d54c62f9807d0a9a54c4a99848d0daa1d0c7605533995e3b043a18cad0daa1a7434d8057190605a4654552f8b9a1d04a95952f2a6319f40bc552f8be61b5430a8ea1084654b62e093d107f554ae2f9847308e23a8436a8178aa4b18bc12095252a5306cc0d79527854e045aa92c27900fa030c0168e1b2a4a02b4a9487cb0faa03242398ea1089e549aa94c02d0395549e23584c30afe3b02423c473108d54961b5837d051a1534245812d02f211c4582551789ce0b7c643462f86fa030c1b5828d0c5e19d4a8b5523aa4601540248db0aa4736f40238ea0aa2f15347038dd504f201242468f2908e6025a317c0c3005a18bca8b85c30cea381c7a48061291210d47be55178cea3ad2a88c1230219543e0d981af2a2d025e04b8b04930b045c976462f81860dac1be828d0a9a06c40d6854903664bcc028848d0cea3ca47038e5f08e609e45e4821319060ba60a384f31951030e0d881b305d2030c0fd92f3005618bc4c282792a4926162a6848d06fa06b41b98e031f3e26141558edd0532276c0628940930b090433b8f8a8c5f0dac1be828d018606cc0d881fb00561534979848d05d20dcc4d6862f1c063e7c792846f11be3d844c289a102460aba4c2c29b024638b2317c36b06fa0a342a681b30362030c979848d03f600ac10182e906e65444155898481870ba41b5837d051a06c41b981b30c5e54344d69523055e0aac0fe802b07de030ca879518aa4b19d4703550f8246) (ReplayFast.packedGroup 6 0x185c0d981b10b5616a401586991b7a26840d981b1012e172c32485ab0b5200ac2d3824100ae378439e932302d21b324d0c46b0076547c1208dab1b6202b413a85c928264cb406446999b7a37544d0846b1b8217a4122869893a312f495e4699848236e46ec85c500760fac1b583791b620bcc0fa827505b6504c64687f910022214425869907fd26866de8dd90b8a37541be836b06e60de42a48db505560a64a8f8dab00ca2684028824b1b5a13dc17a89d11b7126866da8db1282619b48a340c19b7a37541be837301820904155824b048236d414c837306f236e46f0875b1bb2268430485f51bba0c7c180871719a126866dc81fb1b7a0dac2a48dd90eca268402882131b5a13dc4e8c4e705ba33124d0c5cb036206cc01589a10b520aec32589d111ca1e7425e861493570d0417a40c19baa172c6d889ab08d6192c30b80c10b9636c44d5846b0c96185c2e4827503ea0fac31287f9048a378462288850bd23702622cdb91b620dac1bc875b1bb20bcc34282db1bba1cdc64587231b9103066d885c904ea07d41f58dd506fa06b41b981af1b6a0aac14c85eb0c4a31145df87f90ffa0944060866b110a205419482bd0f62088c16283b1070e52424d5c9ab0c493e6e3a187410ec926ae2e4803b1002212c1fd952f1b81022604b861d1f363b04a3e85cb011219242359073048226ac6d48db11b7a09d431280390ffa1f5ca9995291b5526ae04b861d0b961924044907304823b0477294c513553b96019802f1bd526ae0d981af012e172c044861d0c9241cc12289ab097a043c120846b1d823b9403094e31d4237d413a80831c421f2c3ea9532a9c73b9403080970c3a172c324808920e609042358ec10a9a09144d592cf097a184c04187cb0f924b1499c83fb07f2160c2e484db1f823aa427d8521226126ae04b861d0b960224324907303fa17cc1b5861513561d943c78664935719241b583730eb61aac1f385b313560aec51050738be60dac2a183730cca54e430a878f0eca1ccc3c44ee5812e172c044846b1d823c546fb8ee5109a0fec2e285c91e9a3a94a718e4d20e63cf2772c7d31dca5234a8f8e22a8fb025c7cd8ec10bc237fc6e68f21005e51f475686250b92200419295312912523402f8e292a523b62a98c42b1e8151f66e6953128fa54dc02d95291c5154de2eb808908d63b0479080830f964b141fd85c51f26538c72b90731ee9538e02894e2a8fb3b6402f80831e821f244dc85f10cd6227c7144f9b812e17841be836b050e54dca3e8dff2a6200bca9e85f928623e6aa9ecf751f2e3d04a9dc06126820c62a3ec09706d60df414382410c3a17cca3e553986fa0dcc0d981af097a19a408782a8aa6f178404b836b06fa0a1ca988dcd2a6e09046da55379b8237241258db9276e377475e8de0aa6306cc0d892f3298a37046de952f884e3722a62d4c50856110479e54c59e2a10d478e45e1812e0df40d8836b03661784a62952f2a624bcc1438ec0aa6354c4a9ac44b08863c72a98cdc1085236f2a97c5e12a5e37142228dc8aa5f17842249523886e3ce2a62c5e11f6e112c33b8f7ca85f19dc7a44ee5805e52340418e2300be0a9c76645e18bc23cf42f0942f036606c49798f1d1dca1784a62942f1bf600bc03080830f964b140d981b125e618042dd83fb08d611747c3857f098550be2f0942f1bf53b062ea8ec0a85f3b942f0942f1d5153162f0867f1eb150bea0e867700be016c7be8ed52a52389a94dc1231b893ede33b8dd49e1302b424b87dc9dcb17846e44ebd8bf250c2643c67f1b89178604b837d03620dac0d985e1190e36a46de85d525e60a1c6d894950cee4b9c6ea888f0c3a3af438f8dd91bc21d6c3244ebd836606c49798db10b7a4e5c6e04c879d7a321c6fa94850cee19fc7948f191e6a3b943e493391e2a179418c88b31f823cc479684fb20593b96a4689b91c41321e04b837d03620dac0d992f3050e321ca4281b303624bcc6f585bd272e37da643cc87036606c497985d50cee19fc75a81791d8311fc0444ebd812e0df40d8836b03661c4c392871f0e3250bc97982871d7a3b047058f091d72507433b805f00b63ebc7728e330622263a75ece0f1d7a507433b805f00b63ecc77495291c693b060d981b125e60fbc94d88411c263b04a0e867700be3eda94dc1b303624bcc94d8e13190e3b0294dc75b0baa0fbc0d881b30c9219342d5929aa85f15247788f2d1e6a531479845e1812e0fd42f087130e4a1c7c38c942f0a9236e46ec8de11bba53162e988410d0e1d6ca6284f2aa27544c2fd85f91dd1544e7d985fd1dc150be04b85e1010e00d438c871f0b761f2c96283fd0a4250bc2f280350b760ff426d9516a85f00d42dd87cb258a0ff426d87c92672545c7e0c061083d3c467828f0d28623c422f0c5bb036206b42f08605225a223c44992c525ce0c940438da91b5a00ec31283fd279a36c426d8dd900a23ef6177816a8bc3177c2f085e31f7a1f2ca1780871f813ef69628fbca85f021c6ea4fbd8bce17942f185e10bbe16ec30095131f7a37547e0cddd286237827dec03528020fec1fe846b09b63eee7e08faf1f7650c47de4fc18ba63edc7d9942f1f813ede2e9868710823edc77695198c3a4d4aa8bcf511eaa21047a65513a81229646e08f511eaa50043988f4ca8130fbc22e53f589fe2942527c1b10366))) (q (ReplayFast.packedGroup 6 0x8142448f150fd25184794420580ae290c4c2836b06fa080c14381ad040a2f2458289ad194204b4029840719520ba44c78e4c840b0fbc1b5837d04060a1c02b80970bc201442e5854d036206b40d98205005607f42d588db126e26a4128812d263e26d432489f9034a263a4fcc02f1d9a3d5402f875b2912171c7a6420586d60df41018287005e015c0d68053080a102c5818bc7194a04b44c78e4d028e021c3fd8204931f00bc0d981af00c25184a4480830b061f2c9738205022e260c0a38e411cbe08ac4c7498580ae178402880970a9a0df41b585430a9226141438ea700c200bc2e5946101063ad43e4861d0fd24ce43249337018231da4c2ca43005e015c04b85e100a215340d881b325e612244fc824104963b3477a805f01061f2c3e487cd0faa19ac40a9533228e26124fcc02f00c24d04030854d00ae06cc0d892f30912290c01785e100a2025c63d808328c21f2c3e687d5102a54cc4c2c24103f606c40d989850c3a17cc3f48669041e0834149802b13f20af452283310c2629c263dc02f18f526162a6837d0a860dcc2a481b3035e0aac4c24c7b80c209041258ec5289a17c44c18e1e98ef01846464a43810e1f2499c866b0f9609d4137802f00ae025c2f080510b96290c63b946118f63ad430e87e90c924cdc0608c8d9d3651342f889831c3503061f785f303620dac1bc8549036607f49a9802b080a030430a4c7ba8c24b14137802f0a9a06c42a1854903664bcc24487e91e520fec2c1934309264bb44c182411dc131de13a826f0a9a06c40d98ea525e612243f48c139e92451c1208ecc9487015c2f0805100c2017c76682411d4902fe017808080a315340d881ad036637fc6e68f5d1e8200bc21883ed00c231dc63d82751d5a07ec979848908b63c846098a43148a02fc01580511cae4f2c0a2d2c50f6a05141fc4c7b9bfe37347ae8f4118ee0184218802f0a9a06c40d681b318f63ab40fd92f30912116c7908c131942291401580510432395c67f8147191702049a383f898f731dc0308431005e06cc0d79461010652247c787cb0b061f54a998e291306045c1538ed898ef0184218802f036206cc2378f2125e63ab4a44858309524d0a044c43d011105a60b484f298eb0a1c3264c738b020f9c0f94c71831a06aa623c4890c95274633c8dd49373020c9a891469343014c72847a180be505c8a340c18d561a4c39b876481131894961945280af178402b808906fa0dcc7a080c10bc2015c6e680891f1e37fc0d981af1eea10d478481171c51015e044837d03620dac1b981b300ae0a1c97987a11b5237546de8dc104820aaca978f092a3e36aa4a0cdef1dc23b347848e1c8f4302244dc87a106fa0dcc15781b303620dac02b828703f606b4107824100565484472894113ae12f42b089da8f4306cc0d8836b06fa015c14392f329890cce155951e818700bc01a8df480af02241be837300ae03064dc82ae80af022404b80c30182015c19985cb2a3e26840f587a12a4227423d0c36b06e617dc122861507ce1e8426449d1a98a2c6a4d0c0572a3e022404b80c301820ccc4d094c518e9268615c81af056e326c623865b01fa38ba199c097018615341be8373259e12f44e882af06661d063a082b9056e2c023a0c74115f50cce1be8373055e108c04b80c30b960dac1ea89a12a4217dc12292d90c2609041f382fd1dca322c04387cf10520ccc16a8c710eb64b4c3244c7188463b9404387c926721f2c9628c8d1c163a84a008ea8934306b459286998aae2b1202bc0970186172c0d881b30c9616a42d5802b00ae1a623a0c2bb16311a6604b864d06d61a643b281b30362172c32585a90b5600ac016859f01860304044837d06e60de42a487410482014410982ab09ee331430a87370f3a268418f952118ea31c466b855919b131c615d8c7718e631c463d832b07ee3bc263acc7505763352662c4232a3e3312705cf4d1f5e1ecc7194cc5810e1f2c9628e531bea33147054e539ca633147948f15288a3882729cf4d1f5e51147194cc59a7250047294741812e1a640d981b10b96192c2d485ab005600b406180c10e82108c6468ea11d523ae4043934728011d061b58699012e030c0d981b10b96192c2d485ab005619343b2859f018202241be83730c2a094439b879d13420abc3a04c8d9916021c3e592e728c63cb43128e0a8d3306cc0d7947b0d31322e6f98ef51de23a740308c458b92522234cc69901120dcc2a180970c9a1d6c3c581b30362172c32585a90b5600ac2cf85a7018615243098c450e12292c952851306260944028821329f21b42622c37d01120dcc1578097036606c42e5864b0b5216ac015859f0186150c1bc8549035e144462280578496069402b4c458e820c7c128819500a206aa3a0c37306f2090496c8c4500ad1a6604b864d0eb606cc0d885cb0c9616a42d5802b005a167c06180c101120df41b5837306f21854399874107ce1a64120805713420abc96c8c45832e0c824d0d4c502464a545aa4699812e030c060808906fa0dcc0d981af055654444d08fb31dc238bc2f7869893433bb42f58e370d33016c44f880d064a531404140c38b96152423f844f21b21034325864d0b3e030c36a40c1811237546d4837d06e603046da82ab0bd6547c6d580ad00ca14cc30bc4971b81030604480970b9636a4060864d0c92) (q (ReplayFast.packedGroup 6 0x3b3417f8c929367025c028805710ae37d46f58dfb136637ec6fa81a9034637cc3e08de69367109c6fb45e180a202742f0409993660264214843f1e7926ce78a8f2108663c7204cc0991e8117860d881b30bc2166c2ce802a8bc3025c028837d03620dac0d989b3005616a44e8824d0bc127460d981b1136600ac2d480970c9606cc0d889b300561efc04b805100ae215c1be836b06e60a1c11f89d113ae3c5476489db05563ca4a87829913ba38824e8c37d06e627447a08ed906fa0dcc1558f8f2a1e0a6471489dd892e277a4ebc37d06e62774155950f2a42275c214942e93bb1efc4edc37d06e62746a8d82a90d0526ce04b837d06d607ec2d585e090af1754024845110ad02662138f7480af014402b81fd135a025c04c861d0a9a12241be81b106d606cc11f8287013a00ac2cd864a9343027401542e9a5860fea04cc9a1013237fc04dc6771c0d02660288057134208fc17489b30a9a014402b81fd135a12244d0836b06fa08fc14382e9012e274404c809b160d0ba67b286771eb9026e17489db08de328c04d8ca1084a10ec7a049db9e2a124479449d1836206cc015859b0b52192a4d9c2750cf23ad24d0c051048e015a429c9d11be9015e02b92bd00ae047c02840a18a9a150c2a48df704ea3a9a02bc85306d60df44d9828700ae014404b8373055226840509521136a275401c827513b652543fe88010fae212c4ee8d63277127762ea8049135a236c053841108d654cc71149db9c520a5c76c49d59d360a5c70d49b58c3a4fda050c9a106e60df4154885306d626cc14380a1133e09d475240c19d36450c75640a180ae0dcc1be82a910a601442a681b1036626b424480c1014200aa4d6c1b103660fbc024802a9343214c6fb44a58f1e1d92050c54d0092122404c8b1d163e12940508b1a90a7015c028837d03620dcc0d989b513420aa44298def1bca124c14b89dd163e0264015485386e60df44d082a90a9a26d41b589b3050e015c02889f913aa12244ed846f135a214c13a8ca10136328a429ce9b288e386c2f88493015a0a5c42949ad836206cc01589ad148629824eac37306fa0aa44fc81b1036601243df802b0b5627543349520948709d42498e1a93ab238405389d493f306c40d9842513b601243df802b0b5619a4a90899f13ba09d483d49db9d423884764827509260a5c63c433386fa0dcc19949d184ea3a824dac5a906d60df44d98287012e166c2a683ef188d26ce02b8051012e15341be81b106e606cc0fd92f3008e12243df802b0182268415489b3136a1a0ca9049b593b6277c23784931c4126ce6f78de51353124c14b89de9343545402840c180a237dc78a846f1206047c766837d06e60aa4711829713b5015e02b8f38811307ec023802a80af3b440288057011237e402880c1012d1786143864a818317c403681b3035e045c71280ad27f614cc403849725ce3d9430e86690be61efc7ae8047292a05e2044c37d06e6047c1544057a57a3b446fc805106fa06c41b5837303660aa4712829711ca23840158047050e05e413a8afa80a30df41b981b3035e015c0448f3901823d9402882ab1da2045c14c812d1c4a125c58f405180ae02246e28f3900c226cc6fc85e100a206c40d981fd135205e413a82451df226d44d0802b07de3c642158c44934301844d0805308563c624dacef91ca251aca3649a184ea020ca4487cb0b924b9c78c946d134126a602b85e104820142060c9a9012e18742f0805700a217cc33480891b8a3ce403089b306fa0dcc06082a92a4e3b42060c0970bc2015c028837d06d603041208286818318742e587e90c92030499b49a980ae02247308dc4931f3c54030849109263ca4710861d0be619a415395271d910226044898f136612a44d442e985d237da4d9c1b103663b9497980c29353263c4d48df70862015c044846b012e178402885cb06d64d0c2ef85e90be217b47038def1c1e1874a9581fd2862191c09689090ecd26a62f0805700a2022423789a908d6025c2e5837d03620dac0d98679096a3ca479a861d0be61fa43328647050e1e440fd8a7d25ad26a64c7802f00ae022423585e100a2025c1be81b106d606cc97982870fd219e42598eb51e9201849a185832911263e044846b0bc2015c028809706fa06c41b581b31b5211bc6de92f3050e1fa44e84089812e178402b80510a9a06c40d98089131e36c4979848913a217cc0fd85cb13521874332864706f215242578de10eb650c43c8869314de16ca4d4cdc1036606c49798dbd084a11646af498f86d60df41018287011236a413a80970bc2015c02885cb0a9a06c40d6898f1b5a26a430e85f30fd2192499b80c100a6081498f816b13630d4c12849a99b8206c40d98dd50922329c4d889b328424cda4c7c9d106d60df410182871b5209d404b85e100ae01442e5854d036206cc30e85f30fd2192499b80c107de081498f84051b9200ac4da84e3130b37843ad8dd8840b0dac30a8f9b04a1022602b8e6100ae17840288089040a37da174c4911c0d081603081b1036608146f592f3018637d404187cb258a0fec33c85831c0e4d0c249952b1bc9081603080970b960df41b5820300660a1c04187cb0f924b1499c94651bea19e4703861d0fd219240608def289a17c44c18de48113178402b8051012e15341be836b005e26141018089050e) (ReplayFast.packedGroup 6 0x22222dc5bb006a116c1fd458d86fa0dac0d681b301de03cc026828888b700d403093d0828b023c7b081b1035a06cc0d7858d08b63d146e883ed00c2025ca3f8f25085600d409492bd1c5a131423588f7010623e45668ae90f96012c07d81451cb51f6602580ec8b1b023c7b0845b1ba23d1401d947f1e4a10ac0948b6888b70df41b581ad0366093401d8289024e010c076408f8946116c3ec8e03011e0df41b58289024a046222dc45b1c5a374402d808f1d6200cc2c6808316361f2c3e48f0125ce4ce4a318fa31e8a124c9a187b3083617b47cf84fb1f4e40b47d54b1b9e8a023c758803308b638b402d80830f924ce4249944326861ecc20d8edd0bda3e7c27d8fa71f560c4481749a98b9201044c1d3492669116e04787d91c06128c1be836b0512046c08cc54d035a06cc07980ed009e121a047c7d91c06128c2a681b10366013422d8edd1636023c9798f25090e4dbc7a2806d0be226a408c8dd1006a260a4d4c7d91c0606cc02681b1011e07ec0158f4508b63b741be83731c5a0aa44d4408f811e2f1c744408f9e8a2c6c22d8edd06fa0dcc0b68c451c5a124c154808f269931160378dd108b63b747a285f100b22c6c3ec8e03035e021c3e4866b044a0a4c5f0c11b02252f1e7a28b1b08b63b7403a90331c59023e1be837301f2124c14b807b0552023c66e4b1b9e8a10b47bc445b836206cc22d8b1b1ba201cc9798f25084a3d1258dc58d08b7116c02c807700e638b46e88f45092609047c585e526cd116e3ec8e03009a07ec25181b103664bcc0158f45163638b42498a49047e090422d4b1b8fb2380c0d9804d094615340d892f3090e275e08d936e8fb31f6471680bd13ae3b7403b803a93af2c6c4eb858d1ba12c6e4eb8dd100be00bc3ec8e2d01061f243359339035e3d147bc85f127c6501c20f822505fa3a2427d82932785275e3ec8e2d017a01bc04b4089836206cc04447d98fb2124c7a247d98fb23b7407c84a30a9a02f4245837d06d606b41b9828d05520a5c5f08ce5018a31e23ecc7d91ba202f403980968fb303e4251854d017a122c1be836b035a01f4146812d13ae3d122c6c4471ef103fe0fb87d90cd6089411080ff0b1a05bc3d749d78926275a538c431192129867b291471da1293e7a48a439d1a3b8402b8f7c93f305d43708e9293ef4c6c4eed28707b1276e36a849509263d224ebcad1160e03145bb4847a4e62b6236ac54d0a86152471292ed0922388a299c1ad035e07ca102c3d503e5011e01d85331b5601dc6da80751b5e1b54023824b1b720bfc6d482051ba209e41b5837d051a0de41b9831d15fe048c4234047807614cc6d58077040a01646e88da91b8236d42f88db104121fe433588470246011a423d52d1ba1081636a803b0a6636ac6e080771b6a17c403a8daf00b20df41b985cb040a3754155829913ae37842fa87370c2a108c6e4914727d24352102c61d0daa17cc2e5803b0a6636ac03a8daf00ee36d46e0801d003e0df41b5884704960a1c3248205084622246ee89d1a8621d9a423c61d0be6172c03b866904a2211c137820d00ea36bc6e080771b6a36e443f8809102a0bfc1bc8373063a06b40d78293020a0af43328b2d07aa0cc46f08b4f0f2a07ca423c01f003a18742d9800f06d60de42a48649108e087236acdcd190e00ec2998dab1b521b5414989d08dab36ac03b8dcd04b21b5433f929a93af36bc6da8dc10a860dcc1bc85491bba0c9c28d8503060a333236acdab00ee36d402c8dc10be2089433d8dd1100e4b9ca4a8db10bae003c4eb826f0da9275e6d580771b6a01646e085f1044a202440a82bd0cfe0f546e28de1035a06bc2bf81f293a306bc4d9c123022514ce2998dc0900b321c6e646d586a60872299cdc901f200ec2a185490a6636d403c8daf0a2613fc36a8dc5025a201236ac03b0a6636d403c8daf09fe150c2a485131b520df41b581af0daa0a4c14d8dd513420a346e88279189a03f465849a18bf61a0a36ac03b0a6636d411686d4908f53cc34994310ec91b5601d80791b5e13fc2a185490a261b546ea849719d11b562fd86d51b9a1a0c33d8dd08dab17ec2a18549007601e42898daf09fe33a46d784ff0a8615242898da90daa211c66f453381f200ec10f837306fa0aa414b85f11b5202b402c93fb0a6620342498497105a37146ea86d527f2377408a87771bc11b566d4837d06d6150c2a48433084e105c6e68dbd0be6045436a8683051a374413c8c7d10a71bbc2884847889e36f434188471ba1178621a88ba80a301446fd805789fe4092028c031034a379a023c1af044a0a4c089403b80a202a404b805100ae215c1b5837d00760a1c10787bf042207ec64185e10c7a16cc124824d047e08340d6854306e60de42a481af033a068c2798099063a144c5268955131a27dc5068a4f028e05d471c403b812e014402b803b008e093442b81b1036604ac04c88f88077025c028805710ae06c40d9803b10a604ac46d88df134100ee4d9803b00a2015c04b88570bc2275c4ed846b0c4a09d43fe87d72a6627424edc54d0a86152475484271d4d275e0d88549036604ac47c8b03008a214c13a84f31c7a41f475442e980821724174862493a3014402b809710ae546c7138e21035206740d1809700a2015c42b854909e6109c72684e1013201441b98379048e0c7473d80a11dea))))) (q (q (q (ReplayFast.packedGroup 6 0x179402c841f09f6087c02285d7003a007c1b5888121aa544c6238c491efa3c747c1861d08fe08d2624c21f2a2617940228f191eca3db430e88971ed2359c77c8311205e3dc2623c21f2a261794022801f0b760fec1fe846b09b6311c11e8f10988f544c0228d671f7531162f284371bd2021c3e4933921aa37ea456c5e5086e00ec02c804506fa0dcc1548c45005e37946f788ad05422034703882d0c3a107c0448dfb09fa383a622c37306fa0aa401d843700b201142a685430a92020c3e4866b188a38748a392ed188e38d42fc8b1b1c6d311ea9d8e26988b10dc01d805901061f2499c866b06e60df415487b3086e01148a189410c3a19a4a89953b1da92f1e2dd83fa949700ec02c8dff1c5200bc42a80830f9219ac5258e8500f23b645b6c5f1113d292e7148dff007601f40b68a4b00f52c6e30e87770ccd292e02288551e123e3c4e9c5fb0c3a23e61168668846b274432340a180760164022837d06e63b9445c80830f964b9c050823508b708b415440a19e82028443d8ea4846b00ec03e8255046a016477280451172020c3e4933911f2116c3e6941d013523e601d807d04aa08d403c80591dca011445c80830f924ce43e592e7003a3ab46ff8e291d0a1894a448f0911023c842e38f8f1f2e23de6b58f9291734d5442a8f410892110c79c8f151d8250ba42ac437086a3dd23e6ce1b0f663ad23dac4972685163e381851a8b1b3b6433b8ee088b71a0c02242ed88fe4ba214fc5d507de3aa422581fd0a9a06c42a185490366014c0158ea700f2179473584ff21aa2154971829f294a105423f845e853f136c27785370e3e3ae20b8c125011600ea047c00f008600ea046c48326dd02262fc8668808b02240478f61053e37447a284551f1617947bc808d1e4a05c475885c90846011442192c52672223c86a93971d121c940d08f00808b02240478f61053e37447a284551f163de40468f2502e23ac42e48041084606c40d683fd2266136c72d804502d6069c16a8f010e4a4baa14fcf791e8a01840468f2502e23ac402080890846150c2a4829f1d12144c042808900fa023422e8f451e4a05c475885c90082108c1b587cb0f924b1499c940107fa0c6486a8fa309b63e9c2f485cd0d0e1ccc5258f9f0d961ddc963429f9e8a01840468f2502e23ac42e480410112108c0cb8e5b226606de9a3907482e3023479280890846023c7b081711f1611546e88f791e8a00d40308241010a3b743e487cd0cd64c1a0b8c08902e202a46e841719e8a022404680611e4a00d42118083053e1f2a0a2c29316d902360478f61011a380c0948144811b023c7b0808908a237447bc81711cb6023475881b303624bcc0178f4500c2113c7c585e5084606b40d780850f9219ac99c90d5083a3a2403a80791c5a3b7411280fd163606dc5604171811a3ac402a808f1ec202242288dd1005e3d140308f79089e3e2c21181b1035a0214192889311663e8c07fc4ef1f7902360478f61011211446e8802f011a396c029808f1ec202242288dd1005e113c7c585bd1e8a3de407f8fa302df1c7c8a040ff811a396c0478f61011211446e8844f1f1616f47bc8f45036206b4277816b05da3c043929140811b023c7b0808908a237442278f8b0b7a3d1403085e51ef2108c83a91410f921c7c392871926723e8c7808fa71f82435427d82d7287a3b72044c08902de0234716806f02e102b62e382df267502360b78089011a3a240388170811b116c7928089001e023c7b080ad011a3744019802f1d62380c2ee88b8811b0224046858e815b02240488dd1011e3d8422d8f250f6a051470180ad0b1a3b74044805901fd1ed62c68edd08b63c940448059001e023c7b0808d1ba21ed470180ad01ff0a5c07f47b5a8fe22e42ee82548b1f16347a2816d1dba150c1b983790a9206a47bc85131e020c7427f82ff169503fe07f94728b1b05bc044807302e33d146e884351ef105be044808f1ec20df41b581af0b1a374447c807700f238b47a28e8911ee04a41468e03005e523405687cb0f924ce4116816f18a6312415a81eb18b505be1f68059046208b40b787b50b1e50ac4e9416f82de05c466480fd083523de04488f91e8a0fb403c8e8900ee38b42c68dd108b63c9402c808f1ec206bc0a28e03005e52340568ae911ee1f2c11887b502de2d0a47cc58d1ba2116c7928089011e3d845e38e2d02460514701802f11f12f1e76e858d1ba206bc22d8f25011201640478f611e8a17c458d81451c0600bca46934315d21f2407e8b6d8cd6089258dc08f1ec204a47019525113d1636044808f1ec2150c2a4807102563d147448f790a262db222dc0890b1a01cc6e880351e8a116c02c800f06fa0dac0d681b301061f2c96292e71636160c2f283fb1f1611ac1208eb105124cd407a950c963702242c68f4508b601cc6e8803500b2020c3e4933900f23a2486a8f788b1b116c044858d1ba200d447ccedd1ba23d147bc87cd80b217c402b8e8900ea38b49d8889e8b1b3b7422d808906fa150c1b9854900de01c471682a91e8a3a247bc8513052e13fc66f445b995a3d1204bc7d70f99022604b808f1ec204a40448f44828b013c240936e811305147c5808f1ec216342408f250852023c7b0858d09023c9423581451f160df41b581ad0a8615240d9845b1ba2010c0768f79033a0a24744851327ea) (ReplayFast.packedGroup 6 0x3d4120846b0906106ca3283fb1c363f642c1885488370fbc03080830f924ce402285cb0c3a17cc5218f19131e4d0c20d8a490bda13ec3098f31109e3cd2525c04502ee1ed4525826f050604a41f7805100fa311470d8fd9092611645244c4580c2020c3e592e7008a4cd44d485831e32263c9a14bc7808a05dc08d8a4b835a06cc077864501d9290e00f935e93a717cc30e85ad0b5e274a4e8c61d06d627423dac03b008a01443da88f900ea01dc2f9861d00c2020c3e493390cd619a433282931f5239bc4408ee90eee3bb247cc5f30c3a0df41b993330be6187447c803a8f6b018404187c9267219ac01d805114861ed403c8a4b0b0617a4703948904821f32525c06101061f2499c9343083e292c74684ff1ef9292e24b8e1909fe389a521c06101061f2499c866b007601dc03a8941083e290c8a38e6f09fe3b52521c03b00ee01d452149418bd217c477047b5928254847d4433387f64b0c99a4235889e4ea20bbc00f00760134025804f005a014419987b5149608d4122817700c231146238c49010a2f1c3e493390f99312679494251c41311e007803b009600b472f94251c2d311678294251c3d2f1e9a480c082ef3c547268ea502ee3bd2538c11b26d529863e587c925ce4ce420e85830bd24cd475a4235801e08d401d4a4b801e00ec02794c48f6b014419985f7001e00ec00b80450b9618745259352866729c4007803b002a005c02280510b962984007803b009e3b24766842b005a3b8419985e90f6a3872538c00f0076013c0288045043e017ca628a71066654845e387c90cd6451c11285f11e912f1e016808494e3003c01d8015002e172c530c61d0be616cc525ca4b1171293e2f8943a9497187400a801713a70dac33289d193a2292a4d9c05f043e020c3e4866b2672451c530944d1e9123de00a80170b960dac30e85b30cce311445cc64701d219220bbc5c902ed03062e4940e80a3011402880c108464484a9a80c100a2011421191212a623c823dbc1290119163623587b6847707ec026802a81830304028823b1e4200d402281ad03663d04030858d1d5a0a0c02680f501da11ac24180831eba1f2c96283fb0236160c714885589264d0a2c6c06104763c842c6804b1cae1724030803501061f2c96291331ee9163611d8f21053f172401a81ad0366020c4d487cb04de4b14a4380f4847701140d881ad03660fbc0278485224203d49b7826f05063ab4019823b1db207f40158f4100b201dc03c80831c523a143e587c925ce4ce499a87b31102171c7c78f972a2623da11dc03300fa017c04187cb0f924b9c33593350b06227c714811d08bd08d608d81af26d503060288045046a08ec0168035006600c4050867f00fa01140d681b30fa2215407a82831d4238f42ea841509de3aa414f8eb901824d14459423b8cfe163402281ad036622e403080830f964b1497389d301ea26cc137887b047621524e9c46b178e1f424d9c06101061f2433587cb25ce4b14022861d00fa06b42a481b301ea09bc141887b0476030475081fd0bf60fbc2ea84150c8e0a7c98c84f4917301140d681b31e72120c046811d01ea388c137828300b63a9404187fb10f522b602d88ad0236388a2c6c0450c3a003c4d9858d08d6037445c92c5178e19fc3e849b3809a013c007826f01b622e496292e710f608ec75048b9a79622b60d981af00c2017c02d8ecd1c460a9c086458d809a012c027858d0f96021a2c6c04525ce16347248ea10b7a082c32582df0ba63cb22c6d2c5047508d6028858d285e01140d681b300c2020c3e592c525ce19dc456823b1e5208d4242887b04de03d2456c04f04763ca242ac7d1035a06cc0a280ef01ea047414181788fa3120c2428f188b1b01140168035006619dc11a40a18a9a06b42a1854903663a9c0508f14846b06b40d98f2901423ad20a2c1ad0366388470d80a1890a026e14180f480a300ec050807700a2163401d80a100ee01440228145046a1f44017809a8fa300ec02c80830f9219aca288299007601dc03a8a4e846b00ec02c8dff1db23e3c01789b880a301140288145917221544568f4080a30284022861d007601d403b8059028a01446fb8ecd1cf600bc04187c90cd651449d7829301123d42028c03b00b2028403b8075008a187411a81450bca1f446f48def279e01446f947d1835e00bc04187c90cd64ce43e88e6f28a20a4c4d947d18bca011430e888121aa1f44a28829301123e0a3e8c653008a544c77494311dd905167a08dff1db23a1401785f11112020c7cb87c9028a022211ac0450c3a00ec050807500ee08d44e987d11e823b64742888901123e5a3e8c2350fa2028411a89d3008a187401d807500ee02245388ecd1cf64ebc7a84a718076028403a80770cfe3b4473f88891ed9274e01d807700b20a4c4e98f411d9a1f44a2849d3807601644e98dff1db200bc2f893b293a700ec02c867f1bf23b4401793b128a108d653895231eb90286050823513a63d02622ca4b16361d9a525c54306e60de42a486930eb61e224e9ce231bee0114456948d0f9219ac8a18ecd0076274ca1748ad88923ce4211844305da3c5211ac0a10076016452584370bca22b403c8c45005e020c9a187cb0f920c9496293391126311c11a86771c5d08d603c8e190ca619fc11a4c47807601e40228493092e08d44e98e8c846b)) (q (ReplayFast.packedGroup 6 0x11c02281b10a8615240d981af092610b48198db503fa09046d881711b7a0fbc027802b00f236bc28984ff18c608c411680a10f0505c66e48dc5085a150c2a483f508b209146dc87c11b5a065c6d785130f7903d60478051100a030e028808f1b82014404780c31b9a01146e48047086617943db804f01e9030e022808d06fa0dcc06182af0c3a0aa4028808f008e120c6e485cb048251fc3f486471b6236f46e0826f0082109c9e484df1309030e061808d00a2023c023804502e208a42fb8241053e23dc3db429f848a36e4023947f1b7a36c40fe8dab1b9206c40d98dd50536185c6e0842713be1f04015804b1b5908a6028808f1b9a3edc0b889a1008905c6028808f011a36ac6e480451b6a0a5c0328dc11f52203441681711b9a10cc15093f91baa50d46ee417180a2023c0228dc9011a36ac6da80651b82011ca3f8dbd084e0a844da8dd48187023c0288047008a003c3db40a185260a6c14b8dd5134236d2046c051011e011c02280a1001e030c08e808c8187014404780a11b82372403a8daf00ee36d42f88059008a37142169137280e22246ea88591bba203c2fc8fa905262c6c6f040a180a2023c02381af26d60144047811b008d026e04d8f3d1e7210e478a409b81363c742168f188137109c2128f58811f05c40478045018600ec050936f090a026c123829e8137030c01d81af26d6030c01d808f008a16340d9837d03620dcc154809b13aa2384472802a8137026c2118045011e030c01d80a126de12141fc40c38126026e04d80910075026e04780450a861524050858d2242030c3df807300de01c4289822907f202642f9809a87f306cc0d680ed04de4dbc235816b0835030e022808f22420284061829fa6de01140d981ad01da09bc235858d01320fe47568f2102d7172414f40c38122011404780a126de06cc0d680ed0c86185412782470362150c1b983790a9206bc061802b02d61cdc288831f032a1ed43cb86d48f6b06bc0d885490a8614441b98379063e06540b581ad03e61e5436ac1af11b2245447789f9125d05ae1b581ad0a860dcc0d78c7281870dac0d6854306e606bc6398045036606b4076936f0c86185438991210b1a06c41b5854306e60de42a481af0e7a1cdc27882f30a220c7c0b581950daa4e0c14980c311d61ed473d8e771cde3a4c7408e73084e4eda3dac7b505fe0c1478647b59d9a3b547648ec51dd2390421688448dab4dbc02281b3035a03b431e951d013518960ce85148b1b06b40d9828301d9106e78a8f191d9240cc71043f9835a06cc077846b01da09bc1fc85bb053e43321fcc67f1e310cce0368a4e853f0104199417780da0a8207acdbd01ea0144094804681eb16ec0228483035a0234079802d009601341378dad1b62021c9e4880125ce139c425888f1bb218142e987131bc21d6c07a41458be201b43359361044903d602085c928ca0ff423584db27a5030e76881791eda3be473f8f391ed217b4993409b813615342a185491dc23ca47b28f4928324bb204dd52106fa0dcc155809a8143049c04640878082172499a4051808a05dc0438051298a08d4730409b835e044c58f89db0daa125c79c4087808a01440bb80a1013608d404385cb1e2a030c01d801f003a016404187cb0f924b1433580f500ee3b348a38f490c3a17cc33285b30cd2274414986470b1a089207ac543010e15342a4804500a205dc05082351e2a030c6fb809b0076016404187cb25ce189475387c90cd623e460940c3808a06b40d98483011a047407a8e230506016c14f8ea48143021c79c80c3010e011402881450142090475285f703fa05dc2e5861d07f23c541f784850b66274c32343f9853e016445640a1810e05140bb804500a206b40d98ecd00be106c10182830142092c07a80351dea11ac04187cb0f924b1433583f907f61f9426d85c52a2d106e0438ecd00be05140bb804500a23a9401980830f9219ac8a38f490c3a17cc14f8f15090a275ca8e4145810e3ce401d8059010e01440228df7005e020c3e4866b018617cc47c807700ea3b3473d8f5528624ff47a840c38cf23d22043c17700a20114030841b005e026c0618df91bf6021c3e4933927f2383c2fa86791c0e50c470940c3808a01440bb841b013600cc01a80030b96030c0bc8ea107de12149b7811b028a40cc24987dd1d363ad40fe85f70c3a199432389d10b65030e022805102ee106c01a81ad03660a0c12080f501da12143e88ec92066046c710409b806600d40d681b3046a030c75084830135106e030817700a201140d681b30f6a106c42782350906023408e80f504de0a0c04187c926721f344d48e210f663ca2427c41b0f6a01840bb8051109e090442a80830f924ce43e689410daa276c3d98f649283018404187cb258a01140d681b3268629842f4826f01ea11ac24294651e5121560d7807714e1213e1be8373035e0aac5f0894126861b544ed89b31da1106e3da804500a2172c30e85f30836191c324846b090612141378283109e011424284830be61874334829310aa08b46224855808a1214030808313521f24764866b1f51213e030807d1fb23a8404187cb0f924b1433583fb0b064d0c24986691c360a4c1538fa91d35106e02885f3008a18743da806102ee172c03e837d035a0dcc0d989d31486020c3e592c50cd22f1c15493531496) (q (ReplayFast.packedGroup 6 0x2162817c5ef044940b61668858a04b03e43ee4fd98dae52727e7c3b90dc24de44ed4fbd846e0aa27ddc2cd0701384e94292791c260ddc7054fb784060b827d9c11523693ebe2e8828a9f573d142a2931e9f530eb41ec4e0b877e382a63ec3b718f93e9e2ca86cc9f470ee4a2f4f9f82ea0c24a4d81c49f3717343664f97817a123a7c9c3c307cd1af635e85b29f1f008c00a80ee9ac714fc24447798ef24a7c6b14ecd87e60fbc27846a9809a012c17846a59d9a20d22c2c6a90b0a1a927c5c3b328bd33263308cc89f0717ec3324f7d8db6479270cc3531c313de61df81c49ee30e8436387689edb0efc0e34169881605a2559cab30cae29f27b4c42313ad35ae2d185f91ad600aa7b0c5d10b9a0bda7a8c65301f20ab27a6c5a70b3e1c327a2c40109e53ce62e986489047208c45b4f31994a1dca786c7771e193cb60ff81fd05553ca62b5878c9e4b0abc155807726d53c862eb86489e3b1b843ba4c5b858e1afc3578c5a9e231d54a014f0d85460c7a784c65718593c16266840109e106462cf8648831f06440c7802a9e03195c6594ef586ee0aba70cc2c71c3133fe3a98cfe9de3012c02682f69ddb0e84252c6bb09493ba635d878f29d138a696386391c5137d61cf8df49dcb45642824e2389aa153a0b1c39f02c6388a535ca6b14de00aa76cc6c11db1384e1df928524f2384a770c3cb29813b7617885db05e93b660b3928a9dab232c3ba4ed184a6096c03992d89d9b49e44774e2182ba3882764c2c714c13b162b7929e9cff17cc73f4eb98dba201275ac06f00e60aa2758c189296938a63a787d101ee15bc2fc8e289d5b48441f3476f876a1dba72bc39d0432395a752c5a30b521992750c79307cd3a7636b816d27493a6e26986e90d5e36e2749c73d0f45381e1ce8e069d1b0efc9d194c89cdf0efc7374e89858e0c72742c70d0ef24cfa740c6cb05e539fe2fa878c9cf717d43844e7789b2153a739c3bf13b605d49d14d918cb63642737c26305524adc07c865324fd39ae10d87b49cc3526c1854e33879e38ca72fc6f10fa1396e26f91949caf039414343278dae05b41934e4182863902729d3590d4d3946381878c9c9b05b40e24e49870e0e145e84e41817a06e23b7c6db0edd38f63608e3982c20bda71bc20d051538d633193089c67198c3308daa9c5f15142894e2d8c061cba714d29f0ecd389e2fe82aa9c47084c1784e2184260bda70fc3cf0ade4a7c2d98dd50cc60aca70ec6c718c5386e1b8828e9c3308ac3df4ca5994a233270bc18b0a2d384e47790570389383e2a2848c9c17532496f81c69c0f056463b4e038eaa099c1c04dff873a086c35f82f29bfb180412c4dfb899a4e726fcc1b105924a5a306c60d0d7e1d226eac10b1ba937de10c815d05ed37d60b194ec9be71004a7c4def8d960bd26f5c377055537a61cf93849bcf05b40d542e5873a0ddc17282869bcb1654a144ddd86ee0da41be8d5e812b08b404a82569bb30ddc1b482f29bab04240154dd188be11fc22e4db985961a4a6dac633195536c62af8daf8ac6308a209c6ef082536b6164802a9b570e7494b92ad059616ca6d4c40118f613c2662c701198935ae13482b29ac70f3c3a887010df6357e95690c7070134e6106825499ff0b2c1c041c182ea0702674c5990b2a1c32672c04f08291a3634685b299bb10042434cd98fa2022407b4cd78ca633562b783d10f19332e0b381bc9993198c2d94cc58df616ca658c22b01520962656c4cf09e1329e1339458994b1f1c1ec4ca38762071a650c3a301d60a3264dc66128b132461d180eb034a06f2646c3a301d64aaa643c2670c4d31f60ba81c498f715142434c79873a059c63bc0eb037931ce0b084f898c7100427c4c5b8b661bac11c831e8dd71bac37a85b298a70b1c88a4c4d841a096a624c2630511311e01e930487f310a41fc423b807a08ea622c43527e5304e21a953a86c30e2c1b04be18b924baa5e3c43f20b923de36088f6909f17644274b1b877a529a07ac5b901e9030e2e380c294c30f2ca654a4f8122537a525c4cd29ad290e1ce937293f3112c89e49df80824f22130c03f2265019603293fa83f307e413047b183f21ec24edc3b92361275e020946493ab01b47d445898b9616224e9c441280126ce01f8d38910301ac440458d8bae163209bc2e7026d08a62ec822893570e6ca6349a988a6332a4d0c0552729263e3a781ad074e1da431f86390a9e134c2d94985878a4c54a24878892831d3c23f8475269e4b1a47cc3cf0cc608bc95b416582ca06f247bc2c702ce26aa477c3bf0ee122b61d081610d8e0bd242cc22b271d21562b383cb0f11213ea77840c908b1b0427a480f9bfa37ec2a74805a62607123f4c37106ca0a223eec3c71f9d1f462b783d10f111f36360949e8f7f06141e4831c8f7b0ddc1b3820d05111ede15582af01624a623dac39d24924dca3c1c4fd20c91b5637787468c2f191496345878dda161a2f1c3d128cd163602682830439106e23c854e87f300d42dd85e5010a45043e587c9258a4ce41fe85211f810a860e683cf02250a7e01985bd228108ee27182df029504de09b868a8463017ca28422980a642aa0b8c1b1036608ea07ac5e30e2a1812061c2df0415028638f8604811f1ae43b2408d88fe191a028c0750329011e028808f1b8203d40478051018637140468dab1b92) (ReplayFast.packedGroup 6 0x2b2c3c98765258e1b0c31c8cc9198a1e1a1a2c87d250a31f456482c7158e220c3e3834515963a861c192ae868b0dbc1b383451d41205e56884af102e2b1493ed31b0cb603f493e48178aa22b4c266947d15a212bc2bb852f159a3d140a8948d1c3a1004278868b0d2a2b1c0a182bf2a0a205ca868acb06620b8aa86d50d20ba2b72a82d2792a0a52ac56e950d8f264c72a82c573287d393646587f5077e393270ec1611c390fe603083f8988b00cc6224763874a1d8a0e0c3b7038140b61a3902c9c430d4c7104c9b84d6326a6d8c5551b61497e1de925e91ef0e7c47b40c3807a030a26bc2d109ad3cb61be80470c520dac14642d7807a0b5a3dbcf2d0f6d4dee1dc937a93a316844e84e6b8b9a39aaa7fcff50876405aa77c2f329db520c17854e38aaa155c4bd54df831a1f6aa69c7110e91532ea638a510a3a293271ec3571c79531e2918529150d4cbe0a7932ea8db173ca3648b1876222c2a60c019001e03b2672c48519c952d61368626a8c34e047fa9461202d529e2a284f4a93f0e843b4549d86de0d94179549b8042004c078549185964db2a33c1fb28cd52362aa855715b5521e2aa85571835332e1cf8cca9ad313446b4547d8aae154c567547b8886471aa39c28329c951b6027942ca7034e048ea842b23f9519e0ff8288a8cb4e047fa9461885240029c0c437088646ea6a1c5530aa2350a54ac5550aa22a52778cef12701514e3148046a65f1354997545192aa14bc4ba4bdd97ba14bc5f3544d8aa615445bc5377831a3a22828c27704ea41426d0c5cd0ba20bca6cdc5cf285935462aa85511aa1355636d86e11aa931ae9bb830a98d31b7487b482f905e20f260fc5570aa6154460f4c6598d214942958c6498d331a428e8c6a94cf154c2a88a669b27366c292852b1b25366e6d0851d1b3551261d094f30ed139de164837b059639daa1ac1fb2869511e06e802a9ad30b246b4532f85924cbaa22cc090a4a3032a21c6c905e5309e2aa85570aa6309aa1dc5550aa62e02a1cc4d30df21452619c5550aae1544619543583fa0942a18d1ef243a10dc806542f8baa1032672c5d519c950ae1e586fb267542b60d381a12159509617f8596a0e31d441639070a7e707240d54d3f9a7e2b9a6a5d3f31aaa14ac6a554218592053c0a0541d80ea01dc744541998fa2d026a3c5550aa6351a898c39f035a36b69568dad07012daea828b950a5e2daa5c8c573226214942958b90a81f16842ca86ca9d0307ec1008e80a80f01d403781aa936308344d84e818b5e16747404d3f95be0ad45704d3b9a76353c2948d3ea8070eb4183540193ba071a8d5d15f053246aa69dc52f0a5634ea6c0c5550aa615446c053f38a4a14746a74def85ea1a1c76e8dee8d7b0d2c051860927e51ab635686bc9c530f44714413b835e04ec0e853fda6321d929fdc189046e0c8a186c381061a0aa29fbc15b03794fce1198258a6a308c49a889f8a69b176c3664d0d9a1a4d3468a4d0d8d3a34323fdc7fb26694bb61a4822b27c21f7203cc07925b104ee09d838080a34fcc0284317a5da345209dc31702754fd6008800f021d4fce010801b02191a3694f868d0a9d1d8e32086b70ec54c9e129932704a138a60d78751255a38a29e9c56b299d04ee09d93cea7a30d4c109809d04a14f3e34782d2a7970b047cfc3b71f3d40b60bf902ca7931b04a2e4fcf82ea3f3a63bc3a318ed05961d180e502c94ee61c6913c9e3b0ee478e465da8721972709c3c71c25343634d8d0ca7670e6c04742e387060b8a9d8c16d10b9222e16693b0844707dc44582229da316542eb8ed0a7630d2442c42578122095a9d4c2470e953a761e3822b077e216474e831ea5a74ae430e92d2a74b48dc861923a9b6b36d46c38635197d36d63188db48c2f0e9430b53a385820eb47d494ff060d4e561d286ab0ec94e169438fa8a7070e941c05355891a4d542455379a54e19143bb86ff194e4c629b9c0b708d14d9e31d864119894d86010801b02214d7e37793c68dc71f8437153558802132286cc39721b111ee2a7847b09ed4d3634f8d96a6930844321828aa68f1c0c9e353458d22135416953438db61a92939d27319fa49fc67d5273a68649fc93953439aae0cb468e533b859e0c7a999c22b078e39ba996c22b078e4ada798c3b31e61135e26b8692a64f02a430a53238b4a16ac3324e0ba50a49e4705531387064af2983c46326314c1635c92a6a5db0cac69a4d9183f607f41294cf58dee1d2a675cceb1b2233d2975c79d21a533ae32c865719d54b7e02180eea5a7165433352bd87664abe19883d8a53720d493c9454a27b1b6c89e52998dba217293fc32b065e344a939c3311a6549262b693c6a3634a1493c8f6d299203e48d85211815206aa40dd0cd0b0d0d8e40d8362a3cb1ae43a351b18ca60aca8acc1850bc544f61dc832d058223bc931937b118e03e412e8821293a0aa2899c6870e1144561e190d986b20f9a869c35b07cd433631f86b70ec139461e58e50a18f4b1c3b286390c7e434a855c3c106860f9a83ec55d19693ede34a8fb6a0f71ae43b04e5f8f1e397a839c22b255d3c3611587dd055a0ddc78650658c26096282ec3c704560d0c82e87f5119623bca6486d70ca6534a82ec343077e3db40e2903381f205b46f5d0330fb9070e0e1816d29b621643bb8deaa0af0aac1a3903386ee)))) (q (q (ReplayFast.packedGroup 6 0x41d616c82db218940f690c916f284a43a27f7d1c50882481a72dc0330b2d277e4ef90210856477a4efc427086a3ff243cc87923be10949134879885a5332426c77922a91f4e070848e8f77118c24540818f76020439d8737235a183c3e9804910991f4e211942d08221f4c426cfef086a46723e9c24d048e467488e9161085a01b42f891a710ae51fc23a91b3207a08243fc866b044a0194149908502424d540ee81128f771cec39b87d31fde396c39b873b01021f4c7f7919d0c1e46b439991b708a6277c389824722c217c43dd47d38e6e1cec04091ad109a437c8ce8733236e183c389861313be1f4c9ec887893bf136c271942d00a642ba426c73b0e6e467439b873b00c2277c426916093bf020439d87330e6e46dc3098241223a171c0199489207a51fc89091a70cfa46ca426c73b0e6e21343e4866b26724d6c27d85f10e761cdc03293e313aa51d4842484d80c241d40cb90ae8fa713fc29b40818e6e1cec8ca91ad0e6646dc4ef8fef13a621343e98035260e0204030919ca6b717c49ad4e5b833a437a4efc7370e76277c8d393070e6646dc8ca91ad0bea396c8d9824d223a01049e68843048e4584a8991b5226e4672a89c61d028a467272dc7370e76277c33e91a693bf4c1c39b87330e7646b472d9195049a44744ef826f04ee09d48d9903d0906049c32694e901e54c1e39d8737232a4c1c8d65511a33a109c8ca550fa32e109c8c654cda3a6109c8fd548d85b609dc103547d8d4e162ca05545da29a46a4923804128c54fb613b8086a6b34d64105481b8082206a9d9c2db23b54e9e16d91cea743139c860539fa332462c2208fea9cb7396c8db4ca5994a52c2983c42723394b0e8b7842722d13f567ea84271fad48be21591229d5b15142784e4d8aca4cfa714c53d0b012d9e25b8b669c4f05e491d82db234d35ae1cb8eac930b038c14549058082518c40dd2c307fd205e9f385808ef344ec213912a8edb454c48293ec8d1f1e7c3b24543858e0cfca2e43598d76527a1a2c55728fa52342a88ad306b22b2c1a28ad90d721db21a2c7130aae0d641a2948d28fa15cc56587ab2a2114263c7907b0fa218e440d43458aae5234a3e88170aae0d64565948d0aa22b4c35c8ad90d8e2b1c19883830d861ac428483d10ade06bc347874f119e234c2a18fa907b22b241d78ac5199203dc3c683450eba1de22a1c5570a1215bc347855115a620f441992672a262b52284c55706b22b2c347855115a6233c469948d28fa2b041d88ad10a12150c56c89850d621b1c3618ac707060cc41ec8835107a4a14419931b24ce2b1456a83cf19923ca24c2c557291a51f440bd2a715860d6471345438d721e3c953808f219a2b0c1b38365261a150c3c345098aae2b441ac8acb291a14241d293a08a13155c1ac8acb0aa22b4ca46947d2a1a14243b6d2a7274114262ab835915962b041d8868f0aa22b4c46788d3291a51f435886c70d722b1c56c838306620f6441a883d250a20cc98d9267158a2b54664856b0dfe533c2d9875b19350d662ab855115a6233c469948d28fa0e6c45a950d15b20d6456e8793078a533430b88670eca38a431c8ac3158e1a543588ac1130a15ac56a85250a861e1c36b8cc5159205d419685088a87233c4698cc9056e2b121acd48d0aae154456988b515b248bc26683590dae1b6c56485431582064c9cf45438aae48bc56883590dae52ac726851686b3155c1ac876d15a10d6646588330fea23243e285570aa22b4c91784cd291a22d456c947d073654341ac868f0e9e233c469857315a2132432b849d08023d1407c84f10d62076c0af81511582205c9d3931b02da2b1428b85130786150c6af85f50bfa35ac049845ca45f155ca46855115a622d456c868f15aa149436c8ad12a1e1db21acc5570aa22b4ca46947d06b22b6435c92a7158622d4713c2bb159522d63ce93b286b3155c568855115a65234a3e930715960d6445a84011c4e48bc987c5f308ad48be2ab855115a651f4200948d06b21e4c56e86570d1e48842928ad529f2068c22c4e2795a610041cd950d119e234c71386390eb632b42d948b58aae2b449838acb291a0d643c98add0aa22b4ca3e839b2a1a1a3c566852f0c06487432b8713266248821acd48d0736155c347855115a6233c469947d299a1d9431c931906b22b34301922f0be617d491c930f0cb62b74562886d879e1e1a1acc55728fa1a3ca46855115a6234c467839b0eca533431c93190c160d649178725244d0d663478359234d1426395850910da22d2983c557291a51f498395118c2e4e8615d8ac2a60f0f542ab87130aa22b4ca46874f119e234ca3e85730f5607cc0d7856f2a2214bc2928acd15aa100426693a109e2153c37f9306aa23155c38983d50ae61eac0f9856f0aa22b4ca889513899a061e0c38512aa23155c347857711061f1c2a88ad3291a51f4a888e1d158e0e0c1988fa9233e0d1c564551195aa2b44566841723dd543e98585769c4f121c247926f0a8a119498c84f7254e1f62347c557095e2b421a2c37728fa5234a2c83670aa22b4ca86836f119e234c1a2868f1c4e16caa2cc63928b10d162a88ad3291a51f41b78787261233543c7856b15822b6456a834524cd543631f86c30ed10d1643e9279068a2b74a82c3bf28a90d1643e928518fa2b24167836f06ce233c46983450762) (q (ReplayFast.packedGroup 6 0x13ec0bb85f90d1e1f9c79141779db617c40368225101a20b49ad837f06ea0aac7c88177226e38ac7af81210226072474384ff1eed1f9e421875306ea1d441bd87070e220c747ce87311f2a26cc0cc8e588f4309347cc823f1db61d543a8829305321f547c8468f8eaa1d4c0fd83ef0bba16ca30cc2930cdd088e14c8619044516de33b8fa0825f1d543a8868f0b6e1ec414987e7025e1e842fc8664825f1fac78b812f1e7d1fae4ea880d105a4d6c27d87eb0eaa1d4433285f91e664edc78f47eb80da1d442dd812f061644fc38990791f091f9e3a787511dee3bcc18587130cfe3bec789857f0f451f5e2f285e71d9d1f562fc86668f631d4408a47a19d9e3b2c775871b061516de3aa875303f60fbc2ee85b30bf216dc33d8edf10ae18d633f8ed28b6f1e842db867b0cfe18d49db8f4710ae3cea31ac0c710ae3dba2dbcf0f271a16dc33f86348f4319ec33f85908dcb19dc7a5468f8cee3c1c771867b1f421a3c79588570d4f19fc7b3468f825e3dfa31acf0310ae3bea2c8cf7b10ae3d6a199c2990665162e2c586771c61162e99c866b22863b8c3d98ece8b0b16ec2dc8f2e8b07512c25d94928a6b17c4032866d010d143e1cd868e87af09dc99a43bd84ee40d219cc5d925150cd631a863317010c2e2dd8429272d0b0e26f85c50d4d09ee27e85ed0dc908ee2f38604839f01ac281842082f70ef498d865f0fea3b520a5c7511c65045e1d094ba80170cbc7d440058e6e00140058117048e4b0c8bf41178e6e0014064c9df1fde402a005c7130e6e1ccc0408005001647ac8e289df049a213416d819d00120bfc870400b8e261cdc3998081000a002c06484230882109c43c900b243209342e284df109a010416d94630ff21ffc400866b1146212c35383ff0b1611ac032909102421312066c2db000d03268ef9253244e03244ef9206819309348aa804128c61fe433580c9240e17c44ea80650526427c09092e48193509487c400b894621e2002c737000a002c06680c922fd0336066842d210a091c8b740cda2ee032612390848017001421180810c1e1cec3998737210a0124126942d0016389c91d84db0e26001c0ce90f080171cdc00290850846093404087330016494c903915505b6171c06487f90cd621fc0ce90f88193081ca09827720aa4484925400b800a1cdc842860f049a02043998713085a108c89d921905b6171c00587f90cd64214024942d09b61ffc45186a70b16502c0ce90e88017081ca09827720964484909400785fe0cd441280070cd62262003c827104a2284335947c800b51fc040860f0e661cdc38980070016093442b800520b6412c81b905920720b6c2e38277040e1fe4335887f033a40c2002c60f0846002c024942d135211aca3f8857049a0a2c38987370e6602040038005231244448c182db007209d410487fd0fae54cc84081211c7a2bf2002c60f0846002c024942d09b626a42358857049a020439b8713000a00e406440058c1e108c0058049285a136c4d4846b10ae1c4c39b87330102001c066811724a64864932827b000a0674883411789b61c4c16d94630ffe20a445187fd0fae1fe43358117033a40f208bc06d047503363078423009250b426d89a908d6215c12680810e6e1c4c064d13b22aa456c13c8005033a435a005c7130e6e1ccc3078081000e51fc066817b00be052c0179417019a1cdca3f814b0e261ccc3078081000e05ec02f80c900160bf437893e3286e08842f58293022a4852064c02f02f6017c815842328963f74016d46b28c5002e066873728fe052c01787130e66183c040800702f600b423f847508d6017c81585f509b6102c005807f0f961f3c3ea92e7114220a4a318fdd04760b5410e826f1e5a54cc06480ab058610d44ea887f1f1243e484f829309da01d40e781168587017c7ab87a109da1e049598711022a143c14990e905fe088211dc23b044a160c2c586a68017136c39b873320560204161802f00be0c2c21a800b24250c2e017924b001701fc16e800b0f950b0e8608435217508ee2c28339056a158c067414ba0aa10d4825402da056108c20892e9005a3f74a318801064a052a0bdd17f086a45ba0a5c02d00be01fa066c7370e6640ac389860f0102001ca3f873b0bea402c7f385f11f8a37846f1902108461c4c128943505da512c974902709b611ac23a8279000a3f4c0cb8fcb09ea4a2c01b82dd0a7a133c346800905fa1c4464d80cd1f8e4fcc9e140cd80ca54cc3eb880880a3048c0e48050801700dc13c87d525de052c00580c880134c949f1400580da13fc43f82ff100e202c3ea87eb25c605ec29a80050016155c0664007a8fe108c12382411fba40ac0048053082208d4235823b0066518c3fe88010fae0c947338033209609d4003423b9f8a409c104827500721ff42cb87d705fa54cc7e3948b0cea40a2004d075058600247e58fc5006e030c2cb87ff04765032004c0330012518a161d021240e43040308c4684770eb43ff88a30fce1fe42e3821f0dae00247e58fc507ae138c11d82750d4e002c09882c30b223f4c185937f103e0a4c3d887b88013200419287ff0fce311485d823b0012311a815d253205610d490c47a1a2de1e8490a5085a10a42bc9038431244d42be21a844723f542168109015085a402a7eecfdd22aa10d489d487990f247ec8e28439240d) (ReplayFast.packedGroup 6 0xd3468c43058b761d4c3a782eb0bb61b4c9a684db0e260ff495f823a823b017c0269147023a0c1435344218bba1d543a782eb041a3e9470684850c9d0c16210804c823b01342f3914300be451c182888d11260c9405f811d084308c414987b0823b4ce47188e09023a02c47bf8f4b226a435403a8e8e860b017c8a3868f0bba013402b824b025e1d543a9874f0cf60c142fc8fa11e9611fc7bf864f116634e47d8873526990c16347823105261d4408a85fe809b015c125812f03f6373c76d87a11372013418283ef00aa1a3c2ef85f91e863e644448e870bd6203444f8e2b0e1e10822f5c82d092d108602f84211f323d0c9a0849786323dda210c7550ea61d442fc88c10cde0bf4210430580ae092c79189b90f4204bc6e78353006a3b6c02f87530e9e4d347ca8305010910861498220809b26e402b824b025e373c76d805f1f22451c4068325009a5104791404d9db6017c7c89147101a0c9405f8e01009a20b42f581fb07de3ddc7a1935d092e43547158e870e1e10824f6c6791f211c3e03a802f006238043878e589373015c1258f43049604bc6e788a1886a3dda3d0c35d00ad108676d805f13723e4202bc12f00ae096218fc7530ea21c1c38484fb05fa26a202bc4210f4215041ba837b0a8e015c30485f50c1617cc18f88a10a220db41ba875113da0f9c5088a1b1a4a347c55cc6d91f85286e3a8832f1a8235547e14a118ea2348c6bc8d6f0dc23f0a4f6c74f13bf1d443d181ef0f4922861bd8375063e15042a389df1ea6144445049df886a10c47c488998e9e1d443d187eb8afe3d6a02bc1fb0ba210843d08057025e1d543a9868f0b661fac78b80350fae1d4c3a8889913be1cdc7ab48999d9e3d4c401880d064a4f723f5c54106ea1d441bd8547113210ac508831f13da1fac3098a5f141a1b842888a508fd70dec1ba831f0ea2286c3f54a1f94b21b6c50647eb8ea21fac50f8ab90e3a3b5a50fc5410a8e1b8436d851115451fae1bd8375063e15043a885470a221faa50dc301143e286c36c89a893db0dfc1ba87511dd6311c15589ed1f69284644c842b0a8e284439b87330c2613c45268f8909be3efa508c7530ea2277e383818d0e1126a6a27935a91331d4c3a88ecb0be2226479989a90e0e1c2427d82fd0fae4f8c9f48fc093531cdc79b48999d96200c406882d06323c7a210c9df0f4204bc0fd8dcf0ba2370c210868f135236fa210cdb70be201b41bf83750ea20dec30485f50be60c7c6ef82ab1bae1f941808299101a2264669882d09f6195c21049a98eaa1d4c2d98dc31b6e1d543a88ccd142226a2666c3f50fad03fe02a80fe8f433bdc6668ef30d1e04bc6dd89df1dfe17d42f98f0f0f42203441683191df933360978259025e36ec77b842b1d8e0dfc1ba875103f61744666860b0be60aac783833385320ccc32b8ce2999b3b1c3aa837f0ea60dd43a885b3188e0aac78389ed853227b41994c478ea23a92508c37f06ea1d44329829906660aac4f6c65713d9277e0978dfc9367224c19285e0935319946eb46198e264ca46e545e188865102182c7cb1eee4b144e941cf9eee10dc6e5405786f60dd418e812f0a82151c0fd82590ba2186402b85df0c1217cc28d81cf1bbe3c3c7758e951ea617847c241cf9f9a0dd41bd831d060a073c450c37f06ea0aac3a88ecf1e960c0445041cf86fe0dd41558751039e39c477183030a06226432c8d30839f1d443f28301101a20b40e78e8f11430a6444cccd1199a1b6466941cf86021d4428181cf1a5e34c438e86571efd0c161bf837505560dec18e8ec71cea3bdc78383050a062262404cf370856378a02bc1fb06f60dd418e812f04b2174430c87550ea61a3c02b85b28fd7287c50886d91435015e1bd8375063a1f5c3f58613101236ec7638e751dfa3bdc02b8ef2901315042a3851b101239c47678ed71dd613f41818a1090131f5c2a085470a3622844048e9491431d4417f8a1f1422286c36c8ddf1ea63ccc7c28057806a015a3f5c5410a8e146c1bd8375063a1d445068a5114be1b847878eeb05fe3a523ebc7d71b963cfc2158f1e8faf1f5c6df84351e2d1f5e21384411b8518663aa87530a821d442fa87112a0616ca097c23f049204bc30c819d0fae0dec1ba831d0ea615043a885470a261c442fc86e5086619dc7bf47a19d8e3c1c3d091468faf067430c812f049208fc12685410a8e146c3eb837b06ea0c7421187e70fd63cfca258ef71d9e39f47a9882705fe14049d58d2f1c9e13bc3a4489985323332426cf130e363f0a413c7190e4a3c3a412c6771ecd207e40f842f08763c5a40fcf3b08523c6a3f5c433085e19ec2c847e78fce10a42198f1e8fcf3cfc21f8f168c330674126823f1db6092477f8e871e8617c40d18f7711563962097c24d047e09243f3812f0cd63bfc76d8619033a3a1a30cc7550ea201a4a0582ff228e177c11086191f211f9e097866b049208fc3aa83750ea20dec0ce831d0fce179c3f587530a821d442a38e7510123a5473e851300da1c448a385f91d1d202674193b71cf91fae034940b275e08948a38f071e1e0a4c3ea47e7847e067409793391ce21f5c76790d51dad1e8677b806d1d8d05de38d87191df904be4468249047e09340978eff1db63d0c0bb93b71eed05de126823f049222340978edb1e8617c40368f990f420894406882d26b6))) (q (ReplayFast.packedGroup 6 0x1c3a3ebc3ef0fae209c30d882d084e10d46de8634910310fc801482d904e186c1f787d7105a370431a482d904e186c1f787d7298a18d2413c3ef0fae209c31a87b387de1ecc7fa9001084a40323d9c3ef0f660fbc8e3842b23dd209e1f794c51b911cfe257895c8e37297c524898d09261244940409b87e20fcc2bc854e811b193c1f7808d104e026c251857f0e7e109c7aa408d8c9e0fbc04684a30afe1c6c2138f56904f0fc41f783f30d4e21e42bd854e8c9f0fc41f783f30c9e128c43c857d011a026c2a747eb8cda518a3eac61b07de46e421f91f1049e09348cb817907de46e421f91f110f2108c2d1859b0c2a51bc389800523ee47e416d8685058509ee3f2830110161f8413d461b8c360fbc3ea400987de1c4c39e800523b6477416d830100111f563ea8ff1085a3fca3eac439084e3ffa3d9c43d086246ea30dc4410c351ec6163839d29511e8619f93768edf108c1f7852f29960324548870f03d61ea239fcf590afe3e1a38dc7eb1f111c5632b92308e1f0fcc42946e587de184c054845c8c9f1b942bf864e8dcb0fbc8e98f1b1e321a9a36fc3b307b11a9e2be929e8d2f2a1c2928a908d1f1d442b3929e8cdf07ac264464f87de3cd479b86358af64a7a30dc3ef088e10d48dc461989ce0ffa2ffc5950b3e192a2f5c4230b9617d42f3c0050c290b0e2e3804126b20b0a2f0c0610066260a2eec05d2145150e36385428b7f012441f42e988de0ba22ddc04107f916de27f8e988b273c4c3928f9c8b23195c7dc458ba1aa39d20bbc177104e3e122c2c1a31c9d125e33e8f8c88431d541bf83750ea2199408a85fb05510d0e33f8f8c861719ec72e430583463962176c74f0ea21e8a175c7530ea217f4188870883ef1d3c3a883e50afe1ea2097c9290c62240a08ec7550e9e191a05fcf3f1eee10bc2c8408d811a02fc79f84251eb502fe21c84271e75023678b8f1b085a3c7a02bc4391eed0136026824100ae3d0c04686e4810719ec7b14057825e015c02682411b9e1d543a886771f06375a02bc04d0482015c45085bf00ae013412080830d1e17f47cc87550ea60fbc2ee93531f2208cc11785df1f821ecc44084fb1c5651a4743408380c2015c02682411e4600d404287c926721f2c96280831eee274c18c8f951f321cc47ce40838f924ce404184971f3102363aa87511f05020e3aa87530ea217f4041870909f608ac7e085e90cde3e4202bc04d0eaa1d4c2f2843700ae0fbc2ee868f26a617f405f8895011a1c9438d8f84811b1d543a793e50cfe19dc7b3808d1f4102fe02680570eaa1d4c2ee83ef26a608f433b8f0680af015c05f811d07f216ec01a91410cfe1c4c44c8fbe823b16ec01a80610ea61d3c2ed85e122821f2c38992c50d96136c08e40bf80ae3cbc2ed804d0ea61d4433d8f270cee3cac752951881431d4c3a885fd06361c4202bc4370bca013411e80571de652146b34057809a08f421b806107f226cc02b40838ea61d4402840578bca359c77e40518bfa1c1a026c12f009a020c6db80511d963b3c1fc8ed680a3020c7678083009a18d40418057009a04bc6db8ed7086e1a3c2ef837f06ea028401780311be2390c24082291dce22cc44693391f820c6486a84fb1dd639c42fc8313055601442c540a1810601340978db71dae1a3c6098eeb0bf219dc771408380ae0d74097804d01060284446866b017e0bf499c8dcb1b861d44036843327f24d6ca088dde817f4f8c6e140a1825e020c02680a11b7e17743aa874f0cfe19ec6e3808d1ba502860978057010601340508ddb017e0c2c6e140bf8e261c546ef8de30ea61d3c3a886771bae1e941a188c08143020c02685e700ae04bc3a9874f05d618649a64083809a015c0418807258a07dc176804d010619ac44680a1086e07dc33d880d064a017c05f87550e9e161418280f51c1a10847d24305809a020c335888d014210dc9cb871300be015c33b867b101a0c9405f882d26b613ec3a883050b261c2c2fc833d0b6e163470445938eaa1d3c0638e1108430a0c79043058eaa1d44332831f1f6907de02b804d01062034192866b111a028421b81f7105a4d6c27d805f017e19ec18288b31c1a10842c943058a9615042a383050bd63dec2c6880e8bd71c4c347804d00ae092c3a8833d041a108438587150bfe19fc0638ec11edd164e2c68fa4860b01349cb85b91f0107de2ee87530e9e0bac369934d09de1cfc1828f888143020c335888d101a0c9440392c5009a015c05081f6860b27e473440a181420bb42c2805f060a1784797871f1e3d0c1611d844b1e7d0bb63a9874f05d6176c369934d09b61cfc79b811d8b76110c36f40a18ea61d3c05082ed023902863a9874f01420bb6175934d0e7e3d5a050c5e7052a0bb47a78f3f0846028214ac67b1e8d07de33f8f3a81070134041844b086e3cfa08ec5b91e9d020e02680570ea61d3c08e808305d64d3439f8f37006a0c12041c05f00ae013408e81f711260c942f0805f00ae013408e8893064a451c1188293052a4ebc73c819b010600c472542959e561d543a887d51e6507de2c2805f228e179ca1b82fd04620a4c33d86050e2617ac07a861b006a0fac11882b9052a017c8a385e7286e07dc9ee87cb064a4b142c986de8c371d4c3a88f3311823caa2f5c751022a3ec22c9c74f0ea21a7c34d86970b26186c462876f1aba) (q (ReplayFast.packedGroup 6 0x201c97380652246463c8ed85c3291901960648099048e093c2cd85a30846185439b810f00520934a3781110be201940368225100e4b9c1f782a507d217049f68eab1d5241dc88c915122a604843428301004a088c8a742258b52168c8a38225052614d43f28669235514d62d485a30cd24932152d1d7229a031c8d492470082049e3f587e480cb043c01480c901320934123824f0b46108ca37859b0c2a1cdc08885f107de019440392e7024e51748eb4127821e00a40648099049a091c12785a3084651bc2cd86150e6e04442f88065100e4b9c1f781270b8609dc103811d2766463a093c10f0052032404c824d048e093c2d1842328de166c30a8737022217c4032880b0fc21c4c88c915122a60c040ce876c823b09dc29a41118e260fa41f7916722be443c8bc917b22fa07d42e4804107ae0b6c34285ed0ff21ffc44288a30c561a8a04cc3ef0052043c04c84290cf6475a04cc029247e026433a924081330fbc04c80c9084616a42d1866502561a3c26440298192108c31480470222049c24180288223032409583f107e618a402381110a9e108c97d41118b52166c3a7836d06fe013414386488053166c08e8028821f03241f791bb021e45b412391fd087647bc09584230192043c8b6824723fa0fbc30d91ba821f03241f791bb022247bc21d810e822303242f3810fa3fa093c8cc870f225e108c2cb9206805318d426540258b6216a42d1859b0052007c00b85ad004a04440878665054a387a2cbc59b0b46185438983ef23760104a3787372406481418085968bcf1c3c89780c90846179c09081272116411c8a1866d29291c3e1f791bb019209348fe843b23de04ac38747d787963c3204dc09b09911c3e21180c907de46ec12691fd0c3710ec8f785e79e7e3cf431a84c88b8f0fbc9dd817889cf139c8e384292439139e217842523a90b0e33c9388819303241f782c31306108c2d1859b0c2a1c4c4db85e7121e51bc39b85c70ed61c3c12084e70c360b6c901842b23b5186e06482c307de48bc89744e787de0b0c4c1859b0b46108c30a8713136e179c487946f0e6e171c3b5870f04821e3c3cb861b09ce28f450382bb1bb224a44e381292545139e2aa84e68e1f032416183ef0e1e4814901916d0d0a200c18085ef0dc51c3e21591dd23b6459c2f6868510060c04371c6e31015171e1f782c31306168c211890f28de3b341f782c31306166c2d184230c2a243c39b946f136e179c273871301921f5c41387a90eae1c3c41680350856481490186850b8e44bc120916d00be505c401482d81920fbc161898323ba476c34285c7224609048b383010aa2283a2e3c03328c6171c16d87ff11461a8a387c3ef0586260c2cd85a308461854487873728de26dc2f3871301920bf441691db0e1e396c891470f87de476c2cd85a30c2a1c4c12083230e1e0b740cb90b2905b0bf41f782c31306166c2d184230c2a243c39b946f136e179c38980c9006a10ac90292030b2e44bc120832322da22a40cb90b8904f108c416861a8e1f4774461916689cf166c1f782c31306168c211861509ce26cc2f3c0c905860fbc8cc842b231d139e06482c309ce10ac1f785e70fae166c2d189830846185430d890f28de1c3c44f88268e1f0fbc3cb8ea5156647622f3c2c30b36168c1f789830846179a273c59b07de0b0c4c185a30846185400283ef0586260c2d184230192139c44a920289cf032490282c307de46ec19487d70b36168c4c184230c2a186c34a874709ce1e743b78a35151a0fdc53792a705762702273c6950b3616a455784e71d9a2a343508a010e1e19244e0863323fd1c3e19485a3003e290c40882c725b2285c180916c89cf16a42cd864709ce47fa064c3ef0586260c3eb84230b46166c21a84410c2a1c4c4db939f01920014a3791c3238221dc44485a90b460fbc3878ab30cca46fa43bc685088210d41f785230a5221dc8b18241223e00cc2e3946305b6394a4dbc3ef0586260c211859b0b4618544d9c7430191260e9c08435089611048de490f87de0322450c56b0a9d1ece21384331fed1dbe35c8ecc8c37186c3d942c38846168c1f782c30ede519444a9016913f105c53e476f85861dbc1f784230b46109c21f88952005139e5378631155d0b0e3eb82c309f6139c444cecd1131139e80082c309ce105c7668a7889cf0fbc064901d0ede139c7e484230b36168c1f79465202e18541618737203e400428181971fa11396a4e92f485873b341618a870fae154454f42c39d9a168c161901d0ede16a41f988890a2215ac332901b09ca29e432b8a9891130b0c1f79465202e108c2cd85a30bcd0b0e3eb83ef07e60b0c278889885871dbc213900707de0fcc278859b0b46108c3b78427087e400c30a84df06ba537c7f58a0f0586222451542c38e26109c21f900307de0cac00290090d0a0c041618fe104823f52444c42311112266a638a9f0a3e2a3244ad46f01911dbe3b7842307de3fd4444c61b105b1f5c337476f8b36168c21183ef1fea3fc42198ff70c2a186c3eb80c9000a51bc7fd84fd104e14a43b78a2f1456145c0cb84f88edf0fbc2cd85a308463fd47f884331fee185406487d70c360014a378ffb09fa209c29482bb09863b3441694c7121e1dbc2b587a8905b3b3495389b6904f0fcc51a8a9f057614444e0856b0f524a9c261470f8ad6) (ReplayFast.packedGroup 6 0x26c4138535002e032435194b124c6231c465886b1066170c43b85570aee186c282849307e2257243bc09b0dca005c06485230a4a296230dc535002e032441394b1119620cc04d861b0aed170e2e189148d471a8c48a86a30b87005c06485570b851a8e3728017019214d436c89230aae07844ba409b802e032443c85550d461b943d58877013521e600b80c907de0fcc53394d70b8d21de41384bd1252185c15d88de8dcb1b940048017019219b44aa85b10aa229323ffc6bb29c91dbe00b80c903c218aa2e1c1e112d114d6497801701920fbc1f9853529ae155c4c045358a6a005c3ff80c88a6b002452f41118222005c06441118aae21dc2e181d3035e209c4c0811112ea15544bd874f253e15b44b484e70a6a251a088c1d310ee04443b7897a90ef074c0ee862b019121d61c3800a904f1a8c43a80170192209c05283ef08b212f42a98a2490eb1a8c0048a20905b028ca8548278d4623d2405c7ab10cd129e3d5861687e3128c1f884a682434a1493c9271024252c231ac6f70c69200e2b387848fff299c31584bd07e11b7e1c386de8fc30f2c3c547d58f3a185a3c0c2c118d51c3e1e0870e8ef30f0c95b476da4d20a648c3471b81be0a1a38ac79326291c3e19d94568d2f1a5c295851d15451a9e1cd92ea8d4707ac0f780c90d1f078c1a245a9a46219dc91444b186fe16a2255c36d06fe013414344a7894e298c2588a48894f129c2558a448b230e542c845ad84ee40da1f8c3f107de16b22eec11b007505160a287f927d916a602682888b470e84a5c427b8b52168c332801704f61774351866d0d1e09ec00b80c90012255425e85c68d47170c0f945dd84f61a3c00485dd0cda255425e88d28bbb07ac00b84c70d1d09ee2d485a30cca078c00b827b019202343be82a50f5909ee0f08017019202343a8868f07de0fcc264827b0ad615bc3c094d7172249542ee80a92811177634784a3002e03242bb887d250a481c1f791df08aa408401a800911b223d42ee92708d1f026c7528009002e032452484af0d1e1d44336827b12a91a3e00b80c9011a002452c856b0efa294429292268cdb005c2ab80c88c9f4e1463e46358692536a093c4af12110236093808d0ede18aa046c111011918ae2ab855112c5186e25b88fc8bdb12d45b345eb8f1e185a2c7c56b07e6163a2f3c0a31361163e0c6858e8b8706bc2e145c78aae154c4ac40c78db6031a2e1c7511d8916c60ad83d68a6b058429a45ad81c212222cdc15b18ed139e1d984e68b2f0e9c0de459186764342112c395044914e635d83a105e914d61f783f30d8e13da273c38325364af2272c2c1065a1b747cf43e987e20fbc32280e30919032606483e889c3140c87a43e9801229544b783ef123a029422c84bd0ac229ba1ebc3ef07e613ca152c74f04f706b494f4225858e0cec17a4223858e0cec1e0831c825f0d5410682f6824f002437281e111f904860b686d70a2d047646c890926362392088c1110ac6002437289548223155400b80c983c22472060c93503c22362046c0090dca296a00fc6c118e5005e0f680090182023400b80c1003e1d3c31a40c1801223f404dc3ef01521162022c5670f22160200fc1ed003e01140d6868e803f16a42d186650012007c06080c91492297c522865709523d9c04d40c98182002400f83ef08b2007c2d4859b0c8e168c33280a71212240c497812f09521c52060c009003e53d42cd85a90c920fbc1f8848901d6038c022c0c911a5007e2d4859b003e0234323401f803e044431a80c1008a023409741118afe16a42d18665022212ec524859114bd04462bf811114c6047454141118b52168c332857f02222afc53b811d8c623eb2088c57f0b21005e00f801726de00ea064c56312510306094803a8137026c94f86a70ad248e438d9214813706bc7b2871b1e91023625d84bf11f901962b28512804b0f0c99e40098012032421185a30b360fbc03280c1013610b40468025049e543c30a946f048e1c4c39b91cf22ca4744342806d04f5043e33694768137043c064812b0846019406083ef1e2a3c5c04d810f8182019400480c90846168c2cd83ef004a46e4127918b0c9e1854a37824d048e1cdc8e085c722c6470c16d8301096e28042728a168183002421384390faa023604680c90846026609584c880cb03240d480090132043c00480c907de023408891c5087e06740d1920d21d242ec126824709c21de4961806505b2030417f852f10e904461f78427086647840ce81a3048e438485a85392585043e1f795108133002427d80c907de0fcc0468899034613ca032c3ef151a53e454f40298b860f5a012c3ef004a46f422291b8804b10cc21691c88013043c1f7802509ce108c2d1859b0c2a0fbc064810f004a139c123806522ce093c014824d0b8e00248ef406587de043c01280c909ce093c014824d0b8e091c21185a3084a01048b8806d00ca487c43c85eb28de4894093922280cb043c01280c907de139c123842522e2093c014824d0b8e4fb43fc866b10fe06748754029a31e10948cf402580ca032404c824d22aa043c088806d00ca032404c824700520fbc8ef924b1f123e1c9f6811d0ff2427c3358121228e0094927411180ca032404c824722fd019604c859b0b46108c30a873728de03241278247049a00a408783ef022217c403682a5044a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d48908f8d04ee2bf2088c1a307e5020e1f9804d1d5e3bfc16c830480af030c0fb814500ae044404184971ebd020e088867f010505ae026816b03423aca0b5c27704ea3812088c0f50eaa1d3c2ea864881eb01341bf836d050e44842584057828a013407a8eaf1ebe3c8c2e4805704de04446e7843d0bc23d0a088c04d04de3abc2e48041266a200442581a71eee396421c826080af051407a8f231ebe015c0a280f51e463d7c10489ed1ebe3ddc0268eaf05d238043aa874f0ea24ae4969864d1e7216742358f950486137c6e7825502220a9c02d8e2a81eb0824061867f104a3c6c02681790eaa1d3c3a8823b1b8e110c0b5826f0c9a4b4c79c846b05263dac4eb8843258a19ac447823101ea3dbc39c822682d7110c026817900821d543a7816b10f611ac40086471096174c7b589d31eb508ee11d87550e9e090c2ce92b90c8e09bc235881f02d508ee026837f0a960db43a7823a8487090c210800900860dec2a380b12159090e03784208477122463a4209828a082433d867d1ebd089e7b782eb1da508261a18f62834309e46f6414581861d3c3a8874307ca1e92061c14501863e747ab82091f1210d41278de2833717d4383414581863e7410481a1001208247ab80c31f3a066c12187550ea61d441138fb90be605142d9823b14b9090e39d8fc309fa3e2211dc4fb0ea61d443838ab914ad05162f9804d1d861d542e785cb1e6e05147d642278ca6087c7ab837f06ea1d44155833283430914777419b81863e747ab8209009a3b0c122824f1dde378c036935b00664d02061cf57009a3b0c2a087510a8e16f47c48433044e3ee40618fc30a2213f438c8d730cae1062061cf571f1210cc104875101860bac777831f0b2a066c38582fd062616dc4d4419b9eae089c7dc8f890866013476182090a82151c27d851326b6068418d80331bc5030e21985e5009a3b0c2de87130e6a18147df888f111a4b9c99c80c321aa39a40cd8e98844f3d5c7c484330bca08243a985410ea2151c1138eef0bf608ec952831104861cd43888de31f7e13ec7e093df116508ee00487530eaa3d5c7c482271dde4d4c2fd81fd086618042a085471f86144427e87191ade1d1435685d91ada137479b42278866013476185bd00da089c7e1938d27be4fe2113c06d009a3b0c21985e50b7a17e418f87130476089c44682fd26720fa218dc04d1d861d543a7885125ce21ec13786710c923eb2104c31b04120fce026825a86370c6c1f98f13009a3b0c1048de306da0dec7c4846d08de3efc179874705b6340c21a8f5688df00242368fc30412378c7c4804d1d8600cc3aa87530b9a11bc2d985f71eae18bc777446f88da3f0c1048de31e263e2418d83f3009a3b0c0fe8eef0602230c50582d9088239a4a418f3688db002418d8f13009a3b0c3aa875306da0dec2fa83f10c1e1ccc00285b31f7e0bcc16d89f487e73c4c38983f307e23f0c38e8f8887e7164c7c4431b9eae00241f981fd04123c4c0268ec30eaa0dfc3a9836d06f60c6c7ce85f70b6617342e785cb1b423efc4048fad05120b6c13b8c8086370fcc0268ec30412378c3a9854106ea1d441bd854706360c8414f871325490c6e0268ec30412378c1f9831b109a0a7a1f9c2fd009a3b0c1048de31dde3d5c9f1880d064a31147c443f18ea61d4473d420984123bbc00481fd1f1201347618f1306da0dd41f3875506fe1d4c2a087510a8e3d5c1f883f308da14442fe92a5063616cc12387130e9a174c2ec8f9d1f5a0a2479b827717c2323c1958c9888db3e247ab83f107e63c4c0508fc30e3a13f49d48d6e87e73d5c7c48f13009a3b0c1b6854106f6151c74c851309fe068c73482f105b234021f8c00903fa1d543a98433084e3e7479b85f70b9e16ca104cf891e26067474c8f5710fe22ec40392e704110fbe026825284130134761842d0866109c7b98f9d1e6e51fc42b8e1504123eb21f4c5f90ea61d44460871109f6107c21980051f390f5e004828d051202c496b42a580120f1c13182c7222e37e40d98f2d0d5200aca0e8fbc84f70f14794417186ee0da417840d38012034ca2341278012175ca8c411d801205c401d4111806a322a064c00928563322060c0c1019241342369042819311c423991c68183487c829846f23ad005e6169283187d00260888009002e03242ab80c081370564a5440098012005c064809b0222209c13d83b1054a049c2bb887d250a071c07c83d711be52b408e43d78576209a152c0170192155c0f080170192209c15d893b0b8e0fa4a71408d86be0f62004c0170192026c046811107e600244cd85250a5626544c8856b0a26065c1eb4009802e032404680090d2e19b42d88017019202344b4852512e9002600b80c90136209c1f9858f0ad6144c0b69271250a20d41f882a5001221e4a718e1d0c5500260048017019202344138a59141a21d4a2842a5813615ac00b80c907de0a921f8c0170192209c1f9809b0ad6144c0b692710fe2208428886d70b1e0fbc33683f1054b292c1528a9487e3209c4a3885d1299026e00b80c907de1b9404d83f10a6a002452c852b149a292c2ab94508a6b21dc1f888270a6a005c06483ef2962232c2ab88330c3615dc3b78a4b0e7d21de04d86e50a6a1b5c43b8009143d21de1f886a3831a145a2e1d25f24f64c6a1f8c09b02220fc4004898c87e3) (ReplayFast.packedGroup 6 0x2ac2fc85f3004a046c9b886450e9201ca258d30f00d10dee0f7837b072a0134179874f0ea20f0c1f387a31d261afc02687550ea6094c6c8822f00d1127e00c800f01dd125e0ba832d0dba0edc94944718a423ae2237c9dd038911b6163833f05e9110e3228ca08843105c24f426b84d651620a6c14d03791066376866310d90fe6943931a87e7173496543ef81061e221f4c6ff0df201a21bad2750dbd0d0e3228c8c824f098c96882a92556049c14343338f220e843b242818ace1e24041878a84ff09fc1408380813f027c049802a864b1b1c945431f874a4e543b192c70c7601a2041c5f9258e1874041431d8de2215202dc05b005e01fa18dc48f134205e2189c56528650c4634387310e19013e0278ce5082a0c2e2ec8768816b187c05a846880130024284430580125122181c0091b590bae004913085d300249fe42df80121ab2162c00926cd0a560049378831f00240c742758012431a130c00918b5090e0048cc8847700246ea414b8012052a118c0091b55089e0048d5e841300246ee41f7801233120fac0090f6d073e0048586836f0024a8c41a78012263a0ccc0090dd505de00489d08283002496a4135801253ca068c00901a1044600494988187002428c40bf80124da2055c00926a502860049318810700243b34069801216ca015c0090055015e2b586ef0f0900e60db9478801b01242074001801200e406180bf028207f4006860100ae01343aa854b0ea615042a3817700023a9c2f2806901060b5405085fd0b66225c2da8111272e223499c90d51f8239b40cc8db2814300242a3854b009a1504753806903fa1d543a9874f0ea214446b78d730e9217649a985b30da63adc11784db19be14dc32f906e8107050401c80010a8e152c02685411d4e01a402b800d02ee030c05f860106da0dec04186d70a2235bc68094ed0e91020e0048141007200042a3854b009a15047538069001a17941f6805702ee030c05f81fd043e1d543a9836d0e9e1d441bd8ebf0bfa4a942d988970b6a175417993971d6627cc6828d071a02223428986f702da4dfc67b8c4907723204635862d058a2212034c04d09f613f427f8ebf014239b2000c00900ae00340a08177018602fc0fe804d0eaa1d4c1b685410ea20dec2a385bd00021764a4185b305e2177c2fe86050a22223c97380691a0e34041058233007a33dc3708e6480d3002400685bd00ae05040bb80bf0ea61d540fe80c3000217642d985df0c0a2244971874f009a0dec1b6948305e21b4c26d85470a8217f4288803900d2020c27e8d710aaa14c2041cef705b2393a034c0ab1e1d0006004800d0b7a015c0a081770072030c05f81fd043e180402687550ea60db42a0875106f6151c17980010baa16cc2ef85fd0c0a14443a4888d1ade35e46819339046601a486a8d2309fa0ee43c04001809a0dec1b6805705e600342de814102ee00e405f860101063c0c7a38fa50bca4e5c16d888f111a340c97393390e92082c86a80011d16107c27d80a08107015c00685bd028205dc01c80bf010601a408885e5272e22344499339064a435409a81971ce904d616d8c451d2206646ed4083809a0dec1b6805705e602fc13b84b1190100e606180bf0282003402b804d0a9615042a38eab1dfa16f479f8177272e223c973932b1caa520c7c0808328c6081c01c880f224204d2061c0bf0282003402b80c31e3e013475585bd0ea61d3c79f817717c24e5c16a8083111e4b1497385bb010e136c36985d3026b09dc7bd40c3817e050400680570186069c2de8177026a3bcc78b85e5272e223c446889325ce4ce4192932b21aa31147258e79033236fa09ac177026a3bdc2f285bd07f24e5c8968dbb111a391c0cc93390b1505de3a985410ea2151c38992a502ed04d62de87530a821d442a38725026a073c0fa83f91e9e07dc02085bd0ea61d3c96292e70b76021c10584db05aa1b4c2e982771e8d07d62de87530a821d3c2a38dc31bb62f849cb82d5111e4b1497385bb13ae021c26d86d30ca2174c3988dd30a22377c31b84fd1ae1073e0e781f483ef223c9c68f530e624a920fac7c10b09073e3e081350e4a16f43a9874f17c24e5c16a888f258a16ec26d81a31cc61b4c2e9830a834f01342a585410a8e3a8c75385e5009a3a7c39283f9225a36cc0d18e3e834315fc7b540bf801a1f9c00681a10c023cfc0e7867b017d06862258433088a370c79d8857052905161958fa882830034300805707dd03d63988651272213ca041cefd05b63e02034cf4f05b63bda006c00d00d21d4c02b875501060024a1a80f481071d3c4ef80c280e707bc3d14069801a015c061804d0ea60db41ba874f06f606740d182f1048e0c74041806902221cf47cd40698a8e150428a804d06f60db41788069028201cc79f8e831dae22f47c241419cea3b1c78788bd1ded01ce1ba837b063a050473e8e711d2a01b4039414182823bac7a985f111550506181850119f101a67238e551c8638ec732806900e5044602681111d3e3aec16e8e3e82233c2c16d82df1c8d03d63048c588157013475f82d91cc9020e39b83f080e71c74886400d80ae01341b6837b07e636441298073010604441788009009a3abc1bf836d06f6151c0ce80a3013a3a1c0a0802b001a3804143827515f900360558f771cb2013475781f5016238ac031800d1e46)) (q (ReplayFast.packedGroup 6 0x253a00ac12503fe07ec00a802311e2164c4a780c70b1e009a063ca2303f607fc2c98561129d009e2b18a38804704940fe8779039a1d449914015824a031c00a81fb03fe164c1ed81fd040224c4138858706a61d3c1d283291286519c1c1862905e6011c4be801d879e0e0200ac0c70ac607ec0ff8593002a163c2ab83dc802b07b400a801d004e008c2b0855714d5031e2ce83d5018e0f9a2cec1ff03f60e8c14380eb11fe07942a989188b270e8c38d42f385e626ba2a5c2c11f9d14de5188553144514d619582c105c507361e185b0821b007401181cd021905ae96387690e7a1eaa077c1a509e5031e00a8023018e05ac2c780ee84bf180c12f40c783fe07ec063854b02d5031e0ff81fb07360a1c06343dd8a6e2aaa1e0c39d05e10e461a5853486db065c28b435b8ac609c2172c33d05c90bce41a928524f20e42138c9770aaa25ac0f688ce824b0d6c0f0835b024a0f744b881ed0aae2a9a092c125068e0db4138859306b60f0409285a5275a16741a982f288e305d423842f3870e009c00e8195065207f40fd81a903da095430085ad132e26244c985250dba0bca2d6c5571536284c36e817509ca43dc29289fc8b3b24c44a4896506a613944a1436d8e260f041b6812487233db47a894c886db16742d7834706a6067c36885a50b5e4cfc1b6851684e3164c389835b07820494063859d0b5e269c4a7898b07220d1c1a9819f03da28244f886d109ca28b42d682710ad64cfa138ca090e2616942d781fb147e1c2436d937b04e245722d6c7130b4a16bc3d58e850a2d164e0ec835a87830f042c981d903ba24622c9c3c10a1307641f0c1d306890f061f083dd024a0ca41a38353034a0f0448f81ed03c22a9c2ab89708783031c2c983c103c205aa1e0c509078216cc4a1898713fa27bc23781750b5a15444fd45b38b6625242ab8a128b6716cc4988557132d16ce27285b312d625942a8928b12bd16ce2ae85ad0aae2a222d6c4f5099a155c54d459383ca07b447388eb11aa233c272855d12224a2c485453783da0f9a284c3b1075a26221f3c8cf0ac624921f1c5650b010f861ee8125018e28dc47881d913160d1c1a981a503c228244f8894f09ca1574516928b144d0f761ae812487b707f40ff83cd0b750f061c1838513450db62b5870886b7031c0b5425f84be0f62179c72d116e1f1c00589af1311097ea38872c83431a9436f4125a86a031c0fe81ff024a05ac08f82a9055a0f3c991416b91e20aec46d4125824a267c15d89ce824b0adc15c89a6818f031c0928365040207ec1a682f1034650d2063c12507860f04063825f1349031e0d0875702d604941e183c1078a16ac2d2859d0b5e199c1ad87090d9a031c17989c8818f16ac2ce87570c920db44cf89e50c66031a1b6c1fd0eda1b6c15b89c286b7068429b835b056e15544de435b824a0f0c2aa89e0834304941e283dd024a07ac1e083c50b4a16bc0fd835b0e120f6c47388eb123e068446d435b83c607ac49288b506b6242a0b5c36d02d607ac49243dd83d624aa1ccc1eb11c10e4e14d8299210105ae2aa816b0a6e07ac48c436d8d2a05ac3ce812506ca1d921adc55d06a307ac467416b8d2a04941b285a50b3a07f40fd816b0eca0f7499342f3856e27aa12fc2b71399068636d838b065a4dec138911a82d704941e183c1078a14240b583c507820f0c0d0869d0ac615544a181e90b25068612f83931406068455b425f94321a744f741a193ca097c1d5869d058220c4466925f14fd05ae55d8ab5140a28744f3838b04be4dea092c125034207ac0f1859d0e9e16ac00a802301da19240b541a185e616742d781250e9e0d4436685ab0a123efc1ad86491f4a19f40d0435b85e616742d781250e9e0d4436685090ea21e8c7df435186b604946c8861300010bce092836d040207ec1cc83e106a20f9c39e82f287c304941b6874f040207ec1a782f102c23a021ccc34d1b2104960ff8201024a0e6c2d9412587c204941f189c50732158c49b43e387c20f8c092c1ff003a08041c081ad024a00ea1f1c3e307320f842db812503f609e42d64125802a008c09280ec87c30f840ff82010b670e040f585b28b6f011c2db92ac8b77041c15445b787c20e642db8563014624922dbc0a3119d0f860fe81fb07c209422d9c015003a008c0d680ed007516c60ff8201072e519ca2983808b272a9c4fe869d1555163e32283a528cd162e24182868b0f028ca1a453783da14dc49281ed03ca158c467453783ca14da2c2c4bb0b0114de3cd81ed0b0e161429b4587802a008c07686171f1d16160ff81fb0576236c2a5c3a5050d14de0f681ef11e114d60c688728a631ae494545218ad64d7a28cc7ab258d14264e189a30d3a271226ec32b279512760fb930286f712a424e420f813a083c12843358d8e4ef2173c4b7095e2da2172c22b25e90abe5d18ba70db62d32055c335160a18c4588402581560e541bc8025295102ae1bd83c3252e1ef41e1839507ce0094960828305ee098c67f85d306f608c415780ab03b629c2157c0b105060bdc2e9875b04c6187445c9407060508c615781b7055102ae9be80770ef10096131837b072a0f0c01282e51e5a0e02012c263004a083493b40738f663fc2012c0250b96068c626402587860dec3148047252e0b9c131839519fe012c6fc81f507ce18740dd82310296) (q (ReplayFast.packedGroup 6 0x1f1c41387c1104a19b44a847798f8220944a880ef12da15544bc855112c21b5c3bc8973108621364bf87158e2a256a421c6b90f1e20be1ae87468ef31f04412895111a203bc4b6855512f215444b086dd129611f44a283310ef2209e0ec89328ef303bc3e0896d104a25442a9855112c2255c2aa89790f5e26bc41e88330ef215da412c7c103d62342336c7c101de25b42a889610aa6255c2aa89790f5e19b41d8894b08fa251495789730d724a9c15d89388f8303bc0f0891b0f8207842a98900903f0cc44ff480f81de203c545855914d9203e2a8855314c91f060f081e30f8203bc48d480d83a626623e0c8f30f82166c15d88dc8f83154448647b38e2a241a3d7c383070a25143fb89388e2b12bc38a44ef8c8a4a9c27793be83ab26740ea89268ef312bc4ad404f874e013c2cb8053045210542ea85a48edf0124a5240ef83de03ba34bc8fb095a241a077c0ef0d2d1c9e30187268d5b0eec39c462b88c601a2274c82f09d1126e73f861481df126c3d981dd0f5e07b4483862b0ef21dbc293852d0d5a1f043bc83eb03da24342b18913125a133449385650a861e4402288ed12820cbc0779194889b0fac1f68603095a11323dac565278d1dbe3bc81ed07620fac1f687c10c0612b4496871b089a1ed407c885b10be126415d8653295a2372356c6ad0edd20260a0802b081613ca402c0e30c8a38da3fbc6c7254d1de60f687788fcf4c4428347c1895a1c523dbc79b0c2d1de60ee892109360fb446b88fb0762241c25687b50e2a24b42b387951dc20f3ca6788ed0562194c3bc89128e2b0fb438a47b5920e1ce447146ad83ca1ab23d9c1ed11f51ab63d9846b0d591ece0ee87af83da235a3bcc499252231f239cc0fd0e351ab6356849b0ede15844bc87390ef225fa3cfc37306d6009a3c0c63b07d11de602281ed09891dbe0f689008edb0f3c01347678cae3cc224dc1ed09351cfe2008df31e0a050c3ad8f9703711b96163833f14c1126e24d81dd11ad18de2549258893718dc37280450976130448089070936238c1e78027074e1584468471b87da4b740e346e58dca07b449646e58c6e1cfc3cf86970dca18ac39f94ab119a1f1c31b879b0e3615740f68901124224349898e1d11d11cfe0f686370e36240430b88dd03de0aec479471b8dca0fb438d46eb87da241c47986eb0e2b1c547c5473987da256c38dc4a929561c5632b88608e17195c4ad4707871226ba375c90709522402372c1ed120d1ab62b1855f12ad1a5e0f688f28d1b159c3ca85808cdb0fb4333c1750a0e21bc3fb8c7c8cbf1b741db8175100918de31b81ed124d18de2b1862a8c5f25fc316c1e1125918ae0f681e511a1126e07e83ed0946126c43187f72635186e2b6933e83a308ec0e840f184fa03c230cc3c704560aac179837706523a72302c3c729a917f631c80688bf734346898d950d42368a1edc609041a49dc1ed87b504ce1abc03445f1879e4ada2f0c7951005177e2548f8b0cae226a0c7c5f50e6e185200ac015031d049e00a81268b2700542c94271802a09c21a8c01506a10d6e00a835a872700541c9449d802a127204fc015013d0fa600a83e8896300542584083802a020a18fc015063d009e00a8026854b005415243d7802a0f5a069c01501a5032600a80c8801300540044305802a0c122e4c0150d190ba600a82e885bf005416f42c5802a0b1214ac015052909d600a827484c300541304243802a090a11dc015047507de00a81f6839f00540e741a7802a069a0ccc0150331171e00a89ac828300540a04135802a04d2068c01501a1044600a81108187005406145bb802a225a050c015014101a600a80688057005401545b789c602b601e80ac8b670e8436840c7879a031a2d8c1a30b2d16be1088c48831f042c084802b031e222a031c13100c61eba056c131015916b629f853d263e39047a245ab835a15ac2668887149500163a380050e9916961d387688b3b11049b1459383620344796458f84c61f72093c3c704c60aa411b874f074a049c06881b11f75049e1d2874f078e098c79692f7024d150e2b5854287cf0e0c1f342618682098213fc04d04fd11c61db8470807f00fc30c4587886a1eca2a1c18d268d14de02f914688fb0e842a1420986e2082218ec795063902d623e80b487df18f4653430d878e0c3214ac2950c2d0f9e19593a284c30f1c13043df86f239da1eec5cb1da10f6e2e58e6a87330d5c9e4437f869633d2104c37f041105de2d78176872f1ddc9e343938ad64c2413583e886b715ac1f4878886a315ac138c39b078a09c2140c2cf0d2509c63c983ef0e29080635c8dfa83ff056c2cb41fd8f1e023a0fdd267261654120e6ce131069049635c83a702b64c5c63184f92242165a086c3c50f2e0ac2013c7910501008e1d286452519005609285ab0b4a07f40ff820103f60054011839728ce0a1c3148047039a009c063866707be0e64138811b021909c61c990a5052e4612013c1e3004d07360ff82010ea20f141c04027804e24944bb81ff03f60e5c14380e30ac229ca013c56306a1008e00a812503fe07ec01180270b1e07342c982b913b2158449e4027804e073615c88e0818f1d3c9c14027857207ec0ff859306b6279a011c1250046009c2c788f103da14da013ca390ac6253c06f88f0804704940ff81fb050e0e941d18a390ac6) (ReplayFast.packedGroup 6 0x13c51980e1156200241c38e9d05e60b1c40f42b381de013c51980e1156200240d3c32f0db60dd4a5840e1801203bc1f580ef01c22ab40d38aa9116a28cc2ba81fc834f03bc33680ef01c22ab40d38695064a28cc2d582b3153a00241d8844d09d22852226c0ef01c22ab4226847d13fd11360778a7b01de038455681a70d2a0c9451985ab00120e341d883d9106a4a1498d81c713c6246c07c81270e350fb63b2876106ce18fc31c81f7093a4db4121432587361e4c3b241a781de069c1928a32834f03bc0708aad0b56069c50a83ad01de0acc54e800909d219b20d3c0ef01c22ab42d58009070e0acc54e8a7b07da149c52981a713320ec423789af0a0220d441c92850f864c6c394891b13c61804052950a87db03bc53d80e1155a16ac1598a9d09420fb44cc891b00120e1c07789af0ac220ec41c8a6d103a1f0c226872f14a618040528401097a1182250c0ef14f6038455685ab10b622bc15c844d0e5e278c5298601068e32c21f6c3ed10be21a4283816d0bc6141407c86d719ae12822d5c0ef06620cbc4ff847d142913a61c3817508dd12561e586fb0f190ace07780e1155a15ac15984e90f2628cc2d59309092916ae07780e1155a00242d5862d0d860faa316c5ab0c5a03bc0708aad00121ac41f5466d834e2662316c0ef09d2038455687931466090c24a460789a636e22d5c0ef01c22ab427487931466002415d89bf254e15845364575874a1c6a274c0ef056615ac3c483c514660f3c24ac2b913c50ace077800905660fae2ae8a8a856703bc38180e1155a15ac37784cd0df21bfc00481a713320acc041937506d653f405083e90ac21d8431f8a6c856703bc2b586d70e0628540708aad04e228cc3778aa9108600241c389af106a4a141d68a7b2636071c4f180f9079e0cd44ff83e70ac2087c53682b307260da4a8641df8c821da20d3c0ef03b2246a070c5630011013e077832480130024077877912d9002602785510aaa25844bc81a7116a2544426804f0aaa25e42a88961034e1ae42a9895701c215d40fe80090f1e0d9c1b2895b1266433483d930d0d5a18e449f81cf048621b20d3c04f0aaa25e42a889610aa6255c07089730a5e14944a989671be638747828143128a1a540d389510f5e0cc40ef854312963ea4950853483bf013c4b981a7109a25420d3c04f01c215544bc852512ce076c1a8893312fe0efc385404f892a013c0f087b2809f18b407085550b56013c336414d874e165c0a681570055013e1d381a709d21e3ca7494bf03be013c23f884f04ea181c376874b0352117a0efc3eb07da47120d3c1a70d2e07561d381df109e07542cb46978e56069c1f583ed2372078434b472b834e03bc0f084c8834f1cac0d3804f01de078405484c708b11cae2b584d50302144a0d3c1a70dde1c5428b41a78ad616c438a85130a2e15140d347158316039c0ddc1970b2d069e3a781ad0ad6153c26986ff0a1a069c38a872b090211740dd86eb03560d4c368472b8b2e0564368863f0bb2383a2d8c09301ce16c238ac45908061b440ac950681cf035c073802a81071ddc04146eb8b9a172c2d2466d8aa22a4a2d5c5550b5619b441383a703fa04942a98a748cdb16ac2aa8827116a078409286ea8c5f3ab424445ab8c5e03842d5852f03c2292c2a98901080223ea2d5c1e112420784292891289d313a4550852b150913a6292851d151d0386274855501c1077e0299483294a1692070c0e103be12560f1873881c313a407081df0cda074c0f08551122612540ad890c892b249c48681670a6216ac46b88e9070626bc7988835107a4a144198f6d0aee125448345ab921a059c4748331124113a638a81de864b07ac48d41d599ca1692070c1df0cda03bc0ea88250b562ab454e8ab1101a03bc1a88a3307622aa442183eb01c2050c0ad8a8b064a05644ff432587061a7c27483d881c303bc55483511466210c2b5859701c2203c192872b070627fa070c0ef01c2246a395c3b107b220e43e184cd25161a5439586d70a2a05b4237484381de0ca41978331142a3b244ff471b857626fa317c1e1124116ae0ef85510b56078448645ab83be154c2d581e1120116ae38d81df104a209c31781ff8e9e16ac0ff482783c2249a39cc1e111e5059e26686c702ce13d238dc66d03be0784489471581de1de20f3c7ad0fa107560ef866d01de079c38a81d50e36155454e810d14651c6e552810d147507564128aa503aa0ec454080ef155a12bc2bb873910fa27a442f84130ca61c6a412c0ef0aaa1de60f0891a8e370fb424c47158cda077c0f38abd01de155455841e78e36079c3c78a750e2a049454b471581de154455841e78e361c5453a861713960aec52081e712591c5638d87790e2a29a430b82bb13751c56a5f83a7011e1c543778ce506da165a3bcc3a7011e03bc3bc8551153a0d445194779950a0d44514471b81de1c6c3c7855315611c6e23583a7011e203a38ac3eb07da46ea0efc0ef12da1c6c3bc89330e2a077a3bcc71b077e1c6c077896d0e170fb4385877311921f144ad84af0931077e46881df12a11c6e336896712fe15ac38d895101de25b42aa827112f11c6e4bf877912660ec4077896d07da256c25786ad0aee1c6c49f887d01f20f3c42f84990576194c96889388f830f44990477983b22342336c7c111a20fb43bc850510de)))) (q (q (ReplayFast.packedGroup 6 0x227c9e785149157165485448a98a92227a2d4c5a9114719d433d922a851b0a342eb8286913f151c9a2838080f31cdc2fb80790a2d226e2ae8b5a9133112c21f8ff2912f044c0b34895873a4a72449c56b0c7619040a583e92611223e0b08df291170eb41d78b169113024c03d48859656196c5c748798eee21e243dc6c90f9921e61f783e890ef31042978c1a90e7090c1c9486f81524fca436c7ad263902ee05d834490d32e2c2978b6890c715542ab8c0e90bf155c2a88c0690bb18542e88250818f098c06346a1a6961a8242dc84d16b52146024941a8d431a845ca484d8aba2b2a3d9c55d15b91de61c4838715b51ce60d88e2283bf0e9435b81de8e072b042ae8aee82cf1ecc06c802a81770e8c0b3856b017613340b2815b037a0354351c6fb0a25132e15c8b1c872312bc25a8b7683ab0ae4570414d8e061a8a072c4430b5d02ee0b380bb01ca06ec426851681cb15cc05d8e07098e039439c800f0126117c22c85cf082903961c880bb8176059c2b587510ae60754406878b029a1be437f83e908861bac2d285bb0bb6039426380eb051503960d6885b08c21de404980e5051505360dd81d30ad60e8c70b851529d6134c26a80e5099621440a641d58ae6132440681d510b6513200ec75104c6007242dc0eb0c8a123a2f6c3b11d41055e1d1802b01ca055a265c3a301ca02fc0abc15703790e4670380bb16d60e4205dc1670dde385c05d818101ca0e8c0cb81bc872315cc3d684cb0bda489a05dc1d30dde15ac3a883a3035a1454a75873909a6135407281bd02ae00ac05f80bb0542044c3c68381054e0e448a548518542044c3c6866308864aaa0ddc18b030203940dd484d8e72062c2b583a30df21bfc0418443060a099c407ce2f0c4d1e2e31d948f0b491bce0a581f486db188c9b9408981121e2a0b3c36d02ce08062a98b8282cf0db4407884d0de608040b3855316fe2cc45bb838306621d9a427d31315c51bce1b6944c8dd31bcc374831e909b0db4421c55316ad20ee2aa8bac90572ca42e18b8c904f2eac2958b988e730e8c0ac932f0e711a865d486a1167520963138068901f50ec1b6c573101e4a9c30b8c770f561cc41b6481f8c8618f403447b38f6600aa40ec55516c5203e2cd880d8aa21ab23d7c6bb254d1ba637487310f5d07461e681d08fbf53f41f747d7899a0b7c07087cd881213c23d9c0bf28b51ebe22185a48d27134c34947798042135487f472b84c64a8c3b18e570e551d8e1a9820d012253820a2c38302891bee0c586fa8e7306f4072c0d501c9053605d814c8e570354015471b84c60a1a385c4cd0f991bee0c0802a8ddb027c22c46ad8aaa2e5a353c6ef0a2d026e1d1809a82e305c49ed82f68d4b17cc156469784560d1c99d466da0f6479431c81988cab12ec20084588c5b0e9404745ab839e21b2072c0e50055089e0ac86bb06ae0d64a398596826f18041e783a7035a1d3c774878f0b5653a4a5f86ab0d6e17fc12182270d9e04dc169949b0b2d16ae1d3878f29d2433413a86ab0b5518063c78763063e4e542d5c2430dda21b22bac78f063d1286373824282a713440a9444d8aae154c61044438c8218ec03443e18d4a21d21e2c49f26d50dee20584f885f312ec6d441018ea64bda031c10128590026004806284fb09f417c43758c061cb2192c4bb0d1907e62bf91de8277380c09d936105a507a62ab8c38838708ac3eb80f9038506de1d2802682e7196c07e931b25220dea080c01309b102be0808b9b015e0dd2080c0af07c22bc2057c1f9173604040b981b7015e110c59140af815e05cc0fc8b9b03d21e4c15c8b5c83f307940db41e982e6040430b844c836f06dc5ae810102e60e9405781e90eda0ae459141e9a87e06de0808173015e0f143c990d882e72e7c0b98b9b03ca158c56a41738aaa2e7a080c17303c604040b9c4a116b904060808b0b015e1e4c15b81f91645040656a8563173d02be5d080af1646170c5c340af974207a40808b37015e2c2c1c582bb036e2d72057c101166e05cc0578443064904060b981010aea2c2a0f4cba103d22c2c0b985758576078c5ae4507858e0cf474e41e9973e2e840b98101166e02bc0f48555173514161c483eba30249d40054101820205ce1f58b5d094205cc59b83eb015f2d74057832b26662d2a0b9c3eb16ba05cc250c2bb161505ce0b98ad4836f0f0c82e86a7036d0fae56a855707d5110e1318443089b154c5bd415382a63d121f5c1ef173507e61cd9114836f2e7489e8b4a82e70e7410681b7189102be14982bb16164ccc5a580af166e08340b9839d18922b540dbc5610ac62dec3228b9e82e70aec585829326662d2c0578b3702030e8c1068c4904c6395c951815906a60bdc178836f05920b2c2e98e6f036e07d2057c3b107060b0479889af08de195432b883502e64a144158f6d015e04043ef81f886eb0774578432583d22e6a179c40508b1013e2b584cd0e9e1d8496386c306ca0dac1ad94fb0f150026027855700110ace050876081df1b0411240e18de61ba4034404f801203bc0278a3301c22aa41598a6d0aba158c5458aad0d724a9c38d42b38ac20022070c0ef009e28cc0708ab100120acc19486df106a49e4a5886db068e2852159c0ef01c22ac415989e3123607644cc85c314f50ace07782b3142a246c07782f303b22662179c22b01de) (q (ReplayFast.packedGroup 6 0x2c65d8835250a1df483e42e983b21b1415d8c4f05d233041a38cb31d3a1d16941837720490ba615d86c511da32ac174823919110ba615d81e111da32ac36285ab197a3924627833108de05b417446c5857624fa28cc3a106b21462210c4ad084108e619f8239293e24f4172423987420f3c362823886eb149c1ba466d8c7e24f434b834704861812159cc9b07da0acc36186630939181e3c790cd03fa1ae483d836706ca4c3431c81cf00d21e1c2f9874487270d2c866866c860b0c1431c863f10e60fa43598606860b527c64d83050d8a198c1c9477d8ad613340e2816d278e1be443984f78d861f3211cc6b30d56090c97a826b047204d2174c3471281020e1e783a1115a3bd4a86874f0cc2198c041824305d20284267936d0efa1da427b8379083525160fb8604928321641b380a30456536c12c82510ba21aae041826b03ed16ae1e7878f219a16ac13a83670d56090c13580688d571e3c355930c8b57167c33185aa81a705440a080d328b524f631c863f03ed24261e7856b12121e343318661060a04d431f860710e524261d386f90dfe020c439826b0c7e0c12476c3d508d600923dcc1bf19de0fe46c546cf949e099448644a58aba36621fcc3f90e5d0e5e40c87b904ba1292146c36f06ee0b2c11841cd839a0f6210dc1d918ad009601280e5043503461e78df901a1086e6c381e11b5d039601280e503b23182072c0251a8a03946c481e118460e1c15c8ce7057632ac4988d291ce6360c10d832b1286342210dcf310cae35ea072c0250d9e35141d8874f03c2308c1c388ed079e04043008d291b0a0a3400584e908de20d46c1816d250a204c072821b038e342407c839691db0ae467346cf804a351415d8caa872f15ac2ae82c11afa0e5c484414f86a603440a788ec860f0ae45f2402583c20094367429d853a0c1a012c025128224f42b0893103c207645dd8bf91ce630dc4a18bef07060cac7848f3092874cbc068493d83c2158449e494183c20ae42b08be483eb0e9413192ab079e1d446fc81f50cc619841824931845640b42c783471261085e1a586f127f6028c976822b205a094434b86050206085c0154931820a040c107802a894b0e9425240d184c60342045c08b29cd24360a7815d0055009601281e10ac236c461e402583c20094367c561181500962b080248be30ae462a45dd8de21b3c1a585750be61d2a146c26324e637e4068c76301a1040613183cf074a049c08d81050bba4aac14681010886090c11c85f08a37133448642c5868e37aa012c1e103b22eec61f8c2d02e62f94012894101ca0b143008930858b098c1d283cf024e046c08285dd051a4aac0808243058a4c0a012c1e103b22eec0b98be5079e0ec43a7878f187625041d28263004a2fe4498832f04362fbc4548383028a11bc41a816d250a071c07c851b295900963c78c3b076200940938bef01f20e0c19894009283078449e493f857231fa49ec2bb17a124ee1f48606927315746764937999e33c42748c54926b32f462784e9192924ce2ae8d4c92632eec61b8c3b17f20cbc0ba86dd1f3e0d7c23744e9865e13a2397c9af07b20ebc62a47298e5e1404394491b843200aa31bc6570c6d1c9ea8286d90a4e231c3e18726804f0e840134349878e08ac1a4819926751b8648d8c7c811b0ec436d832f24c652c407c88c7119a0ab441087c7043e023418344dd8dc21372497d343262524b61c6937a925707dc3c64929865613a21f0c6db07c1249e1d286410b9a1da2492d1c9243a11048074923874a19042d74073a8c2260c03949218f8e1c1a48fc79529b9247637785e092371fd44658f1c9233194c30244a585123edc3b44217842e090a1a0c39d094900963a89117004a164c1a08105024e1eb2481c269120524561bb836905e9244e2b08aca9223195c746490f81f2163a2d1c79d0b452436a80804e92170e141c18afc92134c247ec82ac869b0d347c949079f162c1a481c3c726ad240608188ff820a00aa449c3490456029c83246f385762f0a1a0c341054903961e7856b299e19841ad87890df2198c1d280e486770aec5e0421b874a0f3c1318df90676011c796862901b649dc3b481f504361acc121433b879e098c449940524ee036c10d86f2804b0cec01248fd9efa460247dcc27116a307a478c8f105360a6483f48f58ac22ffa479c56115a123c68ba8297212d13a61db84e887b70d541ed48a38cfa228a34bc3c70d2d23b61ce94ae81370d4c04d437b82be0dea38ac1810e2923ae2e592b48fff0d5c3ff48e9817602ba1f9c73307e50b961e382e4807f171401f44b18c3a12c2237c3b108dd00e62208038854b0e7415248e7874204d43b248e5895e3012471c5570aa62f7a068c0d12545238658f8659171d237e74d86bf00d1119e23394b491431b6c564489f913e228246ecac50b862b4246dcb2b15f203f45c748d9964e03f45c548d7964e4c6c5c548d5970a157456848d3a89a22d4a1d40bb8d1e02ea468d39129f11c2638485168a3715ac3bb851a919f18ec87f48a18ea22282461c5530aa235fa460c5cb1f5d22f62fa8516917715ac72848b99c1e13c2384c4d30e1101c6038933e90ef15542ab887686430ddc13383210dfa01a2140c4d3050105c61068170915f50a499842818dfa0a0242ec85d04b103d607a84f484ab084412a45158702) (ReplayFast.packedGroup 6 0x8261bb83ed04111e1e11688888efb0aec58347458c161844034472f84863352384c7090a250d361ca834c8e53098c1ce8e4482d313340b446f982ea31a236dc79310cd096e309825a89ef13dc13881eb015d1a4e2b18b10869f0adc5d7427189ee07ac27b81e304e2309c19a8c1e84e3142431184f70d26078c2b98271069e30cc385888f0f46044c17384c92132489c07e8868869f13dc349862303c609c419a86a484e314242b58271021a1d441a78573022630cc2668161111e13d443d86db09e60b9c264859f08c64c0430a8f591c4a3be47ae872511b11b6e266856b10f60fa4288469389ee142434946d395ee158c560469383d6078c34983350a5f155457b452b8a5e14ac2948d648a5f35fc2978d608d8b30342978c008d87156c5ad46bd961214ac58743638aaa155c1b146a58aae154461a85c318551a662aa855717791a4e2ab8551177107a62aa81e88d230e7c35d87690c7e18e407087150a2d17c62ab8bb489ef188c2f881e109ee0ae42ab8c0889ef188c2f881e109ee0ae4431466d8572188a315d31b095e1fba27bc623057213dc2f846238742188c0f0855717b1188e1d08b148bff154c58e401f8d820d5c6f482cb19963b6447b839f003e07f47b88125224217fc30994d28c13142497e43a18aaa0e822f8c8e90e810e861d081eb03c61a622c9c5570aa22f8a1d0c3a10b26078459443a1874207842f888e3100a07842ab84ee8be30e840f0855717b50e863a084a50aa22c82078c33f058e0e840d681590b2e41c417886a9016603c22c9c55717d114660c687050a2d13de0f0833510bd13be15d8bbe894f16847d342d38d220b4a09dc751035e3364133813a894b219c0b0839d06a605c21fcc2b717890fb610a944282ab35a40aa813d09e90ed62578c2a86f30cbc47e4363856a2f521b0c6450a310996132945a8693155c2a98c24860f148c2ab8c1885d30ae459442cd895e2e3214ac56b10a509d610482aa84d7123c24584090c5505ae10e816a84bb0ea41c0421d843a2264492421d887211142238ff683ef403ca1884331ffd05aea7f900c81cb0c3c6f286d2814f17e403440a18e9e049c88b81050b25020e32086c30b49002e050816b001607841d286450c2e1e7498b800b074a038c32292ab01060ae449c8be4814307ac050876b0016129c07240a18142029c10e40a18142029c0058757259a185c0b540a182d6029c10e800b01c6191471b800b074a191407192ab0c2e1e4c66d80a11a3a0ed40f08c0b254e1a549398cfd071a0b04011828b04ba080c1b140a18016191407186170f264a9c0f080230516099c2ed81f7010602841a3823327c108760f58d5a82d707ac07240a783b2002c1d280a703c205ac3228617262e1e3c6cc855d187d029e053816b00160e940718645255617c410e838700160e940718645255609ac6998d8d19e20fe471b927e84d70e1c005861707aa1eac1d280e30c8a4aac15c8ccf126e0cbc3dc846f02da24e42b58295278d087600583a501c6191495581e1060d029e0ec80a7043a002c1d2816b0c8a185c98b878f0949029e053800b1b4a040415c8cf0814f002c38980a702d64a9c30b83d500161eac08088bb0dca150c13540a7843a05ac00586170e260f543d581010be2002c30b871307aa1eac08092a70d2a191407182b91c6e33bc1d880e3070e331c198872f08de20d441c92850f86071c39480f90c06029c670426ba9e2523c334425989de3eaa10ec00b03c230fc080830682d70f54072408b8116356a06ec10329ed034e1668151292d022e2e18d48810724cc605400b83b2002a012cebd2922090a005c00b004a07ac64f4025804a002c1f6402581160ba40f5802500160d4c04186bb0b560d646ad86390c7e141c68e8e731aa63a6c3be408386a6028c0f580250016355c0418d5b0f56146428386391a3a239c36d822f24c6096407c86a481070d4c0f583a10e9e08e41e783051a3a354c2388d4d0d8e058417d88ad01060ddc1bc8103020a0c0a045c00b07da0d8417481eb001600940f08c0b0b56356c67e80dd1a3a022c0b594810582028c1ae85ab1ab60efc0f08c0b04b609443078609043e034c2ae8d4d23ca41ec36b86390fae354c0ba8e6118f9034e1b4836703c2302c2d58d5b0eba1cdc7398d530d2615740348d4d04d614c415380d28117002c01280dd1a3a078460585ab1ab6022c0b5c9a11ce6354c2ae8d4d0d7248d2045c0a306ba00940f08c0b0b56356c045825b0c1e18240b582750eb618e439b80691ce6135c6a9869309a60ddc2ae8d4d0a62202408180d281bb028c1ae822b2a161af4128860f1342087406e834904d61874311848c86930d24034436180160d841f6c1eb18bd0d8617481eb0016009467e8d5703c2302c1f68d1d24e613942ae8d531a9235341b0849d899a13dc2b588730df214421b0cd570716356c3d5892d295644f4462836510321d9434a836087db0094005834707da356c74e87451a910fb61a380a30456094412c85d1285619b41218c9b12890ba60f582e8814f029c25e812c85d3002c15b8cda85670acc1f686390c7e1ac4121849c8017076415d82e9192a1b144768cab03c22f4472483d5189e002c6608e7319763c04798832906560cbc6448cbd0a321aec74d86390c7e1df603480e10c121d22005cc4f192a0eb42d58cbd126a))) (q (ReplayFast.packedGroup 6 0x2c6c60842cb8c12095e2d18215842a009428482570aae08540128509069e0e8212bc1e103c634fa10ac155042a00941d0855504ae09860f08b11056a2d8a12bc155042a00941d0836310c5085616a821504ae07840aa847d004a0e8427b84fb0aae084c15a8bc305ea2f4a12bc21502aa0b5401284f70742095c15a826105ea2d82130c47d1681095e10a82d5004a13dc12b82f5161d095e23e8afe842b155c01283a102aa08540f0855110be0ad45e6421582aa00941d082058aa206f415a8b5a837b1544584415583d61a3a06ec17515910096284802501ba05540f581e1176a065615d8bae82ab142406e802504c20652082c01f04ad03760de80dd0d82142438582e504f6040c082815481bb00940de8509040a07842ab80dd10e508162848025040a085415d855518a108561a98205004a06f40b085090d8e219c4568e39122a0b9410a82cb06de0f542b987ab04862b047928cca85cb08141ea850925fd08160128509040a07ac0f085f081bb15cc06e4205804a14242ab819595ce078c5604025837a142401282050d8209ec08181050e1605560aa8194820b0d5c0b086c1122a0414116948105520dbc1cc427b81465422112c4b7095e3052109cc0d17e60bd46044205837a00940f081eb0ae6037406b886282070d4c163822b205a3ac49e8802b020609a43ee40dd86a607ac0b086c710ce3dc445682fb1c7224543d5836f05960b2410a82430462037447f40d78576214a012c02501ae078c2aa8b6305762c4206bc0250ae614240de80d70e1602bc10281f302c21b04109857711f6148c631948684270e4463182e6840b14242b98205037a035c360802502c2084c1728507044a239a109c025037a035c38580af10fa4a1463e8304841339cc5fe40d7804a082410982bb037a0094104816102c6035c057855519860bd464b40d786a6035c2aa8553195d084e0f1881c82c70e7c1a98163009a432a104c353004a06f40b085090ae609ec17687a30f5a0e5410480af060e432c36182c7205a3ac410943078aaa155c3e68bfd05eb149432f427b8a1215cc17a4209841209ec3264305860a158c5a843058aaa2ff217ac34d03e509ee3a88161099a15ac10484f3045f18a4023841a84130d4c0b0839504f608241178e3905ea529c10a82cb04862092117c3cf0d921ad412180690556478c313822d25c1082610486b5122900960de822f003e06f41a988ad0d8e058448a822f104e332c1b781e31ee2219c28485730f560094792422f837a14242b9822f04af22d40f9422f837a14242b98257040a08ba12bc335015e095c1828e1d24ce0c1c2bb422f837a0d4c3638e3902c22454456836f0596085419a80af08fa3dc443e928518fa0d6431c8069045e46c45a986db16810d660de8335015e21f49428c7d06a61b1c0b08915115a0dbc23e83590db61cba1acce0b0fad0c1619a80af04ae387417342a3a4ce155c5e942578722499c1a4416386a60e7c163902d0d863ac40b1802a837b21ec12b81bd0a120784130c2bb15bd095e0de887b0a1207840f18ae6847305641cf81ad058e0f1c130846c837b06f415d85730a1221ec11c8257111106f643d85730a1208e412b81e31aa1035e9978159073e37d40de80d701ce1bec476425786ae0564774859703c21aec3ff853906b224541b782cb0bae02d412b86911de208c212bc57107bd08e643d81e110f60de41f58529047214741ea85730f5a2e441a983cf0ea205641cf932f0dca15ac9e9852b0f1219846fa83e9037a08547b080d701ce0a8c12b42398a520fac1bc887b02b2078411c83530d7a14ac1828b908a570e142a88553118614ac693832f0152379c23746bd90f614760f0851c8a5321ec35e83eb06f221ec0f186bf1a950fae29482bb07d514a6444871506f221ec0f08239015e154465b865f19250fae43d81e107d61c541bc887b03c2078c05782390aa214a46a7423983c208e407847158e2a0aec4028888904f0d4c10a94e4900b0de443d89090aa2220238ac87b0d7a0de443d81e30d7f24246a146bd83c20fae43d81e30d7d0de643d837907d607844138509015e141c40243eb86f2209c35e887b02b20e7c99783530a0e1c541c283eb037a039c0c588ec87d715442a988c307d6349a476c09103551c561bc887b03c215cc38a87a3069a1afa38ac35302b2078c69d80a903561c546a1482790f6078441346bd90f6078435e48e78aaa35721bcc37910f60aec0f181e1113315445ad437986f222262aa855119710de643d857303c2078c3d594e90d2a222458985070aa232dc1bc8c92911321ec0f18551193922062a98ca890f721ec2ab8551179921ee15d85570aa2301c0f58ad28a53197c68d451d96121af428e852906ae02bc3068b0290e715545de466386ae3a6c37784130cc6198412188df1ec21d22109c2130055183674d86ef08261834121486980de29c2429c5550aae2f52402cd9318ca14742928e731a591fbe1638eb10d8624323ebc8f51a551b0e0d989028d7f1b0c5b146af8d5e1afa13ac24304e91f362aa855718811cbe4898b5685cb1bc41724587986a39cc5fb427b8cc61bfc13d42eba4de1992151c2a3045a0baa039d46100e6260c2c388808d7f1afc397824301ed1ee691390f109fe47ea398c43123f9098678882608e5f1afc35787310e5d0fb6875850323dd) (q (ReplayFast.packedGroup 6 0x15745bc41258dde1d2a080c63f0c720fa2077d3d30cc20d6a011c5570045028619f82a4804707ac0f080a110c602840ec8bb5003e008c5ed80db980a239493e402384c6008c15940a18aaa040405082b917d1028605080db0202309c619855507620e0c09381fd03d215ac13881250a8613bc9e38c4110ee03bc60d86d704bd07f62aa801f07060fac4988bfc824f007c05080db0202155462182950aaa0e0c32b8f3106564ccc5fe41018142036c00f8101024e07f415c88e283fb154400f80e303fa128c1128259076907f600f86170f1e04041d882b90b262f9c750883d106615dc2778bdc824f15442a9857304f24a9c30b90cf0d4a2f8a080c01f074a154c1d8838304c6008c60f8127185207f4080834901de2fd4750846f05820fac41b816d089a0e5c2b593c70c821e02093c01f04c6008c2a98c1d04c6008c1c192830cae03e4798812706562fd214ac555185d09e615c8bde81b7036c0ec82b91761036e00f826303b212dc01186988143028406d855517e1036e050866d003e098c1468c2681a31d4406840a184f2154c00f829517da19b400f80db014230a45fa8e731286308214ac3a501c61914955866c84f307645d9827905720e8213cc27910e50a3607192a284f3007c1318023096d07d605183531899036e3a883cf01b637e40fa89010c5219041468047252d09c63a8856b099a14840c0818b04cb0a544044213867e1fba0b1c15902c508162cc893a81b7036c394420389f609c2063c1af018d07fe3118cc683870b5427b41bd827e0b4a0c4c0d904c905c63a788ce819f0dc419040cb873a05c2001c0cf0006032a0a9d05102f1007e00f81e302a60d120bfc2790779054e0f5801e823706942cb401f8aa6054c00f811b16ad054e2a982bb003e046c582412582da06342378331065634da090c3a703f9039e2a88aee804b0d34598401f803e046c40e811b003e0094073817f0241039e00f811b103a039c08d80af003e00943ab855116b604945b0815324cd039e00f811b024215545b1802501ce05fe0ff889881cf046c057887d250a048400f80250a122b9c2aa8c7d16c62d041d3889902b65434069859701ce1d040c486ab04090486284801f023600942b98ae716ca20740908b610f5652fca7486950aa22d6c0ad817f0b2e02bc24184851ce61c9c5a08b5501a616c422c4121803e046c01281251131007e0de82bb023600940908b130386080c5878555162207fc057801f24cd080e08d82bb02422c4c0de86070aaa2c420e1c11b05760484589850915be0ec40028afd121621f444192850f8e49c40a28ea107b205b457f8b0f06521bc4191822b0e81048615d850902362b7c0028afd004a06f42aa8b11024a2c3c2739313015e048441a41bd8576046c0de41538946056c16682e702a6100463185b106b2118435886390e8905fe0ad8a4b090a165a04ac61306ba025208dc1e1004b155c012860881af48a48e48473209d009601282b3004a035c5e28509176a05fc608800511ca155415b8c0f17b6028c0e183470456542c08d812304a2080c4d085d106361224064893d0a7e4c220e1c5ab0426127442f417f81f24a0c60240d382fe034a012c5570a124bf41cc80d701f20ec40e387f511964a1441a800506760e0c0a28ea1004a070c15d8bc3042e2f4a0e1c02505ca0bb4a6486530c31035e284857303e6155c0e180d707bd070e2ab81c284e70d2c0c481aa83870a8c06b839f0a1200145f58bc5038609cc1598555181e181c24e944484e7154c6018c11077e0e2c4728c0506c6195c46488cd1d1a1f1444e816d093213fc60484ef0a2e300436286f708662fcc34082c104e620c20e1c0d703860ace2a98c028387035c151839f059623942bb855510fa303c9428607093a084c15983cf03850b2e06b88e501ae14241bc42c5892e208c16542a381ae14242f840d781ae0fe214ac1b3069d035e06b85570576154c5e440d78aae035a0cac4cd0529035e06b8195073e0aec0028bc1058a2f2c257839517ae181c24e82a3179d0e561c186571d1a0e5479844ef814a100425e8458896f155c2a98bb687f3155c01241958a12155c0ca41c3868e070a1cfc39f10bd0fae195864e873f155c1cf42c590fa220c94287c724e205140b682c487bf0fe45ed439f8aa20aec5e643998a1206521cac16d06560b121bcc57710fa49e41b142c5804a0b14379436398223014a558bb486b331ec279434f8a9e11944044187899a15b40c3434d89ce2dfa183cadd158e2b2c2738ad8860b0aec58942fb85722caa176c2bb17ad0b965e182bb17e50b2e19686dd06e90986877922509fe47e212bc35d0e95085613b91a28413195c4704205868e536a082c9db24ea0512077c32b06622fea012c2b909dd007e2578b06800b15442ab8555000a085401285090742007c34c81e115ed007e2d18105040a007c077420585722ed2082cbaf003e312a077c2b518b9001601283a1020a00142aa81e304c1001608282d5004a0e8410a835709ee15542ab8c3310a6309c0b086c118c6521c00280ef056a218a077c79701de08246214105842a009428483a10ae6095c0f181e1020a081212bc21505aa009427b83a104ae0b2c2ab85511dda0bb4172847d0572217a176cbcd17ae11f47398bc285cb0b5401283a1077613dc2c3827b02da07143fa88cb056a) (ReplayFast.packedGroup 6 0x2e9459c813716bd00260018005004a0d0c59c8ba307060cc40048003174e1d9c5c4400980062e2459c8ba306622df400f80af035a15ac26384a9001216946fd86410c762e4c1f4869f26124694121811b09a603540b84009800606b41d1801d057e074c5798b391746245c0da869507620cc41c185ed08de20d441b92851032071c17182e101f604c401e80090fc615640a440838006336c0458c5e804b000c5af8b3917460cc41c181d315e62c9400183af0049007e0f1800303ca2d7c09780030106056463b801f03ca055a00fc01f03ca039a00fc083003e02ec11c81e50eae074c07b40bb83a6020c0f280bb01ce007c0b180da8177020c0f2801f000a058c00181e50eae074c3a780bb161a0e1406140bb8106079400f81ad222e025405d4165878e08dca118eb0810707940018b3903c600140418165000604bc001859b01090596041800302af157c5be413797461a7409b80030eae1eb45d183310d3a0aec5868c910b3652f209bc0030eae1eb45be86311712131c25493a48107000c5d28083000a04dc0e9800315e613745a64137800a055400f8083000a0d0c00183b316fa2e2448786368107000c0418ba5003e000c09b8ba68107055c041415b8456415a0abc0031746139c5af408383a6000c5d28b5f174e020c0aac003025f0aec586408380062d7c1c18af301060fac5a64083803e098c0d683a7003a0f3c167812f27ee020c159412f835a0e9c00e82cf0f1623e4491806881ef000c0738ee915e62d347398ba681cf000c5d240db800a000c1c480c395e62e8c5a6832f0c9d02ee0018ba5094a2e4a04ac00315e62e8c2388b4c810b156c5c9405b88460212028c5271c5900964fb8b88803f007c0f2802380062c9200fc2b903c6000c0f28b5e800b2d7c001c023068a008c01281d3000a14bc00f805b03c6000c0028e73012a15540284095800a203200fc0bb000b001400f81e30006089c1a180da8007074c07b80950006030c073805b020a007c002855126662d2207bc0951039000e04a805b000a007c0e982630746000c5d68af9071e15445cc81e302b64fdc5b280d507d62d4c1e380d302ae3ad4139409585aa001400f83a3068603dc35c815b27ee059498b84f901aa4e742c6941b09a202540ab40f7803e00141a1944c804b008c012880d01870a94a1d40bb800620ea012c023004a078c00280030ae6007c1a1944d1016036a012c02303c6016c061802503a60a9405d8270804b0b540018b65004a016a061c0030ae61eaca5f801f0c8a513205dc4e715ce2d5c25a81fa804b0a94012405b803e008c47440058a12008c002405196a223dc59e4005800a1544577855315d60a941a2400580b6070c0028051017639cc2a980c318f20d12061c005287611f43fb8b4481770144001883b000a000c3fb820080a30b5410181c3074202ec73985530cb23a340b6855116f22d2402886ac8177000c2a88b9880a3001400185730f5e4a9c1b086b304460144387405b80b602ec2a88345054a2c8205dc0bb00b6170c2a88345003e166c5c240bb80b6000c00f8551068a166c5cc405b8bfe016c13882b911a6210a02dc68f0e2609e40578003108600962a980251705000e3a8805b000600141e78df90426055401180bb04c60e742b980f7025e06bc2b78cff018504be0aa80030046016c0028751079e37e42b9872b03e503de02d8003000a0f3c131839d04be000c02d80050046098c1ce83cf041a4a8c12c8c491e4a05dc67f40c381860d5c3578df703a2065c09740c38f5a079c07b8ce90185097e0d78cff04b30e7410688f908863122109c39d067e1b0c10982c721963ac448d40f1a8322b9a001c0230aaa03c40018b3c81e3008c1a2805b01e20d0c00f40f18006036e2a98b3080b7016c001866c80b7055402d8259003d016e02d801f0f1e18b412f405b804614240aa857320be016c00186230a12055407880db176903c60018155003e381c597405b82aa007c56582590a12007c0aa88e900b62b9c001815505ea2cbc0788b4080070a542ab800285470ae459040038aaa000a090c2b91589000e16a8003003e008c09d812115b504ee1e8878f1cbe0e9430087d10dce04ea14ac023052a048601181d3003e0a8c2cd8003024250ea151c279000602bc16582a310190b2e00f8d8105960e0c001878f026e0ae457083eb0bba2c5a165c02302aa0b2c001812110390b2e0aa889884bf097c151c5eb003d097e0aa8d428007008c1a281d305460b34165801f04be0e94953950d0d6223a41c1800315ea0fac5a782b9164e090c99642cd8006016a165c00304e10a8e00185511729025e07c8ca280b705545b0400380460d140e9802304be0a5415183310596007c23581b504de0d0c47480eb18ee149408d81a3022640ec7f690830006025c02d42cb85460b2c2a98aea859709e405785ed107a20cc1c892668567090c79242a385460aca064c92301910ace0aa884285470a5412f815505450a962cd801e85472b9c00f859b068602ec6a58b190c562d6214ac15525f909e605d801e84e3154c5bf425f8aaa007c0118ba904be055401180bb015e0cc42928553068a2e042b98c910f5a46b212fc15500462d8a12ccd471aa2166c43140c9a65a08ac064413b8ade04ea112c5f7064506661a581990e9507f615b8b2883d32c842ae8ac4824f))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c00a8085096e0d4c0ed8347002a09642ae8345030e031a084c56106c1031e002815505c60e7c00282230ac621d441a8813015e4a640b685e30dba0f9c10f80e707a2031c95b808a818f0014045856f035e042408580c712460f5c168824281b706140fd82e304b2076c0028387002a0214111850909ce10340ef40158322076c00a851d032209640028387027607ec11880db0ece089a118c20f004611340d783cd073a098c67f83570e9e1aec6fc8df70476098c1ce820d124608c4624420f8572001209dc44d068204ea00ac523000a064428e834b0116163c115820f0029148e0ed81908a3b0b4c0c882b783b60aec002419183220d842b08258832309640f981910046158c07387d5056d06460f9825907860644869839b089906463ce8190856f0adc16943b5876a07b435044c7810a12de00281fb055e077a25ac0b907010a36146914484eb0f3c13a4107820e0964083844c87af0e94131868b037a4a9c0b883d683ef07dc25b84b5098e4002164c6330591103605786d724910cee2ae833a86171034a17830a8a37083414487bd0d5202fa284c25909f315741a244f78c7e17f2277c04927e10cf619e87b089bb157c13c44b98c8612e2263c4b7085e405a25cc403273112de0fb84b5088a10b480144b58892111c39841f783ee50c4225843523e10c7e005831f040512be1e5892a894b13f427f90fa89430d9470d449d8006045492d4499867e31c2238d4a5107e1da218fc239071e05cc1cb42679c9a065c29840898ace0dc4131826701124d92047c79b011d077e1d98ca483330d2c18f81df0b3e1bd41128198842f002c10b845385ea0b3615c83968437086c1cc82b90599086e15b82bb04350f261aa874a86fb08dc32b82a486c70ebc32684c3246e12b4259836286b312ec0a442eb83ba2b7a162c2cf00160b4a119cac303da0b120c8c0e70ac6078c12c41638b9a1b2a09ac59503210476392835882334b6c175403b807604741be836b008e18a4144811881370b3c34d82c881170ae4011408584460014042832f073d021604582c7026a026c0b18084826b0014163832904b214cc0f983c90f7e38641198023056a0b4c1ce8a431c0604d4226c56301cd108600587ac87f3228c2d486790cfe495a1f5c14f00390f7e15c821c87b3114c024942c877b1c941d0404f899a1d3c2b2879f009e146c2a7861f07d250ca001c00319d5002e001800a876b000c2fd42af80060aba1d7c0031b690e9e00192728743000c5e3439f80062d321ccc00318fd0e5e0018cf2872b000c25c43918006368a1c7c0031b0d0de60018c3c86c7000c6bd436180062df21acc0030a750d3e0018bf8869b000c6904349800634d21a2c00317250d0e0018c668677000c6cb4321800630da18dc00317750c5e0018af285eb000c6ac42ed800634f2173c0031aad0b960018c8885c7000c59c42e180063452169c00316190b3e0018cbe859b000c64f42cb800632d2164c00319790b160018bd08567000c60542a5800630fa14ac003182d09e60018c2284e7000c5f74271800630c212fc003187509660018ad68473000c6c74237800630b2113c0031711088e0018ba2843b000c5f2421b8006336a109c00319e1080e0018c6e8403000c6bb41ff8006369a0fdc003174d079e0018d7483a7000c5b741d1a81e51ba0e1cac9000607b45fc41bb86aa31320d6cee50ee905ee927907924a905de37f8e3482d7172c8a24157800607b46ac41498f361602097c7530eaa01a207dc79501f604b61e7936481f71284a6840f7841a0e7495186cf2195036e0018b5f169a0cac59c40098012026c164872a80a3000c00b8c0b0006002c2b18d58802f000c02881ed0016005c0ec80971a2a367c61e8c6f01b624a469a40db8006002c06d821719e5036e001800b1b1e000c005865b01fa05cc98d8d870fe61f142ae84211b2e13bc6bb4097800607b407b809703da07642b18003071230dc5dd83eb17f1025e00b8051042e000c0f680fa802f000c0f6800b002e367c6d381d918de0ae406d8cf3057624c465f4017800607b40ec8017025a025c68b412d8ac6000c61b8c3f177613745fc40178006046c2b18bbb002e03e415d858f17a1046e00180fb8572158c5f240db8006345400e854b1a69025e0018d1118ae39cc67d40518576000c028812f0006014407d81ed187632f40ec811b18d9014600180db00a207b461b85631b3d014600180db00a207b461e8cbf03b231bc2748d35057224c4679405181f607b40ec856300062f445dd80510006025c60b84bd1b61025e00182c517f20ae44988be480a3000c0288c17014a17b46d8883501c64a1404b812c80a31a741988051124222da09bc6dd276103ee00180fb000604dc00181ed17de086c0018c8909d20ae467d893103fd04de0f68d10825f07b46ce411b92520ae4699893119e103ee0f68d1281ef158c5f740db800607b400540d5880233743ad84f081871ddc23383e8807b079401e40bb82d6087405d8925087a475205dc44928f500f60048003007902160018b5f010a2c32045c00316722d7c1988ba2810b0ad4592403d825e0012004c1e3001100760018316801300240f2803d0b36007201ec00303ca055c5d2402580062c945d38af302f62e2200ec003010a2e92004c01f015e00240dd86e90a2d00260f280090006) (q (ReplayFast.packedGroup 6 0x85c8ed4345a406470402b91f686830afc37c433b89fe13f48824339a436495411191ec8667108c1ca432d88460ff2193c42307f50c5e211841e8613108c20e41098882042217ec43f02110bd6256810885db14b408442e3887a0422169c43b02110b462238108857f149c08442b78a3e0422158c43702110abe21a8108853b10cc084429588620422146c42f02110976216810884b310ac084423188520422111c4270211085e2128108840b112c0844201889204220e8c445021107363018108832b088c10040f786a603da0c8c73d03a1061600a886c809f1e44027411d889604720bbc3d5007905c62d3820482b3055c5b141298b9e0f62092c3330391046e2b58176804f009c0e44117822e0722086c3bf039903963228170803b04bc2e440158236007448f810d024a1d0400a87b7098a011200ac01d123e24743ca80150ad61bbca1980e5105d0496309801d0f2a1bbc3a5819f0d4d046e0f6801c80af10e4084401d800a00740f0819500ad00760f081d90016080c08682f5002a0b841c1837902360074237816d0a420cea08dc10d042d015e2ad856304e100561ab8191000a06440e4810d03c2015c0c880150cc607841ef81c900f3158c16640158322072408680150c1a056403c811b059901e60ac80738392015e17a8563056500562b5801502ee104c33088df1d36090c377860f0e9100560c88159002a01cc02b86ef02521b9403c8191021a0492094c7492906028c05d40738322042437784c902521d24a4180a300e504a60c8805709921b940868079024b179c10d4057832215ac377805729ba061409289b50986132436a8511290604a470741858562015c084819103921bbc3a587470be6520c46f80050c3a061493783628323247c48e87950ad6043437781910b0212fc1e489b507b61d020c8c6ef021a1e5448f891d022e0c741aa83c903220f6c0f68740844f4b1c2d987608447129487985032485083e90b920321ce145c28080ae841312f425d8004840343948fe8501241507ee0f081f783ca00120f9cb3d0ac62b1a0f3c2091109078e46c8af483b722f422b40bb8176118408441d3896604220e4c00b0009013602692e9289611d497841bd83c200120c8c3dd22890616106836f06e21fa46ff828c8307105c084408b88be07dc084408580e60422004c3f70211001604280050116005415d800905a5055600f80ae821304dc084815482b71f6423d415582b60bb209bc1ef004904260de81ed25760724084826f2529042608481bd026e07b45ba4137837a07941e781bd026e06dc0f68b02826f060c09b410982aa074c09b8191039204242b18b728213078c1d981bd03ce20d494292791946071447794c901f205b436b865320e604241f081850f6e076a0f3c1e3039206f415d88b116060e943db86452666098c144820d29b1078e0e492ba83b7072494a415582aa04dc0e9c1e5037905560aa81838ac607245b94155837a060c0aa819183922ba40ee81bc82ab06140e4815502124aec999819082ab06140de83e102a906461d983c70a0e08ac0e98191106a4a1493c91b1038a23bc1bb832683a70cc415d8c80839307b40dec1d3001608040f08563026d06464d79313070a32020c3c3bf250a49e47bc87712a0a05b436b87b5015d06165b881ed03cd060e0f281370f36060c31685610aba35820c1c1ed252905f60e29033038d056e0f781ed16a905560f28136827706f412e4137852a07b4566410ba89653ba084cb4303da0d32083c4110672103a073cb6301b7158c56540c9879e52da063c83f0bb216ec9808463082102561e3815a8047008c2b181e1043900960f18024810b078c00a402583d6005612c856304b2031c00a80e710ce13e200ac259002a0214064809501b60b8c1c6844d05c60e7c18b822306a207ec1578025078644f206dc0c9018e09642b180db01cd025605780c7010a005412c810705c6042404a834510ce1132084c0c9018e1642083c0af04b2113400a8223010a0c5c272839f0192031c06dc39b2155031e06380c9810a07ca063c25901920214063839f01b6008c18b905d03f5036e12c80c9010a0c5c0fd85c3044d03263c9844c818f021418b80150446096417e80c901b6039c3c981fb055e39cc58d9263015e231c41080c7076e0e34160832d053a4dea06dc56304b1032612c8015010a0c5c22680230786088c3c981fb1ce64ee405780c785c60cd427c4085856e0b4c08480c7021602148ac80c9020d021608480c704b2076c0028387002a021411181fb03be1b5c36c80af0326314c06d410b8046076c10740db81b604260ed800502aa076c002801504460e7c12c887510721f0c06380850212042c09b813b015e05f41a28227010a088c9f980a903a6132429684ad233d05f619a844c82771b741ba886f03a504de0b084f882170e740ed8005002a088c1cf825910ea20d4409810b07a21d441d680c7010a06bc3e085e3015e05b40c1819702fa1b7418482bf07020bc410c80be8213076c002801504460e7c12c8875106a204c08580c705c604243e085e3026e02ba084c00504460e7c171856301ce15741a2887510721f0c41b88190ade02140e4813b0c3602bc1ba81d3030a1a549538108830b14d40a1886e82771b5c36e93c7015d042e12c81db000a0e1c00a84c6818f0d1c12c81db000a) (ReplayFast.packedGroup 6 0x44ac89486750f461ddc89242c98c1e042402f85d10b9a18cc34e869b059638e4172410985920e4204dc369000a172c2e8861109862614235800b00be173c2e6860f0b6a0424091809b06b63f6a04dc27701360de640d93ec86d318442e7857f06410d6e12c912e805b00cc016432186660c821abd169044645ba084c1090246088c26f8fd7120a3faa0f8c7e5060217bc34286e2824707c4091434f80821faa199c385055e04248e241f183e23fe41119006864340840fc821d84b2481a0f8c2af02124702091d1db2406096480e40df806651ac014405f80be08742bf81c900be183c199405f8c22172c2e785d1043a017c06f824f03e2096c8e28ffd2256001401980290ff2048c3358b6d210d07c602f824f0b9e3ff48e28611055e173c10e805f03f1037e1229163049e3f7c157916680bf184406f82590212091412785d10b96183c0f8916d225e4fb402f87f90cd614dc900920727ae37943bb8293205e481206fc24f0ba2172c2e685b506423f5c803900500824fb4400884b2002137c06f4321848a093c3088223069e0c847f2434f8ff2093c2e885cb069e4fb480c434f849e3f6a190c61100da088c33589d5228e0a4c1278de5203508760ad824f0b9e184418f40df87fe037c10e8004863f0c7c8e38ff3055e46e218fc31f021209648f7431f9ffe088c806431b93aa0a4c6f2427196c20ae4593421d81be11ac122824f02b617442e58611098a05e410e826f1182021c3fc866b04e237942d783a30726127c152c1dd26d509c61388fff1fc64524809427184b209c429b916a843b11ac26285cb0b9a087415289ab0ed206f41b2836925620aac3a042a588d602aa06fc60f0b96056c15281ed001611ac18d80df075d0c6e0058333246d037e46080df0ac2025a152c61108d607b4261421da3e6096480841f1843a40141119018837b1e443b0415b8946173c2e5815b03e206f43e982a50567158c04b41bd8c22074c0de82a583da07c6308815b05ea00140f2856315a1056e30882f50b9a056c0f880050a1e2e320f8c15b0c220bd40f882a482b7184417a815b000a0a96005823882b7184417a81d30002128c30781ed16b2056c5c0892704e70aec582415b8b9e172c2e693e718f6121c247854d08ca2e345c592a7293e1bac0ad8b33170a1a7c1a241258d8e0492100cf5904023dd206bc1cd01ad09c612c82e323e9097e3cd907a84b7409c909825923cd08de25a854e843b042412c91fe82eb487c914829d23e5008e011839681c705d400281d901c6025c2b1831e82eb0014005818502ea01ca071c00500e6002c071818502eb040c00b40e3801601cc0ba80e3030a03dc00b417580e605d415c839882eb0aec039414f839a0afc3964097804a0e7c1198097073a0acc0ba820d0e360f7a04bc097004a0acc0028273076e053c19894df04bd053e01280050016025c13983b7030a0df43d4839f046624c41a38fb2812f0094002800b012e1eb40a7821d046e001401282b300160de41c4834f075a0c6c04b83b104be0cbc4fb414f804a0acc002800b06f20e7c119814f002e096c1e793d30cc205d41ad93491b61096e01282b3000a002c1bc834f012e097c28282a482eb00140058379073e08cc07184dc812f00941598005069e0e7c1198175012e23343e38145029e09ca04bc237012e3e8c1524175846e0eb418d8097054a170c10e4097804a0acc002800b06f208dc1d6831b073e08cc00a8321012e03441ab821d01fa08340518e3d04b605d413843b785aa009400b82b2875b0764002439f804a0aec1594395811615fc1bb8395055e0ac4922439ba02a09648fd4395a0164834102920687270d94a0f438f91a24a2a130c26107da140427e90e2871b0e341c785010a06422a1c7c78320c50e36847909d09fe41a21c2cffd0446402a1c0c381070a425412e908c870b074414e90888703424c845828d21350dde8109023053a402a1bac375208608c48234375853a0bf481f4269a082413c17e904c84570d1c115950b10ba17d42f98604817f02fc144412d84d2098c076404b8f2a04b201ec04b098226ac01e865c83af075c002433b9c520192199c3e50f590a6e432833284f3072400281eb0f5906f614d81bd0ac609e214dc1c9071d07060c3883481af074c06b4175856e05d40c187e703810a5e19d829b052e436a19dd0610532419a107c33b041d0d8e0f7800486870d0c57743618f22185a1a1c1ed06850d560e981cd24390d462e7933082f70afc0bd41ad88021d3c132809308b103560028565015e0d4406a856302b1035606a800506c22d6c1bb8565015e2d642b38b650ad22b9c3cd86570dc20e4c5a040d586c62b2c44d8b61000a1594057853f06ee03540d682bf0ace2d9436c8b590cae0bd41ba41ad89764c7a06ac0bd000a159405780d506aa2d6a0bdc183035903560028b590ace2d9432b8565015e2d8436c83770a7e14f41c0817b06ea15e43d280d505e90e06002856915ce159c5b283bf0aca02bca2a88c50fda0ddc29e82bf1e8a050c0b0801f165e2b2c1c681b886eb15942b3837486ef2d5c1b1891286eb05ec2bc9221227248921b1c0050aca05521b0c0050aca02bc1aac01f10990d4600f8aca814f1a1c053434d800a15740f28aca835b0efc36c865703590cee19d84e124a10d161a2834d239e088c911434d84ba))) (q (ReplayFast.packedGroup 6 0x140ee827103ce493c92d871f0e32049c935926d067e06941c78650824f044c8da90a50e4a078a06bc56302422b2a001d4df01ae000c093866f030d049e001857f01ad000e00181ed031a537c0938177868e00a40bc4127800607aca6f8127039a028c11582e70572084a093c003263a20b424e40038006049c002400381ae000c14094df031a001410081770a2e1c14262800b043a07941da421da4a6486414e925c842b494c90c822323d5080606b818d068e0e5419081f789de366a0f2c4f70ec1068695883f8830f108400241798016089430a40d7a9be063428b80d70016022a085c2d104ba015c7f840d7831a145c36b814d0006537c0d480a301ae07740f28e4d02ee068c0f7800b02160bd40968aed16b22e3c0d08ad0825b0bd4523410ba716042c911919f217a0b7459d410b821604b48cb90b709c6343a096c223053a472487690bf289616dc0bc410ba3ee0a7491640d781460012063c2ad0e81002e01492b4800706340058565267e000a060c0bb018e017e02f80c11eba08146e240c185a207446e6405f84023722001c18d0a2e000c00581f70e0a51bc37e875d0eb61e442bf81ef03ca017c0ee94df031a019404585450346042c0968487291e1b4433285db018203cc1e28381265a078c06b82ed06aa009a06bc2a316b5030614580c1030e211c06b80268183030401341f78006002c0f794df0ca21b943d2418786ea09a412e904882170124238405f83da002e00194df000a002c08586510dca017a085c00b0a86017e0f587a680070d1c0c3931d29be07dc002800b03d6194416381030146000c08a821b00be0e7408541f7830e537c002818d0a2e1bf40fb800b27223e6c051808483ef09ec0024187831a159499f8347030e537c0c681ab290602140fb88eb0a2d07de2e685170dfa089c1f9418783ee06340d485170e0a1bf40f781ed042a13dc30b92c706ce061a10ac1ed0aca13142c041f7831a3934a6f8651031a145c37e81ed0a3215942c094df098a07dc27b92c883ef063428b833f034639340f781ed058e37bc1ce818790b21d020bbc33f034611b417b8365047e1e82096c33f058e049c28c85650dca063424c846d21963b7411f8e8906464e3c1b886fd108201a408a880e824f15940c6933e804f009c1b18b56804f04b4575802703ee2b3c0938b31042a2e0408b8b7f07c22d1428384ca804f2e0c0938b31042a2e0401383cf0995049e002812703ca2b3a093c127000a05dc0968aeb06c62d5c2b18b810bda20d40c38b83009e02bc2728b45022209ca0bbc36316ae2dfc10a8b8105aa00140bb8acf0aba2de415d94a11609085600281e50ac62b3a103d0e90a02486a0ebd1c5240e0bf49068333049e00a48ce92b50e3a0ce204cc17f00520f3c95a80990f09053e993802904a504ae00281e50466053c587810f015e0d8c580800503ca08cc0eb8b1302560cd457e9313106a49e448341f18d2608ca0ebc005009e1a4a0e0c1c1262505fe014849a821f043c1b18b00821f043c095cb11000a07942b18232821f043c57e800502562bfc0f2847d02b708cc0a7c55d161104b60ee800482572c3c0878afd02562b7c0968b13296623343e3814f10ea08ca0a7c12b03ae2b7a096c3d1004d04ae587800509d20794119410f961e001419881e5021e2bfc36e82c11f3e0baa087c233161e0cc400281dd15be158c2738b111626159c3c888550b021b5c2f688390f86053c1048561160903f65a380fd162d04260c191fc81bf0ccc8ef821d2041026e0149330813317cc457406f8ea215bc2a7405f80be47a2036d13b0446455202fd21504b240a2014c15b0052173c308805f048e0c7a02fc05f02b600a42e5806f2346173491985d102f2173c8e5804128c61fe4335917323e601b44ea91470131021e38b81f080df16d42e685cb0b9e056c02f80290ba205e413b806f0ff222943358611010e19d404d91cd23ea088c910409ba56237943bb876b0526026c8b2916b044645c204dc9d523f2465c8fb8717060217bca0a406f80de081c9d3918c810f17440ad802902f2017c2e785cb0b9a021c91b91d322ee47ec03787f90cea19ac18d923881330a4c6f29230810f056c01485cf0c22091c1cd91d280df0104043821528c609dc91940298b961744307802902121fa402f80df1ad62304123809b0132173433a810f256201bc6f2410fa56e493c8da926b0e4609c2084c0df0132184430785cf02124f5c33a924f242a088c8f4410981be026c0028029048e07bc2e585cd0ec21844262846b0132183c2e885cf0b6a1d04149806f11720424929817f161e2c4434d8b0882130d5c08491c5243244ec26f83788213088c4ea91eb2256043c822406f8052010c04d8005048e0f3c084806f0549042600282a903ca04b206fc09b0afe001204cc6110b96173404c920f0b12088c92340998c22172c2e7805f0132466c8c882232351026630885cb0052091c04c857f01be460c14982991bca498206fc5cb0b9e174401482472306479c909915b069e275204dc12b0053173c2e586110c1e0da4014827904b500a61b480050b96174430884c3130a017c2e785cd0c1e026c014810923823fe4893806101bd00a6002800b232a3fa488987ad006600a433a827707aa1ff48c988151bca0a4c15e41098c1e002c08485d10b9e1c5c16482cf04ee) (q (ReplayFast.packedGroup 6 0x3bc43c8751029e06d4a1385110a2e1ce426980190df500ee0708137037603bc05c87a5001e21e40a781b5014a044c0c4942700761bec28b403b801e03840748137037603bc05c87a510f23ca41b8836509120154143400f80ee038432492b908c6188406081bb01de003c09b80b90f4a22ec0fd83a9036a03943bd803b113d03960528740818304dc0dd80ef01721e943a888bb0c4207ec1d481b5018222a41e7874080ef04dc0dd80e101de02e43d28071029e06d40fd932f02e2388403b80e50033006440f810102cd01de07080711c4204dc0dd80ef01721e9437d807710f2145a03bc0e100e23884997802b0df604dc0dd80ef01721e943a880c10a8a05c40a781b503f604d40768489294a05a4089807704e905a63c3812b01ae07f2060c0e1037602340dd86a2811b06cc95440718376038407780b9002204dc0da85d30eb61e943a8807127aa19449da86cb265e0e74269808d032e062c178821902ce00ac64182a1046d01c609b81bb01c203bc05c875b0f4a1d442e984cd28661bfc9c9932f111e05a4132812f00e20302070c1b5004e07ec0da8137122602e400881b50c5207ec0dd8027048a0384077875b03862b6456e8ad109524e1c2ef40e1817204dc12281bb01c109160da802703f601140e181db8abe2b6a0e1c1b5034b1584013416b80ca0674045412f8376002c28841018236044a070c7a501dd02e600a81bb0292053c09b81b503f602e457b8adb175a056417482bb16224ccc5a880e1106a051459e820d1c7a039e2ae8b9681c349e4a558b8c8173158c56582bb0466157c013855b0c7a190c56980e103b900460cf81bb01de0044023874303d1011e0d4808a802306a404581a9033e02e40dd801101de04dc31481fb0e86172c097834706a6011c03285170e1204043bd887907d2188409d40e58106039a05ac2750e8102360dd943880230d740cf81a50352053c09b81b503f605ac05a81bb01de1d7c3ad928b04b602e42ea8415008a1d3c31480470022192c30e862127ea009c3a0830d0ac22b0456c8add159602340e140118c52011c2ea8415002206ec22184d301c902e645e845e816b06a40cf816b037603bc3af81a50eb64a2c12d874f029e04dc0da862903f602ec0ed85cb068e0d4c1258245008e099c2a7861f016a11a432580b9050d099e3148047008a4b6c0dd80ef0ebe1d6c945825b0e9e134c26a87450c4214541d583d3055a03e401388d50c6e097e2b08adc84b70c2c05d81e98016145a0b5c1a9011622ac0d2814f026e06d40fd85cb02d6191c1a982450b4e430c0f187a504ea4a2c013811311aa07a425488f084b3096412d9221053a47d212dc1d1051a480212cd2412412097491540b7816e471c8dd828d23a902de05b91ef0462487205bc21705a647f2002c0b70009033e067800483830704002425585f200120dec1bd0009094e12f800484733934002422b86760012032c065000900f601e8004844f0d84002404b80960012112c5850009086e7148004811f023c0024213a9420012108c2670009080e3db8004809f013c002420186b200120ffc4b90009022604480048293052400240fb81f600120dbc1b7000907e60fc800483eb0c9400241ef8bc200120f6c803000907ae3b6800483cb1a3400241e387c600120f0c31d000907761898004808b011400241d9902e00120e5c58300090446088800483934e6c00241bb8aca00120dac1ed0009061e2b38004830b1e4400241798ad200120abc7990009053e0ee800482331e6c00241038f2a0012077c5810009038e2bf800481a315f400240c98af60012052c0c90009025e24885e9024d02161e7817e80f317cc4da926f0cd101ce2f9811880a3074c013403388ba0212012c3950009008e32a8004802f437c27f919c800b07ec00281eb002e072404b80730576158c1674017839201cc00b82b90045005e04b80250066029400b40338392158c1c84017800a009403c805100e6005c08180ef0b6a15ac21094cf074e09bc07191af0352408c108825522ae522c01990a10ff6072a052c07902060014012805100e6005c2b58421079e1e2436b80ef01c607240e680a505660d2417083e7043e0952028c00501c607d2012c14f000a07ac012800501c6028c02881bb0435009604b802501a1053e00a802502050436014861481c700140f5800501c6078404b810300520344077c005002a108407740e383f6025c2b1810c80f3038c1598078821b072422940d18ac6040c0e4800502ae005c06882bb058903be1e780ee820701e40fd82b280f3053c0e4800502ae07fc0bc8347000a06d408181c902ae005c17081ff02f20e1c1d68203047201e41c885c3066204340114079800a000c0e4889300f1040e0e4800502ae07fc0bc8185058a0ad40818396830b0724002815703fe05e41d681c9040608e4166890f250505e61c381c90472001415d8657059a0b3c1f58f30829f07ec04b412785360c2205bc0b701624b3a067c4d500c9020e15d812a80f301e4041814d03de537c3d24083810600940c2408380f200943d44079a63a033c0ec81eb03da07ec04b80790105033e00281ef0e82000c002931d031a045409388bd0fb6393403285170a8a151c2a484d307e60d1c3088745019e321c08a814f01ee1a840f3926a829f0a141418315029d049e98e837f022a) (ReplayFast.packedGroup 6 0x16024846b02360fd4251822503b243a40c38179278a0014126910320d6435c24885e900ce3da49f5830880af015c87c411b8cfe43f208ac493024d042e28184fd21f1041e0dd8224820306d43a040ff88ea03d634485d90a9e4c0403140ed81ea03b414e82b11b9103d67ba8dcd055e3d02076cf3d040a3702053c61d014d004602f80e30021039607580d2809b3a345734011809a0042002c0052511034e034881f0f75021622c8084814f174c0534049836a0122036c0d302be06ec03640dd81ba2b02070c7370015035e103920681a706eca7c840b00db01b4a1940cf81c6037a051c14f15cd004600892068083004490380412389004605180108197074490340c7834613d2061c0ab033502565728ae715f2069c56040118022477a024c02703f612a4479400d826e06d4006803f015e053c0f281b505ea2e3c5768b591ce60ae45a38b1f26661df45ac400d833a00fc0da80af04c200342fa85f9009219dc12c404981864872006c1b5015e09840f281a3012a0124055800c8093012409480c72859003600681e5036a02bc1308711034607ec0d48095029e0124204826b01a601a443480cb07de059c0b28114819706d443480ed04da119c3ee8114812b00340da80af04c2079402494a5090a175496d80ab0e2201a404a80d30c42516c048802a812b053c0da8095022502ae267868709e900360da8049001a2144453841104a6079405580af033a0144063d2b1018b05d412c86710586030e8f884ff21d9030646b8af4817f17cc2e5868300ee4b6a05dc3871e6102e61c3846e816f02dc9139021052a481a05bc0b705a20abc8fd40b7a016097480a40738b2a183c0864071839e07b202fc05f016d010e04281a3033a00fc09b814f008602ec123821b01de061c4348073017217d404880711092442a05cc0ef02f221a4123813703f606a419180ef037602bc0bc82ad017e1d0410180b88177021401f80d1010a02bc0a780bb03ca055c0bf818500160f2c947819d017f098417a827115da0d045a340bb810a02bc0a7824700e621a415682470052093c0c7819d064609841c682f511b6079c57686e1168d021618f810b063e02147fa8217200102ce92a923d04ba486a042c31f052a0b8c8dd4077830e03ec042407182ce031a036c1bb0df614340464065837638ba02fc06503a2017a032c06504ba015c8de406580e24722026c0770146010617e920c807f06740d180a9001211ac02680bb01c6145c03287130166093412387330102085405a85c500da41d4020820b1002212c1ff803f09be4302059c077014642ec90683a1240d01960f48077014642ec906920703ae0e82026c091013a02a403281bb0b8e013442b80e3033a06a40d181b5047204a441f87610e9a0bdc350821c80cb02442e380090152000c04e819d0352068c0fd81370376003c07780010472145c03280cf025250b4a25883f294600ac17b80b301b20684022877b027502ee0078009033a06ec63d85128173035c1748158816b1c4c04090b521c207e48b484e3000f0b7400340a38462088c9224077a38a07e4008c29d23c1002600480a9036a1312004c077034602a404e8107036a009c028800f034653e40548003035207ec09b81b50012463485891c72396028c5ca8ad9028e2cec008867b2391028e1768b49065e2d6a03bc1a30152027408394f9035206d402880270146002403b918c815706ec26681e30346189400c884501e9028e054800f08d6074c318800d0012472a03bc1bb029204dc054846b001a000c0518091013a003c0ac8b5106562cf49978051239605641958b3d08d602ac106839d017d002605181fb01520024569846b001a003c03b80f31612054c062824d04d101de05180a900062d240fd800f016a0a2c03b92de816b0924126820d166a02d4195836316b502d68d082fd233d01de05981fb15a6003c14483a50ac62e5a038c22323e1017e05b829d05fa46e2008c071002216542e78f6103521164086401180e2017c9978019001e06ec05a80110bea0fc4899800b0e12527c1a98076802302d40dd851104361e9428b819f029e06d4038805f03f6032c28b816d02560aec573801116c102d60da8071265e006400781bb008a02e428b8511033e06740c584d30d960bdc05a810d023608343a040b5848206ec28884d308b2524c97994a301b2182c05a40b9808a1d44997800b06a6484403bc0a9031611640dd850d07e60bdca49808d25e501c602f801902ba003c0fd81bb036a068c0cb80650456145c2a2854909a617d49ba870903d211642e780c3003a10544868c872982528a02fd32f001e07ec0dd8003031a0cfc0a6851900ca08ac28b85450a8e152402f81a308b2173c00e87a5293e1d7407f8a4f04a22434136831480bf0cfc0c69210807720ac5d640198032078c266800f251613cc2ec803b080e017c0ee82390bea063437d80c32265017e266816a80771334097816a8033065c11c400f837602e40708071001e133478284f125160004097841b0346017a007c0e1017204dc0da81fb001e1914041885a802304ac0088b8f168e2d641f08ad08023244415d8b64801f003c03885d70022172c2ea80bb03460bdc05c81b508ae1a841a2400f81c204dc0dd80ef01721e9400788790076006407494270a2e12240ce840506a2022a00cc0e10376)))) (q (q (ReplayFast.packedGroup 6 0x7ec033885b01c60062033c107000d01860c1850a806306d4018405f836a0302021c043020d017610482f280b704648f2405788ae017a02ac10300e1014e0d7806e80930464866404384121cfa020c39d0a3500f60da803d077e0ec45b2403d836a2b9c1d98af8800b04dc0da8041007a00140dd8155015e05e40c3854115ea2be415d809509ce2b7c57180a103a901060da80d4807b06d400281bb02aa05e456081b5000a05e406a856315ee0aec2ae8adf04260d0a002c1b5008200f40c380050376055405781e72992232c3fa8f6d0dc2237474680fd02da1d0406881990ac600ea020c1b5007a061c00281e72992232c3fa88c50fda03540dd8155015e3db437088dd11ae0aec07e838709ce043c15c8b1501ee390419e403d836a061c00282fb01a900160da80d5036a01040d281b5008600140c38041070e06ec05785410092014c5d584e916a6028459f85ed066220dc05c87ed0079014e0da8187260a01462b18bac809306d40c380050aba2e62021c1b5000a061c1824041836a06ec0aa818715ba00160da81bb02aa02bc06a8e73057600141199333159100161df804311de232c3fa81c5000a03440da816d037602bc06487b90cf2493c27f9214800b06d406a8041106a010c1df88ef11961fd40e2800503761b7c194818702fa41b2002c1b502da06ec00280ae808706d406a8041106a1b7c19481bb015e39cc1df86d700861fd4465945f299224645a34043836a06ec05786d7077e07140b68004808306d40dd80af077e4a1493c81c511de05b436b800581a2001201ec16d007a0344003403d841216b2002c00501ae13fc0859254806702ac386402f836a1314309803d083203ec35b874d005e06a4019403d836a04dc3a0403986ba1d3201bc1b50d42083a01ac1b511422b72018c8dd158100be0818575037a1d9476081c8805b038c00bc19d000d00361dd89f6800f001c020802d048e001c00681b5005a00fc057803500161ccc10a824d0352005c00280b5005e4e840184035800e0ce408580d6802f068c016400d800e017c0da8007005a00fc05787b900a2010c6b180ee800f06d40168005000e068c006803f015e03bc0c387b9006a005c06b80c3025100d627f8503051a02cc0059244802f47ec065920c800f00b401f80af019206a40d18001000a131423a8481006a072c11f84db000e3e1c90390c1235a41548bf80f5026200dc43f9253100e0b7414840078002001415f84ff002e3d5485d916f01ea001c90c4035805a00fc2628475015e03240d481a30002001401a8129048e136c01c84ff005e3d5407a9218807300047c3803101ea494a01ac001006a3e1c903924522aa43048d680f503060b6410e874d05ee1c846854035800213fc7aa913b217603d42db821c8063455405690c0805f001415b82bf09fe005c8b780cd227500b605b802d005e408492282b1240d00be0168377040a0abc906402d8062037ca3f800500d606d401c902120aa00bc01a80af0216495400587330102494c0169155048245fc0998e66805b00b481040398062037c0da800509fe02bc01ac1e90a2e08e439d81f6806306d40028031240e037c0298055217644ec01c80af01ae00d40054039800a07a428b80358e6616dc90c403181be06d401881e90016035c05740319b3651fc0da87132016412c11c802f015e035c39980812432001402e807f005a1f243e7913b0cd620a4120916f05fe088415c8336800b43a400290f10062082401a8fd3055e43e201ac03521fa00148788031041206d401f81a3035200e405790f921be002c0c182230e66093404e90e1220e0bdc86b823528fe0b6c880828b04ee321201ad0f9000a43c40188209007900c602b90a700623f4c01a90fd21f20014878804908a243841de81a921bd015e01881a31fa500c687c803521fa43a402b90a70062016c88385b902dd016e01a90fd000a43c403e8057007200cc02d90d7039602ac11c81ab0192429c87c8e971d321cd4980943d068e43743868f4d26a217e49b9829680b700d487e807d00ae00e436b81ab0652429c01890e900c2179487c80490b7a0a7c02d871f0f920b5c883933921ba0c5c27d943c80af00d487e807d21d200cc87c8229220e1c7c02b829f21ad015e01a90fd00fa00cc114910721d243e4459803521fa0014878807d0066072c26d90f921d23a5c74c888d112219ac971811d21be08f486e80c90a6e2db4276910306da41aa024d0f9006a43f401ec29d21d100d600290f1036a00d422a84c4807343a40da8048806b3f4c00290f1036a131422790e1006a43a403090f90072440c2f4860b0c2600f402d91070f924ce418c8317221213ec34393ef0e1a061c3f04049a212145c08580ae807b001487890e900c2113c870859d21f100e67e9800521e2113c870803521d2018487c859d00b6441c3e587c9258a4b9c99c83192212029c88085c127da00e4193832d21ae429c23984db05de40c401e83f2800b012400290e904ba43e2002c46b0946041c87c8225030e05e400290fd00ae3f4c87485e500ce41ac08f9289015e13f488480970922440c08a886910e104562fc92da812f2bb49318b8e80cf019c08a4057800a128c03e808a800b0014870840108d604a47e990e900c2015c04b910280af08940c393c50cfa4402002c057036a00141fa84a30109) (q (ReplayFast.packedGroup 6 0x4c000814f03f64be4a568040802700140da80310036004c0d88021044a00040fa8209044e1d443bb877f0076014402e80af00b609840298139027e19fc01b8163032900de01b839d04fa0c0a029c005006200043a88209044a1ddc028822703ea1dfc01d81b100a5016e00281b10412016a02ec0050e720604032405b827a014ea7e88870e8a015a028c005036a00043a8822703ea00c411287770efe00ec10481ff0d96034c73f845701160144a518511015e014c350819d041d014e0ce942080a300140da81b10002089c3a8847908361ce409c813d027e02bc107827f27fe1a8201dc30f09ae37e432840318086000411381f5041200c401d814f00a2123c0ff93370c5212c4187814b03f6007a028c0310412012606c86ec807707ec00280010ea20124046809f00ba00ea024c0310412151424480e901d6036401d4031800a06d41128001080610140fd803100a601449848cd50092225a029c005006207ec20280010ea2023401dc049005500c6002800100621d4411784030002014c0fd80310c7a18a42028043044e07d42a4814b007608ec00f4053800a06d400082250eee00c423c863d061e26d46e8803b2782044c28b84d900a5014643c94c280631014104803100a207ec02440518056059c05888708093000402480a5008101260028001044a1dec0208263045a0aaa018c4030412000401885a70b3e326c07280418002089c01ec043036a0ae41748563158900c601d814f006100ee0028001044a1dfc20282090312059c04f8005011639fc334826308b500c60da820902260a9c0188a7125c2122a018c005036a0004112877703ea089c0498e1700ea02bc4d88651006d007e0da801f01ce2b6a00fc1b50d42000c3ac88bf0f8e158c00ec1b515822b642f68ac6800706d43bc4001829e06d400f804303f601040008aed000600745c581c100a22cca001c1b5012a2b42000c1b503f6010400f804307aa00f400180011f1623343e382bb0092244401d823300622b6c999870701ba2b24057832b0e1607ca01dc1b5008607ec020801f07aa00f4001800100923e2c46687c70576232c3fa88b10ac62c4401d933316a231f419580af0e162cf2024c1b50da5000600281b500863e2c463886b003e0f543d28225000e00040b6806d00de02bc57a86d900c1000e0da8043003a000c15d805b0c8a04aa001c1b5008600747c588cd0f8e232444e865705ea000c57a81cd0d0218a47b8884e8007007402481b5008600740018b3b00a30aec3fb8070800706d40bd80af066a000c56383e1165901260da8043038206d47c588cd0f8e232c3fa805f0576071c0a2812b01f2163c5a74041836a07ec5c781b500862b740208b3f15f2007c028801d17560cc405c816d036a001c0218bab0bda20d4409801f0092016c17a80e3036a2eac0e68019015e125c15f8b5302ee487202dc0050412100463d81ad02a213ca024c1b5008619141824007800a0894003401d800a023c12986b9009204640a4836b0c7200e41ae847700b617d400e4051836a014456e4041836a01440da8043003e1fdc182401f80d6053c00f81fb0082010c0da82bb02b501060fd81b511aa06d40218f8b119a1f1c0208ad3158e156c9898adb04062b62020c1b51f1623343e382b90aba0d0c5908b35266605145a4401f83f606d400f806b029e01f4021932f00ce2bb4560807f0cae003c05d82b906522b84a0287630081019e0a7801f00d601f41ce808100ce06d42ae8b84812b158c5c64067836a010c1c382b9007e3e2c32b89111e6223140b683290fda019c0d580e30286003c0dc80bd0aba4aac5904081836a4cbc56880312506244413180f902da019c071800f112a1d8c0b3407f836a010c15c881115c101f602182bb00e306d409581fb022e07c2035c1b5173207ec3d9401f836a02bc00f81b5029e1c0c0da807100d6053c05780431ce601f45c28b490576170c5849333164101f60da80af00fe39cc2ae81b500fa2b2203fc005036a010c1ea855d060e08042ad8ada80e306d4038406b836a01ac038cb99036a05543d9406b836a01ac057865705ea060c02188611f1501ae0da80af170a157400f8ad0809b0ae458f4045836a0752021c1b5026e07ec565889b008602a40114043836a04dc026804516ca010c0578b61029e2b9c0bd8b58809b00140da8137008a2d94026822500e22d62026c137023205640da8043026e055406d4043836a01ac09b804516ca053c5738b590cae170c0268b190c6a06d409b807f008a041c3d28095036a01ac09b814f15ce01145b2807f16b2170c58c93331602141c597838b295623143f6855d00862d6a026c1b502da064c026407f800601aa022c1b500d604dc022931d030a01fa022c1b5015e01ac09b81e107962d845ac80810412011204ac1fb1595020600281cd02fe0afc084407d8a0e00c2035c137036a028c0da8b4100d62d9403e8209010202541a68b5a812b1d440368238810306d45ac80af02aa060c565809501022d6a04ac2b70ccd02060da856302b2181c0928b6109ca2cba03ec1b500d62d94022c04500fd01ae00281b5026e01ac03e820100fd01f60358137036a2d6403e811900ff05640fd80da80fb06d4038c14f15ce01be003816d122101ae0a781b5026e2d645a083b90cae1dcc46587f515ce03c47bc80af02da) (ReplayFast.packedGroup 5 0x2e0058409003606d4021800307aa003c000400b836a000c000804307aa002c00381290b7e020c0818038800f00140da80110026001c0bf4013879e0402005c04307aa00040018025000a002c08083cf009605fa007c0770e81002e0da800b000f183c07d87408007000c00980010ea2001c0f280150206022400b801f0c1e003c07d80190be60c3c034846301be0014a25946d00c64d3c147401f800a004401c80ed01fd005e00380010026040c00b401987de0152007c60f0c7a02fc02a4007800a06d400180130002089c3a88007003202640bf810d032200a41b7836506e2168452186a1001e0d14091824d0b161fa2007c00506e6512ca3684a1083611fc00780628033004c01281fb000a06d40008013000600640a785bf0ede512c0038043044e00840ce80ef007e068c05782f70d42007c107877704b219cc062401980260042003c0010006004c003801b008e001e002817f0352092c1b28371050e1fa4a3684830109000e002801300020064011817f06ca0dc4001824f04960a1c3f48483090a0212001c1fb000a06d40118001044e0064009810d00860f54003809b19aa05fc1b7802d094e50cc05788f9008a02640718113031217dc3b5800306f600c427a84d10056016404881ab02da11bc523812d030647e48b5808723ed00c60cb8141034601ea016c20d02c20f02011c005036a0064009800700021d440f2810306ba07bc02587d10f121d1c05f85f302260dcc16f818908c61f7c980848d09a203a40158091019d006600380010032040c12b40198026001c0ee8025036a02bc00d819d04c2065417a81cd1715001e00082270046004c003801900224e44275800500021d440468025033a35a404888088047004c00380190002006c0f240198e66002a003c1b50dae004c000801901c2002c03981e1002a03ec05781b50086222c009800702da008c0a78044804706d402181c50fe221ac030804c80330064010c013003700b40124019800a06d4009800103ca03bc005877707de015c2058409095e21e40458019003613440a788f90122225a00dc0c701150066005808b034600ca009c005000208240fa82250026100400c801b00421dec22b8e7f062232b4386402180261004104802109e218bc26880488043001400080212612089c0fd803c8043082400984010076000422b80790486133c7a281a30045006e0028401044a07d4104822700361ddc0108031006e00ee2e68456806f1b340b0833c80631a5c18740218802082412a90c90c8612c200dc0050796100410483ef0f1a1254257870108ae207c2e682548033004c00081f504120062009c1b50062))) (q (ReplayFast.packedGroup 4 0x524000802f0029002e0da80070006045c00080270ac22b1a001c1fb000500260da80010ab2009a001c003036a0004013856115b1001e0fd80068007053c0da8713010606d40fd80111582004c0068003095600249998ac7125e2b22004c1b503f60044560800d001602840044013836a07ec0058012802b06d4009c00104be009a006c1b5001e06d40fd8120801706d4001871303f6000401380111582003400981b50576002a006c1b50e2607ec0088ac10002009c56383830662157c56d800d158a0f3c0db8082801b06d40fd800d15a1002e960812a800706d40008027001615840da81fb0005002e0da800103f603cc005839d00220054163833f0d524dc42c78120802b06d4008800103f603cc005839d004e001c00481eb00272b140b98ad0801306d40fd8ac9065e000456e80351ce623bc0ef80af118e0d7c4109403043e00244d84011836a003e00081a4801706d400080270ac206d4005800103f603cc003800f1592044456e82b926662b12007c1b50e2607ec0058ac7000e06fc00e8835250a00040138c7d125e02bc56e804f0ab22b4a005c1b503f6000401385610005001e0da8001004e15840ed4003829e2b02000c1b50086000c000800703ea020a003c04307aa000400180070016001407781b50086000c00081030105) (q (ReplayFast.packedGroup 1 0x24001800f15a5000e0da800703f6000c0a7808f0422084c1b380af0016001408282b905762b7c57f8afb06963a72002c005000e07ec00182130232) (ReplayFast.packedGroup 0 0x36a04dc001800103f61cba001c1b503f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38784 : (runProg 6 (evenMask 217) (s38784,get4 s38784 0) p38784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h56 h64 h76 h80 h84 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R (R Z6849 u99 99) u108 108),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4452,(R (R Z7778 u99 99) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5138,Z1749,Z1749⟩,⟨Z2628,Z6080,Z2628,Z2628⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3763,(R Z7106 u64 64),(R (R Z163 u8 8) u12 12)⟩,⟨Z1139,(R Z4643 u103 103),Z1139,Z1139⟩,⟨Z1963,Z5433,Z1963,Z1963⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6266 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4015 u8 8),(R Z7391 u64 64),(R Z323 u8 8)⟩,⟨Z1369,(R Z4802 u8 8),Z1369,Z1369⟩,⟨Z2199,Z5611,Z2199,Z2199⟩,⟨Z3043,Z6514,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z542 76),Z4188,Z7625,(R u76 Z542 76)⟩,⟨(R u93 Z1499 93),(R Z4874 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2482 u108 108) u110 110),Z5800,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3254,(R Z6644 u108 108),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R (R Z6868 u64 64) u108 108),(R u65 Z28 65)⟩,⟨(R Z957 u20 20),Z4516,(R Z7799 u108 108),(R Z957 u20 20)⟩,⟨Z1791,Z5159,Z1791,Z1791⟩,⟨(R u113 Z2714 113),Z6130,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3843,(R Z7162 u64 64),(R u84 Z183 84)⟩,⟨Z1167,Z4683,Z1167,Z1167⟩,⟨(R (R Z2003 u37 37) u47 47),Z5464,(R (R Z2003 u37 37) u47 47),(R (R Z2003 u37 37) u47 47)⟩,⟨Z2965,Z6362,Z2965,Z2965⟩⟩,⟨⟨Z386,(R Z4039 u8 8),Z7523,Z386⟩,⟨Z1409,(R Z4819 u8 8),Z1409,Z1409⟩,⟨Z2245,Z5667,Z2245,Z2245⟩,⟨Z3067,Z6546,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z599 76),Z4316,Z7706,(R u76 Z599 76)⟩,⟨(R u93 Z1533 93),(R Z4893 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z5861,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3309,Z6676,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z6993,(R u1 Z45 1)⟩,⟨(R u84 Z1019 84),Z4551,(R Z7819 u108 108),(R u84 Z1019 84)⟩,⟨Z1833,Z5190,Z1833,Z1833⟩,⟨Z2778,Z6182,Z2778,Z2778⟩⟩,⟨⟨Z256,Z3880,(R (R Z7277 u64 64) u108 108),Z256⟩,⟨(R u29 Z1255 29),(R Z4751 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2074,Z5502,Z2074,Z2074⟩,⟨Z2988,(R Z6398 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z455,Z4136,Z7541,Z455⟩,⟨Z1443,(R Z4838 u8 8),Z1443,Z1443⟩,⟨(R u109 Z2320 109),Z5716,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,(R Z6578 u99 99),Z3093,Z3093⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4352,(R Z7738 u99 99),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z5089,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R Z5994 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R Z6710 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z7055,(R u1 Z92 1)⟩,⟨Z1065,(R Z4590 u103 103),(R Z7845 u64 64),Z1065⟩,⟨(R Z1870 u108 108),Z5280,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2828,Z6222,Z2828,Z2828⟩⟩,⟨⟨Z288,(R Z3994 u8 8),(R Z7361 u64 64),Z288⟩,⟨Z1329,(R Z4770 u8 8),Z1329,Z1329⟩,⟨Z2151,Z5546,Z2151,Z2151⟩,⟨Z3018,Z6434,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z501 76),Z4163,(R Z7587 u64 64),(R u76 Z501 76)⟩,⟨(R u29 Z1477 29),(R Z4856 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z5754,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨(R Z3205 u110 110),Z6610,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4402,(R Z7758 u64 64),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u80 Z1644 80),(R Z5107 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2576 49),(R Z6026 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3405,(R Z6809 u99 99),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R Z6854 u99 99),(R u1 Z9 1)⟩,⟨(R Z906 u20 20),Z4470,(R Z7783 u99 99),(R Z906 u20 20)⟩,⟨Z1755,Z5142,Z1755,Z1755⟩,⟨(R u84 Z2663 84),Z6088,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3773,(R Z7137 u99 99),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1143 u88 88),Z4654,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u110 110),Z5438,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2927 113),Z6274,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z340,(R (R Z4020 u8 8) u103 103),(R Z7397 u64 64),Z340⟩,⟨Z1383,(R Z4806 u8 8),Z1383,Z1383⟩,⟨(R (R Z2212 u41 41) u47 47),Z5620,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3047,Z6522,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z546 76),Z4206,(R Z7631 u64 64),(R u76 Z546 76)⟩,⟨(R u29 Z1504 29),(R (R Z4878 u8 8) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),Z5810,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3260,(R (R Z6652 u64 64) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R Z6880 u64 64),(R u65 Z32 65)⟩,⟨Z962,Z4527,Z7803,Z962⟩,⟨Z1821,Z5164,Z1821,Z1821⟩,⟨Z2734,Z6146,Z2734,Z2734⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3855,(R Z7206 u99 99),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1195 u88 88),Z4699,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2033 56),Z5474,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2972,(R Z6374 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u80 Z394 80),(R Z4044 u8 8),Z7529,(R u80 Z394 80)⟩,⟨Z1413,(R Z4824 u8 8),Z1413,Z1413⟩,⟨Z2253,Z5675,Z2253,Z2253⟩,⟨(R Z3074 u64 64),Z6554,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4330,(R Z7713 u108 108),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1552,(R Z4901 u8 8),Z1552,Z1552⟩,⟨(R u113 Z2516 113),Z5954,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3314 u120 120),Z6684,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z7003 u99 99),(R u65 Z65 65)⟩,⟨(R u84 Z1029 84),(R Z4560 u103 103),(R Z7825 u108 108),(R u84 Z1029 84)⟩,⟨Z1837,Z5212,Z1837,Z1837⟩,⟨(R Z2782 u120 120),Z6194,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z3884,Z7309,(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),(R Z4756 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5522,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2992,Z6410,Z2992,Z2992⟩⟩,⟨⟨(R Z481 u12 12),Z4142,(R Z7545 u64 64),(R Z481 u12 12)⟩,⟨(R u84 Z1448 84),(R Z4842 u8 8),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2324 109),(R Z5727 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3102 u108 108),(R Z6586 u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z755 80),Z4366,Z7742,(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),Z5093,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z6002 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R Z6757 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,Z7066,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z4599,Z7849,(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z5295,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6232 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z292,(R Z3999 u8 8),(R (R Z7369 u64 64) u99 99),Z292⟩,⟨Z1347,(R Z4774 u8 8),Z1347,Z1347⟩,⟨(R Z2160 u41 41),(R Z5560 u103 103),(R Z2160 u41 41),(R Z2160 u41 41)⟩,⟨Z3028,Z6442,Z3028,Z3028⟩⟩,⟨⟨Z505,Z4168,(R Z7596 u64 64),Z505⟩,⟨(R u93 Z1486 93),(R (R Z4860 u8 8) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R Z5763 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3209 u110 110),Z6618,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u80 Z819 80),Z4415,(R Z7765 u64 64),(R u80 Z819 80)⟩,⟨Z1659,Z5113,Z1659,Z1659⟩,⟨(R u49 Z2587 49),Z6038,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3422,Z6829,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z6858,(R u65 Z20 65)⟩,⟨(R u84 Z922 84),Z4492,(R Z7789 u99 99),(R u84 Z922 84)⟩,⟨Z1761,Z5147,Z1761,Z1761⟩,⟨(R u84 Z2670 84),Z6096,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3797,(R (R Z7144 u64 64) u99 99),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1147 u88 88),Z4664,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1983,Z5445,Z1983,Z1983⟩,⟨(R u113 Z2939 113),Z6284,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4026 u8 8),(R Z7500 u64 64),(R Z349 u103 103)⟩,⟨Z1395,(R Z4811 u8 8),Z1395,Z1395⟩,⟨(R (R Z2236 u99 99) u108 108),Z5638,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3051,(R Z6530 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z555,Z4228,Z7692,Z555⟩,⟨(R u29 Z1508 29),(R Z4883 u8 8),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2499 49),(R Z5831 u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3293,Z6660,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z6931 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),Z4534,Z7808,(R u84 Z970 84)⟩,⟨Z1825,Z5173,Z1825,Z1825⟩,⟨(R u56 Z2748 56),Z6156,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,Z7249,(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z4707,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,(R Z5482 u103 103),Z2041,Z2041⟩,⟨Z2978,Z6382,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),Z4122,(R Z7533 u99 99),(R u1 Z408 1)⟩,⟨Z1426,(R Z4829 u8 8),Z1426,Z1426⟩,⟨Z2263,Z5697,Z2263,Z2263⟩,⟨Z3079,Z6562,Z3079,Z3079⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4338 u103 103),Z7725,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5059,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2520 113),Z5974,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3318,Z6692,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,Z7011,(R u65 Z69 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4568,(R Z7830 u108 108),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1857,Z5220,Z1857,Z1857⟩,⟨(R Z2786 u120 120),Z6202,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z276,(R Z3979 u8 8),(R Z7313 u108 108),Z276⟩,⟨(R u93 Z1299 93),(R (R Z4760 u8 8) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5529,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2996,Z6418,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z489 76),Z4147,(R Z7549 u108 108),(R u76 Z489 76)⟩,⟨Z1452,(R Z4847 u8 8),Z1452,Z1452⟩,⟨(R u46 (R u45 Z2330 45) 46),Z5736,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6594 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z776,Z4380,Z7746,Z776⟩,⟨(R u93 Z1595 93),Z5097,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),Z6010,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,(R Z6772 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,Z7085,(R u65 Z116 65)⟩,⟨(R u24 Z1096 24),Z4612,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1940,Z5418,Z1940,Z1940⟩,⟨(R u56 Z2841 56),Z6244,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z296,(R Z4006 u8 8),(R Z7376 u64 64),Z296⟩,⟨Z1354,(R Z4778 u8 8),Z1354,Z1354⟩,⟨(R (R Z2183 u108 108) u110 110),Z5578,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3032,Z6494,Z3032,Z3032⟩⟩,⟨⟨Z525,Z4178,(R Z7605 u108 108),Z525⟩,⟨(R u93 Z1490 93),(R Z4865 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2433 u103 103),Z5777,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6626 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z823 80),Z4426,(R Z7770 u99 99),(R u80 Z823 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5125,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z6052,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,(R Z6839 u99 99),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R Z6864 u108 108),(R u65 Z24 65)⟩,⟨Z926,Z4502,(R (R Z7795 u64 64) u99 99),Z926⟩,⟨Z1786,Z5154,Z1786,Z1786⟩,⟨(R u49 Z2682 49),Z6106,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3823,(R Z7151 u64 64),(R u84 Z179 84)⟩,⟨(R u24 Z1155 24),Z4672,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z1998 u37 37) u47 47),Z5454,(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨Z2952,(R Z6292 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z380,(R Z4030 u8 8),(R Z7515 u108 108),Z380⟩,⟨Z1404,(R Z4815 u8 8),Z1404,Z1404⟩,⟨(R (R Z2240 u99 99) u108 108),Z5652,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3060,Z6538,Z3060,Z3060⟩⟩,⟨⟨(R u76 Z593 76),Z4235,(R (R Z7698 u99 99) u108 108),(R u76 Z593 76)⟩,⟨(R u93 Z1529 93),(R Z4888 u8 8),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z5846,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3300,Z6668,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z6970 u64 64),(R u1 Z41 1)⟩,⟨Z980,Z4546,(R Z7814 u64 64),Z980⟩,⟨Z1829,Z5181,Z1829,Z1829⟩,⟨Z2768,Z6170,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R (R Z7258 u99 99) u108 108),(R u65 Z239 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4728,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2052 u8 8),Z5492,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2984,Z6390,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z441 65),Z4131,(R Z7537 u99 99),(R u65 Z441 65)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z4833 u8 8),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2267 u12 12),(R Z5709 u103 103),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3085,(R Z6570 u99 99),Z3085,Z3085⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4346,(R Z7733 u99 99),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),Z5066,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z5986,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z6700 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7030 u64 64),Z88⟩,⟨(R (R u84 Z1040 84) u88 88),Z4580,Z7835,(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5244,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u56 Z2796 56),Z6212,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z283,(R Z3984 u8 8),(R Z7323 u99 99),Z283⟩,⟨Z1321,(R Z4765 u8 8),Z1321,Z1321⟩,⟨Z2133,Z5535,Z2133,Z2133⟩,⟨Z3005,Z6426,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z497 76),Z4156,Z7559,(R u76 Z497 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R Z4851 u8 8) u103 103),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z5745,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6602 u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4386,(R Z7750 u108 108),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5102,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6018,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3382,Z6798,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3732,Z7089,(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),(R Z4624 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1956,(R Z5423 u103 103),Z1956,Z1956⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6256,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z300,(R Z4010 u8 8),(R (R Z7382 u64 64) u108 108),Z300⟩,⟨Z1358,(R Z4783 u8 8),Z1358,Z1358⟩,⟨(R (R Z2188 u108 108) u110 110),Z5592,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3037,Z6502,Z3037,Z3037⟩⟩,⟨⟨(R Z534 u12 12),Z4183,(R Z7613 u108 108),(R Z534 u12 12)⟩,⟨(R u93 Z1494 93),(R Z4869 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2469,Z5787,Z2469,Z2469⟩,⟨Z3243,(R Z6634 u108 108),Z3243,Z3243⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4436,(R Z7774 u99 99),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5133,Z1734,Z1734⟩,⟨(R u113 Z2612 113),Z6070,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,Z6845,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z6850 u99 99),(R u1 Z4 1)⟩,⟨Z883,Z4458,(R (R Z7779 u99 99) u108 108),Z883⟩,⟨Z1750,Z5139,Z1750,Z1750⟩,⟨(R u56 Z2645 56),Z6082,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3764,(R Z7121 u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨Z1140,(R Z4644 u103 103),Z1140,Z1140⟩,⟨Z1966,Z5434,Z1966,Z1966⟩,⟨Z2893,(R Z6268 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z329,(R Z4016 u8 8),(R Z7394 u64 64),Z329⟩,⟨Z1370,(R Z4803 u8 8),Z1370,Z1370⟩,⟨Z2209,Z5614,Z2209,Z2209⟩,⟨Z3044,Z6516,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z543 76),Z4194,(R Z7626 u64 64),(R u76 Z543 76)⟩,⟨(R u29 Z1501 29),(R Z4875 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z5802,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3256,(R Z6646 u108 108),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R Z6873 u64 64),(R u65 Z29 65)⟩,⟨(R Z958 u20 20),Z4518,(R Z7800 u108 108),(R Z958 u20 20)⟩,⟨Z1818,Z5160,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z6134 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3847,Z7165,(R u84 (R u76 Z184 76) 84)⟩,⟨Z1187,Z4684,Z1187,Z1187⟩,⟨Z2030,(R Z5465 u103 103),Z2030,Z2030⟩,⟨Z2968,Z6364,Z2968,Z2968⟩⟩,⟨⟨(R u80 Z388 80),(R Z4040 u8 8),(R Z7524 u108 108),(R u80 Z388 80)⟩,⟨Z1410,(R Z4820 u8 8),Z1410,Z1410⟩,⟨Z2247,Z5669,Z2247,Z2247⟩,⟨Z3068,Z6548,Z3068,Z3068⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4318,Z7707,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1534 93),(R Z4895 u8 8),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z5866,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3311 u120 120),Z6678,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z6994 u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z1023 84),Z4553,(R Z7821 u108 108),(R u84 Z1023 84)⟩,⟨Z1834,Z5192,Z1834,Z1834⟩,⟨Z2779,Z6184,Z2779,Z2779⟩⟩,⟨⟨Z265,Z3881,Z7285,Z265⟩,⟨(R u29 Z1266 29),(R Z4753 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5506,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2989,(R Z6400 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z459,Z4138,Z7542,Z459⟩,⟨(R u84 Z1444 84),(R Z4839 u8 8),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),Z5718,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3096,(R Z6580 u99 99),Z3096,Z3096⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4358,(R Z7739 u99 99),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z5090,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R Z5996 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3333,(R Z6712 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3688,(R Z7059 u99 99),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R Z4592 u103 103),Z7846,(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z5286 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,Z6224,Z2831,Z2831⟩⟩,⟨⟨Z289,(R Z3995 u8 8),(R Z7362 u99 99),Z289⟩,⟨Z1330,(R Z4771 u8 8),Z1330,Z1330⟩,⟨Z2152,Z5550,Z2152,Z2152⟩,⟨Z3021,Z6436,Z3021,Z3021⟩⟩,⟨⟨Z502,Z4164,(R Z7588 u99 99),Z502⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z4857 u8 8),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z5755,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3206,Z6612,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4403,Z7760,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u80 Z1648 80),Z5108,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2577 49),(R Z6028 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3412,Z6810,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R (R Z6855 u64 64) u99 99),(R u1 Z12 1)⟩,⟨(R Z907 u20 20),Z4474,(R Z7785 u99 99),(R Z907 u20 20)⟩,⟨Z1756,Z5143,Z1756,Z1756⟩,⟨(R u84 Z2664 84),Z6090,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u76 Z172 76),Z3774,(R (R Z7138 u99 99) u108 108),(R u76 Z172 76)⟩,⟨(R Z1144 u88 88),Z4655,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u110 110),Z5440,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2928 113),Z6276,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,(R Z4022 u8 8),(R Z7492 u99 99),Z343⟩,⟨Z1386,(R Z4807 u8 8),Z1386,Z1386⟩,⟨(R (R Z2215 u41 41) u47 47),(R Z5629 u103 103),(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨Z3048,Z6524,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z547 76),Z4210,(R Z7688 u99 99),(R u76 Z547 76)⟩,⟨(R u29 Z1505 29),(R (R Z4880 u8 8) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R Z5823 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3261,Z6654,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z6882 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z967 84),Z4528,Z7804,(R u84 Z967 84)⟩,⟨Z1822,(R Z5165 u103 103),Z1822,Z1822⟩,⟨(R u56 Z2736 56),Z6148,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z194,Z3856,Z7207,Z194⟩,⟨(R Z1196 u88 88),Z4702,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2035,Z5476,Z2035,Z2035⟩,⟨Z2973,(R Z6376 u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z397 80),(R Z4046 u8 8),(R Z7530 u64 64),(R u80 Z397 80)⟩,⟨Z1414,(R Z4825 u8 8),Z1414,Z1414⟩,⟨Z2254,Z5679,Z2254,Z2254⟩,⟨(R Z3075 u64 64),Z6556,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4332,(R Z7714 u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1553,(R Z4902 u8 8),Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z5958,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3315 u120 120),(R Z6686 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R (R Z7008 u64 64) u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z1030 84),Z4561,(R (R Z7826 u64 64) u108 108),(R u84 Z1030 84)⟩,⟨Z1838,Z5215,Z1838,Z1838⟩,⟨(R Z2783 u120 120),Z6196,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z271 u8 8),Z3885,Z7310,(R Z271 u8 8)⟩,⟨(R u93 Z1287 93),(R Z4757 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2082 u120 120),(R Z5524 u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2993,Z6412,Z2993,Z2993⟩⟩,⟨⟨(R Z483 u12 12),Z4143,(R Z7546 u108 108),(R Z483 u12 12)⟩,⟨(R u76 Z1449 76),(R Z4843 u8 8),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2325 109),Z5732,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3103 u108 108),(R Z6588 u99 99),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z757 80),Z4367,Z7743,(R u80 Z757 80)⟩,⟨(R u93 Z1592 93),(R Z5094 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z6004 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R Z6763 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R Z7067 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z4602,(R Z7850 u64 64),(R u93 Z1083 93)⟩,⟨Z1924,Z5300,Z1924,Z1924⟩,⟨(R (R Z2837 u103 103) u120 120),Z6238,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z293,(R Z4002 u8 8),(R Z7370 u108 108),Z293⟩,⟨Z1348,(R Z4775 u8 8),Z1348,Z1348⟩,⟨Z2170,(R Z5561 u103 103),Z2170,Z2170⟩,⟨Z3029,Z6444,Z3029,Z3029⟩⟩,⟨⟨Z510,Z4170,(R Z7597 u99 99),Z510⟩,⟨(R u93 Z1487 93),(R Z4861 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R Z5765 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3211,Z6620,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4418,(R Z7767 u64 64),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5116,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z6046,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3427,(R Z6830 u99 99),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z6859,(R u65 Z21 65)⟩,⟨(R u84 Z923 84),Z4494,(R (R Z7790 u64 64) u99 99),(R u84 Z923 84)⟩,⟨Z1762,Z5148,Z1762,Z1762⟩,⟨(R u84 Z2674 84),(R Z6098 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u76 Z176 76),Z3799,(R Z7145 u108 108),(R u76 Z176 76)⟩,⟨Z1148,Z4667,Z1148,Z1148⟩,⟨Z1984,Z5447,Z1984,Z1984⟩,⟨Z2942,Z6286,Z2942,Z2942⟩⟩,⟨⟨(R Z350 u103 103),(R Z4027 u8 8),Z7512,(R Z350 u103 103)⟩,⟨Z1396,(R Z4812 u8 8),Z1396,Z1396⟩,⟨(R (R Z2237 u99 99) u108 108),Z5644,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3052,(R Z6532 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z557,Z4230,Z7693,Z557⟩,⟨(R u29 Z1509 29),(R Z4884 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z5842,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3294,Z6662,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z6950 u99 99),(R u1 Z38 1)⟩,⟨(R u84 Z971 84),Z4535,Z7809,(R u84 Z971 84)⟩,⟨Z1826,Z5176,Z1826,Z1826⟩,⟨(R u56 Z2749 56),Z6158,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R Z7250 u108 108),(R u65 Z226 65)⟩,⟨Z1200,Z4708,Z1200,Z1200⟩,⟨(R u56 Z2042 56),(R Z5483 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2979,Z6384,Z2979,Z2979⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z4123,(R Z7534 u99 99),(R (R Z429 u13 13) u41 41)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4830 u8 8) u103 103),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2264 u12 12),Z5699,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3080,Z6564,Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4340 u103 103),(R Z7726 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5060,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z5976,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,Z6694,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R Z7017 u108 108),(R u65 Z70 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4571,(R (R Z7831 u64 64) u108 108),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1860,Z5225,Z1860,Z1860⟩,⟨Z2787,(R Z6206 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z277,(R Z3980 u8 8),Z7314,Z277⟩,⟨Z1304,(R Z4761 u8 8),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5531,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z6420,Z2997,Z2997⟩⟩,⟨⟨Z492,Z4151,(R Z7550 u108 108),Z492⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z4848 u8 8),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z5738,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6596 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4381,(R Z7747 u64 64),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1604,Z5099,Z1604,Z1604⟩,⟨(R u113 Z2553 113),Z6012,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R Z6778 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R Z7086 u99 99),(R u65 Z117 65)⟩,⟨(R u24 Z1099 24),Z4614,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1943,Z5419,Z1943,Z1943⟩,⟨(R u56 Z2843 56),Z6250,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z297,(R Z4007 u8 8),(R Z7377 u108 108),Z297⟩,⟨Z1355,(R Z4779 u8 8),Z1355,Z1355⟩,⟨(R (R Z2184 u108 108) u110 110),Z5579,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3033,Z6496,Z3033,Z3033⟩⟩,⟨⟨Z529,Z4179,Z7607,Z529⟩,⟨(R u93 Z1491 93),(R Z4866 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z5778,Z2435,Z2435⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6628 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z827 80),Z4429,(R Z7771 u99 99),(R u80 Z827 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5127,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z6058,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,Z6840,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z6865 u108 108),(R u65 Z25 65)⟩,⟨Z927,Z4504,(R (R Z7796 u64 64) u99 99),Z927⟩,⟨Z1787,Z5155,Z1787,Z1787⟩,⟨(R (R Z2705 u37 37) u61 61),Z6114,(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩⟩,⟨⟨Z180,Z3826,(R Z7152 u108 108),Z180⟩,⟨(R u24 Z1158 24),Z4674,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z1999 u37 37) u47 47),(R Z5456 u103 103),(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z2958,Z6350,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z381 80),(R Z4031 u8 8),Z7520,(R u80 Z381 80)⟩,⟨Z1406,(R Z4816 u8 8),Z1406,Z1406⟩,⟨(R Z2241 u99 99),Z5656,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3061,Z6540,Z3061,Z3061⟩⟩,⟨⟨(R u76 Z594 76),Z4244,(R Z7700 u99 99),(R u76 Z594 76)⟩,⟨(R u93 Z1530 93),(R Z4889 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z5851,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3302,(R Z6670 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z6985 u108 108),(R u1 Z42 1)⟩,⟨Z988,Z4547,(R Z7816 u64 64),Z988⟩,⟨Z1830,Z5184,Z1830,Z1830⟩,⟨Z2769,Z6172,Z2769,Z2769⟩⟩,⟨⟨Z244,Z3868,(R (R Z7264 u64 64) u99 99),Z244⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4730,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2067,Z5494,Z2067,Z2067⟩,⟨Z2985,Z6392,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R (R Z7538 u64 64) u99 99),(R u65 Z446 65)⟩,⟨Z1440,(R Z4835 u8 8),Z1440,Z1440⟩,⟨(R Z2268 u12 12),Z5710,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3087,(R Z6572 u99 99),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z708 80),Z4347,(R (R Z7734 u99 99) u108 108),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),Z5068,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),Z5988,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3324,Z6702,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R Z7035 u64 64),(R u1 Z89 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4584,(R Z7839 u64 64),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1867 u99 99),Z5258,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u56 Z2797 56),Z6214,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z285,(R Z3990 u8 8),Z7328,Z285⟩,⟨Z1322,(R Z4766 u8 8),Z1322,Z1322⟩,⟨Z2136,Z5537,Z2136,Z2136⟩,⟨Z3006,Z6428,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z498 76),(R Z4159 u103 103),(R Z7560 u64 64),(R u76 Z498 76)⟩,⟨(R u84 Z1457 84),(R Z4852 u8 8),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z5746,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3195,(R Z6604 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4388,(R Z7751 u108 108),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1638 80),Z5104,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2557 113),Z6020,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3384,(R Z6799 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3756,Z7091,(R Z139 u99 99)⟩,⟨Z1114,(R Z4631 u103 103),Z1114,Z1114⟩,⟨Z1957,Z5424,Z1957,Z1957⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6258 u99 99),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z315,(R Z4011 u8 8),Z7386,Z315⟩,⟨Z1359,(R Z4799 u8 8),Z1359,Z1359⟩,⟨Z2189,Z5593,Z2189,Z2189⟩,⟨Z3038,Z6504,Z3038,Z3038⟩⟩,⟨⟨(R Z536 u12 12),Z4184,(R Z7615 u108 108),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R Z4870 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2470 80),(R Z5791 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3244,(R Z6636 u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4442,(R (R Z7775 u64 64) u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5135,Z1735,Z1735⟩,⟨(R u113 Z2614 113),(R Z6074 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,Z6846,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z6851 u99 99),(R u1 Z5 1)⟩,⟨(R Z904 u20 20),Z4462,(R (R Z7780 u99 99) u108 108),(R Z904 u20 20)⟩,⟨Z1751,(R Z5140 u103 103),Z1751,Z1751⟩,⟨(R Z2652 u20 20),Z6084,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3765,(R Z7127 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨Z1141,Z4651,Z1141,Z1141⟩,⟨Z1969,(R Z5435 u103 103),Z1969,Z1969⟩,⟨(R u49 Z2895 49),Z6270,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z332,(R (R Z4018 u8 8) u103 103),Z7395,Z332⟩,⟨Z1380,(R Z4804 u8 8),Z1380,Z1380⟩,⟨(R (R Z2210 u41 41) u47 47),Z5615,(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨Z3045,Z6518,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z544 76),Z4196,(R Z7629 u64 64),(R u76 Z544 76)⟩,⟨(R u29 Z1502 29),(R (R Z4876 u8 8) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),Z5808,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3258,(R Z6648 u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z6876,(R u65 Z30 65)⟩,⟨(R Z959 u20 20),Z4520,(R Z7801 u108 108),(R Z959 u20 20)⟩,⟨Z1819,Z5162,Z1819,Z1819⟩,⟨(R u113 Z2720 113),Z6138,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3850,(R Z7169 u64 64),(R u76 Z185 76)⟩,⟨Z1190,Z4687,Z1190,Z1190⟩,⟨Z2031,Z5466,Z2031,Z2031⟩,⟨Z2969,(R Z6366 u99 99),Z2969,Z2969⟩⟩,⟨⟨(R u80 Z390 80),(R Z4042 u8 8),Z7527,(R u80 Z390 80)⟩,⟨Z1411,(R Z4821 u8 8),Z1411,Z1411⟩,⟨Z2248,Z5671,Z2248,Z2248⟩,⟨Z3072,Z6550,Z3072,Z3072⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4322,Z7709,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1535 93),(R Z4896 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),Z5867,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3312 u120 120),Z6680,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7000 u64 64),(R u65 Z63 65)⟩,⟨(R u84 Z1024 84),Z4556,(R (R Z7822 u64 64) u108 108),(R u84 Z1024 84)⟩,⟨Z1835,Z5208,Z1835,Z1835⟩,⟨Z2780,Z6190,Z2780,Z2780⟩⟩,⟨⟨Z267,Z3882,(R Z7291 u64 64),Z267⟩,⟨(R u29 Z1267 29),(R Z4754 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5514,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2990,Z6406,Z2990,Z2990⟩⟩,⟨⟨Z466,Z4139,Z7543,Z466⟩,⟨(R u76 Z1445 76),(R Z4840 u8 8),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2322 109),Z5720,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3099 u108 108),(R Z6582 u99 99),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4362,(R (R Z7740 u64 64) u99 99),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1583 93),Z5091,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),Z5998,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3335,(R Z6730 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R Z7061 u108 108),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z4595,(R Z7847 u64 64),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5292,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6228,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z290,(R Z3996 u8 8),(R Z7364 u99 99),Z290⟩,⟨Z1341,(R Z4772 u8 8),Z1341,Z1341⟩,⟨(R u46 Z2153 46),(R Z5551 u103 103),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3023,Z6438,Z3023,Z3023⟩⟩,⟨⟨Z503,Z4166,Z7589,Z503⟩,⟨(R u93 Z1484 93),(R Z4858 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),Z5758,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3207 u110 110),Z6614,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4410,Z7761,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u80 Z1651 80),Z5110,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2578 49),Z6030,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3413,(R Z6811 u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z6856 u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z920 84),Z4476,(R (R Z7786 u64 64) u99 99),(R u84 Z920 84)⟩,⟨Z1759,Z5145,Z1759,Z1759⟩,⟨Z2668,Z6092,Z2668,Z2668⟩⟩,⟨⟨(R u84 Z173 84),Z3793,(R Z7139 u99 99),(R u84 Z173 84)⟩,⟨(R Z1145 u88 88),Z4656,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1975 u110 110),Z5441,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2933 113),Z6278,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z347,(R Z4023 u8 8),Z7493,Z347⟩,⟨Z1388,(R Z4808 u8 8),Z1388,Z1388⟩,⟨Z2231,Z5633,Z2231,Z2231⟩,⟨Z3049,Z6526,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z548 76),Z4216,Z7689,(R u76 Z548 76)⟩,⟨(R u29 Z1506 29),(R (R Z4881 u8 8) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),(R Z5829 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3263,Z6656,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z6887,Z35⟩,⟨(R u84 Z968 84),Z4530,Z7805,(R u84 Z968 84)⟩,⟨Z1823,(R Z5167 u103 103),Z1823,Z1823⟩,⟨Z2743,Z6150,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z195 1),Z3857,(R Z7208 u108 108),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z4703,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2036 56),Z5478,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2975,Z6378,Z2975,Z2975⟩⟩,⟨⟨(R Z402 u88 88),(R Z4047 u8 8),(R Z7531 u99 99),(R Z402 u88 88)⟩,⟨Z1417,(R Z4826 u8 8),Z1417,Z1417⟩,⟨Z2256,Z5690,Z2256,Z2256⟩,⟨(R Z3077 u64 64),Z6558,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4334,(R (R Z7717 u64 64) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R Z4903 u8 8),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),Z5962,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3316 u120 120),(R Z6688 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R Z7009 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z1031 84),Z4564,(R Z7828 u108 108),(R u84 Z1031 84)⟩,⟨Z1839,Z5216,Z1839,Z1839⟩,⟨(R Z2784 u120 120),(R Z6198 u99 99),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z272,Z3886,(R Z7311 u99 99),Z272⟩,⟨(R u93 Z1292 93),(R Z4758 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5526,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2994,(R Z6414 u99 99),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z486 76),Z4144,(R Z7547 u108 108),(R u76 Z486 76)⟩,⟨(R u84 Z1450 84),(R Z4844 u8 8),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),Z5733,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3104 u108 108),(R Z6590 u99 99),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u80 Z758 80),Z4374,Z7744,(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),Z5095,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6006,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,Z6766,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7082,(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),Z4603,(R Z7851 u64 64),(R u93 Z1088 93)⟩,⟨Z1936,Z5304,Z1936,Z1936⟩,⟨(R (R Z2838 u103 103) u120 120),Z6240,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z294,(R Z4003 u8 8),Z7371,Z294⟩,⟨Z1349,(R (R Z4776 u8 8) u103 103),Z1349,Z1349⟩,⟨Z2171,Z5567,Z2171,Z2171⟩,⟨Z3030,(R Z6446 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z512,Z4171,(R (R Z7598 u99 99) u108 108),Z512⟩,⟨(R u93 Z1488 93),(R Z4862 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z5768,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6622,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4420,(R Z7768 u64 64),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6048,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3452,(R Z6832 u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z6862 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z924 84),Z4495,(R (R Z7793 u64 64) u99 99),(R u84 Z924 84)⟩,⟨Z1763,(R Z5149 u103 103),Z1763,Z1763⟩,⟨(R Z2675 u120 120),(R Z6100 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u84 Z177 84),Z3800,Z7146,(R u84 Z177 84)⟩,⟨(R u24 Z1149 24),Z4668,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1987,Z5449,Z1987,Z1987⟩,⟨Z2946,Z6288,Z2946,Z2946⟩⟩,⟨⟨(R Z351 u103 103),(R Z4028 u8 8),(R Z7513 u99 99),(R Z351 u103 103)⟩,⟨Z1401,(R Z4813 u8 8),Z1401,Z1401⟩,⟨(R Z2238 u108 108),Z5645,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3054,(R Z6534 u99 99),Z3054,Z3054⟩⟩,⟨⟨Z564,Z4232,(R Z7696 u64 64),Z564⟩,⟨(R u93 Z1527 93),(R Z4886 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z5844,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3296,Z6664,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z6952 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z972 84),Z4536,Z7810,(R u84 Z972 84)⟩,⟨Z1827,Z5177,Z1827,Z1827⟩,⟨(R u56 Z2750 56),Z6162,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R Z7256 u64 64),(R u65 Z227 65)⟩,⟨(R u24 Z1203 24),Z4722,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u56 Z2044 56),Z5489,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2982,Z6386,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),Z4124,(R Z7535 u99 99),(R u65 Z434 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z4831 u8 8),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2265 u12 12),Z5700,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3082,(R Z6566 u64 64),Z3082,Z3082⟩⟩,⟨⟨Z671,Z4342,(R Z7729 u64 64),Z671⟩,⟨(R u29 Z1564 29),Z5062,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z5978,Z2522,Z2522⟩,⟨Z3320,Z6696,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R (R Z7021 u64 64) u108 108),(R u65 Z71 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4572,(R (R Z7832 u64 64) u108 108),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1863,Z5230,Z1863,Z1863⟩,⟨(R u56 Z2789 56),(R Z6208 u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z281,(R Z3982 u8 8),Z7318,Z281⟩,⟨Z1307,(R Z4762 u8 8),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5532,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2998,(R Z6422 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z495,Z4152,(R (R Z7551 u64 64) u108 108),Z495⟩,⟨(R u84 Z1454 84),(R Z4849 u8 8),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u46 (R u45 Z2332 45) 46),Z5740,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6598 u64 64) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z805 80),Z4382,(R Z7748 u108 108),(R u80 Z805 80)⟩,⟨Z1606,Z5100,Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z6014,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3373,Z6796,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3729,Z7087,(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),Z4619,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1951,Z5421,Z1951,Z1951⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6252,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z298,(R Z4008 u8 8),(R Z7380 u108 108),Z298⟩,⟨Z1356,(R Z4781 u8 8),Z1356,Z1356⟩,⟨(R (R Z2185 u108 108) u110 110),Z5580,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3034,(R Z6498 u99 99),Z3034,Z3034⟩⟩,⟨⟨Z531,Z4180,Z7608,Z531⟩,⟨(R u93 Z1492 93),(R Z4867 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u46 Z2446 46),Z5780,(R u46 Z2446 46),(R u46 Z2446 46)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6630 u108 108),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4430,(R Z7772 u99 99),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5129,Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6062,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R Z6841 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z6866 u108 108),(R u65 Z26 65)⟩,⟨Z934,Z4506,(R Z7797 u108 108),Z934⟩,⟨Z1788,(R Z5157 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2708 113),Z6118,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3829,(R Z7156 u108 108),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1160,Z4675,Z1160,Z1160⟩,⟨(R (R Z2001 u37 37) u47 47),Z5457,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z2959,Z6358,Z2959,Z2959⟩⟩,⟨⟨Z383,(R Z4032 u8 8),(R Z7521 u64 64),Z383⟩,⟨Z1407,(R Z4817 u8 8),Z1407,Z1407⟩,⟨Z2243,Z5658,Z2243,Z2243⟩,⟨Z3062,(R Z6542 u108 108),Z3062,Z3062⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4247,(R (R Z7704 u64 64) u99 99),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1531 93),(R Z4891 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z5854,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3303,(R Z6672 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z6991 u64 64),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),Z4548,(R Z7817 u64 64),(R u84 Z1017 84)⟩,⟨Z1831,Z5185,Z1831,Z1831⟩,⟨Z2770,Z6178,Z2770,Z2770⟩⟩,⟨⟨Z247,Z3875,(R Z7265 u108 108),Z247⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z4731,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2069,Z5500,Z2069,Z2069⟩,⟨Z2986,Z6394,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z447 65),Z4134,(R Z7539 u108 108),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),(R Z4836 u8 8),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2318 109),Z5712,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3089,(R (R Z6574 u99 99) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z722 u110 110),Z4350,(R Z7735 u99 99),(R Z722 u110 110)⟩,⟨(R u29 Z1568 29),Z5071,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),Z5990,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z6706 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,Z7039,(R u1 Z90 1)⟩,⟨Z1042,Z4586,(R Z7841 u64 64),Z1042⟩,⟨(R (R Z1868 u99 99) u108 108),Z5261,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2803,Z6216,Z2803,Z2803⟩⟩,⟨⟨Z286,(R Z3991 u8 8),(R Z7331 u64 64),Z286⟩,⟨Z1323,(R Z4767 u8 8),Z1323,Z1323⟩,⟨(R u46 Z2147 46),(R Z5543 u103 103),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3009,Z6430,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z499 76),(R Z4160 u103 103),(R Z7566 u64 64),(R u76 Z499 76)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z4853 u8 8),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z5752,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3197,Z6606,Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4390 u103 103),(R Z7752 u108 108),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1639,Z5105,Z1639,Z1639⟩,⟨(R u113 Z2558 113),Z6022,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3385,(R Z6805 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z7092,Z141⟩,⟨Z1127,(R Z4632 u103 103),Z1127,Z1127⟩,⟨Z1960,Z5425,Z1960,Z1960⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6260 u99 99),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z320,(R Z4012 u8 8),(R Z7387 u64 64),Z320⟩,⟨Z1360,(R Z4800 u8 8),Z1360,Z1360⟩,⟨Z2197,Z5603,Z2197,Z2197⟩,⟨Z3041,(R Z6508 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z539 76),Z4186,(R Z7616 u108 108),(R u76 Z539 76)⟩,⟨(R u93 Z1496 93),(R Z4871 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2471 80),Z5797,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3245,(R Z6638 u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4450,(R (R Z7776 u99 99) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5136,Z1736,Z1736⟩,⟨(R u113 Z2616 113),(R Z6076 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3491,(R Z6847 u64 64),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z6853 u99 99),(R u1 Z8 1)⟩,⟨(R Z905 u20 20),Z4464,(R (R (R Z7781 u64 64) u99 99) u108 108),(R Z905 u20 20)⟩,⟨Z1753,Z5141,Z1753,Z1753⟩,⟨Z2662,Z6086,Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3767,(R Z7136 u64 64),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1142 u88 88),Z4652,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u110 110),Z5436,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u113 Z2921 113),Z6272,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,(R (R Z4019 u8 8) u103 103),(R Z7396 u64 64),Z334⟩,⟨Z1382,(R (R Z4805 u8 8) u103 103),Z1382,Z1382⟩,⟨(R (R Z2211 u41 41) u47 47),Z5616,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z3046,Z6520,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z545 76),Z4202,Z7630,(R u76 Z545 76)⟩,⟨(R u29 Z1503 29),(R (R Z4877 u8 8) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2493 49),Z5809,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3259,(R (R Z6650 u64 64) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R Z6877 u64 64),(R u65 Z31 65)⟩,⟨(R Z960 u20 20),Z4526,(R (R Z7802 u64 64) u108 108),(R Z960 u20 20)⟩,⟨Z1820,Z5163,Z1820,Z1820⟩,⟨Z2731,(R Z6142 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z186 84),Z3854,(R Z7187 u64 64),(R u84 Z186 84)⟩,⟨Z1193,Z4698,Z1193,Z1193⟩,⟨Z2032,(R Z5473 u103 103),Z2032,Z2032⟩,⟨Z2970,(R Z6368 u99 99),Z2970,Z2970⟩⟩,⟨⟨Z392,(R Z4043 u8 8),Z7528,Z392⟩,⟨Z1412,(R Z4823 u8 8),Z1412,Z1412⟩,⟨Z2250,Z5673,Z2250,Z2250⟩,⟨(R Z3073 u64 64),Z6552,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u76 Z605 76),Z4326,(R Z7711 u64 64),(R u76 Z605 76)⟩,⟨(R u93 Z1536 93),(R Z4897 u8 8),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),Z5868,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3313,Z6682,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R (R Z7002 u99 99) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z1025 84),(R Z4557 u103 103),(R Z7824 u108 108),(R u84 Z1025 84)⟩,⟨Z1836,Z5211,Z1836,Z1836⟩,⟨(R Z2781 u120 120),Z6192,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z269 u8 8),Z3883,Z7307,(R Z269 u8 8)⟩,⟨(R u93 Z1281 93),(R Z4755 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5516,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2991,Z6408,Z2991,Z2991⟩⟩,⟨⟨Z478,Z4140,Z7544,Z478⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z4841 u8 8) u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2323 109),Z5723,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3101 u108 108),(R Z6584 u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4364,(R Z7741 u108 108),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1590 93),Z5092,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6000,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R Z6747 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,Z7064,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4596,(R Z7848 u64 64),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z5293,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u120 120),(R Z6230 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z291,(R Z3998 u8 8),(R Z7367 u99 99),Z291⟩,⟨Z1343,(R Z4773 u8 8),Z1343,Z1343⟩,⟨Z2156,Z5554,Z2156,Z2156⟩,⟨Z3026,Z6440,Z3026,Z3026⟩⟩,⟨⟨Z504,Z4167,(R Z7590 u108 108),Z504⟩,⟨(R u93 Z1485 93),(R Z4859 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R Z5762 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3208 u110 110),Z6616,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u80 Z817 80),Z4414,(R Z7762 u64 64),(R u80 Z817 80)⟩,⟨(R Z1654 u88 88),Z5112,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2579 49),Z6034,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3417,(R Z6817 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z6857,(R u65 Z19 65)⟩,⟨(R u84 Z921 84),Z4488,(R Z7788 u99 99),(R u84 Z921 84)⟩,⟨Z1760,Z5146,Z1760,Z1760⟩,⟨(R u84 Z2669 84),Z6094,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z174,Z3794,(R Z7143 u99 99),Z174⟩,⟨Z1146,Z4663,Z1146,Z1146⟩,⟨(R Z1976 u110 110),Z5444,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2934 113),Z6280,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4024 u8 8),(R Z7494 u108 108),(R Z348 u103 103)⟩,⟨Z1394,(R Z4810 u8 8),Z1394,Z1394⟩,⟨Z2234,Z5635,Z2234,Z2234⟩,⟨Z3050,Z6528,Z3050,Z3050⟩⟩,⟨⟨Z550,(R Z4222 u103 103),(R Z7690 u108 108),Z550⟩,⟨(R u29 Z1507 29),(R (R Z4882 u8 8) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2498 49),(R Z5830 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3291,Z6658,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,Z6918,(R u1 Z36 1)⟩,⟨(R u84 Z969 84),Z4532,(R Z7807 u64 64),(R u84 Z969 84)⟩,⟨Z1824,(R Z5170 u103 103),Z1824,Z1824⟩,⟨(R u56 Z2746 56),Z6154,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u1 Z206 1),Z3858,(R Z7247 u64 64),(R u1 Z206 1)⟩,⟨(R Z1198 u88 88),Z4704,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2038 56),Z5479,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2976,Z6380,Z2976,Z2976⟩⟩,⟨⟨Z406,(R Z4048 u8 8),(R (R Z7532 u99 99) u108 108),Z406⟩,⟨Z1420,(R Z4827 u8 8),Z1420,Z1420⟩,⟨Z2259,Z5695,Z2259,Z2259⟩,⟨(R Z3078 u64 64),Z6560,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4336,(R Z7722 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5058,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z5966,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,Z6690,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,Z7010,(R u65 Z68 65)⟩,⟨(R u84 Z1035 84),Z4566,(R (R Z7829 u64 64) u108 108),(R u84 Z1035 84)⟩,⟨Z1856,Z5217,Z1856,Z1856⟩,⟨Z2785,(R Z6200 u99 99),Z2785,Z2785⟩⟩,⟨⟨(R Z273 u8 8),(R Z3978 u8 8),Z7312,(R Z273 u8 8)⟩,⟨(R u93 Z1293 93),(R Z4759 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5527,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2995,(R Z6416 u99 99),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z488 76),Z4146,(R Z7548 u108 108),(R u76 Z488 76)⟩,⟨(R u76 Z1451 76),(R Z4846 u8 8),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5735,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6592 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z768,Z4378,Z7745,Z768⟩,⟨(R u93 Z1594 93),Z5096,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),Z6008,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3355,(R Z6770 u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,Z7084,(R u65 Z115 65)⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨Z1937,Z5305,Z1937,Z1937⟩,⟨(R Z2839 u103 103),Z6242,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z295,(R Z4004 u8 8),Z7375,Z295⟩,⟨Z1353,(R Z4777 u8 8),Z1353,Z1353⟩,⟨Z2182,Z5572,Z2182,Z2182⟩,⟨Z3031,(R Z6448 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z524,Z4172,(R (R Z7604 u64 64) u99 99),Z524⟩,⟨(R u93 Z1489 93),(R Z4863 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z5776,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6624,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4422,(R (R Z7769 u99 99) u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5122,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6050,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3460,(R Z6838 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R Z6863 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z925 84),Z4496,(R Z7794 u99 99),(R u84 Z925 84)⟩,⟨Z1770,Z5152,Z1770,Z1770⟩,⟨Z2681,Z6102,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z178 76),Z3803,Z7148,(R u76 Z178 76)⟩,⟨(R u24 Z1154 24),Z4671,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1996,Z5452,Z1996,Z1996⟩,⟨Z2949,(R Z6290 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z352 u103 103),(R Z4029 u8 8),Z7514,(R Z352 u103 103)⟩,⟨Z1402,(R Z4814 u8 8),Z1402,Z1402⟩,⟨(R (R Z2239 u99 99) u108 108),Z5646,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3056,(R Z6536 u99 99),Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4234,(R Z7697 u99 99),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1528 93),(R Z4887 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z5845,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3297,Z6666,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z6958 u64 64),(R u1 Z40 1)⟩,⟨Z979,Z4542,(R Z7811 u64 64),Z979⟩,⟨Z1828,Z5178,Z1828,Z1828⟩,⟨Z2754,(R Z6166 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R Z7257 u99 99),(R u65 Z233 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4726,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u56 Z2047 56),Z5491,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2983,Z6388,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z440 65),Z4130,(R Z7536 u99 99),(R u65 Z440 65)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z4832 u8 8),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2266 u12 12),Z5705,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3083,(R Z6568 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u46 Z689 46),Z4344,(R Z7731 u64 64),(R u46 Z689 46)⟩,⟨(R u29 Z1565 29),Z5064,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z5980,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,(R Z6698 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3649,Z7029,Z87⟩,⟨(R u84 Z1039 84),Z4578,Z7833,(R u84 Z1039 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5242,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u56 Z2795 56),Z6210,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z282,(R Z3983 u8 8),(R Z7319 u64 64),Z282⟩,⟨Z1315,(R Z4763 u8 8),Z1315,Z1315⟩,⟨(R u109 Z2128 109),Z5533,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R Z6424 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z496 76),Z4155,(R Z7556 u64 64),(R u76 Z496 76)⟩,⟨(R u76 Z1455 76),(R Z4850 u8 8),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z5744,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3158,(R (R Z6600 u64 64) u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z807 80),Z4384,(R Z7749 u108 108),(R u80 Z807 80)⟩,⟨(R u24 Z1617 24),Z5101,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2555 113),Z6016,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R Z6797 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,(R Z7088 u108 108),(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),Z4620,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1953,Z5422,Z1953,Z1953⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6254,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z299,(R Z4009 u8 8),(R Z7381 u108 108),Z299⟩,⟨Z1357,(R Z4782 u8 8),Z1357,Z1357⟩,⟨(R Z2187 u110 110),Z5588,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3035,(R Z6500 u99 99),Z3035,Z3035⟩⟩,⟨⟨(R Z533 u12 12),Z4182,(R Z7611 u64 64),(R Z533 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z4868 u8 8) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5781,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3242,(R Z6632 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4432,(R Z7773 u99 99),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5131,Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R Z6066 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,Z6842,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R Z6867 u108 108),(R u65 Z27 65)⟩,⟨Z936,Z4512,(R Z7798 u108 108),Z936⟩,⟨Z1789,Z5158,Z1789,Z1789⟩,⟨(R u113 Z2713 113),Z6126,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3830,(R (R Z7157 u64 64) u108 108),(R u76 Z182 76)⟩,⟨Z1165,Z4676,Z1165,Z1165⟩,⟨(R Z2002 u47 47),Z5459,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2962,Z6360,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z384 80),(R Z4038 u8 8),(R Z7522 u99 99),(R u80 Z384 80)⟩,⟨Z1408,(R (R Z4818 u8 8) u103 103),Z1408,Z1408⟩,⟨Z2244,Z5666,Z2244,Z2244⟩,⟨Z3066,(R Z6544 u108 108),Z3066,Z3066⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4314,(R Z7705 u108 108),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1532 93),(R Z4892 u8 8),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z5855,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3306,Z6674,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z6992 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z1018 84),Z4550,(R Z7818 u108 108),(R u84 Z1018 84)⟩,⟨Z1832,Z5186,Z1832,Z1832⟩,⟨Z2777,Z6180,Z2777,Z2777⟩⟩,⟨⟨Z255,Z3879,Z7266,Z255⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨Z2071,Z5501,Z2071,Z2071⟩,⟨Z2987,Z6396,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z452 65),Z4135,Z7540,(R u65 Z452 65)⟩,⟨(R u76 Z1442 76),(R Z4837 u8 8),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2319 109),Z5714,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3091,(R (R Z6576 u99 99) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z724,Z4351,(R Z7737 u99 99),Z724⟩,⟨(R u29 Z1569 29),Z5088,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),Z5992,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,(R Z6708 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,Z7054,(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z4588,Z7844,(R u29 Z1044 29)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5263,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2807,Z6218,Z2807,Z2807⟩⟩,⟨⟨Z287,(R Z3992 u8 8),(R Z7352 u64 64),Z287⟩,⟨Z1327,(R Z4769 u8 8),Z1327,Z1327⟩,⟨Z2150,Z5545,Z2150,Z2150⟩,⟨Z3015,Z6432,Z3015,Z3015⟩⟩,⟨⟨(R u76 Z500 76),Z4162,(R Z7581 u108 108),(R u76 Z500 76)⟩,⟨(R u29 Z1469 29),(R Z4854 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z5753 u103 103),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3199,Z6608,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z811 80),(R Z4392 u103 103),(R (R Z7753 u64 64) u108 108),(R u80 Z811 80)⟩,⟨(R u80 Z1642 80),Z5106,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2575,Z6024,Z2575,Z2575⟩,⟨Z3388,Z6808,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3762,Z7099,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1128,(R Z4638 u103 103),Z1128,Z1128⟩,⟨Z1962,Z5426,Z1962,Z1962⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6262,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4014 u8 8),Z7390,(R Z321 u8 8)⟩,⟨Z1368,(R Z4801 u8 8),Z1368,Z1368⟩,⟨Z2198,Z5608,Z2198,Z2198⟩,⟨Z3042,Z6512,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z541 76),Z4187,(R (R Z7617 u64 64) u108 108),(R u76 Z541 76)⟩,⟨(R u93 Z1497 93),(R Z4873 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2481 80),Z5799,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3246,(R Z6640 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4451,(R (R Z7777 u99 99) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z5137,Z1737,Z1737⟩,⟨(R Z2626 u99 99),Z6078,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3493,(R Z6848 u99 99),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38784 ok38784)
